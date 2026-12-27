import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s40321 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 8191183124523274141738) (lf 57349)) (node (lf 2885984291) (lf 136348771008632) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 1008908579568877626) (lf 15235375299) (lf 15235375299)) (node (lf 1008928926708973774) (lf 1130504672546062372) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 1269899) (lf 3359063) (lf 1269899) (lf 1269899)) (node (lf 26941055082509) (lf 117659824472116) (lf 26941055082509) (lf 26941055082509)) (node (lf 50032947060803) (lf 112158642618444) (lf 50032947060803) (lf 50032947060803)) (node (lf 108807751488355205487820872) (lf 1103512765085892696) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 12013707411) (lf 1008892087766876188) (lf 12013707411) (lf 12013707411)) (node (lf 12550840499) (lf 136354743648356) (lf 12550840499) (lf 12550840499)) (node (lf 14698586323) (lf 1035951068054077536) (lf 14698586323) (lf 14698586323)) (node (lf 2007267) (lf 738667311682322444) (lf 2007267) (lf 2007267))) (node (node (lf 50031738724379) (lf 1008908580441292858) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 8412724202890844700724) (lf 16711622837) (lf 16711622837)) (node (lf 136903762043081) (lf 1130485979774369812) (lf 136903762043081) (lf 136903762043081)) (node (lf 1040481) (lf 882790193923620890) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1335429) (lf 3375413) (lf 972878681561825336) (lf 1335429)) (node (lf 125905692565667) (lf 774704906270769180) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182403) (lf 954873079279550536) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101313244) (lf 1130525563401519142) (lf 15101313244) (lf 15101313244))) (node (node (lf 112710479093893) (lf 3318163) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739076749) (lf 12214845494) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167996997) (lf 9150593983432754987092) (lf 5167996997) (lf 5167996997)) (node (lf 1080994217999302828) (lf 7453367386077380771848) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 117108525670547) (lf 15033524320) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447603) (lf 819749698637578284) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311307530437) (lf 1080990362862747750) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007253) (lf 675621314945531924) (lf 2007253) (lf 2007253))) (node (node (lf 8043618172539944263818) (lf 1008918476045942860) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9224227824150619963546) (lf 837769594705231926) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1558297154224275530) (lf 134700107366420) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3383707) (lf 8191120065332397817882) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 918820094346887196) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893181635) (lf 1026930673317609544) (lf 13893181635) (lf 13893181635)) (node (lf 57731139018789) (lf 1103489672657010736) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1187979) (lf 3506539) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 13422805064) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 9150593984532266614870) (lf 1695823) (lf 1695823)) (node (lf 132507192058031) (lf 7010429357724455305228) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10256777044238822162438) (lf 918828887084204043) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 93696104730989123407855638) (lf 9150566939844758159404) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881943) (lf 1130500272620437512) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577650871) (lf 7969759133148945661972) (lf 16577650871) (lf 16577650871))) (node (node (lf 846763051944411276) (lf 1008926169741606923) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 69823216672815) (lf 8486484158687564480566) (lf 69823216672815) (lf 69823216672815)) (node (lf 9224362949183415074970) (lf 137999044313114) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293455) (lf 6789149506826970382372) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122313) (lf 3375437) (lf 1122313) (lf 1122313)) (node (lf 58827831861283) (lf 85770363551772) (lf 58827831861283) (lf 58827831861283)) (node (lf 5973286981) (lf 8265123241897275113548) (lf 5973286981) (lf 5973286981)) (node (lf 131407143526567) (lf 138001460822078) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 2214731785) (lf 3473785) (lf 2214731785) (lf 2214731785)) (node (lf 1369155862660497424) (lf 131955757547606) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 7583932489) (lf 8855473103149164445786) (lf 7583932489) (lf 7583932489)) (node (lf 925745) (lf 7010456379322219577356) (lf 925745) (lf 925745))) (node (node (lf 12416376969) (lf 837769590141796359) (lf 12416376969) (lf 12416376969)) (node (lf 9076653869361651925142) (lf 8265042163909842763828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882121) (lf 1130488178260787212) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056429) (lf 6789149499130388987926) (lf 2056429) (lf 2056429))) (node (node (lf 6375858207) (lf 1117015860944044043) (lf 6375858207) (lf 6375858207)) (node (lf 12752224440) (lf 8043699252721969889338) (lf 12752224440) (lf 12752224440)) (node (lf 69825498701911) (lf 138000520839200) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440925) (lf 7010591501604692099110) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548869) (lf 3309867) (lf 909820590197129258) (lf 548869)) (node (lf 12013838499) (lf 102265050841116) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 1035930177333149754) (lf 55530505183301) (lf 55530505183301)) (node (lf 1008928926440472734) (lf 1103500666968145956) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 24740152582149) (lf 3211609) (lf 24740152582149) (lf 24740152582149)) (node (lf 1351106279510409228) (lf 131953475846196) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 99739700883462732043010058) (lf 8265105231896812109908) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 1130534363252768862) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14161207443) (lf 85771236130844) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 15436071014) (lf 12282388643) (lf 12282388643)) (node (lf 14430134467) (lf 9150666047623862812768) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 7453250294686092181516) (lf 2023651) (lf 2023651))) (node (node (lf 85232590831888008332066826) (lf 1080966174479351866) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576050203) (lf 1008905281033994292) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930389) (lf 1103472078591655956) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162371) (lf 6272631660065350516762) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3506485) (lf 8781650082664010203198) (lf 1597579)) (node (lf 125905692565637) (lf 819740902544556060) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111478853765) (lf 8265105225299742343240) (lf 117111478853765) (lf 117111478853765)) (node (lf 6913040483) (lf 1103478677137915946) (lf 6913040483) (lf 6913040483))) (node (node (lf 7526974222789667537028) (lf 3391845) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488486540) (lf 126456320278586) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1495237412451287052) (lf 1117009263874359380) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856929871) (lf 8781532959386884407304) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14295474325) (lf 15436177510) (lf 14295474325) (lf 14295474325)) (node (lf 9002857885867424759972) (lf 9150485875051465343020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406084) (lf 136347898544234) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147447) (lf 6789095454835348815892) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888236565) (lf 112159515197516) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107381) (lf 8043699250522946633782) (lf 12685107381) (lf 12685107381)) (node (lf 12765570287405265141786) (lf 137998775877654) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260681) (lf 8191237158922709663770) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000343173) (lf 3277119) (lf 10000343173) (lf 10000343173)) (node (lf 127005875364007) (lf 954848891365916700) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503843529) (lf 1080973869248757832) (lf 15503843529) (lf 15503843529)) (node (lf 1603338648727093284) (lf 134701986414640) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1302667) (lf 3309935) (lf 1302667) (lf 1302667)) (node (lf 12819243183) (lf 131955086458956) (lf 12819243183) (lf 12819243183)) (node (lf 6375989323) (lf 9150621006130030886998) (lf 6375989323) (lf 6375989323)) (node (lf 131957436039342) (lf 8191020978444014092300) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 14429642899) (lf 94567328989228) (lf 14429642899) (lf 14429642899)) (node (lf 105015777091735) (lf 9150593961442522431532) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134423) (lf 1103489669972656136) (lf 14430134423) (lf 14430134423)) (node (lf 8121032793) (lf 882786897804951572) (lf 8121032793) (lf 8121032793))) (node (node (lf 8117414155484147122316) (lf 1080983764853276683) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819325111) (lf 9150593966940080570422) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 1130500273828397082) (lf 14832853197) (lf 14832853197)) (node (lf 3277077) (lf 765702103586127908) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1188989884648439812) (lf 3178833) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 90068884532267569981440010) (lf 98967589650476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933166948361) (lf 1008918473831350348) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 1103503967650562116) (lf 16577781927) (lf 16577781927))) (node (node (lf 270353) (lf 3416479) (lf 270353) (lf 270353)) (node (lf 11879686289) (lf 14630600794) (lf 11879686289) (lf 11879686289)) (node (lf 12396644405983100600336) (lf 119855224012890) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 132507124990128) (lf 765688905285763084) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14563844233) (lf 963870385144250422) (lf 14563844233) (lf 14563844233)) (node (lf 1515577) (lf 9150503893848021368884) (lf 1515577) (lf 1515577)) (node (lf 66526963769417) (lf 1130493675819008012) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007261) (lf 8781478923887937257494) (lf 2007261) (lf 2007261))) (node (node (lf 12819095703) (lf 125351439925259) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 918836587021303866) (lf 1597507) (lf 1597507)) (node (lf 69825364451359) (lf 138002265882656) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211553) (lf 8191183122324250886182) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 155659) (lf 3506477) (lf 828759095439196208) (lf 155659)) (node (lf 15235080355) (lf 119857237147676) (lf 15235080355) (lf 15235080355)) (node (lf 97926090784102505085681668) (lf 9150666026733141884986) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690018337) (lf 1130496976098770982) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 80999653353768227677749252) (lf 3359067) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460059301) (lf 116560447045686) (lf 103915460059301) (lf 103915460059301)) (node (lf 113813212455107) (lf 963886876946251860) (lf 113813212455107) (lf 113813212455107)) (node (lf 1630361895557480490) (lf 675614713043927048) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1220629) (lf 12214255627) (lf 1220629) (lf 1220629)) (node (lf 6863008549520194945170) (lf 136355548954736) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8043744303020015894674) (lf 1080989262411546724) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056403) (lf 7231952416195958210572) (lf 2056403) (lf 2056403))) (node (node (lf 120407194837147) (lf 963880277192015879) (lf 120407194837147) (lf 120407194837147)) (node (lf 105016045559979) (lf 1080962875072053300) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711885013) (lf 1130496974890811412) (lf 16711885013) (lf 16711885013)) (node (lf 3227907) (lf 8191102050933888303130) (lf 3227907) (lf 3227907)))) (node (node (node (lf 873787397950750852) (lf 3178809) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1026915284114751620) (lf 837755301054070812) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840311429) (lf 8265123239698251857992) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023779) (lf 1103489672254357546) (lf 15504023779) (lf 15504023779))) (node (node (lf 253969) (lf 3539301) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 112163608428616) (lf 3288719403) (lf 3288719403)) (node (lf 121509793800333) (lf 1117009264277127252) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574767) (lf 5534689831825006821388) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516339626117) (lf 16107266160) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424645268) (lf 918828890439909420) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834291348) (lf 1130485978969063432) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986798679) (lf 765693303332274196) (lf 7986798679) (lf 7986798679))) (node (node (lf 1279039888305635348) (lf 1080980466318344203) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1548461) (lf 918834387998048310) (lf 1548461) (lf 1548461)) (node (lf 121510733373595) (lf 1130500273559961622) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195149) (lf 90166933094432) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074117765) (lf 3178821) (lf 11074117765) (lf 11074117765)) (node (lf 126456052433063) (lf 9150566931048665137180) (lf 126456052433063) (lf 126456052433063)) (node (lf 15503909059) (lf 1080973870188331080) (lf 15503909059) (lf 15503909059)) (node (lf 1099008066820260004) (lf 1130522266074546232) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1695903) (lf 3391859) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 123159530176596) (lf 16040452267) (lf 16040452267)) (node (lf 14966972619) (lf 1080981566769725526) (lf 14966972619) (lf 14966972619)) (node (lf 7584211049) (lf 6272568601973985820684) (lf 7584211049) (lf 7584211049))) (node (node (lf 100615985488019) (lf 900818886352863243) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642841239) (lf 9150666019036560490540) (lf 105015642841239) (lf 105015642841239)) (node (lf 16577650839) (lf 1130525561388253192) (lf 16577650839) (lf 16577650839)) (node (lf 13872496543862660726840) (lf 6272586621870053474326) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 2214846487) (lf 119856096591962) (lf 2214846487) (lf 2214846487)) (node (lf 12819292319) (lf 1080963973644107830) (lf 12819292319) (lf 12819292319)) (node (lf 15101304989) (lf 1130522264061280282) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 8191237164420267802660) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13490069641) (lf 3293521) (lf 13490069641) (lf 13490069641)) (node (lf 783720904639398026) (lf 123156845821996) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7047028745) (lf 8486529206778466173004) (lf 7047028745) (lf 7047028745)) (node (lf 57731273498697) (lf 1130522267282505802) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879456905) (lf 10470121500) (lf 11879456905) (lf 11879456905)) (node (lf 1080961229026328720) (lf 125359358771296) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12396716473472743178256) (lf 8486529217773582450784) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 974931) (lf 909804095509102604) (lf 974931) (lf 974931))) (node (node (lf 118757323341960) (lf 100064887128118) (lf 118757323341960) (lf 118757323341960)) (node (lf 171531867463732) (lf 954862085505450036) (lf 171531867463732) (lf 171531867463732)) (node (lf 12691900407449987481672) (lf 1130500272888872972) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1810621) (lf 909809595080851478) (lf 1810621) (lf 1810621))) (node (node (lf 1297054836638056464) (lf 136347495776267) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1614019) (lf 8265105217603160948794) (lf 1614019) (lf 1614019)) (node (lf 105785658223678075989245982) (lf 16442523680) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260709) (lf 855775195645329446) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548899) (lf 3244337) (lf 7453367412465659838520) (lf 548899)) (node (lf 1351717) (lf 136349911810076) (lf 1351717) (lf 1351717)) (node (lf 117111478853827) (lf 9150503904843137646664) (lf 117111478853827) (lf 117111478853827)) (node (lf 6510288929) (lf 1130504672680280102) (lf 6510288929) (lf 6510288929))) (node (node (lf 95118293082253) (lf 3490139) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 125356540198966) (lf 97318390243469) (lf 97318390243469)) (node (lf 927853687049044106) (lf 981901275455766612) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175177901) (lf 6494019600652427411464) (lf 16175177901) (lf 16175177901))) (node (node (lf 10182981059645083369476) (lf 13690830859) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1387139475112869924) (lf 9150395803058917769260) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1531272257522516036) (lf 1117018060370149476) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1728691) (lf 882782499758440460) (lf 1728691) (lf 1728691))) (node (node (lf 120409073901723) (lf 1080973869248479243) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911211163) (lf 8043618185729653817398) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885001) (lf 1103492969312894996) (lf 16711885001) (lf 16711885001)) (node (lf 3318163) (lf 7010528444612839030810) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 900805695837372444) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 1008916274808094792) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007331) (lf 1130525563669954602) (lf 15504007331) (lf 15504007331))) (node (node (lf 385055) (lf 3359083) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 125357748158536) (lf 3154468903) (lf 3154468903)) (node (lf 1062962225558880396) (lf 981902374967394390) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826438324271) (lf 6124985642184786214924) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7822230220957683957892) (lf 1138814) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772698647) (lf 9150548925446248644652) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419557713788950) (lf 1130493675550572552) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16712130775) (lf 81370840039444) (lf 16712130775) (lf 16712130775))) (node (node (lf 103914386186389) (lf 1008923973604081750) (lf 103914386186389) (lf 103914386186389)) (node (lf 12684992669) (lf 8043744286519220420662) (lf 12684992669) (lf 12684992669)) (node (lf 120410684874907) (lf 1130525562327777302) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162383) (lf 1071957873766367264) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 13221798021) (lf 13221798021)) (node (lf 58827026571307) (lf 9150593952646429409308) (lf 58827026571307) (lf 58827026571307)) (node (lf 126458200129730) (lf 954875279644983372) (lf 126458200129730) (lf 126458200129730)) (node (lf 1892455) (lf 1130511271360757822) (lf 1892455) (lf 1892455))) (node (node (lf 1140957193) (lf 3252619) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 136353669906516) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 8855446081551400173658) (lf 16040845519) (lf 16040845519)) (node (lf 7584210993) (lf 6125012663782550487052) (lf 7584210993) (lf 7584210993))) (node (node (lf 963870386419851410) (lf 1008905281906409524) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 135802505322647) (lf 9150404814656219037748) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106603593) (lf 1103463281961631756) (lf 48934106603593) (lf 48934106603593)) (node (lf 1121531563521802424) (lf 82470351667222) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 4228112411) (lf 123154631311456) (lf 4228112411) (lf 4228112411)) (node (lf 12819341497) (lf 1116992771602710582) (lf 12819341497) (lf 12819341497)) (node (lf 8265136760400524181660) (lf 134701180551200) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3162395) (lf 6789167522324991524902) (lf 3162395) (lf 3162395)))) (node (node (node (lf 221195) (lf 3424597) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 131952938975276) (lf 1417261) (lf 1417261)) (node (lf 14564270217) (lf 8855473095452583051340) (lf 14564270217) (lf 14564270217)) (node (lf 66528037642341) (lf 1130534361910591562) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812111379) (lf 918820095219302428) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 136354475212896) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 1026943868799320160) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 7231862344203410636812) (lf 679987) (lf 679987))) (node (node (lf 118759605043336) (lf 918836587893719098) (lf 118759605043336) (lf 118759605043336)) (node (lf 1515703) (lf 8265123228703135580212) (lf 1515703) (lf 1515703)) (node (lf 14564384981) (lf 1130525561656688652) (lf 14564384981) (lf 14564384981)) (node (lf 69826438225983) (lf 747682203089240090) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1297089471455674384) (lf 1117024658312331376) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1663171) (lf 981886980462428218) (lf 1663171) (lf 1663171)) (node (lf 123710025162959) (lf 1130496975964553252) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227943) (lf 792726999885283370) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90117) (lf 3195179) (lf 828755796904312874) (lf 90117)) (node (lf 2886000675) (lf 94568469331996) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 1035930175990972474) (lf 1613893) (lf 1613893)) (node (lf 8265145767599913156766) (lf 1130507971080994852) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1400971) (lf 3408215) (lf 1400971) (lf 1400971)) (node (lf 1351106279510458404) (lf 123157382692916) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 58829979623499) (lf 9150666036628746534988) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282160193960349040712) (lf 1130534362850115672) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 14161191059) (lf 85771235967004) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 15301853284) (lf 12148170915) (lf 12148170915)) (node (lf 14295916739) (lf 1080987063388291168) (lf 14295916739) (lf 14295916739)) (node (lf 2007251) (lf 6789149493632830849036) (lf 2007251) (lf 2007251))) (node (node (lf 50031738740763) (lf 1026922976333217803) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622837) (lf 1008905279691817012) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 1103466581033435156) (lf 14564384969) (lf 14564384969)) (node (lf 991345) (lf 972862187813208090) (lf 991345) (lf 991345)))) (node (node (node (lf 1597573) (lf 3391797) (lf 8781623057767711047736) (lf 1597573)) (node (lf 125906229436579) (lf 9150395794262824747036) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747322053) (lf 9150539933640156676168) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101313240) (lf 134701315325990) (lf 15101313240) (lf 15101313240))) (node (node (lf 112711552835717) (lf 3342687) (lf 112711552835717) (lf 112711552835717)) (node (lf 6936768500368374268044) (lf 112162668904506) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5167996941) (lf 1008922873220038740) (lf 5167996941) (lf 5167996941)) (node (lf 1957999) (lf 7969876220142187741192) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 15301640203) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 8043618180232095678508) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 1117019159881777254) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007221) (lf 6051225691885624573972) (lf 2007221) (lf 2007221))) (node (node (lf 8043618171440365453450) (lf 112157300195339) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224218816401005428890) (lf 8265042165009354391606) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1558297154224275482) (lf 137998642249748) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178761) (lf 765696606027989018) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3162431) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 7896161312436369653788) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14430052547) (lf 9150611991234194735176) (lf 14430052547) (lf 14430052547)) (node (lf 1603338648727339076) (lf 1130514568956166192) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1302673) (lf 3539307) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 116561923440716) (lf 7449600047) (lf 7449600047)) (node (lf 647243) (lf 1008923972731666518) (lf 647243) (lf 647243)) (node (lf 131957436235982) (lf 7231790286609372577804) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10256777044239291965446) (lf 981879282806915079) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 101717107957927) (lf 981879285223211052) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577667287) (lf 1103483072902791176) (lf 16577667287) (lf 16577667287)) (node (lf 1117028512710705334) (lf 765693307493105684) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 990878240020267148) (lf 1008926172627337306) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11732412989545260630046) (lf 981884782781349942) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9224371956382669815962) (lf 1130493676758532122) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326223) (lf 7231871364596804927524) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1188959098322862084) (lf 3457357) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90067113590792198824411146) (lf 9150666010240467468316) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7047028805) (lf 9150566957436944203852) (lf 7047028805) (lf 7047028805)) (node (lf 15504007335) (lf 1130534361105285182) (lf 15504007335) (lf 15504007335))) (node (node (lf 3288473609) (lf 3539321) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 136353804124246) (lf 11879702701) (lf 11879702701)) (node (lf 7584096333) (lf 1035947769519194202) (lf 7584096333) (lf 7584096333)) (node (lf 132507192107185) (lf 7231817308207136849932) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14563860617) (lf 837769595577647158) (lf 14563860617) (lf 14563860617)) (node (lf 9076626847213796245654) (lf 9150485879449511854132) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 134699569905676) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056413) (lf 7010528442413815775254) (lf 2056413) (lf 2056413))) (node (node (lf 10671579287) (lf 1117015862219309152) (lf 10671579287) (lf 10671579287)) (node (lf 12752224432) (lf 8486421110491804434490) (lf 12752224432) (lf 12752224432)) (node (lf 69825498701855) (lf 138001057775648) (lf 69825498701855) (lf 69825498701855)) (node (lf 3490077) (lf 7231952430489609371686) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155655) (lf 3375405) (lf 972870984980430890) (lf 155655)) (node (lf 15235063971) (lf 109961632350236) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 1080966172667363386) (lf 55531042054213) (lf 55531042054213)) (node (lf 1004422578034032798) (lf 1130525563267301412) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 42333143965709) (lf 3227993) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318390292645) (lf 136351522422836) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291179273090748661770) (lf 963886875604074580) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 58830516477995) (lf 134706147213416) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 12013756563) (lf 11543085067) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 16107044970) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 1080987064327864416) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 7969759128750899150860) (lf 2023635) (lf 2023635))) (node (node (lf 85232590957989897477251082) (lf 1116994971498381370) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414164371814629418) (lf 1116991671688314932) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101272277) (lf 1130493676355878932) (lf 15101272277) (lf 15101272277)) (node (lf 3187075) (lf 6493992588950267789338) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3522869) (lf 972885278631592004) (lf 1335443)) (node (lf 125906229436549) (lf 7527109337371195686940) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907571875973) (lf 963880278534307912) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181475939) (lf 1130500274902138922) (lf 7181475939) (lf 7181475939))) (node (node (lf 7527046280383705464964) (lf 3424613) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 12483117114) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 116556689129556) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929839) (lf 909801898499457032) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12147925125) (lf 1138794) (lf 12147925125) (lf 12147925125)) (node (lf 9002857885867424759956) (lf 900814491930394668) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406036) (lf 1117024657439916144) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800679) (lf 7010456383720266088468) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888236557) (lf 963886874261880843) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107373) (lf 8265060179407863906358) (lf 12685107373) (lf 12685107373)) (node (lf 122610379350227) (lf 1130493676490096662) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293449) (lf 882790196339834906) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3309887) (lf 11074084997) (lf 11074084997)) (node (lf 100067236438178) (lf 8265105201110486532124) (lf 100067236438178) (lf 100067236438178)) (node (lf 15503909065) (lf 1117002666804592712) (lf 15503909065) (lf 15503909065)) (node (lf 125909316706469) (lf 1130534360165761072) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1433739) (lf 3342703) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 136353133035596) (lf 16040468655) (lf 16040468655)) (node (lf 7449731147) (lf 1117010363385987158) (lf 7449731147) (lf 7449731147)) (node (lf 1080995317645164718) (lf 666609717644263436) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12282224791) (lf 1080958476085461003) (lf 12282224791) (lf 12282224791)) (node (lf 101717107859607) (lf 1008900882987483180) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577716439) (lf 1130511267736879112) (lf 16577716439) (lf 16577716439)) (node (lf 8121032761) (lf 999880488116797460) (lf 8121032761) (lf 8121032761))) (node (node (lf 990895282651824268) (lf 1080983766665396314) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12819325103) (lf 1008906380545622070) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 1130504671874973722) (lf 14832853149) (lf 14832853149)) (node (lf 3326229) (lf 792723701350400036) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1188989885118226438) (lf 3211601) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 102815948431523) (lf 116559775957036) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729259970569) (lf 8855446073854818779212) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365720846502) (lf 134703328591940) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 401425) (lf 3359103) (lf 401425) (lf 401425)) (node (lf 16174686381) (lf 131956025983066) (lf 16174686381) (lf 16174686381)) (node (lf 12396716463577138528272) (lf 9150666044325327929434) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16175186096) (lf 828739301008474124) (lf 16175186096) (lf 16175186096))) (node (node (lf 14564139157) (lf 981884783653765174) (lf 14564139157) (lf 14564139157)) (node (lf 66524279136309) (lf 918833288486420532) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691792317210438565960) (lf 1130494775330652172) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2007229) (lf 8191210135125922136086) (lf 2007229) (lf 2007229))) (node (node (lf 14966579351) (lf 1080989262411497483) (lf 14966579351) (lf 14966579351)) (node (lf 5033730115) (lf 9150539925943575281722) (lf 5033730115) (lf 5033730115)) (node (lf 105784551419033653416149022) (lf 134704670638112) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244321) (lf 828753597881057318) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286731) (lf 3522861) (lf 882802290967740464) (lf 286731)) (node (lf 12013887651) (lf 123155772080156) (lf 12013887651) (lf 12013887651)) (node (lf 97926681079912863791333380) (lf 1116994970625966138) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 794719) (lf 1103478676869480486) (lf 794719) (lf 794719))) (node (node (lf 81000833945388945089052676) (lf 3391835) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 117659958689846) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410416455883) (lf 8265123246295321624660) (lf 120410416455883) (lf 120410416455883)) (node (lf 13355938164155175485482) (lf 693629111553441800) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 46732801187861) (lf 12214951990) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 16107159664) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 1117018059967381604) (lf 1744981) (lf 1744981)) (node (lf 2056371) (lf 7453313345080875483148) (lf 2056371) (lf 2056371))) (node (node (lf 102814874558611) (lf 1008916274136809479) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916399583387) (lf 1116991672091082804) (lf 103916399583387) (lf 103916399583387)) (node (lf 136904298930377) (lf 1103478675661520916) (lf 136904298930377) (lf 136904298930377)) (node (lf 3252619) (lf 747682207518474266) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1089541) (lf 3227961) (lf 1089541) (lf 1089541)) (node (lf 1026919682161262724) (lf 7527172387765978988572) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377182341) (lf 9150566955237920948296) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 1130511270018580522) (lf 15369789635) (lf 15369789635))) (node (node (lf 385041) (lf 3457383) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 116561655005256) (lf 3288719399) (lf 3288719399)) (node (lf 130305886822541) (lf 8265123247394833252438) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324327) (lf 5682263784414951669772) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117108525670533) (lf 16643981323) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 9150539918246993887276) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1130488177992351752) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 828743699054985236) (lf 7986798647) (lf 7986798647))) (node (node (lf 1279038238836817932) (lf 116556688949259) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1548445) (lf 8265096208204882935862) (lf 1548445) (lf 1548445)) (node (lf 122610245066955) (lf 1130504671606538262) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 828753594659684384) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981531652258) (lf 981870489130188828) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15503909071) (lf 1117002667207360584) (lf 15503909071) (lf 15503909071)) (node (lf 1099004218327990436) (lf 1130525564609478712) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1695919) (lf 3424627) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 125358553464916) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 1117010363788755030) (lf 16040714443) (lf 16040714443)) (node (lf 62129856913457) (lf 675616916899020812) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118208171532435) (lf 918833289358835764) (lf 118208171532435) (lf 118208171532435)) (node (lf 100617327796375) (lf 1080958477025542188) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 134699302060040) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905708437720) (lf 8191048005539336503318) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 4228128799) (lf 1026943867054456839) (lf 4228128799) (lf 4228128799)) (node (lf 105015911309487) (lf 100064014712886) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832804045) (lf 1130525562596212762) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 882795693897973796) (lf 3277079) (lf 3277079)))) (node (node (node (lf 109960827576452) (lf 3342673) (lf 109960827576452) (lf 109960827576452)) (node (lf 837765199746654346) (lf 125355869110316) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 57730333745161) (lf 8855464088253328293964) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642343) (lf 1130525565817438282) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 96766755176584) (lf 774704907143184412) (lf 96766755176584) (lf 96766755176584)) (node (lf 1466419) (lf 126458870415456) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1026943867457142880) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 76972793528332) (lf 974899) (lf 974899))) (node (node (lf 118759605059732) (lf 1116992772475125814) (lf 118759605059732) (lf 118759605059732)) (node (lf 12416639157) (lf 8043744285419708792884) (lf 12416639157) (lf 12416639157)) (node (lf 123709622509781) (lf 1130504670935449612) (lf 123709622509781) (lf 123709622509781)) (node (lf 1126034063100707004) (lf 999881587628425238) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 10625756950164884652048) (lf 136348770959466) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624713411) (lf 9150548933142830039098) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195735) (lf 16845176864) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309861) (lf 8781505954281794551846) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260721) (lf 882806689014251576) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 10470015004) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571876035) (lf 918844283602698312) (lf 125907571876035) (lf 125907571876035)) (node (lf 794657) (lf 1130507971215212582) (lf 794657) (lf 794657))) (node (node (lf 112710479126669) (lf 3539291) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577765) (lf 126456051843126) (lf 130304007577765) (lf 130304007577765)) (node (lf 981897982156300426) (lf 8412724220483030745172) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15906676941) (lf 7231889363602151653384) (lf 15906676941) (lf 15906676941))) (node (node (lf 10537312403) (lf 13691347020) (lf 10537312403) (lf 10537312403)) (node (lf 1387139475112869908) (lf 8043600165833586163756) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1531272257522515988) (lf 1117019159479009382) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 9224480056518695862450) (lf 999876090070286348) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120409073868947) (lf 963882476215304203) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816351084699) (lf 8486340043499488362550) (lf 102816351084699) (lf 102816351084699)) (node (lf 9150593986187843240136) (lf 1130514567077117972) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3350935) (lf 7231889373497756303386) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3440955) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 8043699236229295472668) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670170696942895236) (lf 8855446071655795523656) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1035953273856082082) (lf 138000118644778) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 647199) (lf 3391851) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 126457259802696) (lf 4228243499) (lf 4228243499)) (node (lf 1062970472097464460) (lf 8412724221582542372950) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110620845065368920025317422) (lf 6272559594774731063308) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1237015) (lf 819749699509993516) (lf 1237015) (lf 1237015)) (node (lf 34638307680279) (lf 963864886713696300) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564384979) (lf 1130494775062216712) (lf 14564384979) (lf 14564384979)) (node (lf 16712130743) (lf 7231862348601457147924) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506572230805) (lf 117654858416139) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564735) (lf 8265105215404137693238) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675210) (lf 134700241584150) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211535) (lf 107759119400992) (lf 3211535) (lf 3211535)))) (node (node (node (lf 73735) (lf 3162443) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 1008892086894460956) (lf 58827831877675) (lf 58827831877675)) (node (lf 126458200178888) (lf 8855401037858544992332) (lf 126458200178888) (lf 126458200178888)) (node (lf 61029942616103) (lf 1130514569895690302) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 2214731789) (lf 3375481) (lf 2214731789) (lf 2214731789)) (node (lf 1369121227842879504) (lf 14228111444) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6510207049) (lf 9150593986731289870426) (lf 6510207049) (lf 6510207049)) (node (lf 925801) (lf 6272586616372495335436) (lf 925801) (lf 925801))) (node (node (lf 10134659209) (lf 1080962875944468532) (lf 10134659209) (lf 10134659209)) (node (lf 135801968320663) (lf 819754096684089396) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882133) (lf 1130484879725854732) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905573990584) (lf 1071939182068498454) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 6375596059) (lf 1080987063388209159) (lf 6375596059) (lf 6375596059)) (node (lf 12819341489) (lf 8043681238323460374586) (lf 12819341489) (lf 12819341489)) (node (lf 1826911) (lf 137999715434528) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 7010528451209908797478) (lf 3195163) (lf 3195163)))) (node (node (node (lf 352267) (lf 3473749) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 136350985551916) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502109321) (lf 9150621000632472748108) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129454227529) (lf 1103503968992739416) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1812127763) (lf 963856087935844363) (lf 1812127763) (lf 1812127763)) (node (lf 3691405347) (lf 15033417824) (lf 3691405347) (lf 3691405347)) (node (lf 6107586627) (lf 1035951066711900256) (lf 6107586627) (lf 6107586627)) (node (lf 1666396739890462770) (lf 7453223273088327909388) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1269787) (lf 954865381221548043) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 8855419039062914973748) (lf 16711622839) (lf 16711622839)) (node (lf 123709622509769) (lf 134699570495500) (lf 123709622509769) (lf 123709622509769)) (node (lf 14093884494345342271550) (lf 765696601867157530) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1297089471455658000) (lf 131949851967499) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1728707) (lf 8855419042361449857082) (lf 1728707) (lf 1728707)) (node (lf 123710025162911) (lf 1103478676735262756) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260711) (lf 7010591503803715354666) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 155653) (lf 3244331) (lf 8781505956480817807402) (lf 155653)) (node (lf 11208532131) (lf 98966515908636) (lf 11208532131) (lf 11208532131)) (node (lf 55531042021443) (lf 8855473085556978401338) (lf 55531042021443) (lf 55531042021443)) (node (lf 1008928926708973726) (lf 1103489671851704356) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 1663115) (lf 3424599) (lf 1663115) (lf 1663115)) (node (lf 1351106279510458380) (lf 125356405981236) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 58829979639883) (lf 1080976069211586636) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196226605860044872) (lf 134705073422430) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 10403111059) (lf 1116978478823964700) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 131956831289446) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 1117015860944126048) (lf 14295916691) (lf 14295916691)) (node (lf 2007219) (lf 6789167508031340363788) (lf 2007219) (lf 2007219))) (node (node (lf 50031738707987) (lf 102261695397895) (lf 50031738707987) (lf 50031738707987)) (node (lf 2039993) (lf 8855446060660679245876) (lf 2039993) (lf 2039993)) (node (lf 16711885015) (lf 1130488178797658132) (lf 16711885015) (lf 16711885015)) (node (lf 991329) (lf 84669374922778) (lf 991329) (lf 991329)))) (node (node (node (lf 1204363) (lf 3424565) (lf 8781650079365475319864) (lf 1204363)) (node (lf 99517413499013) (lf 810733703289798684) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840344261) (lf 954873080621727816) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101296856) (lf 137999850209318) (lf 15101296856) (lf 15101296856))) (node (node (lf 112711552966797) (lf 3514795) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488486564) (lf 117660227125306) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 42336231399437) (lf 9150611997831264501844) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929895) (lf 8191237149027105013768) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10537312389) (lf 15301959780) (lf 10537312389) (lf 10537312389)) (node (lf 101716973625493) (lf 837764095804915756) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307415701) (lf 1117024657037197418) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523817079) (lf 6125012668180596998164) (lf 8523817079) (lf 8523817079))) (node (node (lf 8043618172539877081226) (lf 1080976068271767563) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9224227823600260169882) (lf 9150485880549023481910) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1558297154224209946) (lf 1130534358286712852) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211529) (lf 8191183115727181119514) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630814725) (lf 3211583) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 8265096193911231774748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503794371) (lf 1026930674659786824) (lf 15503794371) (lf 15503794371)) (node (lf 1603338648727339044) (lf 1103500667773452336) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1433745) (lf 3260783) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 123158993305676) (lf 11879702699) (lf 11879702699)) (node (lf 778319) (lf 8855464093750886432854) (lf 778319) (lf 778319)) (node (lf 131957436235950) (lf 7453151215494289850380) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 84023517546408279781031942) (lf 1035922481624170540) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957911) (lf 1008900881645305900) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384919) (lf 1130504670667014152) (lf 14564384919) (lf 14564384919)) (node (lf 2039929) (lf 792714905257377812) (lf 2039929) (lf 2039929))) (node (node (lf 990895282651873428) (lf 119853881704459) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11732696719070832476190) (lf 8412724203990356328502) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15101305051) (lf 1130494776270176282) (lf 15101305051) (lf 15101305051)) (node (lf 3195157) (lf 7453250307880231714852) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9740205138888510980100) (lf 3490125) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 1080949680932519964) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 4899512329) (lf 981896877409255500) (lf 4899512329) (lf 4899512329)) (node (lf 16577847527) (lf 1130514570298343492) (lf 16577847527) (lf 16577847527))) (node (node (lf 139273) (lf 3187075) (lf 139273) (lf 139273)) (node (lf 132503030849709) (lf 14362329174) (lf 132503030849709) (lf 132503030849709)) (node (lf 7584096329) (lf 1080983764853407834) (lf 7584096329) (lf 7584096329)) (node (lf 16175186156) (lf 8191048000041778364428) (lf 16175186156) (lf 16175186156))) (node (node (lf 14564139159) (lf 918834388870463542) (lf 14564139159) (lf 14564139159)) (node (lf 9076653869361651826838) (lf 900818889976905780) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769429) (lf 137998104789004) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056381) (lf 792716004769005590) (lf 2056381) (lf 2056381))) (node (node (lf 12819095707) (lf 123153758814219) (lf 12819095707) (lf 12819095707)) (node (lf 12752191664) (lf 918836585679126586) (lf 12752191664) (lf 12752191664)) (node (lf 52232909938767) (lf 138001460477984) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522845) (lf 7453313359374526644262) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 286727) (lf 3440941) (lf 8781650071668893925418) (lf 286727)) (node (lf 11476983971) (lf 112160655638556) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 1116994970223198266) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 134701181108260) (lf 1843297) (lf 1843297))) (node (node (lf 42333143932933) (lf 3277145) (lf 42333143932933) (lf 42333143932933)) (node (lf 97318390292621) (lf 12080627764) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291233317385855918090) (lf 8855401042256591503444) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1630363545429098570) (lf 138004682096744) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14161240211) (lf 12080021515) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 16643981418) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 1117015861346893920) (lf 14698569923) (lf 14698569923)) (node (lf 2023603) (lf 765688909446594572) (lf 2023603) (lf 2023603))) (node (node (lf 85232590957989897410068490) (lf 102263037575179) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814629402) (lf 98964503085108) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136903762026697) (lf 1130494775867523092) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195139) (lf 6272640667264605274138) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3359031) (lf 999910174930747466) (lf 1597587)) (node (lf 810742502000967812) (lf 8043618171436002656284) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125908377247941) (lf 9150548940839411433544) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778806339) (lf 1130504672948715562) (lf 6778806339) (lf 6778806339))) (node (node (lf 7527046286980976582794) (lf 3457381) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488437388) (lf 136351925076026) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793849485) (lf 9150666041026793046100) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826572574823) (lf 972852293282758664) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14295408773) (lf 16107044871) (lf 14295408773) (lf 14295408773)) (node (lf 9002839869819446395028) (lf 8265060173910305767468) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9002984002601856041108) (lf 1130480481410842632) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800663) (lf 693635713455046676) (lf 8523800663) (lf 8523800663))) (node (node (lf 15944730714125) (lf 1008922871206674443) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107357) (lf 8486421108292781178934) (lf 12685107357) (lf 12685107357)) (node (lf 122610379350219) (lf 1130494776001740822) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326217) (lf 1071941381092343834) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 13221568645) (lf 13221568645)) (node (lf 126455515504802) (lf 9150548916650155622428) (lf 126455515504802) (lf 126455515504802)) (node (lf 14430101699) (lf 109959619362888) (lf 14430101699) (lf 14430101699)) (node (lf 130307497435301) (lf 1130507972423172152) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1695883) (lf 3482023) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 13691240524) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 117656200757334) (lf 7449862223) (lf 7449862223)) (node (lf 131407076245678) (lf 8781316788803793485836) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14429708439) (lf 1116987274916986924) (lf 14429708439) (lf 14429708439)) (node (lf 135802102669463) (lf 9150611975841031946284) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967038103) (lf 1130514566271811592) (lf 14967038103) (lf 14967038103)) (node (lf 8120901689) (lf 1071938082557460500) (lf 8120901689) (lf 8120901689))) (node (node (lf 1302559) (lf 1117012563684425818) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 1035927976967716918) (lf 12819325087) (lf 12819325087)) (node (lf 15101305045) (lf 1130507970409906202) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 7231952429390097743908) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9731907717) (lf 3244369) (lf 9731907717) (lf 9731907717)) (node (lf 102816082649251) (lf 117659287601196) (lf 102816082649251) (lf 102816082649251)) (node (lf 7047159881) (lf 9150593979034708475980) (lf 7047159881) (lf 7047159881)) (node (lf 62129454243941) (lf 138001863475268) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9731940489) (lf 3383707) (lf 9731940489) (lf 9731940489)) (node (lf 132503030833297) (lf 136354072559706) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396716473472877428752) (lf 1080983765792981082) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 16175169712) (lf 855760899175350284) (lf 16175169712) (lf 16175169712))) (node (node (lf 14564139145) (lf 1008906378532012043) (lf 14564139145) (lf 14564139145)) (node (lf 171527639580724) (lf 8265096207105371308084) (lf 171527639580724) (lf 171527639580724)) (node (lf 12691900403601495457864) (lf 1130496974353940492) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1941725) (lf 8781505945485701529622) (lf 1941725) (lf 1941725))) (node (node (lf 14966841503) (lf 131948912394251) (lf 14966841503) (lf 14966841503)) (node (lf 5570601027) (lf 954865384040333370) (lf 5570601027) (lf 5570601027)) (node (lf 105785658228184424664121374) (lf 134705073340448) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277089) (lf 8781478932684030279718) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286739) (lf 3178801) (lf 8191210153817619808312) (lf 286739)) (node (lf 15235113123) (lf 125354795368476) (lf 15235113123) (lf 15235113123)) (node (lf 97926681115943860034904068) (lf 8265060189303468556360) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6510338081) (lf 1130500274633703462) (lf 6510338081) (lf 6510338081))) (node (node (lf 81000834017446539126980612) (lf 3440987) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 119858981978166) (lf 130303739125901) (lf 130303739125901)) (node (lf 120410282221763) (lf 8855419056655101018196) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175177957) (lf 747672307484590088) (lf 16175177957) (lf 16175177957))) (node (node (lf 46732801122309) (lf 12483387450) (lf 46732801122309) (lf 46732801122309)) (node (lf 29140480991253) (lf 16644030584) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972369477) (lf 9150666049822886068324) (lf 48933972369477) (lf 48933972369477)) (node (lf 1859795) (lf 828739304229896204) (lf 1859795) (lf 1859795))) (node (node (lf 120407060603027) (lf 1008916274136809483) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911276715) (lf 7379535399074901999670) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272265) (lf 1130507970007253012) (lf 15101272265) (lf 15101272265)) (node (lf 3260675) (lf 6494019610548032061466) (lf 3260675) (lf 3260675)))) (node (node (node (lf 872488965) (lf 3277113) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 8265042150715703230492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167502018) (lf 981894678385999944) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789603) (lf 1130514568553513002) (lf 15369789603) (lf 15369789603))) (node (node (lf 647185) (lf 3228009) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 117661166649416) (lf 4228259887) (lf 4228259887)) (node (lf 1062970472097464516) (lf 8412697199984778100822) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 61030076833871) (lf 666609712812425228) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 117110136348821) (lf 16644137080) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638441930791) (lf 954857687458938924) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775720983) (lf 137997836353544) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 855765297221861396) (lf 7986667575) (lf 7986667575))) (node (node (lf 1279039888305586188) (lf 116557561708628) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12685058221) (lf 9150539923744552026166) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066907) (lf 1130507970141470742) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260685) (lf 96764002959392) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074183301) (lf 3227973) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 8412724189696705167388) (lf 1400875) (lf 1400875)) (node (lf 117661570236610) (lf 8265096220299510841420) (lf 117661570236610) (lf 117661570236610)) (node (lf 9003074083391570215076) (lf 134702523285560) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 927837191354318986) (lf 3506547) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 16040452263) (lf 126458065109076) (lf 16040452263) (lf 16040452263)) (node (lf 1827023) (lf 8412724223781565628506) (lf 1827023) (lf 1827023)) (node (lf 925807) (lf 693631310576697356) (lf 925807) (lf 925807))) (node (node (lf 118209782145171) (lf 954862082686615563) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 1116987274044571692) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 137997836943368) (lf 1777753) (lf 1777753)) (node (lf 136905708437688) (lf 693636812966674454) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 6375612447) (lf 1026943867054456843) (lf 6375612447) (lf 6375612447)) (node (lf 105015911309471) (lf 9150666024534118629430) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832803997) (lf 137999044902938) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 8191264186018032074788) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1138699) (lf 3375445) (lf 1138699) (lf 1138699)) (node (lf 837764100167843978) (lf 126455380754476) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14564270277) (lf 9150611993433217990732) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243913) (lf 134703731245130) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1204243) (lf 819740903416971292) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 15033253984) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 8855464099248444571744) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 1071933684510359564) (lf 811091) (lf 811091))) (node (node (lf 972878684649324680) (lf 100064887291958) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12416639157) (lf 8265105214304626065460) (lf 12416639157) (lf 12416639157)) (node (lf 119311441764553) (lf 1130507969470382092) (lf 119311441764553) (lf 119311441764553)) (node (lf 8523735135) (lf 1071939182069088278) (lf 8523735135) (lf 8523735135))) (node (node (lf 1297089471455674396) (lf 9329164394) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 14161584323) (lf 963872583295090746) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195727) (lf 138004682096672) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162407) (lf 972868785957175334) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 8191264197013148352568) (lf 1138821)) (node (lf 10773348923200854310916) (lf 8043555121041219354652) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289283) (lf 7896161336625625464904) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709958095064) (lf 1130514568285077542) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 112711552868493) (lf 3162463) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577741) (lf 12214681654) (lf 130304007577741) (lf 130304007577741)) (node (lf 981897982089117834) (lf 1008922871877861460) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906676909) (lf 765686710423339016) (lf 15906676909) (lf 15906676909))) (node (node (lf 12147925139) (lf 14362435670) (lf 12147925139) (lf 12147925139)) (node (lf 1387137825643986964) (lf 8264961094718503436332) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531270608053633044) (lf 126452293779558) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2040053) (lf 1071933684510949388) (lf 2040053) (lf 2040053))) (node (node (lf 6862900449933387776138) (lf 981896878281670732) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9224227824150620029098) (lf 837769593363054646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794139) (lf 1103500665894404116) (lf 1794139) (lf 1794139)) (node (lf 3416479) (lf 7453250302382673575962) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409392645) (lf 3473723) (lf 1409392645) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 8265060165114212745244) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670172895966150788) (lf 9150593976835685220424) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 1130534359763107882) (lf 1876069) (lf 1876069))) (node (node (lf 647215) (lf 3441003) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 131954818023496) (lf 7449468971) (lf 7449468971)) (node (lf 8707854107422429315212) (lf 1008923971389489238) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110621361578709332299202606) (lf 6493920523659648335884) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10256632915856606773254) (lf 837764092583575563) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307581975) (lf 8265123224305089069100) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967054551) (lf 1130496974085505032) (lf 14967054551) (lf 14967054551)) (node (lf 16577781975) (lf 738671709728833556) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572230797) (lf 117657073172566) (lf 121506572230797) (lf 121506572230797)) (node (lf 34638576148527) (lf 9150548930943806783542) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956933029675162) (lf 1130534358420930582) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244303) (lf 122052770775072) (lf 3244303) (lf 3244303)))) (node (node (node (lf 188423) (lf 3195211) (lf 188423) (lf 188423)) (node (lf 32438747488291) (lf 1035913684658733084) (lf 32438747488291) (lf 32438747488291)) (node (lf 126458200178882) (lf 9150548943038434689100) (lf 126458200178882) (lf 126458200178882)) (node (lf 13208400238713586335782) (lf 1130522266477199422) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 3288473613) (lf 3408249) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 123159664394326) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7583948873) (lf 1008926171754922074) (lf 7583948873) (lf 7583948873)) (node (lf 7584161841) (lf 6493947545257412608012) (lf 7584161841) (lf 7584161841))) (node (node (lf 12416376981) (lf 1116991672963498036) (lf 12416376981) (lf 12416376981)) (node (lf 7010591510958326464662) (lf 837768495193604148) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348809) (lf 1130485979237498892) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056411) (lf 7231862349700968775702) (lf 2056411) (lf 2056411))) (node (node (lf 4228112407) (lf 1080987063388209163) (lf 4228112407) (lf 4228112407)) (node (lf 12819308721) (lf 9150485882748046737466) (lf 12819308721) (lf 12819308721)) (node (lf 53332690034775) (lf 137999849668640) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244315) (lf 765703203097755686) (lf 3244315) (lf 3244315)))) (node (node (node (lf 614411) (lf 3490133) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 11543756844) (lf 26941055131661) (lf 26941055131661)) (node (lf 118760746287240) (lf 1035940072937799756) (lf 118760746287240) (lf 118760746287240)) (node (lf 66527500738633) (lf 1130525566756962392) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10134659219) (lf 981870490002604060) (lf 10134659219) (lf 10134659219)) (node (lf 3959840787) (lf 126459138850916) (lf 3959840787) (lf 3959840787)) (node (lf 6107586579) (lf 8855473106447699329120) (lf 6107586579) (lf 6107586579)) (node (lf 2023669) (lf 7969732107153134878732) (lf 2023669) (lf 2023669))) (node (node (lf 50029859676187) (lf 963872580610506763) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622839) (lf 9150566944242804670516) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930391) (lf 137998105378828) (lf 136904298930391) (lf 136904298930391)) (node (lf 1040505) (lf 828746997589868570) (lf 1040505) (lf 1040505))) (node (node (lf 1335331) (lf 131950724497520) (lf 1335331) (lf 1335331)) (node (lf 1859779) (lf 981886981804605498) (lf 1859779) (lf 1859779)) (node (lf 122610245099727) (lf 1130500274499485732) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309863) (lf 7231952432688632627242) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286725) (lf 3260715) (lf 7453367404769078444074) (lf 286725)) (node (lf 11476967587) (lf 100066027552796) (lf 11476967587) (lf 11476967587)) (node (lf 46734412161093) (lf 9150620990736868098106) (lf 46734412161093) (lf 46734412161093)) (node (lf 1008928926708908190) (lf 1130514568150859812) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1155085) (lf 3490135) (lf 1155085) (lf 1155085)) (node (lf 1351104630041640972) (lf 12080463924) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 58829979607107) (lf 1117004866230616140) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076801099) (lf 138003608305758) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 12013723795) (lf 85770362912779) (lf 12013723795) (lf 12013723795)) (node (lf 12550856883) (lf 136354877866086) (lf 12550856883) (lf 12550856883)) (node (lf 14698602707) (lf 123153758896224) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 7010528436916257636364) (lf 2056439) (lf 2056439))) (node (node (lf 85231410240267290920763402) (lf 102263910383674) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 9150593965840568942644) (lf 1531963) (lf 1531963)) (node (lf 123709622493385) (lf 137998641659924) (lf 123709622493385) (lf 123709622493385)) (node (lf 925793) (lf 1071941381091754010) (lf 925793) (lf 925793)))) (node (node (node (lf 1335435) (lf 3473717) (lf 1071957873766760504) (lf 1335435)) (node (lf 125906229502117) (lf 7527091322972686172188) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377215173) (lf 8043744296414825070664) (lf 125908377215173) (lf 125908377215173)) (node (lf 1859683) (lf 1130534359494672422) (lf 1859683) (lf 1859683))) (node (node (lf 6346382602072256233604) (lf 3375461) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707655931444491223180) (lf 123157785346106) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5167947789) (lf 1026937271729553492) (lf 5167947789) (lf 5167947789)) (node (lf 69826572574827) (lf 882780300735184904) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12147990677) (lf 15435874315) (lf 12147990677) (lf 12147990677)) (node (lf 103915996881045) (lf 837764097147093036) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330671253) (lf 131949851967594) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147479) (lf 6272586620770541846548) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286173) (lf 1117004867103031372) (lf 1286173) (lf 1286173)) (node (lf 1548475) (lf 900819989488533558) (lf 1548475) (lf 1548475)) (node (lf 1558295504352788506) (lf 1130488178931875862) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227913) (lf 828747000811290650) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9463472261) (lf 3244351) (lf 9463472261) (lf 9463472261)) (node (lf 127005875298467) (lf 9150539909450900865052) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430101705) (lf 9150620998433449492552) (lf 14430101705) (lf 14430101705)) (node (lf 1603336999258325028) (lf 1130525564072607792) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1695889) (lf 3285391) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 125358016593996) (lf 11879702695) (lf 11879702695)) (node (lf 909391) (lf 1026938371241181270) (lf 909391) (lf 909391)) (node (lf 1080995317645164718) (lf 7969660049559096819724) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12282159251) (lf 94565113888779) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091751) (lf 8855446056262632734764) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967038163) (lf 1130507969201946632) (lf 14967038163) (lf 14967038163)) (node (lf 8121147481) (lf 828743702276407316) (lf 8121147481) (lf 8121147481))) (node (node (lf 990895282651873420) (lf 119856096428122) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11732696719070564040734) (lf 8855446061760190873654) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 14832853205) (lf 1130496975293464602) (lf 14832853205) (lf 14832853205)) (node (lf 3227925) (lf 8191120070829955956772) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9740205138888510980100) (lf 3539277) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884532267570048622602) (lf 1116978477951549468) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 57730333745221) (lf 8412724216084984234060) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911015) (lf 1103500669115629636) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288604689) (lf 3219847) (lf 3288604689) (lf 3288604689)) (node (lf 16174686383) (lf 123159932829786) (lf 16174686383) (lf 16174686383)) (node (lf 12396716473472877428808) (lf 1117012562409242714) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 132507124990128) (lf 738667307118886924) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 12416360585) (lf 954863185889493046) (lf 12416360585) (lf 12416360585)) (node (lf 9076653868811560468630) (lf 8265060178308352278580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865737) (lf 1103472078054785036) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007277) (lf 828744801788035094) (lf 2007277) (lf 2007277))) (node (node (lf 14966579355) (lf 123154631475296) (lf 14966579355) (lf 14966579355)) (node (lf 12617973936) (lf 9150503897146556252218) (lf 12617973936) (lf 12617973936)) (node (lf 69825364451415) (lf 134703328296992) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178785) (lf 7969822193439333613606) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548871) (lf 3457325) (lf 1071950177185366058) (lf 548871)) (node (lf 12013854883) (lf 117658213859356) (lf 12013854883) (lf 12013854883)) (node (lf 55531042021381) (lf 102263037968442) (lf 55531042021381) (lf 55531042021381)) (node (lf 6510338137) (lf 1130534359360454692) (lf 6510338137) (lf 6510338137))) (node (node (lf 42334217805837) (lf 3342681) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577771) (lf 102266795671606) (lf 130304007577771) (lf 130304007577771)) (node (lf 99740291233317385788735498) (lf 9150548947436481200212) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545429098538) (lf 5460866824533992112136) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7748434236364146507923) (lf 12080734260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 1032298) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 1035953265735155812) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 792710507210866700) (lf 2056419) (lf 2056419))) (node (node (lf 102815008792731) (lf 102263910547514) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414162721943142426) (lf 9150666023434607001652) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14564368585) (lf 1103475377126588436) (lf 14564368585) (lf 14564368585)) (node (lf 3219847) (lf 6789149501329412243482) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597603) (lf 3408183) (lf 1597603) (lf 1597603)) (node (lf 1026919682631049378) (lf 9150422815860589019164) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111747289221) (lf 963880279876485192) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181492323) (lf 1130507971483648042) (lf 7181492323) (lf 7181492323))) (node (node (lf 7527046286980775231620) (lf 3506533) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433647) (lf 12483280954) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 1080980467258097748) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856897103) (lf 1071931485487693832) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14295670933) (lf 16107044875) (lf 14295670933) (lf 14295670933)) (node (lf 9002857884217955877012) (lf 9150503889449974857772) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 1130484879457419272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800631) (lf 738671705165398036) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143888187405) (lf 116555346771979) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548469) (lf 9150503894947532996662) (lf 1548469) (lf 1548469)) (node (lf 122610379350171) (lf 1130496975025029142) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178765) (lf 765702099425329184) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (node (lf 126456052375714) (lf 8855419025868775440412) (lf 126456052375714) (lf 126456052375714)) (node (lf 15503843523) (lf 9150666034429723279432) (lf 15503843523) (lf 15503843523)) (node (lf 1099008066820260036) (lf 1130511270958104632) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1433759) (lf 3359091) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 117661971955796) (lf 12819226795) (lf 12819226795)) (node (lf 1695947) (lf 9150666042126304673878) (lf 1695947) (lf 1695947)) (node (lf 1974385) (lf 5682272791614206427148) (lf 1974385) (lf 1974385))) (node (node (lf 14429905047) (lf 94567329153068) (lf 14429905047) (lf 14429905047)) (node (lf 105015642841255) (lf 94566456573996) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804653068439) (lf 1130522262853320712) (lf 135804653068439) (lf 135804653068439)) (node (lf 66527500640313) (lf 693636808134836246) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214846491) (lf 119855223881739) (lf 2214846491) (lf 2214846491)) (node (lf 12819292335) (lf 8855473083357955145782) (lf 12819292335) (lf 12819292335)) (node (lf 15101305037) (lf 1130514567479771162) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 7453367401470543560740) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13490004101) (lf 3260753) (lf 13490004101) (lf 13490004101)) (node (lf 6862972516324592599178) (lf 119858310889516) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973286921) (lf 1008918475173527628) (lf 5973286921) (lf 5973286921)) (node (lf 66527500755045) (lf 1130534361507938372) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879456909) (lf 3441023) (lf 11879456909) (lf 11879456909)) (node (lf 16174686353) (lf 14630764634) (lf 16174686353) (lf 16174686353)) (node (lf 12396716473472877395984) (lf 1117012562812010586) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 974947) (lf 882782497342226444) (lf 974947) (lf 974947))) (node (node (lf 101165137297544) (lf 1008906381418037302) (lf 101165137297544) (lf 101165137297544)) (node (lf 1405189058262908980) (lf 9150539922645040398388) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 12691900407449987498056) (lf 1103478675124649996) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1941693) (lf 882787997316579350) (lf 1941693) (lf 1941693))) (node (node (lf 999903581552459926) (lf 131950724382826) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 6644342851) (lf 8043744288718243676218) (lf 6644342851) (lf 6644342851)) (node (lf 105785658228184424395685918) (lf 138003608223776) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326241) (lf 8191210143922015158310) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548883) (lf 3211569) (lf 8781505964177399201848) (lf 548883)) (node (lf 8338730055520019054755) (lf 131951865233436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713432342723) (lf 8412634141893413404744) (lf 112713432342723) (lf 112713432342723)) (node (lf 794713) (lf 1103483074916057126) (lf 794713) (lf 794713))) (node (node (lf 86321394720901) (lf 3473755) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915728511141) (lf 123157516910646) (lf 103915728511141) (lf 103915728511141)) (node (lf 8043708269824413548682) (lf 9150566961834990714964) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175177933) (lf 6789149491433807593480) (lf 16175177933) (lf 16175177933))) (node (node (lf 10182981046450943836164) (lf 13422911560) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 31339638464533) (lf 8264952087519248678956) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 1080989263351119972) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859763) (lf 8781478918390379118604) (lf 1859763) (lf 1859763))) (node (node (lf 120409073885339) (lf 109958276907019) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276699) (lf 7527109351664846848054) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711950553) (lf 1103489670777962516) (lf 16711950553) (lf 16711950553)) (node (lf 3285391) (lf 6789167515727921758234) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682631049348) (lf 9150485866255372320796) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 7822338331541218279556) (lf 8412724213885960978504) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007363) (lf 1130522265135022122) (lf 15504007363) (lf 15504007363))) (node (node (lf 385035) (lf 3309929) (lf 385035) (lf 385035)) (node (lf 7449485359) (lf 123158724870216) (lf 7449485359) (lf 7449485359)) (node (lf 990904631520952460) (lf 9150566962934502342742) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826438324303) (lf 6051198665889813790732) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117110136283269) (lf 1032203) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638441930775) (lf 8043744281021662281772) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104422856315822162) (lf 1103472077786349576) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16712130791) (lf 909808493555613716) (lf 16712130791) (lf 16712130791))) (node (node (lf 86322065875085) (lf 1008923970718318603) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685058205) (lf 954863185017077814) (lf 12685058205) (lf 12685058205)) (node (lf 122610245001371) (lf 1130514567211335702) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326221) (lf 101162049536032) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221666949) (lf 3260741) (lf 13221666949) (lf 13221666949)) (node (lf 32438747504683) (lf 8855446047466539712540) (lf 32438747504683) (lf 32438747504683)) (node (lf 126457663258818) (lf 9150539935839179931724) (lf 126457663258818) (lf 126457663258818)) (node (lf 1099008066820014244) (lf 1130534360702631992) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1187857) (lf 3539315) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 131955623329876) (lf 16040583343) (lf 16040583343)) (node (lf 1958095) (lf 1008926170412744794) (lf 1958095) (lf 1958095)) (node (lf 7584210993) (lf 6051225687487578062860) (lf 7584210993) (lf 7584210993))) (node (node (lf 118209782210711) (lf 963869282075574283) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505322663) (lf 8264961099116549947444) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348821) (lf 1130534357481406472) (lf 53332287348821) (lf 53332287348821)) (node (lf 1121531563521802424) (lf 8781343815899115896854) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2080595991) (lf 123152416636939) (lf 2080595991) (lf 2080595991)) (node (lf 860289795624386718) (lf 1080963974583681078) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832738461) (lf 1130534358689366042) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 909817291662245924) (lf 3326231) (lf 3326231)))) (node (node (node (lf 106507) (lf 3391829) (lf 106507) (lf 106507)) (node (lf 837765199679471754) (lf 11543593004) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13490495625) (lf 1026932873683042380) (lf 13490495625) (lf 13490495625)) (node (lf 66527500755017) (lf 138002266128458) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1543675923) (lf 837755301926486044) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 131956428636256) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 9150612004428334268512) (lf 6107603027) (lf 6107603027)) (node (lf 811059) (lf 6272631652368769122316) (lf 811059) (lf 811059))) (node (node (lf 118759605059720) (lf 900822184887795723) (lf 118759605059720) (lf 118759605059720)) (node (lf 136901614297269) (lf 963869284760207412) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762043093) (lf 1130514566540247052) (lf 136903762043093) (lf 136903762043093)) (node (lf 8523735103) (lf 738675003700281370) (lf 8523735103) (lf 8523735103))) (node (node (lf 10625756950164884652048) (lf 1117024657037197323) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235326147) (lf 8265123232001670463546) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195679) (lf 1130494776941264932) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211559) (lf 1071947978162110502) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3326257) (lf 909828286778523704) (lf 1204357)) (node (lf 99517413499043) (lf 9150359765465805717532) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840311491) (lf 8265096218100487585864) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709958095064) (lf 1130522264866586662) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 95118293049477) (lf 3277151) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460010125) (lf 136351656640566) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 8855446078252865290324) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 8781478916191355863048) (lf 15906480301) (lf 15906480301))) (node (node (lf 14295408787) (lf 14630871130) (lf 14295408787) (lf 14295408787)) (node (lf 1387139475112755220) (lf 9150404810258172526636) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1531272257522401300) (lf 9150666050922397696102) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007269) (lf 5682272796012252938260) (lf 2007269) (lf 2007269))) (node (node (lf 8043492070650799079562) (lf 1008918473160097803) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9224227824150620029082) (lf 8855274924974350483510) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909840411) (lf 1130525562193559572) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 7969759136447480545306) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 918820093004709916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172896167501956) (lf 1008916276150272072) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731139264581) (lf 1130507971886301232) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 81605370723245044590002182) (lf 3457387) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 136352864600136) (lf 4228243495) (lf 4228243495)) (node (lf 1062970472097415308) (lf 8855446079352376918102) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192058063) (lf 6789068428839538032652) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10256777031044682629126) (lf 837764098019508268) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 93696104730989123407855654) (lf 981879283881033772) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653084887) (lf 1103478674856214536) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577781943) (lf 6789149498030877360148) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506572181645) (lf 117657073336406) (lf 121506572181645) (lf 121506572181645)) (node (lf 69823216705591) (lf 8265123229802647207990) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956933029609626) (lf 134700509429786) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260687) (lf 130849266532384) (lf 3260687) (lf 3260687)))) (node (node (node (lf 319495) (lf 3260747) (lf 319495) (lf 319495)) (node (lf 58827831894059) (lf 1116978477548781596) (lf 58827831894059) (lf 58827831894059)) (node (lf 1646665) (lf 963882478899740748) (lf 1646665) (lf 1646665)) (node (lf 16040911075) (lf 1130525565012131902) (lf 16040911075) (lf 16040911075))) (node (node (lf 139277) (lf 3449251) (lf 139277) (lf 139277)) (node (lf 11216124826914795126800) (lf 125358687682646) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6510190665) (lf 1026940570264436826) (lf 6510190665) (lf 6510190665)) (node (lf 7584161841) (lf 6789095450437302304780) (lf 7584161841) (lf 7584161841))) (node (node (lf 14563860629) (lf 98964502642699) (lf 14563860629) (lf 14563860629)) (node (lf 9076653869361651925158) (lf 7822320306140008218676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769431) (lf 1103466580496564236) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056379) (lf 738672809240461334) (lf 2056379) (lf 2056379))) (node (node (lf 6375596055) (lf 1080987065200279648) (lf 6375596055) (lf 6375596055)) (node (lf 12685090993) (lf 900822188511789114) (lf 12685090993) (lf 12685090993)) (node (lf 69825498701915) (lf 138000118136864) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277083) (lf 6789194543922755797030) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1155211) (lf 3539285) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 109963242962996) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 1117004865827848268) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 134704670769240) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403094675) (lf 1008892084880637963) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 131956697071716) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 9150621011627589025888) (lf 14430150867) (lf 14430150867)) (node (lf 2056437) (lf 8191093036038052151308) (lf 2056437) (lf 2056437))) (node (node (lf 50029725442067) (lf 981886982677020730) (lf 50029725442067) (lf 50029725442067)) (node (lf 1515701) (lf 981883683269722164) (lf 1515701) (lf 1515701)) (node (lf 15101272279) (lf 1130534357749841932) (lf 15101272279) (lf 15101272279)) (node (lf 1040497) (lf 855768595756744730) (lf 1040497) (lf 1040497))) (node (node (lf 2617548835) (lf 136347898544139) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 9150593969139103825978) (lf 14161633475) (lf 14161633475)) (node (lf 122610245099679) (lf 1103483074781839396) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326247) (lf 7453313361573549899818) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p40321 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12747448dbd1cf243ec07d859f222d456647387daa2af095c8a782c90ebe0a2c13b802b225a383c12b82791afe00fc6fa80db222201dc6eb81ab012245563d891538f1e45463f481f0a29f1d943b0875f05520ab404182cf229144ee12b87650ec21d7c06080c505d244ec154914d855a45261038276a277095c1748e4b21e2031c06082790eca1d7404e80ed093637d41f38d571cf244441a3805b00fa389c1599100a22f062453cc0bf0fb6217e47387ba801f06243ed87df0f1e1e5c3dd885f017e003c244425794f2446c71e8df52222445c06181ed03d207947448dbd1bae43ec87f80e901f6017403d875f0eba44a405f825704b2303c0c38bf90fb2177c3c591338fce07ca894c0fb00ba44ca88bcdf522521d9488b913b07cd44fe3b290e4a22f446c71e91292262445c1aa8e270572080c02f83331bea444489f80d7229144fe88d8e3d225244c488b83551c4e0ae410183331bea444489f914a91ef1d943b1875f00fe02040e3890304b623da8a5c05f229308f40f887f511ca1f9a8a3c0d5098245160f89143817e450688187e6a27f445c6fa87650ec6036c0708d7f1aae01fc023910b014e44f60ad81c4a22f44a489883331bea44443b28dbd00ba0f9c86f813d0f9a1e2c3f391172277069c89c8dd721fe06ac0778d7ea2731d7c3ae91378102068287fd0ff035601fc6bf51318eca1d7c897c3d705920f9a894d12907ba392a895c78b0f46018a894d11b1c7a29e413d8e0f04fa35fc028807f056244ac1bf875f0eba37d4888912f1aae44c40d380a7018643c40d0833306920d1c6eb8dbd1c4e03ec1019128a263016c0739111056201ec89881ed03d207947448dbd1bae43ec89ac0fb017e44ce3dc87bb0f7a1e2c3c787930fce1f6c3e881f30312177409f5131856201ec3af83d7068e1374713512f80a201fc3b2876301da08b4053802b02ce0714896c1e521b544ae1bf8a79223638f403d87650ec6031406580cf055e0b4c1648e271c9609ec13e8e0f1afe014405381a71bea13746ab822d02ce00ac86d81c489bb039c888805f03e21f9c3f587ed0f161e4c3cb87b90f4e206c05f806b09ba0b82894c05f027a08f4893c7d3118e1fea892c13d00c6448e3e6912191ca1e8a88fc7e90f8b239c3e2511d91da233a88dc75f046f020c11b50df81ea03ec86f5061810a418288cc7990ff922ee47488baa22f03a40f851158ffa02fc3cc87c0a2171d7c3ae910a846f0b3c139422f845e008411b51139bea44460e6875f0eba073c0e88dd71b7a443e040910aa21b080c11e510b820a0692884c2db220f02fc882c815220723943dc51018eba03ac16d88150f161ee405f84c321f143fe0d381a9035636946bf90fd809e029a87dc75d099243e663c8e7894f329e487bca7b21eb1df453e50f3a1d6383a536c75d0e221c1c53e8a6f0bce177c5368a710afe154a878c75f21df030c06283d6a1db0b4c875c205049529e63b087070dfe3a343aa83dd1c961b9c36f8a78a1d3081412650e78eca01cc0b690e581e20f9a871c3f121ad4386011802f0459437e86d8dd6a1bb2d543bf8b50a1b71d7c3ae90d98102069286bc7110e0e115c22c84d50aa543563a08379029e0c241b050d38e42108c2e98528a17742ec41b50d1841e084438d50cf87664242866c71d0b1a1d4a865c14f06c506c60c081b0904723a441150c78e46431a864c7310a6d431e17f832aa18b1cec38e837b0ead430e8348030a1830eb409390be905b23b441650bf8e3a0c041c1832aa17b1c8427f85790baa04a429550bb91da208285cc721060204bc19550b789ee146a469c8d30df522463f0887991be21e23d0c7a11122168285ac055046142ce1ee86eaa1631744857c5970c4942b62d1838d21572264452883ea15321d4853c8ed1121429638e87528f3f14dc24188850b421e7c44a50a38df6225446f88d2a14314dc43a888191da220284fc7710c4942763af839f07420c34138509b8fc2209646f8824a1330e141f0509785de0b9c06a509589f2168a848c5d72121424e10a82d104e1424604d81c6a11f0ecc3b9508d859e09ba845c2cd04e142262e9869b085a12d2843c559210b13d428c5083803e00b421b50818412081c1d1507f873e0e8c83ec083040e0b3c1384291840e0a44137507b8a9a151c0874c7b87f2412263cc085099e0fe424e4c7198e231e4336867918f531e6641866f18f131c663a8c730ce631c283cc2dd20ef1fd4472881487471d7c1d1507589aa07ac2a6860290872394421507387621dca838c4570e7a1152837c8c70fa541b61d48301065141ae0668030a0d30824105871aa0cf1cf42678456a0cb133c22a5063810a3544830c4d10939417e39c8600a0bb1b9437682cb20b7136406a50598b9e12ea82bc7090e2a154a3acc7370eb1415626184ec913b239444e50538b9e12fa3adc5930eb5414638e875aa09f03c4039504d823a412e10f80308d970b2c3655049810a133c24b50478ec61892302cd4d0b3e3542300c60501a21802822c5090a161c643818329208708ac1118030a083175c1dc8772a07f175c3b948a991d222a281ec5cf0ee540ee38c870b03c607941b050398906169a475c8ed11d540de086819e991b323464f855b197d32362af8565191940d62818505006140ce10682cd04a540c62ee84f90b4140be27084e518d9) (ReplayFast.packedGroup 6 0x458e0738ddc8f2f46a402e875d027e14cc0fc860d0c0238842ee85e119d231e43448e1c801b003c6d6805d04ae131c15b875f001a384404182cf04e609dc13c802b1bba44b407381d11b8a01e48b8400d801e36b48d4805d04ae131c15b807b04aa377407381d1017e1ee43c587e70f2e0ccc8789181001a35ac13c827b00fe37dc0289163014d1e5e02e807b03a2131c3cb51af98f238728d6c05d017e45d40a251a981ea03ec8d451ab863242ec1c6483791da20da8d4d12d1b89469e06883d6a34b446c0738ddea34707440eb8dc09ae3200c6b882dc97a32f4c5e886ad1799468647387b0a33f0ccc886511d8df6447445347758eea33a28cec051014d466e4738802a2e745cc3fc519980be463a8c6c4d52319465e70e8d4d231e038c83c51958f7223943d74c0980fe011c0534c038ebe30243538c028f3702fc3cd87c2a3271ef405f519183fa09da8c7c203047d46363ae9184a317436c1679189805609da8c3c2cf04ed46162a6860aa3071d742658c791c85442e040910aa30301ec13e80dd001945fe02e87968f1f03d407d912d1b8d003e12b800f0f1e20ba8becc791b9d45ee0318005027945be8b780be9ae3239c40b4a7581f61e5a4a1c05d02791e3e8a7911b05a61d943b1875f0eba0d1c1eb824b019203440e681ed03ca00bc0fe8205038e12744a1878f1bc237246b88dfd1c56391c72181ab0b3e09fc50e478f80ba458453a917b0f1e09ec13e8d68a2f70adc6f48d771b9e39cc07381ab099a444253ac7650ec6071c3ae8d6d1bf2371c6ef8e351c720a040d5859f1439250e0f480c92236250c6d7400f85a6003c1028a75105d45e68ba80be8f2f1e5c05f517791b21f428bac7d122e723643de47978f2e1efa8b8c0bf0db245be3e082df0f331e6440e516da2da374c0ef8da6a2db075c0ed8db8801b0adc3ae82db22122054006805d0f1636bc4008c7904ca45ae3448db6a2c301e403d8dc6a27737240eb8db0a26b017418b836d027a20c488bc8e50f99444602e9134a207017401c80e121bf018c59fc0bf1553440c3d1400f801e1d941f38a9d85a629d61a3824a8fbf231c3ef478f857a01ec3ae84cb0d122cfc13288030f1e1eec05f80e71b82167c6f74943805644b4017875d01a207b40f4849d1b6236ac6d38db71b7209ec344859f167d003e3b2825722c2003a417c76507cd1e763af825b155e1acc554433f94ee29f43598a74801f00ac896802f00421d943b082d300fe437c15282390ebe1d741dd90f107ae02ac05380d1039a07b40f4849f034e12741f38369001e36c46d78da91b7236ac6d38db7056e01ec07384cd0b3e09ec4a19108801f1d943b082a500ba003c3ce8689067e2a723cec2bd00f6390c7038de91ce609ec07384cd22110cfe3af875d0d1229dc5558ae9161e0be4397833f105e1e7441c838d0b3e382c13d8e46801f377c7158dc71c7238d407382b700f203ec266859f001d437e3af913a84af1d943b0875f04ae445c03f90df22260b4c88882a52277083413b5111a2260b4c88b807f04ae1d7c3ae911107ae0bac06881ed03ca092c7448dd7005e127473c859f15d61dfc5775111a22637d488883551b7a0ccc02e913b027a1f343c587e701d21d740fc860d0c2a3a240f6916989aa181a8b1c1a703e144ee07a80fb225a375a889d11321be383c71381ff00be445c03f913b04ae1d7c8b18e4b05920a3471e807b0572459c8b483d7066608f43fc88d90f7a035426080bea2d3095c88b828d1c7a0ae403d805f03da07a47448dbd21f602fc3de87930ff2443419c83dd1cad459e0748df4a2cb1fec3cbc7970fa604f28b1d0df1c4e445c03f825704f21d943b0875f05b20a941678277005644b46eb807922c644840738df4a2c70b3c88b807f2276130487d80d503da3a22890c2b300be442286fd11704ae09e414982991c7a392c03d82b121be07340f681e91d1236f46fa90fb00ba039c884510184960ccc09e50dfa22e095c14c8e4b052638f4158807b04f21d7c86f81a72272375c89082d307ae0d546de805d03ae4402890cdf5222e095c14c8e4b052638f4713805f056201ec13c911122011fd689087f4a2c30d1c1f3515b83ae04f28a5c03700c5437e6fa911704ae0a6472582931c7a0ac488880e722b60b4c713820321be0ccc8a550dfa2b60b4c71391611aae017c069911704ae0a6472580e722220a4c71e82b100f61d74898816103e236f43f390df0f161ee43e680bf027e43ec299860b1d11458688b8257052638f48ad82d31c4e0a6472582b100f613728afc33305b641dc11e515d91ca1fd28add11704ae0a643b2875f07ae455e1bc83e6a22f445c064915aa22f35fc12b914f1bea036c16480770eca1d8c8ab8e3d222e456c0f681e903ca3a246de8dd7038e06ac07d805d21f6444489480bf0572389c1258333027a1f343e7878b0f1e1f9c3ed81f30312061c2ef825f14c1456e12b914f1bea0b246bf82790ebe0f5c199915b034e06ac89c8dd6a2b7036c888807703e21f9c3f4878b0f1e1f343d880910002001401e8035027a36946ab815b1b79445e3b2876104ae455c1558e3d1afe453c6fa80db22220b2403b913b005608148968e271bae017c15c81ab228e35fc12b8df5005644b46eb81ab22ae38f43b287610556081471382b900be00bc06d911100ee1d7406881ed03d2)) (q (ReplayFast.packedGroup 6 0x1ff4886823d24cf464471c517b80b61eac3ea917aa4c7498415f914b039a033c02d80e101b235948e592431b0e377c07b9165221908e693082bf2296073406880cf00b608e446387bf0ff608f412180130cb202fc3668ba3899a43ea11cd2612296442c0f287130e0e08e41b3926724c62e8c5505173a2e6090a5d1d14b22160794389870704720d9c0f380d1019e1d8c3bc85e70bbe37d43668df30c4211c45dd844b1745499e8a5910b03ca1c4c383823906ce1d7454a5261a296442c0f287130e0e08e41b381e7039a032402d875d0ebe47346f28e5f01c2018c3d187a70f52239446c88c70f9a1fac931813d02862f0c07a85e124c1499663c8de8a4c71fb43e981cd0192016c3ae875f027a050c07a85dd24c3068c0d381f2a4bf1de41e3525d918e212292acddf2456376a929c1cd0192016c3ae875f027a07c407a9254a297494c8a5525b8c2a450605f914103f1452e0f2876507c6442c8a58d5d006a079c6dc925703ca36d415f8da901c2073402d80cf24b2437a895d12b0f71452e88581e71b72495c0f28db5057e36a407081cd00b6033c92c80bf0f7223943d191cb2296360292cc07b00ee36bc9218d5ca4af1d742648c791b6d494e0f280cf0192016c3ae875f067a47346f280e100c61e8c3d288e511ce1ee43d89253016e0acc15c8e3f1c5e474c921827704f235d4015809124ab069c0d1525383ca379407081e71cbe073402d875d18f2396c03e84c9017d494626280bea49f38fc19e8db0a49b07340f88ddaa4971d7c16491d4a29303ec0eb807b07120cf40c3921f22ee1f7242fc01b017e217c3c64809914220226fec75f1bfa38ac0419148a4930b2c3665247a48e375a915c2072455491e1c48e3c90ab236442a5245840e0aa2921c07f0ebe0a341395241a32a02fa91fc051052648f6103822ca4771eec05f523985961b9291bc0e11bb948d607c80f71b8a442c6d65233839a44e48d152319c560e2471f522f81064802916c41b208535ce0d381ab233a35ca915c75f01060a2c13a5229a31607c2913c205153948963be8d16a3bf1c3c38391dea447016c06c809100ca48868c087b2a43f03ec09e521d8f0a30fa90dc5dd19f1486603d8262a42f1afc90ac7610dc9484e86d80ff039547e604087650ec61d743af801f00aa01448fc5211858a09da900c75f2401483e88587130e0e05bc5108360907323a441c520d80b603840e881f1027a482e8bb87eaa4131df466652078a6618046e9520590e621343db52038c4a18028cec07f01de0a648ce479b8f3621ca900c20d059a09da8ffc2c7049547f68e78d28a3f702fc554caa900c947e60e581a283ef450c0fb51f78eca059c1f051f58eca47ce0ae83e0a3df0b1c87541a181021d743af81a503421d943b1802b003e03fc8f7822ca3e31d9416c83e2a3df0a640e5489391d2224a8f6c7c1017d47ae6e6910b1b6947a658791e9070a47aa43bc8e910ed47a658791e923d71df458651e9961e1bfc38387570b2e1e0457a51e785ee0c6a8f2c2f70719478e3be8b0ea3c309dc71751df8cd6477626b86c8a3b71e0c69351d985ee0c628ebce5b0996398a8e9c0810ebe474a8eac1e507ad474e13a82730056033c86d51d183fa09d28e7c7851a0d442e0f1910aa39702043ae875f23954736040875d0ebe00d401b8d751b2a472e07f81b70345472617c83bf0719471e6e386891b9d18163028d328bd3060c2f48dd2a38b1bb4364433f867e0b6441751c385620acc70851c189b2181a8dec4c9235d29be3af81e906920f5a536c0ed1811288607f912c867f0b6419f800d05ae1d943b18385238207940f481ed14420714094816b0c3e29ac53d8a6d14e2159473e4a219442034406180c914de43f48de91c3035629b46f751c394da374a8deca6d1af143f606180c921f929be3b1875d0ec229a405380ad0046014c24e84b494d329a45378d5b03523582537c1af03563612534cd871b8206b46b2433f8eca1d8c37f8711067e0b5c8de8a6f02da059c295837f070a470406181e5038a30245108a6901ba039c6b251c18ebe4692534d11b121629ac8e08a6902263642510ca210efa287a537d11b067e46f416b875f14de44b48b091a501d607b40f4911b238229b471c51c185ae0acc02f912109821b3436486590d9e41e48c74a77864a08b2537c02d004a0cfc16b80eb237a0acc11c805f22361d745378a771216442426084850d9a1b2424e86590d9e465c71a51bd867e0b5c3af81cd234b0de41eb433fa34a0cfc8de81cd0eba442c53b8257223646e43448c79237f37a40e88db6a37b05848d151ab85ee46aa8ddc37f04590cfe53b91a504ae446c19f91b8a347468c6d381cf1b5146e60e68ddf039e07446e3910b1b5d0cfe159823900be1d74344833f14fa19643538c79232d469653e82570566017c3ae8a7712161a9c35b8c7922de469407386891bd146de1328801817e217c401479d91ca20023c9c75d18f238d23c5c05f056e02fc3de87930ff21ee43c58815231e448432c879d161e1ab417051b581060b3c3af827304f244828d9c0bf22e644328d8c8d90ff146a609e8daea3171fac8c0c8d90f4d45c63ae8c791a99458e02f914a801b095c15b800f098e458c03a800d03d2442c6e28ddd039e05840ae8d3b1b1a016c0d4914480eb1d7c03a807900f6371470881e52315) (q (ReplayFast.packedGroup 6 0x239446c87cd0fd620640fc81f11b1a372415982db04f209ec1398dc69b1b069c0f681cd01f606a40d5813f1ae6391c6bc8d9f05660b6c13c90fc9ae71d742ee85e115dd1ec63d8833903da03840e683dd1ca635cc7008df70f4e23643f58d878c2a07e26b9c2391b9601e407081cd00b648ac6b98e2d22520ae492847b181c208e40e692370f6248d46e48dc3245636346e347b1839a48dc070805b00f203ec90f920d0f9a1f4c0d588e5118e1e8c3df87fb1bee1ec46c34df780b635a601c80628f6303840e687b11ad248ac6b68d8d857244921dec0e10472073402d83bd1b1a48dc6fb8dcd1c7e03ec90f920d0f9a069c0d588e524fa35d43d18065233a00e47014df7839a0ef46c680e124d536361de813b047207bc07081cd019e016c6e28e1b01f6487c944920d0fa235ac0d381a911b2363442390fd251a384415d880587120f0a1dec13b047207bc07081cd019e016c9438dc51c3601e407d83371c324a246b583bd034e06a46c690fd04f24a3470882bb071249848ce8df702d600e41008e1f04c6201440188d911ce1e9c3e887e900ca04fc2ae81f8a51b09e402d9243052638546fb82b500720b6c031928ba30220621ded2891ad608e46e280e1039a033c064805b0ebe07c493787ed077a0e244638e11103609cc921827905b63852944c2391b8a01e407081cd019e032402d875f035607c493787ed0712231c70887b504e609e401a8090a4df03ec03c926f030d4a1e09d823903de03840e680d100b61d943b1875d067a37348f0807901f64a1c0d381c5038e07c402783e30fd61fb446c88c70f221e9c3e8886f027e14cc300860d2512019400d845f07d21152944c0c3019e032401c803b1c06396414c80ab05e2127c25586cf20aa396a943c239067a373403c91e101c204ec0e680c30192016c93e9287006600d401c803b1aea380c72c80a70152467413c84ab249e396c15984c322114a1e11c8dcd01f601e409d81ef01c2073406880c900b61d8c3ae80650f4623943c487cd003604fc1f48533093a180472d862507d63964940c47508a9478606780c90ebe07f410191e0a4fb04ec11c81ef08de49f429e8e5ca4fb117c06884651cb249c61f88454a4df1d743ee87db11b2239c3e887e9027e494e0f985330c1a1802926c16b0c49460e01a9182a46b038411c81cd01a2033c02d81ff224a45ec16088a11bae1ff491a523781c20acc89252358482473632c86cca30706ac04850f39c7a48ac7074d87839a03440678dfd04060ae405f8245230619643668e4a8f6303840e680d1019e016c892806305660ae41608007007237f412092430cb21b3471e4239839a034406780c90eba1d7c0f3823924de43cc3d88e211bba4a0470891d304ee09e4015802f034612740d38e1d00fa49f491b81f1241a1fb491a88c71b1a1ed48e580911ad51ec691792711b0e13143d84d8780f601f43c947b1a45e07940e6805b0f6238bc6ef80e1239a361c05f51cda45e034406782c324b238f26c3d26f245e377c07090f3250d1ec607290f324de07940e6805b0f6200148e6813d057645e23d8c0e521e649bc0f281cd019e032402d875d0ebe1ec40d1802b01ea04f43e988c70f7e02fc15d82bd049a199c73147b183ca073406880cf00b61ec40728d87017e488e15d82bd24b2398a6c3d0f324de073402d87b90f7a239446c87e70fa204f407b92531aca472c6c347b1834e47a40f281cd00b61d943b1808701b2072c3d8827904b209fc05f87b911ca1f9c92683e1040a47e453b47b181b243cc93781e5039a034402d809124461ecc3d8845f11b2239c3e887bb028602fc29982bb057a398c333845aa4e348bc879926f03ce07940e6805b1cbe37bc71c80e100f60aec93880bf250f1ee43de88e511b21f9c3e89252a4e3079c3ae9282a1e749bc11c81e703ca07343ae833321e6388472f8def245e38e403d82bb24e2382c8819283a5064a1663c8e72a507034406784cb24b23a228a8c6891ce543ce11c81e5039a034406780c900b61d743af90f3246e386c6ee91bd24fa4a0470891d304ee09e4015802f034612740d38e1d00fa454447387b1012235ac9218e15056a4422940c23924fa46f40f28e1b246e073402d807b057602fc3dc88e50f46389493fc47100c949f601a80371ad6472c6c651bd8eba46f2879c4c521e549ee1618e3ca4f3039405f52778eba31e470350f3a1e648bc19981e5039a034406780c900b61d743af824b005600bc0d1849d034e37a472d8e3501c201ec15d9144a4eb1f9c0f850f3a45e0ccc93791e903ca073403e90f30d1238bc6ef82c324e249ce8818df8a4e3033c87550f3866649c493986670666033c879527381a2033c12986cd040a383a938c07d245e49bc0f281cd01a2033c92c8e631bea38f415d9102a4df08e48f4910b1b5a48bc6d7926d1b6e1a2492f8dbca4db1d7463c525f81a2033c92cc6670d99464630a84eea297073492f423983ce079488581cd019e016c8a582391b5236d46dc80e1057e495c9369259017e1ef446c87f9019e03243af910d047a46446d7526d83ca49863b283e2847308e493080e101d63782930d14b039a4984935c2bf224949a606780c90ebe443411e9263a322377a892c05b22f622843fe823d002a001c8924239a296079c0e680cf0192016c3af9261057e498c11c917b1142) (ReplayFast.packedGroup 6 0x35746d590fd04021372934c05b027d499e006922f047249968f491c71bad123e344848ea4c707340f85257801a48bc6ef82391b8e07346b681ab03e1494615d927aa46f14cc91ac0fb027d47c68c0886c8eef1a243bb8c0ea37b0aec1c48017003206342438268a2fb003406880cf0eca2344364800f07c5374672f81eb1b6923463b086ec80eb1ee405f400d91a2377407082391b8a01e400681cd00b601d471091bd017e1ee4472886901a2033c6e886c90d9e389430a847109dd234600680d1019e3744366865900ea08e402d88d11ba637bc03c80e122fa463e3ae918398f2130c739517d839a02fc3de88d90ff2033c064875f103a463c93348d1801a03440678dd10d9a196411c81cd0192016c3ae875f11a237040709105225209dc01781fd093a207403e8dcea25345846e3911584062072882c75d099245f2468c00d01a2033c6e886cd0cb2073402d875d00f2441446880e5103a132493248d1819e03243af81fd04062342882c079001a03440678dd10d9a19640e680c900b61d7c070910503fa001c10182770f26132486f5105898a207287dc0bf220a0b823cbc38917ed0036067879703d201d400682390eca1d8c88a82bf05660ae48f58de51cbe38bc71f9243038e43ec6ba5115819e1e5c0f4807504721d943b18dc51bba386c71082bb056a384470a9243038e35ac87dc621035618545094dd18f2e07a46e88de39bc60b041618e1a9bc7389c15f8e629ba303943cb81e900ea08e40e680cf0192016c3af8dd11c4e375c6fa8e631d1243ec03c80bf0f7223943d18de31c7a09dc1038df71c1d378e11c8dd700f2073402d90fb017e1eec47388030fb6030c3ae83890406098c13c90ff0316167c87c4dd181ca1e5c0f4807504721d746e88e211cbe374c6f18e39071244542659284a22b378c71c82030472374c03c81cd00b61d7405f87bb11ce200c1348e1f8d124a126f1c2391ba601e40e680d1019e032402d875d0ebe09dc01781fd040e12747058e730072132c6f14dd18f2e07a43b283e3099a039411c875d1ba247a46e28e1f18f2471a70fc239039a034406780c900b61d7c13b9243005e07f46b08077006a378e05f87cd903a1ee432c88e50f461f326e8c4cd01ca073402d8079017e1ee447287a31ba2378c6fb92549bc7133407281cd00b601e405f8dd11bc61efc463889f0f7223943d7879703d2033c064875f222a1de470f859f1c6a09cc9218279230635da88ac079019e03243af8e2f04e6490c13c91831ae9387e0e68dfd8c2a17b26f1c0d1019e03243ae875f08fe127401782770f253746072875d0f2e07a426681cd00b601e405f87bf118e212463c8dd09bc318546004dd1839a1d746c688e91cb536363bc8389078936163448bf88f2f003411c8da700ea36e406480d10eba1d7c06787971b5e09dc017849d1b6e167c3b18da90c421854573481da22a08fa3cbc00d00ea36e492b8dad103a08e46d38079039a0344067805b057236146de86cd0cb208fc3fe88a10f821e5a6c2c00d00ea36e411c8da70eba49b46db88e98b3e1dd634487748f2f02fc0708da880eb00340f58dad103a08e46d3807903da36d415f8da901c2073406880cf00b61d743cb823f0cb247c43668db11b7a31e46db84cb017e1ee43dd88e511ce1ebc40180751b5e0e243448268903b033c064875f03fa080c13b8dae8f2f07ac0068da901c208e46d380791b5a07b46da82bf039a016c3fe88a10f8202fc3ae8c79098636da03ac23903d6369c03c8da901c2033c064875f04e6490c13c91831ab900360e680cf00b6003403a8797057e0cf440e8d8501b223a49348d650ff2490c46c8ddf108e20126c2c33d057e07348924d738eba132c93248e98776498240ec2391b811e5e0068de5019e003440d8def00ea03443cb82b305720b046f08ddf1bea446c17586c88f2f08e46e08079039a034406780c900b61d7c3cb83391bc60f746f080e3103a37d436686c90cb21b3c170881911b21fe411f918f24c5234613b8dde903b378426691b50f16377a40dc1ed1bc91f3622b87b188be019a3d3c8e911a21bea3cbc05b039a49a43fe88a10faa487a26ec27904c50ef646c87d1243d01d66ee800d8472073406880cf0192016c3b287630eba1d7c07083bd03da13746e28e21237a00343d38e2700ea384413b9243005e35ac0e3849d035638742cf8a1080eb01d415e80bf0f721ef447288d90fce1f443cb47a79c42034406780c90ec61d7c36482eb04e61884708861514e22a9c12d8af4801b0ef426e80d1019e1d8470a882f238a003226ec0e100b61ec470f87cd0fd61fb446c88c70f4e1f443fc87bf1036018c0e6805b000a04fc29980e101a2033c02d806b08be13746fe82b9231e1abe32c845a89bb00d40038003006603840e680d1019e016c1598d8505c202fc11f81a70d9e1abc36484dc8f9b1ec40f680e1039a016c0fc81f1034e20743e687d311ca231c3d188150f7e1fec03180330006001c01a8d731b0b073406880c3019e032415982db05c202fc11f82790d9e1abc05386c91afd35ce30a8e46903b073407081f103f21d943d883e703da08e402d8d8500f203ec6c6813f103220746b988d91142391c3d387c1056601ac26d80be9b0b374c3088d731ba204fc07b816b1b09387e3af87b101c208e40e680cf0192016c6fb87a30f4e)))) (q (q (ReplayFast.packedGroup 6 0x35e425d81c7094628326cac0790ebe0e2471c808324020b446ca82771c4239cc0fe82bf00b60394261881d1c1f196426b86cc9b3f360494382d7001a29bc2cf818300f2367c707882f810a134c06a86c905de20ba707c4c51c1d367e6c0859f0302060c2628d9ea1fb003436480d51c3f03bc3764e0f801a016c3af8e5b05ae03941eb833306aa38746fec2b92365367e00687630eba1d846cf808509a6126c6ca849d1c5e0fcc16b8a6f097e03546e8c0ef105d367e03c817b0eca1d8c3b0875f1c6a396c04182cf240209cc0728e1d04f24484721924305d6071c25d8a170c42284c2718a0c9b03167c0c180790ebe0e2493b808324020b4413b81fd1b0236563af808305a209dc017875d09a612726c0c05b1c3a135c07284c5057e1b343d8c659103908e605f803915510036072800d01a2033c3ae823918f24964933478f9cbe099e3ba8e5a8473099c11c800d245e45840e680d1019e016c3ae875f0f1e07b40f5911124be1ec463c8d811b2a1f6c47387bb017e495c8eb838917fa2fe491186b71be936560c4818b01f60e246da4d81819e034400681ed222208e49179161039a016c6c08e1f017d1ec692f878f03da099c3ae875f034e1ec46ca8c7923ae0e245fe8bf90d6e37426cac1a70f62497c06780d1001a1e3c0f6911103d6099c11c922f22c20734061805b0eba02fc3dc87bb11ca239c3d187db1006217487f8c791ad203ec0c683891cb649f42478d77801201926b4cdb51b6e46f424747b1a4be033c068800d0f1e07b488881eb245e3604707478f84ce08e4006922f22c2073406880cf24be1ec488881e904ae0af46ef8daf0f1e35a40c491530fb535a6006922f0f62497c06780d12222095c15e8ddf22fa1e4c94182670472458406180c900b61d740d3927b035635b48ce804f21fa37e40548039093e018c3d188e510b6123435586b905d633b23d8d25f001a4a0c1338239245e45840e6805b0eba02fc3dd88e70fb621746ca81e904ae1ec40c4801701f636bc63c8d688f6308e4006922f22c2073402d80bf0f76239c42e826722fa1d746cf8c790f62005c07d8d69891e36da3d8c75d18f245f46cf8239001a48bc8b081cd00b602fc3de88d90fa21eec473885d0f7223943d182671ad236a46f4848f027e14cc3d84d698eba31e40d38239001a48bc8b081cd00b602fc3de88d90fa21eec473885d0f7223943d1826722fa06ac6b492690a661ec42478d77233a440c70347b181a2016c1f480090f6211526cfc1a7047200349179161039a377c6d781ab1b3e35b26cac7bb11ce217440187db22c207343ae81ef1b2a062c0c480171b560e247318c79091e396a6d5c7bf118e227c7178ddf1c7238f43bc8dfc9b2b073406180c90eba069c6d590ff22a2379463c81a90356396c6ca8d750d12013c246849f015145463ae875f07122ff45fc8c790ef2454287fcdf51cc643fc1c48279031a00541314daba3ea49ea3e1c7c3017d1dde1c4875f0eed35ce6dc859f1b6d0f16744859f21f1099e00681cd01a2033c3ae83c503da07ac13391111b5645ac63c925923ae0e2492b92231ae5495e6de84cb1b6d488e02d926ea2d748bc92c8d80a223488c9178e2f24b249426d5c267078a07ac11c800d245e45840e680d1019e016c3ae80bf0f76239c3ed880318f2496470f8dab030e005407d826922d636f26d5c3c504ce387c3de88d90fa21ee447287e703da176c0e6875d030a0e246d58de49c3f1ee447287e7001a48bc931426784ce497c70f4d739ae637d270fc4c71ba3130c87c4d818f26132c71e4267878a07b4006922f24be099c26ed2511ba1099e1e281eb24be06040d38239001a48bc8b081cd0186032402d875d017e1ee43dd87bd11ca239c46c87e70fb6200c42e87d11c1e31e426e8df5103637a48de86890916099c24f808f04f202b46b244dd82fe06040d381eb22fa08e4006922f22c207343ae81a90356137493485330c0218340fc44dd9b0235748ce84dc9c1f08e4006922f22c2073402d80bf0f7223943f3917d1bbe36bc92b8d9fa33a49ca1e2c239001a48bc8b081cd00b649dc94183c503de497c12b82bd017e1ee447287e71b3e383c0f88dee9c1f367c006922f24ee08e41e281ef24be095c15e928322c207343ae859f18f237a48888db69b3f08e4006922f22c24a0c0e6805b24ee0f140f7925f04ae0af405f87bb11ce200c3ae81a70302367c0c081a704720034917916122fa4a0c0e6805b24ee0f140f7925f04ae0af405f87bb11ce200c3ae859f18f237a40d481ab1b3635dc8ce90fd04f2383a1e2c00d250648bc93b823922c2073402d875d03d24a1c1c482bb017e4a243dd88e70fb6200c92f8187002a09a41e28e1f1d110f1611c800d245e45840e6805b017e1efc463884907894a0e06880cf0eba49645d19282a513069c006922f24ee07a494382bb071208e48b081cd00b61d7405f87bb0f7e239c46388031092497c9448e891b3f37bc63c81a9035639cc6cf8d790d1243f413c8266a5134a1c15d8389078b167c87c8779078943e63ae90f8a4bf497c00652878eba397c63c859f1cb549de3c9859f1c71494e30a81f29ba338bc15e8e629b57374492992689ad3016c6ae919d1ad236aa707c239001a48bc8b0826304ce0804707868924ed498e9318ddea4f7377c0d48d90a4d71f9c0fc44dd9b5e) (q (ReplayFast.packedGroup 6 0x239447387af10ba17c4004929f0eea38ba94fc75f030609cc6ba8279094602522f8c48f091238bc25181831ae908e6260817d00f2016c3ae875f03b2135c6f180bf0f761efc47388c710ba227c63c8239252a17c494d8389091e2ff494ec7791ce54a6e3b1875d0ec249ec3bc85ed09be12246328793030612ea93dce731c7212240c184a31af117c602d817d09ae130403c81d91bc602fc94a800d0f76239c3ed87bf118e227c3ae929b047211bc22f87c1114223243de88d90ff21d8c1f48017003206342f8853308b2196412283bf0d7a13943108cdc8be3076426085e90be236e473e854524f54a563dd88e710061f6c0ec807921f243cc8de9294a537076426092999c424a5c71342398eba31e43df88c7113e1eec473885d03b213040be9293252a08e494bc7790c2617b211cc1d90982034c066817d00f208e294ac7bb11ce21743ed81d90982031c066817d00f243e487984890712127c25084a3031639bc6bf81a700a602a211cc2391ce6123c71c45f18ef217c2949c7b911ca1e8c6bb52919c22060c6b547978ec618840be875d0ebe3a246fa90f30c2a1e5a947cd75030638ba93dc7130e0e49ec0ac816506bd49ee0ec80d3019a01e43af802b01ea03f413b818d03120e2493d528d8eba181c30587630e261c1c3af82c907ae18941ee854106c54a2605f9175027d47163b082d72389488e3b09222a50705ec3af81cf234637941aa83d6a4fb15fc31252738af61892937c75d1817021424e4c05960a2c2c3598b129807300c60786ad1815300e3af8c031809499e15b82c11c292f963b18761010e128c25d8be38ebe2f945f486b317c5498e19e86891739497e16380d4a4b338f40c18d7ea4af1194274524fa31607e291bc75d001a1354305853300b648d491b524380b61ec291bd18d1b7917a60ec80790bd135de02d8d76a4470b548e24d9f8cb2367c36151f5a44202528d9c86909d145f6006805b0eba463426a8dad246e182a6d8c05b249e050c6d8417d82fa00348b5c7630eba13548a9c60b14ea181a8a8c2c300f20764006875d1c22463426a8daf0c1603ec19e8533235943ce3dc88e50f4637dc879512b85aa4962890c33d2249445615a82bf1c2943ee0068e62a0ef1d8416891c49cc71d7426c860b0c0e1d8c53ac53d0c4917a607d833d235905f63ae8c7902f9120690f8db882fb03940be4183858a490a0bec17d03063a2473984cb00f205ec006805b0ebe120472f86d71c720af434485e91c420b4c1eb833306aa45b453a8d728bd305f40c18e890dae38e415e807902f61d7c7038e47161e1e2c2f48aaa9c0f01e4006805b0ebe0b241eb8def0666073c8d946d780f2003402d875f010648041678e2104ee0f5c16081fd066608f43fe88a10f8243f405f448182fa060c7448481245e1ddc71c448182fa060c74484cb00f2076402d82c3017e1eec47388031c42120471c86890712080c1344481830605f474484cb00f2076402d82c3017e120472386d7058643ea240c0830f76239c3c687b911ca1ebc0c1807900b61d7c162924304e609dc6bc827903fa00d44248091090205fc00d4de187e603bc25f41838eba31e40c14a5d84ae398a424c035012920be5328a610d4a29720c1c17d0b3e39e45d181db00f2016c0728183055e02fc3df88c71092378471a882f1cb60b4c1648e1d0f16390a6f0cba300f2076c072805b055e02fc3dc88e5102a39e41628e4311a31b6417041838b3e03940be8e791746076c03c800d00b61d7c0c187cd11a1365673c83891b1b1de43b1875f0c4237846f447cd80b61d7c041920104ee387401781fd040e0b0470380bf00721f320c1c59f01ca05f473c8ba303b601e4006805b0ebe060c468ce35057a02fc3de87bf11b2231c3e887f9109220bc94383d7066636344688e1c9b1b016c886482f8b3e39e40ed82bd1b19060e066817d0b3e39e45d181db00f2016c3af920104ee387410382c11c0e02fc01c912a82fb1d7463c882f1ce601e402d80e5098605f406982af05960b5416b82d11c8e388472f8e39040607646ca417d905e39cc26184d702fa38e487e818294130b8483b910c83071b3432c882f1ce6130c072807900b6496471082b9222905f636486cf105e03940c18079001a016c3b287610ebe020c900827304ee388413c820701aa0bb472382ad056645bc04c817d141143f60e78dee91a30d5490f8d728473016c3af920104ee388410382bf0472382a417c82f05aa0b2c15780d30b3e076c03c875d11a231e487e50ff91ca21a427550fd80b6390c70e80e5098a080c6cac0bf103a1ee432c88e50d8620546cf48d1905e0b442cf8792905f00343b1875d0ec2135c36488d1010a126c417849c91a3135c36481830b3e00343b1875f11a2425c3108de91b0318544c0482f87e6035470f84be830b00140324183830606040c2882f1b0243f416b8d951cbd43f66dc800d0ebe365472f83d7066648346f74d9f8d9e0b826c0cd811b3e0b5c9434d9f8ec2367c042875d09a6126c3b1849d07e643f425f4dfd84f60cfa6cfcd810b3e20bc0c28181001a1d7c6b98e5b05ae0f5c199920d1bd120be0c08183001a1d7c6cf8d951cbe0b5c53783d706aa388400682d70ebe0f5c199805b01ca37f44178e729bfb01e426190ff1bfa38e287fc4c308fe01e40bd87650ec61d848da8e472486) (ReplayFast.packedGroup 6 0x1e5c94b818499cb135435c875d02fa062c00c87610dd208e463c8de301a6033403c805b0ebe41dc52e8e5b0db233948b7868904f209cc717507789aa034c066875f1b6209cc13c8e3f80f2016c8844db180f2016c05f87bb11ce217440187db0f7223943d180190ec2062c374817d02f61d743af879717f2061687c8e3d248e46f40c28bfb09c212225fcc75d0db21de4676423980321d840c586e902fa01e402d875d1c7e392c5fc81d918f20b0c04192011c8602fc70a87bd11b21f4488a8db11c8e1de483b82389b6300343ae860b0a9a14cc6d8423983b201e402d82c3017e1f0445088c90f7e231c44f87bb11ce21743dc88e50f4605f43bc85ed0d7a13942718238a22b006404192011c2a0b0c0ec817d00f2016c3ae875f01a6135413b8e4703fa1de440e907799d21a94676418b8032062c26b91c4831700640c584d72445062e006875d09ae062c670c1d903ae1ae48c28db48317445426b801902fa01e402d875d19c2386c63c90770566396c71780bf04061eec92188e70d9a1b0c3ed885d01960314367916f04f209f413d8d751c06014405580a7093e069c246825b0315338600c87610dda01e402d9115056a02fc3dd88e710ba1f6c3dc88e50f46135c0be875d0ebe1b0c6708389030a06345fd8017002a13849218489235d338688a84d70d920b4467084711c75445600c80790ec238fc0ec84d720ee44ac7158e15222a080c92186ed0d8544463d1806a9b3f1b644e64ce180f2016c05f87b911ca20547088d9f15512ff672d868919c906160be807900b606125fcc75d0ebe48c47258bf917fa1a9c5fd49cd8eba33b467286b319c11e3e36c8aea8903378c933911284cf470c15c8e148033006413384c1098e130c89590f8877b1d743af83890ef22ff2133c019058e00344e6878f00320b1c917800d0ec61d743af826707ae0ccc1aa83bd2256095c8a9807900b638e424082bd22f10ef61338019001a0b1c3af83d706aa0ccc1dd878f245e0ef48958a5ca1fb18544e142678f1e00640068267225643f48b58e5ea1fb48bc0be800d22d61e5a6c2c53300b6153491a8dae8f2f1d743af8e391d1231e41c48d851ce5099e03c805b0f1e00641639111017e48bc0be875d21fa1e5c7178a5d18f2099a87ec78f225600623cbc7bf118e227c2ed8019245e05f43ae875f0f2e1de45fe85ed071218546ef4d77894626723c7c019058e48bc03c800d00b61d7c3c783bb07ae4a0c199835509ae095c1de90fd057a02fc3de88d90fa21354240c05b09010ef603c805b077a0af405f87b90f7a239446c87e70fa2487c8a143bd80b635dc6d783bd0fd545ce90581f8a287361c6d44bef8eba1d7c5fe8bf70bc22fba3c7c78f09aa1ae23c7c019245e135c0be875d228638bc52e8c7909aa1e3a8a1c019245e135c26e807900b602fc3df88c7113e05f43ae87610ebe4a5494b90fd07122fe45fe86a70dca2fea87ec4d51c7127360ec92828d7307640ed8e5e80d7016c0354019801a006435c86d789824a343ba46b98d720064164800d02fa1d8c3ae928d0c421b5c6ee8e210c2a337466b89c3212e1b2466c86a704ad1b5e71982c9001a0f741dd817d0dfe1d7438386d714ba1b2484b875513a21df44e64e078f721ef447288d90f461fe402d8e068d73003435c916b1c651ae600c84d704ae1c1c389875f059200341ee83d706c605f403c805b0ec61d7487e8ddd231a1884710861519ba335c0fc86b9228543f63af82c9001a0f5c199807900b60b0405f87b90f7a239446c87a30ff2381e031800704791b5e160807900b602fc3de88d90ff245cc87e8e070dae38e28b9c00d05921d7c1eb833300b608f488681ff24a943f603c805b0582496a879d173017d38ce0ed90fc9afb0ae48864d779b0e377a5edc2eb04e517c6473885c8033006400687630eba17c48a947cd81060b1406a47b1810a126a2f8c4d5003108e66bb8488803305f403c805b0eba08e43ba80191cbe386c0ed8c791cb61ec46f18a5d017e1ee43dd87bd11ca239c46c87a310ba1f442f883e9002e35dc22f846f08aa39742998545027e36d23d8c00d05961b24366929f0cb23984717847105722aa23bac75d098a460a00cc1d9047205f403c805b0eea378c05f87bf118e227c94c875d18f201e40ec805b017e1eec473885d02fa1d7c3e680190f620e245fe8bdb0f2d1ec63df88c7113e1eec473885d03b205f403c929b21e5006622f807903b2016c1f480190f62115a3e6c7bb11ce1f6c3dc88e50f4607640be807900b64a4c3e68389030b06140c64bdb891e4a723e6c75d18f21efc463889f0f76239c42e81d902fa01e400690f324f61de42f68c350c1e2f6c16287cd253e12242718cec97b71e4c71b848908ea1284719477583b205f403c800d00b61d743af82cb0d921b3463c86cf0cb24a7c3ba8d7d1c423894708847105760e2405f8bfd17b61ee422588e517de21a42f084ee9afb07640be8079001a016c3ae875f057e02fc3dd88e710ba2aa42388e771c76122425183891afa25fc07780d49553016c05f87b911ca1e8c033800710391dd60ec807900b600243ba8e2508e2384455482bb017d4a7e3af808304e60bb617680d49553016c55447758032076403c805b057e207211cc17d00f2016c3ae80cd01a6130411c8e5f03b631e426b8e5b1bc6297405f87b90f76))) (q (ReplayFast.packedGroup 6 0x1ee43de88e511b21f9c3e881f90286183430a920684cf0394133449da4960f741b14267893600343ae87130e0e1d7c24e82af07ae0ccc3548081221644e40d28363034e00ac07a83dd04ee099c5fe46a9893602dc00c8dcf1b8a0acc15c8dc91b8e48ac0c1911b1b86358413c80391bee128c8fa449d893600343ae875f1b2202040d2802b230e127436b849b23d2016c030875f0f16095c3c784cb0d6a1aa435b8793155e096c8cb478b893a130424d86d7238912766c8849b1b3e0b3c24e807b00fa38d224ed1e90dae126c6c88d9f059e0b5c3c7825700b602fc3dc88e50f461274344878b1c39367e3ae875f010200340d280f5005644e40d3910b0936016c1eb827706662ff403d80bf0f721ef447288d90fce1f440f8813d1b51364636b80191b92373c6e284c30032373c03e849b001a016c3af80bf236a1ef46b48dc711b20b5c3fc919f07ad1b5e24d8019001a016c38987070ebe0b241eb83dd06660d8c8858dcf1b8a01f470386d7017d361602d80bf19cb016c3de88d90fa244025d1c6d909d5217626992228f2f33946de478f9c8638ac3448e4a893b1d743af8081001a069407f8d9122c6384224dd26123d21d7442e849b14ba12743448c791cb5127624d878f058a38ba24dc85d001a1d8c3ae87610f2e2e8c91782c715d235a4042849b093a378492f4ba38eba31e442e8de30f2e47a4006805b0eba1c4c383875f1b3e020488581a515d20d9c07a82c51746182c2998d851b621a2470e8db704060cf40a087d3118e1fec122865b1ced36c68858e351b5e07746d84d8580b636f471e8e2703ba0cf46c287d3118e1fec8864ba3858a1d743af8081001a069407a910b003247a402d8481174636c43c9818b1c3a36dc1018779067a2e8409e825b0fa62c8446382e50ff62f5c35282449b631d743af8081001a069407a910b23d2016c03e84cb0d1238446d7833d027a1f4c46387bf017e03846ef4ba3803212043ae875f010200340d280f52216016c71e8e891b0a01ec5d187d3118e1efc93c4d9f803247a4006805b1bae37146e78d6900fa132c9158183058a4a7c8b58dc31ac212046e981ff01b21de440e86a516252ba63b287630eba1d7c5744d69803249925fecdaf241a377a3cbc0d3019a217400c800d0eba1d7c26a84810f2e48bc9288d69034a00ac07f824d18f2196491792510032120407284c123d2016c2248bfd00f602fc3dc87c111ca22843d188c91b3e1a240c58e770ef21b4435e4d9f81ca016c6d28e8d006e49fa5fec7610dca38f471c8e3b0ef21b442388c508f2f006426a848110ba378c07280d3019a00343ae875f1ad2442c0d2802b01ea09dc63c84c123d2016c3cb807b017e1ef446c87d11b0a1a2470e8bfd1b6d361602d8dbd17fa389a3cbc4c101a6033402d87971c2236bc03e833d017e45d48d44d6981ca130406980cd003247a402d875d0ebe375c63c91c71b9e48ac0c1827300fa370c6b08279017e00e42519195012933963448dae97fb0cf409e485d90ba006467082cb09ae2ff43644ce18ec61d743b0808100fe02146b084bb1aee373a5fec00d212d2fe615f8e1090bb0b2c00c800d0eca1d8c3ae875f10ba37340409139034a03fc26b8a0895d3020489c81a501fe282650480d490bb135c895875d01ca135c63c82cb0d921b3432c885d057601ec00c800d00b645ac2408775017e1ee4472886915d2387473b847115512ba636780e523d2120c82a84eb08e23a1c30a8df290bb006400687650ec61d743af885d245e371c0409139034a03fc26b925f141303bc0e5478f803200343ae875f1b9a38bc040878e90bb03941658019001a135c36686c90cb24a7c3c98e111c7601f426182bf08e245ac2408aa88f2f0064006875d0ebe373c71a878fa3120692240c1dd03c236e48858dd28033039400c423980b628220c5c75d25090616002817d80b6018a00cc019098e130c3ba90fb21f1019e1c4833d1731006600c817d0eba1d840c586e900ce003c889878f0032062c033800f2226120403c817b001a016c70a8185017e076c89d918d1c8d0616006805b0ebe1ef446c87f9030a38ac04182cf04ee0f5c0fe8333047906163ae8c791c8605f43448ae880cf00643b0818b0dd205f403c800d00b61d743af823919ca019c91784dd17fa076405f87bd11b21f440c286d917f22fec3cb83891b0a182a0c2c18b00ce48bc26e807900b605f400c87610dd208e45fe81d9017e1eec473885d10061f6c3dc88e50f4605ec3ae875f0309019e672800d0eba33840c58de3047200643b086e902fa01e402d875f00ce297470d8bfd0db2367c041865922de207413c91d080cf062c6f1807900b602fc3dc88e5102a08e44688d690106062c6f1807900b602fc3dc88e50f4608e467290f91c4e36c4033845f08de11947418e6f07e2115429985450bd236f26d8c07900b602fc3dd88e710ba1f6c0be80330012001401a8489031238fc6bf849f034e09e40574d698316378c03c805b017e1ef446c87d10f76239c42e88030fb61d740be823918f233940068db10c1645f491b91510a9a14cc2f48d6899cb08e400c876103161ba40be8ce5245e13745fe81d920ed2ff63ae8a5d1c5e1b6463c8bfca0ef01e402d80bf0f7e231c44f87bb11ce217440187db0f7223943d1922f00321d840c586e902fa05ec3ae875f09aa) (q (ReplayFast.packedGroup 6 0x1d843af84bb038e201c1c4848110ba0cf46ee87d31ad521763af8da90fa63572403cddf1c2235b46d784a303560cf451347dd83160f1603380d1019e1b24064875f17b6019c0f587630c4201e400c83c5100e0e243ee8e210406017c0f580cf01a21b3432c81cd231e1ad46f748078ec618843ae875f1bbe49dc71c8615177e33741df8bf68fbb167c0a68bee8fa706ac2518a2a890f18545fb44818eba1d7c5ce8b9909062e5a1e2c14b00cd098e0068d3d071225fa0c5c1ef00cf00343b187610ebe019c0418183058a09dc0108487031637346e78d331b8a375c6b080f101aa45ac4038dd30976375425187790cb631f20c5c4870ebe019c04182c504ee008400687610316351c52e80f101aa45ac40392870dca398436889cc831701e4243875f00ce020c1628277004209cc13c81832456095438987070ec207648b587dd01e21f4c06a8367100e1b941318e771c3a39e40c586d10cb61de469042638ec21b943b184bb09020f143ca8263067a27343688e248f2b1e545e886b30d4a2f5a1e2ce27067a0f12403c0f1089201ca1e2c75d24b20f142518ba88fbb00340d28d4c8fa7019c041875f058a09dc01580210e261c1c078816101aa0d7c0ac844700e506960068d57099634ec02f81a48f2b1d745e08bcd09062eb2354c16107c1121e03384d7058a4a7c36444818ec21d8c25d875d0ebe35cc6ae84a317c231941df8ba8834b003469d8d391a5a0afc01f84a301be0226920809480cf019c0448dcd03ba12048c68da6811307640eb86b9231a36d2033d1610ec61d740d2806724ca1aa40448e5b14ba1a2424391530f174a1c42e448789aa1e2a044c7130e0e0d9c00c875d0ebe0e240448e1d1b6e39e402f820301f60cf45d08b9d0ef21acc739824509aa182c3fe853311421f540a240898e261c1c1b38019071225fc0788089130e0cf43bb8dbc84c7167c6b9833d1c4102261c4875d0ebe25844b18b99173a12142cf87970d12121c07d8e271d121354101860b0a6617a40a287d30fa2231c46c8795100e1f7400d8263030e00cc0448279034e029c6bf49878eee389a4bfc00d0ebe34ec69892631aad1aa603392650e261c1c0d283671c5e38446d78e3d067a45ac3544793896a11dc03946a98eba38e493b87791785019e3898707034a0d9c00687630ec20b2c03391e91b9a373c6998dc51b4e03c419e84d701aa01fc3548ce080cf06943c984d722d6019a4bcca750c15019e16587130e0e0d9c3b1875d0ec2019c07880d500fe12ec4bc8e5b250e35dc6ba49798eba1d7c1c4896312fe261c4bc8d7309060cf470e4ae98eba1d7c5cc8bef1c420cf46dc40678e261c1c1b3800d0eba1d7c69d8d311a8e1814033479385961c4c3838367001a1d8c3ae87611a7a38bc71a8e111b5e03c419e84d701aa01fc4b8896b0d5312ec2418964834b06943549265231a1e4c72d9287127f2974344885d9cbe37943e4c7630eba188430a8cd68f27463493283890f261ddc6c6818a8f2746341e28e89077b1d8c31083bc8f1f1a24601478b8f16396c6ca8e728f171d8c310878b1cbe1ddc744478b8eba167c1de8de514ba18543448cd6877b1d743af8389077a2fdc30a8df48d530b2c00687630ec21aa48f48dcf1a66370407884d701aa463403f8ce10c42374c25d84830c2a2682354c2cb034a00648b084d70d9a463432c86a91c4239cc6f7805f0406130c35ac0e910391aa63b1918d0c420b2c006875f0d521814943859f01e20e246f48d8101a91aa63b1918d0c420b2c006875d0d520e246a38de501e218544e180d48d530b2c006875d0ebe25fc5fb8bef01aa1514078860f1a9d126e0748de884cf03a46f24259801a03a469a42398da22f3a0d2ce35034a38f42658e1100be371c00c91611bbe08e48c68e3d099638e42cf8daa847303a405f41a58596003469e80f11b8e38d43b1875d1bbe135c73180d50c4238e42cf90fc8033006415d82b91c3500665fc8e2e801b1d7c006849b04b2006416983d706660d540d28267234608e42688ae884cf069400c82670935069624d8019001a1d7c16983d7068e1d941f381a509360064006875f05a60f5c1aa8333245e2ba435a823909b2095a0d2c49b003200343af82d307ae0d548d1825880331d7463c849b001a1d743af80190102069401591870032442c24d86a90d6a095a36bc8c70f911ad612c91e923721a248df46a989360034354875f05ae0f5c199823909b2471211cc75d0ebe020400681a501ea44e40d3910b04b208e490681df1bdd08e66d481d51b7100663548259016202e424d8019001a016c3af8dc51b9208e4041911b059e09dc13c83d703fa457a11cc01904b202c405c849b001a1d7c6b48dc705ae0f5c19982390d9e4772354c2590936006400687130e0e1d7c16483d707ba0d8c8858dc103aa46346e9426790ba003a12cd26d01ca126c133800d0ebe0b4c1eb8347245e1aa43af8259001a126c1eb8061241d09663af800d003247a46b48dc70562097c12c8dc909ae1b2484b82eb127d1aa624d8267001a1d7c16983d7068e1d9435483e70eba1d7c040800d034a03d40159139034e126c16983d706aa0ccc917805b15d22ff406384c100f6451c05f8ce51b511aa624d8267001a1d7c16983d706aa48bc00c8dcf22c2369c006849b0ebe0f5c199801900b61d746e084c3017e) (ReplayFast.packedGroup 6 0x99c26180bf0f721ef447288d90fce1f443fc878f1c9a0ce43ba478f83a200346a3816d1cba1ae630c81f8893703dc89a41a180ce442c389870706ce1ae404087650ec61d743af81a1090f060c16284868343019c88587130e0e0d9c0d08de30eca0f8435c91e902ce442c24d4777896a02aa24dc7930eee38748df8e35093639e473b820300f6131c32d881c8eef1e4c03e8797098607743c786891b4a459c07b87768f1f07747088ddf1c7a38ec19e80e90cb643ca3bbc79300fa1e5c26180bf0f7a23643e8813d067a38443448e2683430b2c033910b0e261c1c1b386b901021d943b1875d0ebe06840c1848784ee00ac0d191f703950686033910b0e261c1c1b38765003206841f086b902da059c8858793090e38748df8de9093636dc6cd8e71067a03dc30c91730279121e35c80f101021d8c3b08487008e01cc3bb80ab08ee12d23bbc2cb05d6477c36244878ec61ae40b6862502ce03c4165877700f6442c3c991e901021d943ae87070ec21d7c38882ab090e072c1789139034648cc36781e7003e154c039845f0f1e096c574848509061e2a3c7c75d0ebe1e3c5a18b23077e2c6a0d0c06722161c4c38383670eca0f840d086b88f1f1e4c24284830f1d1e4e02e805f1b591e3e24387650ec6072c919878b817e43fc3dc41a18096413c16586ff0e1e1d841bf81a101a21b2423b82eb0c9e08ba3bbd10b1c6a38446ef91b91b5e01f402f833d098603a405f87bd11b21f443fc8775827a017c07a801521b6091406891cc8d7347a48858081001a1d743af8d3b1a9a34d4698805f057e01f40e9833d077a355c26586891a7a474c9158183058a09dc13c8d391a5a00ac06d803f0112436c24181e717861de46a843bd80fa017c006875f0596096426180bf0f7a23643fc83bd048a07f410182771a790ef61658e0e80cf0ef4033922f0d6e49921dec765077a0f8a354c20504610ef635c80670f1600346a386a907791ae61de86b9001a3534033878b0d511ae603383bd0f161ae4354c7610dca03c4163922f0eca1d8c3ae876105e20f8435482ab008e01cc1bc816d12c2094235cd22f001a355c3bb8d3c890f03a406f8d64877b019c91783bd1cb638bc72f859f0d6e24fa1dec067245e0ef47398e3507121adc6c68e78877b019c3c586b9245e45843b283e10d520ef46f780e909861d8c31092510ebe121c1de8e891c720e243448201130a200413443bd8ec618843ae859f077a38f43ba8dde8f17019c35bc4d72255121e3ae875f1bf2382c6ed83890b3e121a354c37923dd17a632c9128878b012c03942638d4a338a11cc6891d11069604187650ec21d7c8a6827283171efc05f4067a4c21d7c03380c9019e07340c58dcd1b9e371403e805f057e06949328dd72456060c13984cb1b86358413c803f0946022406d8dc0834b371415f805f1b9e01f40e680d1019e03243af86cd0cb2130c0d2818304ee35840fe8262834b373c26180cf01a21b3432c8dc5039a06940748dc0834b0afc02f91288317019c0e680790316386c02f91e1034a378c52e91d704724a3c730865b04c7037c40e423980ce062c70d8e5b034a297434482390e0e07bc40d91d71bc6478402f800d1a8e01e40e680d1018603243b1870f0ec2099c05f87bb11ce200c132827904c6011c05584b50cd60fc423b845684c7396c3b287630ec235d425d81c7094606ac51f423983d61e2a0d2c18b1cb600346a380670186033c06487630dfe1c3c3b0875f1cc2069412a922b030609dc9478e030ca212ec01084a300e62b1c23b86411cb106960c58e5b0986019c06780d10d9a196470d91e100be01e40e6801904ce20720c5c067019e0324389870f0e0e0f146f1818b1c3a39e435483671b6e0cf40d2866b1cee196c3c98238834b387402f8e7900f207343af838904062e845ce86b70d6609143fe88a1093647b20c5c75f00ce033c064818b04ee00bc13982790eca1d8c0c181c72456095438987070d520d9c1e28079039a034437f870f0ec2069425d86e50cd6194422b84790ea6098c3ca85e910ba0cf45f292908bd31d943b181c7077e20bc8fb8a6884c71d843728d7f1d1a128c638418b80ce062c38987070d520d9c1e28de304c5120602f914884c7098c38787070ec21d7c3e986e50cd617a41c4878f0e1e1c1c33587610dca1d8c3af8e271b7a3a3419e8b9b09022e7c25a867508ee2e520c5c18b0d53019c0f583c50eca1aa43e043bd8b3e0ef23e0c7630c4200343ae8d570c0a354469a87758ef2185466e43c580f2019c0e680d1019e032436686c90cb21b3c1e28e1d1cee017c15f87751b6e03ec19e87930406459412247938ebe2f6c71a4775839a03440f58de9093639cc3ba80bf0f722394434919108be118c2368e651ce20fc42a28454878b019c06880cf0d9203243af8bdb0e261c1c1e2836700ce01e40e680c3019200343b1876100321f743e985e907121f046d68d3b1bba017407d8047098603a405f87bb11ce1f6c0c381a70f2602a23e0c0cf01a21b34061800d0ec61d743e0833d066a34c46d9804700e605b44b0c44b24051f06101805f019e03443668659039a1d8c3ae87610ebe12045ce8b99048a12d424287fd00a622843e080bf04b211dc82745e9818600343b1875d1a7a377c7088daf008e130c07485e90a66180403988078b2a18923e9c7650ec6))))) (q (q (q (ReplayFast.packedGroup 6 0x231c44f488d918e223241ac8c710691fb646387ec8f1b239c3c6485391ce214a37dc8d70df5233e46a86fa8f23233c37d401b8f22006a3c6c78d00351e263c4801a80c7038402d806291e70e240ec82bb0785217602f8d7c909703ec02e915a830f073c0c348478e6e4332417c3a9217d206e1d490b8901f020c84948058106422a401c08321191d6638e87588523020c1484497810a125a057c07f015d02ae03f80aa8ca31c7c328432d8e460cb2197c723065d1266042849884ef020c13b426f810609ba138c08304e109ce041827284eb020c13a439f8ebe0e7a295c7210a5516f63ae85bc8b7f1d742df45c18eba17022ddc75d0b7502a603f80a8814f01fc05340ad80fe02b2327c71f0c9d195e38f86568ca71c7c32946558e3e1952298c7210a6114b6390852c8a531c84294452f8e4214ba195c72306550cc6391833086531c8c19447558e3a1d523abc71d0ead0e963af83a487431d7c1d0439d8ebe0e72400c081206d067e040819e833b02040ce41a38102068a2e1c75d0b8504f623f813c817f020c05f47fd801a45c23fcc73721491f76391906c8fb70fe483247d98096413a3e9c00d1aad1f460068d508f9300346a747c1801a35323dfc00d1a951ef60068d448f7700346a047b9801a34f23cbc00d1a751e560068d388f27003469a478f801a34c23bbc00d1a5d1dd60068d2c8ea7003469946b5801a351a2f4c00d1aa90a7e14f877280c748a4031418780f203e40d481868b03209c26ec8cd101d070e1d882a48383070c3b881c0893b160439c8752890f121c0d581a91d89121e77881ad1e6d121634f84b488831e1c0fc4263a2f608e6450884a83070afc02f81d9100a060c88641a1867244920c1c7f911b2211a09ec0190e261c1c09e910b093904f68f4801908820b243af83d701a2068488d82eb0d9208e412b875d04c60064164875f08820f5c06881a122360bac36482570eca1d8c0c181c703d20f74241813d04722f8c3ca84851b8a369c19c8dca890b06043ba42398e1e1c1c33541a1a3d20064164875f08820f5c0f681e9039a03241ee90f10472121c02381a1090a49942f480728343006422083dd05921d7c1eb80c9039a07a411c8487008e07b487887650ec61d74383871100e613740e281690aa617a412b879703421a247088e2d1c6e0ce429a8bb88bd3011c00c82c90ebe0f5c06880c921e21d8c3b086c908ee0bac3bb44dd87ba0b243af83d7019207340f4823901a243c43ae8c0905d61b2412b87970d1238447168339152912163c981cd01a201f4242859f1bde388471c81a10572080c36686590d69121e00c82c90ebe11041eb81e90f2607b40e680d1090e37146e08dd31b8e49946b082b9220a1b3406d85e8890f11043b287630032071c24383dd05921d7c1eb80c9039a07a411c81ed01a21d743dc868922261b2431082eb09ba28b412d8a1c89bb1c1c3888a690f1e13740b485528f731eec6ef478f9bde06ac6bc44dd8eba2fbc12d8b43167a178459b448780320b243af83d703da07a41ee87630ec2120c6b9859f1bde38847298d79067206ac25d8a26847300346988d451a760ce411c44418eca1d8c37f87130e0e13741b1878f0882060c0e3815b027a29a40b18757090e1dd43ae8a530efa29423bac483141911063c787070e2613741b184410eea1d943b181c702b629a4530877d14be058c862444181e21c1c38983630eca1d8c220913d1811110600c81e9059203c403f80d5008e1c4c387829900e6085c0a3844100611dd600c87070e2613741b181e9231a1d943b181c70f1e1c1c38984dd06c61d843ba8dc11ba6358425d86210c2a128c3de8a3c8eeb1d943b18019038e1e3c16487070e2613741b1875d0f721dd43df8dee8eeb1d943b181c70eba1dd43dfc59f11fa1ef60ad8a688eeb033471c81a10eea35e23dcc0190f1e03c4383871309ba0d8c0f482c901aa1ee43de8dde8f7300643c787070e2613741b181e90f721efa131c9cd0d4e098a3dfc0190e0e1c4c26e836303d20b243c780f101aa1d943b181c70f761ef634484d722251eee3b1875d0ec235b40d584bb094628ea3dcc2c901e238cc03e859f1c4238e46bc805f057206ac06d91468f1f006416487070e2613741b181e9001a1d943b1875d1a6634d43c780830306446c0e38d2d0f720bac17481ab01aa286c5088a170c0a1a9c26c8d568f1f006416487070e2613741b181e906661e3c8b5800d0c0a00346a887c91a691ee60068d351a661d943b18761038e34b40d584bb094628fa3c7c00d1a7a34cc69a81cf0eca1d8c11c868900fe03346ab81c71a5a1dd636481ab05d623dc47944dd87ba0062243ca610efa297a1dec7af04cf23943ec4239801a34ec69e82b90d120ef46ab413d8ec61d8425d40198eca00641f1406781ee04f200cc01900ce396c9178e2f23d21a2435b8a5c80cf1d941f0806700320de48ff802b21b6079c383910b0e2247a4133816d0aa607343af80810eba068c3b18621047237a46db8e711ce6184429a8bbb17e20efc6614239834e48bc88586b709ba1e5c02e8239098601f4074914484cf0064917800d1a9a34f435b86891aad08e66ef86891be9068611c8e38817f1d7c908401980ce068472d800d1a8e02043b287630eba1d7c243807d1bca05ec8f581d11c36442c3c991e9003238bc3448a5d0596) (q (ReplayFast.packedGroup 6 0x1fc040815d038142fe01280c9217e056403f80810382057449a90c58e721d5a85fc07f0102057c0e04f2b875e0f824c7c77d131d3b8679581af1dc142e60d481ab1d81424e39c85850ead4236166820d0499422e8918942a0ff0b1c874507980a602aa561cad31586102455950778426085438d506d80f60ac48f6506781f639c270dc4991816172470d506580fa132403a5063857e07848c9505b8c1e17ba82ac0ef051a02aa826c1e50732067281bc4d708b54016162828b040e09ba79bc77d0f063482778c7830efa31426dec5071b793a3631586469d13128c2508ec2927f1a2449f4e87806a128c0494e838cce094a50bc043142d39e604182cf01a939de07b80fb1d6539ce3c687a49ce301749444e6f80b200c2732c6371cc71cfc38d4e6181a6031c126802100e5397e0f1810502b1397629e8e5b89aa116a705c4cf1c1539660e891790285394e17f83b7065539361cc88029c970b1c1784e478e760ddc3ab4e4381de02aa71fc25b0d4e401271ec3c9060e0e7271dc5d7014a072a71cca89151619e45424e3785920f5a71ac383065538ce2e686249c5f18a43224e2d89ea155c28d4e2b824e0caa713c12f06fe0caa712c5cd0ee538862e685289c3b1cec3aa4e1b8a0e16f270ac0ff0339384628090d29c1f14042944e0b87f2115a703c6950dd910fe31a82210ca110d621a8023087d380e02984ab1bf30fcc21b4df590560c626f9c7170ca937be2f9861c9bd3171c280852a9bcb0c041d14de390ee22a432186f50a3116a62f385a89bc314042974ddf86fe0cc26eec74106c1376e2138dd789fe14b26eac8bf0d210fd638a86510c9e01641fa84369ba713fc2954dcf875e1dca6e6c3af0655372e45c880a9b9310b432a4dc7a176479a6e2c741029e0d826e1c5cb1b7937063a0814f0af2154a6dec1970b7936e631a80309b6f18d431980309b6b14042dd42ed85ca0bb26d9c3ab0ee536c62c5861c9b5f04a42954dad89ba20f26d5c113036536a640982869b4f0bac1f14da582d607126cfc2eb0dd1366e17b838e9b2b081c1384d9180fa01ec6c6c62b0d21360627b85a69aff0b3c1cc91d49afb01f426580749af3007c1164d778b9217026bac3f1250135ce02980a89ae31ec460583f320a535ae01e805d01b635ac0338d6da22e1eba6b5c1af012135a6391871f0465359601d80e308d601926b0c5d1039535762e285cf033e007c0544d57808e02a26aac5fd0a0e16ea6a8c1e3020a0672400c5b51001353e06380c50d9135362ca8622975302445d481f29a97042c180819c9a8f141c2e285f30b75351611783b7045e08c4181832a96370fc42a68b1a9a83037c02084a701291d3e236874f0d0924fe13d8201127d34f601681010206117469dc65f0cca1c6a69cc63b0e3534d63b786e49a6717543b943fd87fa0fec38d4d31876e0ca2697c5cf09691fd63fa823e943b28741c54d2d87ee10da672c8950b41338e26e828299c30bfc1944c7d87660f82638c4d508b930262628074980707a406a4bfd87be1dca5fcc03508ca129c0328bf7a442024a5f8c54d0c112fbe88b913297cb16740c64be3879a03525f0c03f04fe2f6e8aa809097a307b45cb4bcf8aea13fc8694bcd81fa05625e0c059086d2ee632c8456975b07cc0498ba9a3421fa25d0c3f708752e7e01a81ab00c52e7619c884a97370d641a8871a97330acc32d86d30d752e5e16b905a972b1f1c3d94b37a24e090a591c46f0c3201ac8c581f29637135422a436d86da2172574c2f707152a56253809294ef174c2954a75806a05f2534c61903e5297609f91270489294e326877294a30fc421b4a3f805e10e251ec46f00d528ee38e8772945b184429a81f31457482c09f4a278566196c3699079047d287642086fa942f145c08b4a11a10208b2506c3f108b9273613c80aa930f14cc32c845c930b4604032497f89ae0fc422b49638f2220821b6c7fb106a0db24b0c2d7054f135c06a42a3854e1dbc151493f856235c413248878a6e221c46748fda452019247bd18100d523b61f8843a85b71eac3cc82da87ef0fdc1fa871a853f0a8414f48e782fa448c4254365905a20821aec35d0e1a0d92044c0770111207602f881c91cb017c87948df83a2440a46cd0670aa5235e095904c91ab039492b48d3898a4642466c2b505c1123e03e848e91971d7c83f406783a2019a464c1d124d1212603b88488c0b003430248c780aa29da45ac75d20c51d6e38e875a80d3016c034406580b6019211ec05f0479025603b809484cb01ec132418980f206220c6c0790319024603b8090891701f4245424180be0902122c05f048908fe02f823e8487017c121414580ba051209fc05d027d050602e8140828701740a1448980fa1222246c07d0919024e03b809284d301ec134449d8e3a1272455c8df11a5221646f8884914b237c455401b91b2006a445c8d91169216e46c888a9067236441947c791b21f1a03ac8e500e91e264728788909f239442d4841909e2102415c84f1055204e42788128fcb213c3f24899914a2262443c8a5110d21f6452887c90cb229443247e3914a1f8a45fc8cd117d22ce46688b290c7233443148ad919a22b23c8c8ed0f2122e647688b8909b213446548a3909a228a447c84d111d21ce426887290b3213442c48a19142232245bc8a1116d1fce45087f2913f) (ReplayFast.packedGroup 6 0x179c4fa4953810602047cb8f8d066a3e624a6c36512a6253412d80850102256c4e34953936a1714042808112a525364b381650196032404183d7120b3f6c7b183391ff523e649d890111ea23e41b280cd01960324041894d120a269c48d89f907ae28043648e3f13e5269e4d3808f1372096c4f949b982ca032c064807f01063c14768833707ae3c1a4d4c3af065124ee47c89e306ca424c49d496f9f9a3d7419c8fc2927724ec4dc8781137d24ee4b7893a92eb073c5cf496f87660d9406580c907ae0f824b4c7370ea924ee29988f506ca059406680cb0192009c040893b0c0625bc39b825307ae25a44b88975077e26d40c0890892eb40547b583391fdd25c67d28f5306723e424b7c3650ea925a64b489c30bce279a4b4c5dd0bc227424b3c0cb004e092a49dc3650a661d5406680c9010a020438586090b8523d647a896f0f0225d247ac8f912e60d944b3896b120223d44b4893a92d715f4862496992ea06042ce80cd0192020c04089690c16179c7d0825b12e1259e1b28085010225ac4adc5c512a71704385891f8b2e1d5a47cc8f921a5246e2e78d8291f3059488983651db61e144b391091efe1df479287212212246c47c85cd13cd23e688488f90ee5246e3c18f251236272c0c0891f04b627ba48fcf41010602047cb874d0b163e7a48dc697123523e61d788f90efa1e0c03f808113de360c4d4808f1e663c2c76f48f98f06020c040825b123e254c1b58f97030223e46c189ca92a7256c6c1895292cf3b6c8848f7f06ca032c0648025003a0f5c1f083af0272259a48dc91b1d9e43e412d891e9d9f032c03f80270102023c1258ece9c7f0efc71f491f810a01fc041808f1e12120c48f4ecf9dbe3b3c19c8ed89e6706044e84f31881a3ca64678f2790fa1462776c87d119d3ba634a87729dc3175c25d4edd8b06154a515cf331e5206ac75f49fd945607e21b2c385126a0d944fe8edb8efa253a6c1c697222927f63c1895913f926762c38528931f19144b2c8ad104d25661d8807f01060bac85c490f85ea0c6a1b2c385126a0d944c74901876643ca478c5cd0ae6374a1eccf2f03563ada1b2c385126a01fc041808122120f641b288f11dd2441479285d3123e246c0c0808f1db50f7e3be893886cb0f640b28385126a442406580270496096c48083dd12e2240c1ef8365220a17344ac436580fe02041b28ee092030f643b880cb01923c9a1efd0f90b8a25621ecc165070a24d488482792226009c798896507b2231c774890087b33d041ec83df12ca360c34a890f217e23c2487c37f121d259612d895891f323e40c0899c87bf0f7c12d892a87bf0f640658027049609e4060808500fe020c0408edb1ea23e347ce8eed1f120a047ca83dd05e2360c7cc8697067a128c4b243d980fe020c04083df1e6a0f647a7807f010209fc13d8edc87b30f644788181224a44a47744f35875e0f641ef88f104f20074013822d1e6a060485f912522530e247705125a20a3c9448f490f921e086c4925115810a01fc25d510d8c561912798c385126a44248868f7f12cf3ba412d89669e4f0f5c1f14967819603241eb89671dc13ba60418f271dd206ac0d68f309dd33c9c03f80831d7606a477450bf80fe020c77b81ab1f5d360e04280810ee61c0c85f85c111e2247c03f80810302357c6c181af1b7d444e06580c9010a0f5c00c510da20a3c9406680c90c4a18842b9860aa1f343e44815109876643cc87f4f25810a02042e38f24a20b009400e837f0271440e28d910186363e2e415887e9e9f3b6c1408f949e6b01fc04180811dae3e2413e8f8a9e4b14042e04f1f876601fc04081c69ddb007401391ba86cb3c9419e8f1f1e9e06bc7674165819603241b281651dda0f5c01280c902b23cd484989349ef3176c2d149e393c61e045004f35870a24140ae8ee09e4b01fc0408f791e4a06bc76c4eed82ca245401280c902b23bb42c28f349ddb2454064802502b2059477650cd9ad20aaa85cc69905513dee45f883c9ddb3bb479ac973077e2802776c38521891506456864282cb3bb448a836502ca42e486683bb1e6a150486983bf129e3c9c12d89668a8303240128159010a02040c085409e4f01fc04180811db63dec0d78f269ddb0594880878313fb1df44fe496792e20efc4fa4541936a259c77685070a82170a4dac9d1077e25aa4b3c0851a8e171c4b383bf13ce15944da50cda19a23d285cc36521723dfa880c7710eda01fc04182eb055142e60b280c901960f5c85c50fb8196030417850f98302271a85ccee11e6b1dc48f949d986fe0f824acc78513b1059601280c9220605642bf836512022454064910302be05944ac80cb07ae3cd27a0c7850f06277a79ac18122020f841d78f0ba1f2244a4acc0250192440c0ac857f12b243ea776c07f01060e2478581ad1e813b8603f8ee121723cd40d68eec9dc301fc0408ee0a207189487f4f7f8efa2422770cee11efd440603f80811efa3b7c0d78f28a1ff1e1449050fd8fb20f9a6e7c7231b9d43ee3c289c2a1f30dac48750cd877e2422480c785120142fe012801d0e461c8409c4959810a020428385c086cb433463e90bf122a04ec03f808107760ecc87981c10222049c1b2878512dd0d961b2878512b10d9639482f906d60c6c1b2834092cf259c2b2896ea1e701fc04085d1038d434e3be8974a19b))) (q (ReplayFast.packedGroup 6 0x12a44e28403081a10244d789970a02268a4a5c4d501a9162648688a51232176c4dd890b0b11248e26c82d101a9242e34a807700f6248c4858dcb1173248c10d890a8b1322942ed89bb093e1db44a586a100fa01dc03d89c913ee162443088671172204c34882870c4e18bc10c89270e6e42943298da989aa14f46ba4589939227dc03e8077095216244fd862513b927ee3c089fa8b1316244d884070b3226622c4c58d0b12266426f89dc93931df44fd49bb8eda01e403e80770d3a1a644f58d911182219444c84a90b4a100c2068409139226c44cc85010a52161c2c689dd0f0a27da4a3c9ed0d32251a4c1c07d137640c44e2493d80ee01ec4c1893d134b086c14349a38b1e14a230ec5870c3925060cb914492331dfc49b48a5914a1a6c48c48a5924601dc03d88a5134a250434b89ed1296364410d8da9118525064d2807700f6250410d89a31b970a1c6e58d90934b1a6434f89a4914b2294485869f1231229603b807b04360a1c406880b104a22e46c888a50dee18a418c89270f060da44b489f0914b01ec03b821b050e202c45c8d91101a229441286450cda19e449389f10e6e1d541b4831905ea3d3c4885183860e0d7a8bec5750a5145e61d4839ca2eb0b1c12841198a2e04628b8c02b003e08ca8b5c205049d2f365e68178a2cf134c16886c6939b21b436c82b709d6127c4e682dea2cb1364813c1ed0c0d26f610189bca03f015409c5003a03e409c3449002a2c7103474651618b9a14aa8afc7310e4e1cb469151518cf645428adc3a30516232a8a9cab922a319fc580514d881a102c55845b5821a16d25cbc0ed172d452689381429aaf03b46ab5147840e08c28a2c5010b79450e0f38e148113037c2638088a27b18e4018513b87d612842444be1817202cc0d58be0a2730f5c1d383a2900b08344025135869235fa7d2c04508c619042094df389a216dc3034a05876a37ca1c1c3830ea9280e5018a1504362812362c5d107723e92361c6c301a61b12899c2c7049944ae02980a6a253008c22a51258bae072a889c5d30a5d442627b8518a20b0f743765029807a40a2881c1ff1ca543e60e5819e872316dc0cf429187220a42879c22d0ca940962e4819e90134864404906c97b7036c5ed501d893e10da800d025203a1a2480050d39bd210da866c3ad038942fe2e484baa0cf06bc83350b980f6080c3c6506781b6024a81fc74106cd0ef602183bca05306bc5d64b95807a036c5ca50178c9e405638a852e9d330acc15c8e989ff70ccc0a14ff3850202527f8c5eb11461f5a3cdc79b09d93fbe1d6819e9fbb21fc415831e830b038c15980751ce21e8c0c24fdb840620727e6c9650c913f0e15c91989f4b1a643b94fa1a36208fa7cfc1d103f137f66fe87b89f3b04f43e04f998c6219427cbc2bf22413e56411831e9f27174c6e94f918d3e41ca5cac1af17293e3688b89429f13075c8334f7f843619225cac093172a045a7b6c6950c9d3dae01d80650826214c3d24f6389ea43227aec3b11ea70bac1f34f518b92373a7a7c73b1e830dec3aa4f358d3a1dca4b1c96306313cce42984109e171cec3ab4e3b877238ea784c3a90ee53c1e2e587729e0b3e2c8f34edb85d608b26f9c69d044e37cc1944ed98ed64332768c02104953b3e3a083fc9ca70acc40e4e3f84ee09c418389f387560e7a1dec0df03b606b42cf8a95077a27ca71ec1ff058208fa6fcc4e9130b26144364df5a0d6115a6f1c4d708ad0a3e106828f1009360e06380c50d992e7e1f9849693eb074c8a249f381f206b40c445b58b6a43624f7d0d10495279e1d6903e93c7167c0c649d183ae03ec0a249cb88021c6a4e3c0c107e6015c01849c38b6e31ea4dec2b9048926e6084854902b126d60768072934f1c6c26984010931262e45f889693130e9c71e498188fe1a3231fc82110561e44471863f0ea125c6126802701a9259e3af83a70ee5256e27f89538e821c6a4a7c40b129b18ac32146f18de21bcc88149498ba218824a2c3751ca524e62058de292631dbc3b6892b838e071402780aa925318c4327492590ca22ba490c6510c9e01646fc491d883610ac018491380a602ba19bc8f911ea0d940b280cd0196032448e891312520f5c3668939066e0efc356901706723db219bc0cb11f20cdc013824b01920f5c04180811fba3e4c1c48ff0923b256449849179fb23f943448fec8eb724c43c18934866f23d44ac8365124a0cdc3aa89310eb624d219bc8f512b224c449283370eb719cc4944337924a032c47c836502ca03340648935122624a439c8675123a0f5c3668939122e0efc356875b1eda0cdc490492591f223d44ac83b106ca032c06489450e6e0f5c4988935019a032c33c8913124a24e448283bf12561b2478586a7202d251647a895912621e0c1b28755126924ee3158645122b37d445849098b324142482c07f01061a7411382aa920716443ab48f991ea25644c48783131623e43c389808feb1fd403248f591ea245219bc0cd019214cc2f0860920520cdc81248f98b2e0d9482848f586ca23d449d88f912ce240c2cb87571292059406680cb01921cdc4a286cd07ae253c35983bf1eda405c19c8ff292070d944b3890102ca032c0648083129a240c12d83d712120efc482494d86ca259c4b58165019a032c0648081129a16740c083d70c1625c44a9825b137a) (q (ReplayFast.packedGroup 6 0xe72954c6991b3d4a9e457894c9e4f102c4a788af9e4e22ba952c7710ba2067c1d15293881a4a4a951c4f5196d184e3098fd0a5434474746529f8f0a33e24f3c75f13cd289626f8b649447288c512529d98a64a6e3c08c3ca5331df490fc78515f548466e59210a3fb47f43be921ea4ef49dc63c52978efa2a32905d23924154a5612a8d8c92130e144845101a202147a949c11324523a32911d223115d4a46183898907921cec1bd880506bd49de93b869710154a3e01091fea51b1cdc944c3850ea94a1e5b5877d16d14a1617a87330f2136e632b8651086236e2941c2f506314a0638f8966a47348e43765249a4921bb293fc717119549ee39f8362a4f316e438d5219a496486293bc80b092602142e489670e0616f40cc9269a12e2672492c4a9124a191a933c2d90dd5499648a916294471df451149cb87fe272a931c2191f31498638e8966a4b7134c3724401805e008c20052598c5e1acc3465257811e12a26e5c7851b9549563818772850f086c0478286a4a31df4655524b8f0a37ca634cc690f023202923c82b0639490e6368781190d490668c878119ed48de5b5878116cd48d61d3830707920e7a919c21b22c5100620083f321e548c602880a8a457259418e5229915e22c4415887d063a1be428e522390fa147a6fccdf90f021e14658521f8f02341290cca670f022962908cb930f022e1a906c40d2109202e1fc880aa417134c3664a4b8ab6292a903c3b11b4d36ce3af8db2a377031406391baa40719dc57e4cb58bc232d2900c6790cf6312a8fbc5690ac232f2855d0ab071d47d68fa877f0efa32b28faccaf0f0632c264fd1f50efe1e0464f51f5995e1e1c65151f3a3ba47ae8ef877f23c31df468451dfa3ba342c3c18d0ca3bb1e043c387851a553f167e291db8f021e1c69351d7a3ae2e165c2877f1711475e3c08787172146263179188a3a3008c11951cd8a1200c28e3c5cf0c414636317872b2319471643e88aea37f10041f9864e9d070b1474151bd842a081c32851bb84ee00bc60551b9884a24a28dac361235f078c082819ea3532374411887706361be428d4cfd8d4e1acc67e4c1d8abe15a460e51a38c2a1e6a8cfc50b0e3542a627b8d81215214623c5c0eb0f15466637e87729bab375444b519785d61bb28cac4d30dd146465e68176a31f0ba415650bb9b3642ec8ec518da0b61a4e31786b30d25462645588bd0d21461e0898e2ca30b102c84351798c561e9a89dc431217308a432a506794c6044c6565063a0c61dfc3be8d24a0c7476c694505b915622f2814c77d0f062e42715ce2b0efe1e0c5c9500999f21df467b4ff398021df45ff4fdd99f21dfc67a4fc78e3a41ca7e2cd070efe340a72cc05d1cb13ebe2b18565146d3bee0b9847b02dd3bde7ee851e9db32dc43be8b6e9d070b443734e4b841a0b3413b4a658efa2992715cb910efa2e3a713c0ff027130b62b185650aae30b2524ca490efa291a6f8cdf10c2a3a126fccca10efa328a6f9c77d14b537b65c38dcb8efa2e225d4cba91b7b183c30c8dec9abb1be418d4d3d85a21b225fcc7250e522d6a5d4cdeb0c2a39ea5cbc5630aca2d8a591c0e51bf12a5606d8ba8945b075451649fb81ca2c8a08cc043023127de2698e1a93e3036c81449ed8ece3b624f5c0eb11a127a602f906293c703840f949dd898a416a4e2c4d71a7926ee03f8b96936b00fc7f949b180be42e24d7c1db13c5256e390895a935b037c54a49a38ba235722d4c4f90b51267634b86ec9333037c5fc48d381d2234a466c0e71199265e2e6899c9023172c40849418b8e25024c1c4c32275251e0f38df2928b079c1c8493d876e38aa48cc03d20cd240e1c28902921b03c4725490b875e389a482c2d51d0523062e58dbc80cf0174033484981b2212245ac00d116922e63ae875f034600b489b80d11816079400c48a5860245e22dac1e70b690a46167829090cf0ed44824865824e2512400c047136918761c290928b13079c4004295923224bc14a858900ee01f434c8695121a18741178efa8c3b1a5434c88b88b1324644978865052a01dc03d890d1232162430e8695045e22e477b4865921a24642c4861d10ca0b4416286ea90cb229424f8271005e202e2678498852b243448c85890eda202c31082950b1b27ec4ee42958b1a0a54485858c9023065c2df4295914a1db43b3876100fa01dc03d869d0d320a7c14a89eb1f8a3644460886509521904804480b921a24642c4858d114a127c3b68867018e1ec424c8621005e008c1f983ff0b7a202c4d180af036e14bc497890d114a127c0578695046a2042405c8a50d32202a433c8a5093e1db430e9079015a02ac010802300a22714824849901a609c44978811914a1db403d8695102222e47e386211f5e18544ea840d1359204603c807d00ee01ec2548f9b10c2219c0cb88371026272449e461d8b1a229403e80770d3a1a644f58d9111822194254840d081226c44cc861d1017277430989ba8b1b22943b6807d00ee01ec4f689470d2a27a410d82871016204485388650952100c2068409135e265c30e89d70b1a14a427f8501130516362c6878513e1272603c807b1b352716011804f1bc2412230ec76d0c39268e06280c704e200bc24c458992322434452876d00f201f403b807b0bb616244f689470d2a27a410d82871016204485388650b4a) (ReplayFast.packedGroup 6 0x22fc94a83a2a5930ff422e4b97881a442418dd1c50c910486090831b03770c04186419399ba1df49644121832604845688b97032e05ec484929103264b5c38f83ad070a18741f383e11cbe0b24973869512ce06ec97e8754a5cf0e147e28a1125ce13dc44a887905e203c40b781770222155428d4b9792124b5c09083ad172d45a68b48552972f2e5c944c70d25114b9e50892e725e61dfc6354a1199ba1dfc66c419383264b5c18d871f075a4a4448492fb0d2a259c50881bb0c3a4bfa91bcbb109be2e9a512c781144a48da97fd2fb0d2a397c1c2875507ce4bf60b787090fb2194297dc7870f02321426f8c5090c3193c02c822c8a7f1d7c29f41938f0e1e143c092d7218234ac0c98860a13b031c30449318c12031c498493d8a12410a186c37f1279064e1d6830125c604c484e8695061a3db40c98650a45b13443d84193832648b2977c5090e354bb623f8403096904c6098822b065d2e5e5cb92bf1196008401784370ca549fe215865294232e5c34a927f14221942680c6a51a014b9e63792f319b90c6e18d91f30b960eb43af8132a3bb134424c508782220712399c407210d0c6e908831b25921a463be84a98f0a337218dd2d70d220c6c254430d8d2a4bb493f830d061e2472254c121075a37e48fe924309ee120c57c878123ba280434a92ef17b20bd425484030856106c97390f3074605ec30b90a889531a5495992fb0e66348a18dc7850efa048496b8691075a37e48fe91df169631bc27b869509064bbc5e582f50e520dac97d8403063612a42ad862f1986112c68052fba4fe193c0bd8627214640e2977c3ad07924bbc4c452f98d7e425a97bc2071dd1498e3188652a4b30de46e24d118d2a3e624a0c6950cad1a4690892d70d2221863c0878525d51a4697b92d725ea04849318bc916c2336c68282f5128112a63c888ab1042218445e8319095209fc348494198da120c61e8407075a3434397877f1a121a5497c855d12824acc7cc873d00b20fd4688822c928333fc4a09258a5f31a542418519215221ec0bd88bf24b24acc7cc8a1180b22842931c77d24c6337218dc3ad221242a443d887f02f6218c4158b9709520c6c18c8087022208640e4876d0ca1498e27b877d23fa2f2c61f91e123be0bd4394836b0ace442434a887510fe1e44415862f0632498c68052f7824237e297ac37925e940fe0a7903ea5eb0f241d683e0a5e713dc81c52f1804200bc21b52efa37a3ba41f152ed972e232c3284e638e3e18c473151e198de101c61f509d8c6a18cc8f04ca1883e19525cbc7170c6a4afa5b0ccdb09ee32825afcb5f16c62e1c2b18b6e96bf2d845cb856916bd2d865b0856716d930b6064909c983b49dc529c4d10c1115765298c2d183a1572973d1bd23c109b610b826d01a9294e97692e714a54bb66448ca10ac2307a973c55b0ace30a2971c081004e4afa529cc3d0ab233022aecc8f0aba308a090ca5321821d7c1d685d514a64b9c09091d694a74b8c2ea83ad0e3e1d7c9768301026a294c19752e38baa0eb49718301026a14bc82f832f0a06141482152e382421754971875f075a4b9c8eb4b7396e62dfc2ee8b7696e717842ef8b72a5c7048497192ef026a38aa977c5d5075a14bc82f87190a0614149769043065d4bb60908e2b25c7175438f869512cd4aee1cf83a1010643ca8f0c3ad21e600c40c992bea1e70c341878030a0bf020403f81c8a0b7072c0768170a05b034c06382f09dd30b1413849418c5e416a407c7270e522eea29fc39d101e1c6a099c71f1dd1048618985d5075a04842808f251282065c2e084d1213a18246fa92e30a5214bc29f81331a224afc38b902d23be0c4c09085010baa065c2e0894109a237d42978133075a3c9484e86090a5214fc68892bf0e2e40b4971877f0f024782816c69521e537d621689df87e61262090c5d5075a1c7c3af89df024237d477491de9beb277c09085d5075a1c7c3af877f0f021df43b986951a11048630085d525c610cc210860109fe175482f85770a560484688803120d603243034d118e3e1d7c18686350e35277e95d85d5075a1c7c3af87730d2a3f144ef92d523bd277e38f83ad0ebe17543b9869525ae1dfc3c0877d19b2277c6848c6b2522120c5e3872f1a22109c6fa8c3b197e179c27c902d0b4211b462052eb990e137c6294d118baa3442974c12903954b9e34a8a3aa5cb0f241bc91829beb10cc21384210baa1c7c3af84ff0aee374c0908df50e7200c4186871a9beb18d43188df4a4ff193c93f8656a5c713fc2bb8528a5c319ac96fc4d708a9427606781ed21394aee2ea92d720920ffc1f992baa3731a6c8dc52d78e3e1a6c4f34d118b224b5a624c3f32091310629b8885112919fe62486790cfe3102624cd110cfa312296ec7250e522f4a48ac6f312294b6e02780a6a5b31d148fe52d7825214c296ac59125a70e1482852d18d3236ca967c55f0ad230aa65ac5df19694b3610d8a70a5970b1c37352c999b61e0467752c78e7e18e438d52c5809e03bc05352c38bce177c66052c1900a0e7295fc3a3073e0b3c1384a9986d62a6295ec7210d2e174c4b352bb825214ba6d8c5cd1b614ae62f38cbaa56f158465d52b58b1e314a959c69512514ac639e871aa4b3343492c8cfea55f163c2954d9f8d2a1b92200c6950f6241242698d9f08014ab613892ab879a)))) (q (q (ReplayFast.packedGroup 6 0x315244bcc2d170a323c6548c570c5631a40bd8197192e1e842419039112a225c45f8d8d04aa26245da9313061a2dba634c1210ba20eb462ad2bf074643340e3802120aa49341f348af89ea086c4574c2d875a4b8c09085d1170a204462a86970c42063c30584d10976048434b809b8ba218840c7809b20b9063e1d6818f185931568318bc518aa1e84634877f199d31a631581210ba20eb439685e723ea1dfc5a8830d1c56086c6308bd5131248d41e4825502f60f8c2d182d919c6225a630d31305ea225446785a310fa05ec843851a98ab2044622c77f19d52f1e2ca847c978b04842e88cd3196234ac27a8b83100e314a5dfc36906512ef6396872f17792eee34b905924ee13446b84bb38be221aa5c2d0b102412e0e205867b254d2db62c9862496af031c3054811875a065c1cf83cb079a0eb49718121032e424406a84930bea20424c5c40b18311e8627b84f9191d09b64c59038824309b40908b6d0f424022529c77d19f1203e04381ca84db1e848fe8b57170a17543158b6d04da0c1c17987190f422e0c3be91eb16962f2c95e821b06d631bc5d58403081214a461f857514a6203a5d5d31d06312e165c18b5716da09b4183870505e61e843be8df923be2d2c5e5893104360dac9328c6e970709b418087a124212e0610d922b1d192d9e84b83e684db09b43d091fc84db09b485e8b570efa18ac5b6826d17022e0c5b38b4a97071e844c4923504aa05ec8f58cc303264af427c8c6f0906375481c4b679706086c5ab862b16da09b45c087a1101f203c3be8cc303262f2c27c8962922b245432246378c6e44f2508c697084612d2136c7a104da47f2477c37907c109b65ab8b8316da1e841d6862b11de09b43be8df903261d1c5a58b8509ee086c4b18a11179509b64778b5716da09b43be8b8491df18ac5ab8b8316da1e841d68bab0efa37e48f5819311de24c427b8b6717962c5e3948b16975718ac5ab8b8316da1e840cb826d246a294c40784f30efa37e458b8bca970b328c2ad8cc297072e0c3be8b84970309b45c04b8596da0c345c4441d883a14ba5c1cb6d0f420c345c34a1187921d04508426d875a4b8c0cb88cb257e0e8c402826c970314045294b6d8f0a2d5e3d08b5715f12d9e1e48b6684db0eb40cb83a3042a00bc1cf83cd0b96230428385fd0b8209b4867849896cf1bf45084b578f421e0458a4b458d2e12fa284c5091cc92cf690284e8963b10348b191c5221120261588808962f0bd41b587911e5218fc46d83190c821d42512c66f15e5258e17a836b12c528461bc92c092631a5c4f347a18c3a4c2c3d0929102420eb43af8a1119e62f1465d8cf91fba326c27a931118ce43045c0893119aa120c2f385a1112a4c4c317928d19e128463d08121075a1d7c3c087871a2e4c4463b84df121231123d0d30b0c3a1e82406cf8b0a391e8651292910242203486092330c022e143d08c69168a327465e8b8319ae103410d85e7121210d41178fd08f434a44512880d218248cc5c28b3d14222eac58e8b5717762ecc241840d0436179c27c87a11d1928469488a25101a43049198b3d0c562e143008a1124ee04843978909045e2c5c17a92cd16ce13dc98c92a096cf315464484831fa92c5e21a8b1716ce2db498d8fce967b18ac59e8cb319262efc5bc8c610e6a13d49874b859986341c66e8b89194613e46804a11970a3f1464f8a110c5613dc680877f18d632fc5e3848319c934063158cc316962f2c637873504360bd488e916291df4494683480d944a4a441d6875f0bae4c247e28c9f0c56428c50884f72182475c1c283e107ce0eec16c8d010efe2d1c65f8bc704361cd42f39313101a225447782830b421a243bd4d0199862d2c5e58d010e6a086c17a880d0df60a244158087063a04440e550a3875a065c98290cf0e2a1c64971839f11960e8c95f83cd100a09b424984d5102128969858a24995f086c53e4a258c3a1e0494883ad0ebe4304657931112624c8c4848a2523b648dc17a90a2a3b71e0458750a38f0218ac8ed90a318be137c61750a389ee18ac3c087350aae428c79484830816306a991cc6516fe32e45e18ce91932103417a87350aae13d43158f28a3b71e046488c590906428a657c7870f02475c8ed8cd1195e2f5c17a862b0e6a155c27a8f29081624246285321a38a458a7e7c4f7081a120c74688a7214e16842ed9277081a120c1178fcea63f21f48844fd58bce3f5298ec9651d194c6e10d8a8299cb179c6725319881a102c60a5317a38a3a32851c73509f2428a3d0c7a1114d22be4579162a4671c7409085cb12ce1a8430e893098c32de49198c60a62b062c44f85eaa5830c1c960918299cb4c4c672512599ba31bc94a8ca29a032f2c661931517110286050912499fb102c7944c1d99fa34046854931875a065c5298719073e0f3438e85cb12ce1d7c60e931112622042985c5d526154c5627c931385ea1cd445550a3a14640c2985c9030e164c2a988c5d726113d0639b8f40a61f0bd488e530da47617c44c1530b8252164429553098d2e28ea983c62b0d1d294e2e58197075a370c2e08c2d14a54c160cb83ad1aee370c2498c2d0c114c0e25781c6a603086c49d52ff82ba071297ec4d10c05272e26989cb18154bee4c5868ca5e714748e2894ca5cf086c94152d78aee1fe294ac483081a4424854887b02f6) (q (ReplayFast.packedGroup 6 0x200400c870f0caa10843ca8f9907ba1eec65d8cdd102e335c5378d0121ad096638f869507660b7c2ea8773100233a41b48dd1247e1ee403d80510eba1b3c3c98f5d07ce08b4055802f040a335c24f87971f3a1d4c02f82b9181622d40e782590982468a674c71f0d2a0ecc16f85d50ee620043de8ce907ba381a680c5d51b4933a638f8695076617543b9801908fe1ff216fc3b30d2a0b7c1b48ce91a02175c7ae83e701de41e432b4d018d2a33a41d98cf18e3e1dcc387865099d30b7c1b483b300a233a42eb8f5d1c860f9a674c05105be0da41d988010d2a1c7c3b9875d19d23d741f3822d005e08144a490611f3933a638f869507661dcc02882df06d233a4675cdd11eba02aa674c71f0d2a0ecc3b9805105be0da440080a5045a00bc1028cd719d21f242ae8c7d0e262ebc0bb81e9226133a638983b30b362ebc1f083e722623e7406881ed1c350b7e34a82df0902175c4a08ce580a6338e21b86330ca1337617582a507c61ad6167827689031a547cc83b310021c7c3b9870f0f7a1e5432a8e0300320f743dd8481038a057435a4cbb846e37f235ac16b21c512067018019225a335c84180a504ea37f216fc3b310021a5438f84810ba22d6c35a87bd249a0b7a132c68904c9120602888010d2a120435a85d7086e00bc3bbd19704591ad670183b30d2a1c7c3b987bd220a0062240d23f0766200434a871f25661ddc0df81b70ee61ef43dc875d0e0e1c443a983b3034e0de40b592ff22d61f243c787970aba12048b4855303da1ad23bbd2b310020b7c2eb877713631a548cb481785ae4aa23bbc69519750b7e91f805107661a54367871f0ee61d743df87bd0f721ddc0218cdd045a09e405282eb08021eec00c87c10562489c1f58797038a03ac89682df01ea26c440b4cdd8766071466bc02f00561d7486c912d01a233269378018997701440558c9781de308249ec71f192e1c7c62a893c996f1d7c34a871f075a2d6c0904b5781862d5a395d15f0e5532ce0a78baf1bba327e169824c99370b5c3664c9989aa115a630cc6116a9325e17f89528f431e849518c96992706442de4c8f8f022ada2b1cabf15b2158c57c4c8b8e7e2f8c38d4c8987e230aa634cbe306bd3186694825b182531563a0919e988b194438b8328985b162c3124c2b86060c140184be386122f8a610cd830dd1301e0f5817697c70c2c0184bc585aa09320c2c05f03092f0e2f08cb6977b341c637848319b92eee60686b3180d2ec63a0850b06161c6a5d7c74121952eae5f691d916e12e360528ee09717049c1984b858ba228ea5c0c10102061c6a5bfc72517792df686c81c096d7143c2de4b5b8ba21dca5a1c3cb17c52d0682c8d710922418258fcb1f0ace156c6154b1f984215846454b1d8e7a19aa4c5c5550c49258e6ca88a4919f3f3418c48c18e4a1c9c6684899832e170244bc6d90f351cae3958cc89023086c53d46a187e2116231fc62b0d19146633e86791579026e04d81210ba218942c5812081374bd435081bb1022026c28c925125ba1df45c68b4f17a633a410d82f506d613dc31f48118242204438c88988d43026c28c818f8e8a418a04dc1210a3217443be86a101361c64179870506020c1c49888991182063c5908bc316b6262c5d8418f92c613dc44b88ce81371a8428c877d25ea04842e883ad061a2044460809b16422f0c5ad929504362ec45a086970806102c4a484b5174e063c58e409b824224042e883ad12c64a5427b889716d61a5c04d8bba963b1344939860a92c72d0c5bf889704360dac17a8bab09ea102c65c9273186923063158b71176e2cd464c821b06d60bd4980872912c619f427c8c2524e63242350c5190f061df435092f517ad1a8628c874523ea1e0c3be81210ba20eb43af88c10e321c14180877317221a8444b8c61162f13dc67648c18a321d148fa87830efa0c344088b91118233b2467c4f70c562d6c4678b6a9023065c4088c689317086c58e48cf8e523cc231fc319105218fc98f48c189ee225e3158b16901f1cfc33545198242146438c82f30e0a0c041838b85112e24c4407889911822c342e8862b15da13dc4679273124a2d04794821b16aa1cbc58f4925881a262a467c4f70c56233c5a08f2904362ef45aa48cf8ba210342058807183123065b48b8b16b22df45c9840d0c5613dc3978f28901f04842e883ad166632a462b8b6f176a32c410d862b1132325c24188c124e6308c2048b81124a044440748c1991e1e846724899920217441d681971b8617dc2fa8c7716cd225e28c8b850e0a04842e883ad0ebe3154180889923ea418c09088c10ba249cc44b8baf09ee30b42058b831682086c5a8489797162e3c5be889716c52266183870505e61c6409085d1075a1d7c3b991f518c2418c09085d1075a18ac5e28bbd188a1e843c888cf10ea226428d8111038a05ec7bc894898c30eb40cb93030b8131563508772918317cc46045198a3204842e8927c985b314c3bf8c4e975f31146774b41a62e4422457c4711a6d225e27b8b828b4717443124519985a2e1444b8c55115e332c63f8d2919ce13d420685e70a3221d485385a302f631a2457c1210ba20eb43158c89061a2ebc94a840d168232dc4578b7c975f0eb46318c5d16d21e842f3872d18c22ebc1e488ee991333bc94a8c8698ef36943124c55824230b41d685d1032e) (ReplayFast.packedGroup 6 0x12945964eef81b20192775c2d104ed36fe12a817b07120e845f54d638ba614c26afcd631b7e06bc6af4d63835a06a46b14ee39dc606b40d48eee9dc73b8c0d78f809dbf3bac0d48ede95fb2bf45808b110cda2c1a997cb0110222a2a57ed32f15fe19cc57e532f8cde19e45824325875e0c941f3532d80720192995c2d70d914ca60148438a64f03ec09f532581f60622991c3b3038d4c7e83b826ea63b13442db8b9ea63313445cf531783a223f2989c77d15c94c3e8c5817ca61722e43a95309806a0192896d12d03f14c1e47885cd0b1605e430f81710a560de40f5810902b14c1634c86971652023c60c5303803e4c0a883c2b7220e27aa981c02d08714bfe0e8917312854bbe2e68c2ca5d71dfc53352e385620b8296ec8590f6d4b0e0258233045a4b0634e864e94d303a453452bd841a0b3412552af899e0fe422e52a7845e1aa417f8373075e015419552a387e647720e1c69903854a863b786eca52b329c2c58cf8a5230b54128490f8226243a946c14f02ed24563778914965b2cb4909527388a22f8c5d75265898613aa928c57721492cb61c28b2ca493091c1164b2da0a249242cb8b2ca4931e045985237985600c408e832aa4670ea4197437786ee3872909d213165d33761ba82ff19ba475a915c12f0b1e14b2909c77d166132ee3918cbaa3f70f441f251eb875e477a8f0c37907c9477e1b98ce0a1c718ac45688bf21c619127a8c75d1ea1476e02c8776a3af0dd465951c58b3e3e3a5d1c0eb174546f602d91faa34708b44d888029b4f00dc07c81a901c206246d38064a33f12847d2518f83be14d40df518d81060b3406a51638c2207544f15161820a25128afc517082135b648c8d6d00cd45162e39144a297038c032513d8f5201926d7c5d51b5d44ee2ea8129255d44c627a853691fb038447e512da3160192892c4271ed9435e2c790d6a2370bdc3c851058b8e16ea739ce7300c9438e983821904aa0a9286bc42719ad433e34a8427125143363d886971ae1432e3338bc4a18308cc11890bb876a428e17f900786ea0caa4f5c2b713d5383e39c900697170edc5c54b6d8b9e2db244cc5cb113128462e98a109b931a7c89d49bb8d3637224dac1ed1375037606e89b4832b172c0ca443f8d3a10fa4d8c3a91361335e2e38e0e923f1d7c66b473b8e760df448f49cd9032273225cc2c3229512de25c876d096d426e0e881bea123119401d8064a10f1fec3d4817d000e08fa7c4c0791f11412602590c2996f32dc090500985d20b8c06a50078afa42927eec11323cd3f561da87729fa3015c21b41b18362426c8f34fcf8b1645827e6d2490dc93f1615682ab05c609da7bcc099231d3cc606780d10d9112f603f808509793ca60aa8c990aa53b865f18c549c07051c1b14dfd85aa1b9a6eec0ed0155375631984210c9d37466698c530ab232c26e1c3f10c9d338e67186569b4f45643d2472b8e4a1caa6c6c3b31ac1360e27b851c9af3140428290d89a0b412400c4cdba37a09da5e1d2c31786336a680c0d10f62006267fc635144133ae3a092ee85cb0aac15682e504ed33a61168cdd840a2eba65dc2ff1cc90a0e12d8282867f1eec19f8774996f1d7c1d68b5a99471084281852e977f1cf48cf4b6b8102020c1d14a218d2a19424a3cd830dd51dde04287768c0f181c4a3839f83da0e7a4d6c75d17c6254a3cac7bb003232ec3ca46778cee2c220cac19516d5254e283895288032c7422a42df8ee6484c0e3413182621a5438f83b305be17445ad81c7039610045108da685bf0ecc09886950e3e0b7c2ea8773177e1a542ea8400867f446c19f827d0f71231e02089ac88031c7c1d987730e1e259c49888c70ca90b7e1d981310d2a1c7c16f840112ce1dcc4638bbf85d6453c1f14b61840e09d2463c3b3038e072c66b8a21118e0f82430c717041221824d8c301065510064d88b610b9604c420083b3061a049c1bf830503820f845dec1e521b110065b085d70b960b7c5df8125045a48f40179049086e4acc2008cdd0f0a30046518b4b177a341c8f0825b200d2ffe12d90ba977f172c2eb8b6105be04c40e08b7d21b2034406786950dca1b349598b8780b229425bec02b1af12d864d881209693016432742df876604c434a871f05be259c3b9870f0caa24c60e381cb0102335c07f8a2100ae00643bbc3f300611206824863307e61952200c7810efa34145ff8b49170e2d846368cff19b6096c17b877685bf04c416f8d9f0d2a3e642eb85cb0ca2195c376863321060b9c21b86cd01a2015c5be42df8d2a04c41d981bd0241096609f801100e906fe07b813e837b0bac1564131876606f40df86950e3e175409a87730e221c4c2978131065e10b41138e1f015506fe12c81bd037e089c02883b30d2a1c7c16f87730e260c3216fc3b300fe175c05580c50186031c0778b6707c60dcc1eb41bf84b206f41d981bf07661a5438f877309021c4c5df41bf837e377a12cc1bb037b09640de8f5d196d06f612c86950e3e259c0de83b312620b7c882840099bb4bac68648b589be321a3bbc4832319100634a839f07c61c5c17580ef20f2195216fc2590d2a1c7c4b381bd07660144840877684b31c7c34a83b305be17543b9875d0e1e09646e48401116929be546877d151522d638f8695076617543b9870f0caa014c6e48ceb0e3e1a541d985d50ee6))) (q (ReplayFast.packedGroup 6 0x1ca9e9c0eb0dbe13ba9e8c5b125a13b467688072a51f4a3c03953cf88be1f6a9e6c4d10b654f2e1f58ec3257f11dc9c54fdb80f63f6a881c0e703aa09ca513ca271d763f0c3ff884d0d761a247628b998b6e31e2513c4d503da356c6ac82cf1cf20e642da8eb503a23ac42a6910f1aa2397c2d783591dbe4c7a40ec65b1f861ffc426881d0d124f2c762481d898e2e62139c6d30cb6200c03d807900263aec7598a2707320b3c13c827290070acc02f881d220645bc0fe82031d6e09e475d82911c9a200c1ca92bea79731e49e185b727933b240ea8eb48feb000c00987f4a78f01f42618aa8a78b01ac7475121a2423ac29e1ceb32783073c75a53bfa57a3aea9dec8d31d6927761ee8ec0918b0b0c263845508ae14cc2a685450cb23b24763877903c21af44ee889f1189371e6e391e49dbf0ee404c81ca94573b7c515531ba6362bc29ddc5430a761c6a9dcc5470a9643429dbce05094e359a0dcc1b90ee52d2e3c28b4a82af055c9dac7410aa5324e2e58c92a767129c2508ec4a76303944c29264a75b135c9d653af8e3e1c8c1028232a75b432c333802f08b94eae01184568113129c04453a9a2ba1e8c6fb53a7809e04e2505c7210e46282a9d2c4a124ca1a249d1c86b0be2122a9d0c057027149962509264a73f01fc7bb82aaa73b0394237898509dd4e6e2ad8ade956714d40314a0b94162aca9ccd08d20fe0aaa9cbc4cd11bd4e560298d18a727218411753918f02286a9c7c10b033942b60c090ac80cf45dc033538d81e24e2e02680729243248421a433787be0cda9c4c4ff2561417e09a83b70baa417a9c3c5d1100d4e1606680cb0d994df627a855b0a354bee042808301020e841d287710e32170225ec69b09794a262c38624897b174c21684bca083109c8be4f77803a009c11945a189064bec2d04b6b8d2e1b924fcc3a716d525664ac89f89e5f1a7c8204a018d2a3f3219bc33712690f661ec8f2286cb3b9c7bb81ad1e5d0cde7a78a0106ca25a419b4a018192032c7a7808301024df494491388b03160414149f993f21dfc50053839d6e190476153818c1217142e0537f835607ca9bec08301024dee1d383a09bcb020c04083a91bc94de628385c29b731a6c6dc5377a33a26729b9ce0b09754dc634d864ea02b1a6451d4149823e05242bc81749377174c216901513754d8e018819b257542e634e843321714ce6155928b81de02a2110c635044226ea91cc76d0dc944d63b583e69cd31da493e4ded86d20f9a5b7c40d129928265048b6e9bcf11949b14d49a51627aa5c8c7050ed61d9c041807f16d60aa447a4b698efa2e4251ac0f703be04fa512c205219528262068b6893db1c143b580270106007403f8b6b13da23d22fec1ff048104563be8ada80c715543b4862500c648e408a87230e3a37b208ac5650e461c745454063a472145c2aa8111146a05c450487690e3e1dac3908113022a4dc49b981cb2672397c9a985fd144a38ec04f854d00c60fc421e40639cd2379c6a481d500c5289638f8723045e38322fec55502e24ce472f81e3020a1dac3b481cb144a05e489a83e30bfa15349bb45fd8ed21c143b5870320120a341ce90d90bfa133c2dd53778e3e36f4966d2cd15e144d61ee821903c61dac38e8767226a0a9409083d705ae1ba48f95373a472044c9b9856526eb1c7450c5373822615549a98a12a6e304442aa8a3526df0de40bc536b8dee0c6291cc71d26d648e29aac6191bb13ebe6de8ad096bf03840324a358aaa28d49a99354946b155408887690ed6145c51a8a0908ee39aa51ac8010396189438e87210e462d7c0898faf14b2159c51a536d8e461c7c0258233040e08bc3b5876710021f64154536b8aaa4d4a9b4c77d184917fe37e87030bfe055c2a9511da23a190a9b3c77f19614d9638e91f2a6c739ac02c8d18a6c307fc9afc2b3047d307e8d08918946b307c0898a34a50b18a4942535d81ca42429adc7690bf6187a9acc113146d4d5638e92398e4237e282dc04d11d9346638f872111d92b563bf8d18944b1c143b58b6b02c928262aa87690e3a28249aa8ae30aca189456e4a098aaa2b5450485670aca289253fc1131425282e53f8113141528963b486250e3e2adc578844b144928262aa8ad502221c7c38e8723151624d4580811314324d6457e8b070ce22afc82d84470e3a24d43b392390ece282437653598e3a155456a87231516044c50c893502221c7c2258abf22a24d645884a098ed21dac504505b8dfa1c0c0a6905b0aa54d663b4876b0ece072c4008171029a1b9497c86eca6af1b04373505b8ed21dac82d87672672079c82e4ad58e3e1c743908ad315b219f43378ab308962b529aac721159d4d4e3b48624a20f03ac88345898e7e0d9a1c7c2f704b60e3a29fc39b0b1214fa699c721077234ca9a8c53d0fb54d3e16989ee8b670ffc2d98c0aa69b2e040184a3f804228fa057c04f015d4d2e34e82271f314d2634e86509dc33b84018439f83ce0e7a3cac7650ec20a943ca53478e421d742e38772a68b17142e8819e9bbb011c6ee534399920fcc00c4dc189fe37029a0c8f10b9a15cc99fc0570a51428627a90a0a66f0efc17c838a9efb13649954edfa66e3b7c0d68f7ca67b1a6c32b533b81fe040c2de517d89fe45f299cc76b0ed2071299bc1af1dbd4cd615f8242a6670b4c125533184fe) (q (ReplayFast.packedGroup 6 0x7b47588f971d810d4e13b8c0b070e2f920f7c47103dd08e63b686ec82a3038c6fb40b381660544747814b11bd05460a880b31d6a038402d81eb1d9207a476081cd02fa460411c92bd1d7613141a54239829602ca0a8c0b3019e03246ad8d59007200ec75b8ec3040a0934125873f06a605441fb40b381663b2c46f83331d6a11ec7668eb100ba073406880cf0d6e0934037873f0cc63af407382b70da608e4729814305c21e643ea42399d9a0adc75a80e7066607340688d5b1ab20d1c1a18ec10e36233440a88431afa0f1c7628779047111ee86580c30042084410280b300e628942c1847b1b0a3b2c329938315bd02ce75a80b31d6107be26291bc81673a3c07081ef1d9a432c1028eb7007205f43d19117016607340f293ed1cee04fa0f7ce8f01c2073426381ef2116000c002803922fe3adc15b82bd01663af440e8ebaa11707bc07081cd225205f4008908aa253016c0e680e103de239c86f8eb3058607947604e53827605cc6c2c53301a2030c23c912900e5289646f837902e5237e06880cf0d6e092a36ec6dd1199098e2e6852e83df0ccc06180cf04964af412882051d763adc03d82bd03de4e5c9eb8e8e83df0ccc067824b01a21adc059cecb01663b340f783330cce4a4211cc5b31d9107be0598ecd1d1e03840e680d103de3adc01c88e702fa3acc3d187a503ce445c4298ec90286250c2998535002e3b1c3338d75255e3b0c8cf8ec483df02cc5128ecc81673a3c0708ec1039a033c05981ef1d66079c764877904723af43698263119a0ccc40c90eb230237dc75b42399d1e03840f78eb303ce02cc76484cd04720ccc8f78eb711be12e695e807b1d7508e67608ec901c207348bd82390971098e0708263078d258614582f083df04ec0bd81ef00f202cc0688e8f1ab635644b0802f040a4ee475b845d0cd2237c86884cb0b663b124b0c0b31d1e131c07d8079039a033c6c240b3819e3a3c05982bd05860adc75d8ec11d7a08340f481e51d623acc40e8eb70072239c199824a903b47bc1ea90048d7b0cdc06a8e7905a60b2475d8eb91d7a01ec101896101c6207472945e38582130426a84cf0d7a3b24762847101ca4f1c2f184eea72f07b475a93971d914f5e1068205041e0b4c31c802f004e00846ad8d5900e64f5c22484771d96300c329938302e60f749ed53ed8cce14cc01793eb89ae11729f4c2bd1d9a0ac475e866723754f9e0f48158a7cb074475a406f81e20b1c126806f00e60de423c817280df3b2c025804d24c60134761804b270601bc2318ab8a7c7130c9f0c3eb09154f7e1aa83e0a7bb0ec41f053d18dbe499259bcb3702854e0622f846b08ae0fc47614961866e196c4b08ecc93a30b3475d807b058e3af416a8ecd00ba0abc06980cf01d6131c36c87c3247621348ac86bb0d7a1a243bc8ec51d92182c2ce85b71d6639dc1c4818c918b3b3436c84c701d6196415780d30a66112c4628eb100ba07748938eb9059a3aec83688a10d761af434487791d8a3b244e88c78a24f077402e833d14ba464c8d691b1002a091252ec01100262972462c451118927463f885330a9a3ac432c85b71d66274475e82af224d274615782c705923ae47608203067a2742893c0eb1f112746122912713a11e2e36c878aa6df07440e9931b9d620d5476051bb81ae03c47478eb523763ae4062824d01ae03c47478eb523763ae41078211005e031c6ad8d5908ae11749dd845f1d8e4cb430c87a90fda3e7a93ccd5b1ab2130c2628ec51d924ee495751bb83a20ae40d0c1a11f2e27764ee8ebea2cf01c4079510f8a9a3b22775d3810c1539be0d083dd1d7d0b3e1cc84d503da39e41678ec50b6e46ea167c39909aa07b473c82cf1cde3b1c29e8455005e09da737c0d700ba130c71fc07d03161fb435c425990da21a48bb825898d303c406a49f5a2c216dc6b083ad221d272e030936e91e701e405b80031d660f0c47e8387034e0672330ceb501ae031c0618ec31d12424423287a30f5a213c439898309d2167430686150c063b221adc1d3056a01d21a6c3551d820b541a9835b068a051c0a583331ab6356404284d301aa035c75a88f31d7608341a689cb1c7e198493c48f383a601ec15d818b13ea49740d388f307863acc1c3819c869b0b541069167139638fc13893d11dd50d2e03d82bb23250d161a5834506963a3c05a80bd0982053c19984c3098e3b147668d75255e3b0c32c866721223ae43d1915d04850d2e0b0814f0986131c7628ecd010a0fe495787db1cde1cfc333806f18d10d160bc834b1d723a3c0a78333016a13047638d5b1ab205e41a6834506923b04237806b25921e8c32c915d266939be2608085098a131c7648ecd07f211540388bd087ef0fdc7374a7386aa3ae23f8c4c71d991ade01382051d6e4f64106802100e63b2c10884770ca64e0c9ed925f1d8601146ac8d5b005e083c9eb81fd0d6e09e410e87f10fda07347638eb501d21ae235bc205041a008475b93d900e63b2c10884770ca64e0c9ed8d591ab600bc10793d71d8e243453986b71a6a3ad4372832f0c321db4312931aa7b73aec75b8ebd054609ec53953d99ab2356c010802f0422083c9eb820d1d76086406380f11d7a0a8c13d93d908ee3b2c329938314e54f661068ebb04f63b1c75a8619005e356c6ac84552772188c53853d788f24eec22a93d5818e) (ReplayFast.packedGroup 6 0x3f0a3efc18b06a63af41638eb900be07640828eb300f21b2413491271ca648ea134c1051d66062c1a98ebd05923b041628ebb07120b1c75c820303b2034c36480f5005a466c8ac8269031a1a248cf43538316034c0848107005a00ac6ad8d5906a63ae4725845d02aa093a1a9c4c700be03ac0ec81051d6601e436491ed0f320d4c7608eb50db223321a9c0eb04e63b2a0ecc1052785062e75a91231d9a131c0828eb3039e23940ec8ec5004a02cc47480d501ae277475c805f00f21b2407a802d0056062c3ef8fdb06a63aea472d1231d9a27748948eb883b3448c76684cb004a02cc47480d501ae076476089dd1d72017c0828eb300f2041c36480f511ca055483d83d71d920e1c0ed8a79135d23968918ecd099611fc01280b311d2035406b81d91d82277475c81051d66042436480f5005a117432c88e51dd63b22891c8e903b23b0408481071ab6356469d8c9a91cb017c03c81db11ca062c19987df07ae0e1c4d74f8987ba3af2474ce531f123aec0828eb30212135426784d71d92170c76288e91d993e260828eb32782133c0828eb300f21b2426089dd1d72017c0c587df01ea00ac7628277070e26bc26a8ec883b30414759810701ea00ac1dd912303b21f7c8bd84d909a63e24764517ba24604240838d5b1ab234ec8bd519f8b3a302c762517b8d9a448a7c4cec5135e0e247c45149981612642e485bc93ef27dc9f551418a9a4faa0ecd1231ca6041475981d913ba3ae402f80790212041c3648d5b1ab2062c2628ec909863b142a68d3b255d448e72991229f133e2475d51239d9a277475c91232253196c7655127820e041426684cb1d923b1483d92aea247041475981d90776277475c81070d9200ac7c48ebb098e3f6a7c4c27713e609c24eec14713b9392e33186690e352776015824a8d931b24157802b04961b244ee8ecd057a3aec72582c307923b024eec6c9055e00ac4dcc66704991b261578025005602cc75c82c105660ae47668ebd1d7626e413882ed0d9126e675c82c109ae3b3246fce8f08de183c4dc8ebd1d96394c03584cf098a394c3d6887309de1b3c36888de93733a3c237860f098a21367298ecb00d647c49e947ff898e3b149d9856f0d120fac9d145e38cb60b0411f87ff10e621342f145078c721a8c017802b0166356c6ac85071d6205644dc84530e7a112c86884008a0f131c7298659005e356c6ac805d27ca277475c82c7041a19a44f78ebb1d9601ec15e86d123da01d445088690d761a2476284cf18f21264283849f279e13aa4eed3e51ca607f401380b30582277403d807d1d763b141628207099e3adc6348e8f275208fa4eec2c100ba131c72981fd232646c41228339067a2772539c05d00be29cc7584e7783ba460402e8e5306963aec3d1801100ea0afc75c8667211939660ee805d1ca62cdc6c387a32302445c0a189430a66004455893ad1d99361e7298d8588f6019259bc1dd00ba394c00180050072250c75b917720fe199c7668ab1898e0b0c8c94a2588be18647298ecb0dbe13c4447c49f101515be7298ec52766130c27444db89ae02cc165833718d1099615e8264816f3b2c05b83f907e23b0c25b93b308c62ac211cc2390c4902de26a8eb519321154299853d0a9a3b1c75880b71d72199c7668ecb066e0b3c120c4c704810b3e05982af056e0b3a120c1d100ba394c30c86d108da096427740b78482135475a80b3066e02dc15782b3059f31a475e40b79932196426a84550a66153475881d1016e3b047298fdb1f123aec1678eb284833ad426a84550a9a3ac40e885470a66326432c80b31ab6356405e84c709863b347628d3b010a02dc7608bd105ae2cdc19983d700da43ca05bc33d22924cd2059c1cd01663ae472980b71d6a090476481eb03da079c7588ec11d6639dc15f833d00f245fc26d92fe84833ad430a84c51ca602cc75c805f039a090475881e903c63b0475982bf00f24502120c4c50ade3a3c75a80b708be394c0598eb901a209040f28ec1057e0cf4893865908b6382c2998ec500fa3962120c56f1d1e02dc22f80c304823afc0b68ec727161184761424181663ae405b845f0ade3a3c44782b31d7a1f6475b81ff1d663ad430a84c5039a034419c8b9d0faa1f5c88c88a30482196422d8e0b0a663b142cf85ea911f3acc03c8e77098a15bc7478e5301663ae40e68f89144a45fa2b7c0b708f711c476540b79ca602dc2628ec90ade11ec747456f816e130c76284c51d9215bc763847926a115be0598eb9016e131476481ed1d8207ac758833d1d6a079c73b8e530c324bfa05bc1cd1d6a02dc76081e903ca07b47588e771d9218546c28ec70a6a04fc3eb8873111e234c3c1856e9b0b394c75a91231d1e02dc76081e91d6207b4764861503ca39dc0598eb902da3afc19c92fe816f394c6c291231d1e02dc75a80b31d72017c0e682bf03161fb48938eb103d6361c764512781663ae402f8e53016e073415f919323620cf4122801522fd02de72980b31d72034403e8079016e3b1475983f903c607940f38eb11d823b2489385330a6a115423c8ec6a2473ad472981cd08f63b2430a908ba49e01aa729c0e91d69361632c80b31d7203440678ecb0cb636126fbc207051609c26c2c6cd1d992f960b68ebe944b0ce429a8ebf02da3b1a46fc6cb1d992076891806a88f702cc75c81cd03d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24b4224879b27163a220c1c3370166060c75c82731d7a03c492f427383063ae435b8eb504e63b040e984c71d961b4c16c86a30dd624bc496910684e73b2c36982d90d463ad4169824b0dd64dbc53984c7125e441a0c1cecb066e0b3c75a81831d9207541398ec106a63af407586d3066a23321a9c1831d923ad40ea84cd066e0b3c05980f10f9a0d4c75d4273899a3b2c19b8eb50166440c75e82c918d1060e7658337059e3ad40c180bb03a6073c7608eb30da2289a0c1cecb066e0b3c75a81831d7a03ac3698335119a3b042638272866b017c19b8013103220548d88d7d047e38f476281fd1d6e0fe4025803083070cdc16780b301e21f346348ebb05923b040c18335067a3afc0b08eb083073f0c3fd925d0fee17c4078818286a7394c7ed4183802602cc0c183c31d660e1c86c859d0b6e3b1426593cb091d0d2e07582e0868f134c1658c6884d33ad405981d5039e3b2475984d113ea16dc301424fa13e0f9a122cebd0dbe03ac26b84cf1d9a3b141268205041a3adc49f8eba83b3051476484c51ca6356c6ac907f1d6e00e40ec84d7099e3b347628ecb08e21b4403293b10f461eb4761911710e60fc4277860f1d8e11d422c85330a8a14ec2a18eb121a2077c7fd825283b305040598970828b02cc26a8145058e05044b84145828a3b1c23784d51ab6356475e81d908ba14cc2a693b91d62062c3d19117049e093419982d30286077476041d9828a3b1c2378e53005e0fa41f883f91d863b14261908d178a3aec76686d92749051626a8da908f614f4761845d255e00ec0148ec51d96051475e86df27610516059925f028345d483f8eb700723ad402d80d7018a4dbc0be9181049a423493c8ebb069646ec98d410981d623da082ceb103ba4482037c2c704960d5475883471d7e0d3c126873f066619640098d5b1ab2432c1fe8e4b1d9a3b2c03784c7066e1b4474780310066394c2388d8711ce1eac3d68eb3116e21cc3a7868309d63b1c31e849f020a3b0c9d984cf0b72125a082c4750a4210d205bc1d520c902d62db860a8027041475893e5020a3ac40a081091d720ce475f833d1d823e240828eb1016e3a3c05a81450cb21b2407a802d01d6004c26b908720de04fc299845508be1fd455440138d9202d40a28659020a3ac40a0833d1d82004c36c8ecc802703ac40182e100263e8440c4109816a05140a08333020a3ac402e802b0cce47fc95e824b1d9a3b2c75e8ebb05a61b4c0758ec103ba41b43cc92e2816f051432c814106660414758802b1d6a07440848ec1067a3ae405b824b08962742084c0b7020a3ac475a81d1016a051401280b3089201c476580d51ca60b5c16482d31d9a3af41398eb8816f050419981051d6200b400f802b016e01cc06280c7049611548388eb90a16154c19c8be4816b042405a8ec0821305140a081051d620cf408440b5816a3a3c26080250166076406a82d70fe1076603880b7021f131476440b5821e02d405d84c1028a19640828eb10d9203d4016806b08be1154299813f20de421c084c1091d71043e03084c10282041475887a322ba130c762810f1d720cf419c81d91d823afc1ee80f283b3051432c8141020a3ac4059833d1f863b0473c8eba828b041475893e5005a051422e810503b23a3c729845708be14cc75880f50483207409f41d9805a051422e81d91d9214f4763845708be14cc0828eb10d9203d423b8eb51d963b0c0e88619048204fc76687d709b621cc75e8a250add0766729802d028a115c22f845d0a1614cc0828eb100ba1b2407a85db03be13140ec8e8f08f23ad47658ec70aa6188c738825911a6184439c89270ce627820ecc02d028a115c22f845d0a66041475886c901ea04fc738906f000644f20a2c1051d621b2407a84c109aa133c7648ec503be01f47298e711ca60414758805d0982135476481df0d92133c762807d00ea1e8c01685330a6a1164763847508f23b0c8488e8e8283050426a8ec9020a3ac426081df1ca603d436484cf1d8a01f48bf4141805a076422b865908aa1b2472982691d9214f476380b71d1e0d4c0a0846f1d7a1f54837814522321ea475c8065000e09121a9c02d03b211541348ec90a7a3b1c0a0906f08de1ea40c542699ca600b40ec84570cb211542858533020a3ac436480f51ab635640ef84c5235a01e452e8eb31d72042c72541d988be076483787a907123a3c1348eb9028a3af40c5c0eb00d5043e082802b098e13147668ec9120a0c2c5cc85b3021d05160158145058e062a134c3891d1e076483787a90faa446422f86c906a609a475e80b502890e260ec87d710e6117c23b84791d6a3b0c76386190ade289475e814509b61fc2134c45f0d9209a40324353a29609a6003823c83b3041475893e503b105060828eb101ea14cc0a041d9820a3ac407a8942828b0414758805d0d9203d401681d9058e0b241628eb91d823aec0ee807b028a394c8c941d9820a3ac436480f5004a02cc06a8c6901ae3a3c75a81d1128645fc83780030f5236120c5c4c713723b320a2d177236205144c389bc8213199c3f841058d9203d401681051d6601e40c581d904d23b3416582d705a20b5475e8ec11d763ae4075838900be04248a08ec913ee3b144d784c914f104261348ecd0212041c6ad8d591a7509a60c583531d7a0b141638ebb1d7209a43fb87df0cb2) (ReplayFast.packedGroup 6 0x41406b80c703063a3c02d80752326437c0c287a32362001c299806b047e117c35741dd828202dc758810501ae060c7478eb503a239ba0a0c10501ae060c74780b71d623b040ee81411f2e3ae20a0c14103063a3c0f780391d6e08ee1028105043b031412541ef816e3ac476081dd03063a3c02d810501ae437c0a080b71d623b040f78eb9067a24420f7c4b902833b040a08eb90306041407981831d1e02dc75883331cb1050605b8eb11d82077408280d703063e5c747410f8c2a17ba05bc10f029e0424087810503063a3c05b8eb902821cf410e40b79d6a043c2a685451d8e18640c18e8f08de188c05b8af308962ada05bc1051d6a043c2a28ec70c3215343118ec903de035c0c18e8f00b6196446f8ec5016e08ec54b421d820a043c0628d5b1ab215244f741ef8f46041408780d703063a3c51e85451d8d07660798104821f004c0598159068a0ccc08280d7018e060c747805b021e35d475a8ec308ca424433087a323023b14421915d255e09a432c81d91d824cd44798eb915620d3476641d9802602cc08781831d1e05641a28105018e35d407986611d8a4abc32c8ec301ae42443d1915d06660d541a88eb910ba17f475d8eb7200a0a441cc915a8213042475e410f83063a3c00980b313960562084c183020a0b6407941058212041426a93c8820b076408481051d62077476081d71d6602040ef8ec917a23b346a48244820b043c08281d903de3ae415981831d1e004c0598159066609143d1915d10ba08f41218ebb000e196404192af141a03547628ec305a208747664245821e060c74781d901d64d740358ec308be49c2087c10f1d82042408281831d1e02cc1228eb103ae077c7598ec901022f4476686bd1d95091608281d903063a3c2a2854d1d8e3b24237860f1099043e08481dd03c20e22084c10503b207bc75c82b303063a3c07580b3021e3aec04181091d8600ec232935d237a1eac03e87991d8a133c06a82d113d63b32084c10f1d76020c08281d903de3ae415981831d1e03ac02d80b307e204248c9807d1d8a133c73c80d51d820b4476682450cb223149e787f4848b07bc75c9129124d04260878ebb010607640598109048a115c73c80d508aa3b0416888c4848b060c747805b03b203ac0f78eb90566133c76284d51d92419440a84d711a23b32087c10503b207bc75c82b303063a3c075805b00f63f6c8c9865923024d7476183f10212378c8838ecc8213060c74781d908be0422082c4c51d9207640f78eb9056603ac0c18e8f021e041476084c709863b34762808517a1043e00980b3068a05642a6810e83df07bc12282d51d9a076436c82d903063a3c76586eb08e22af20f7c24505aa3b340ec86d9098e0b3475d807b05a63b0415780cb01d6060c74780130166117c16d8eb7040a3b2c0f78ec9028a1964225824902b23ac40ee89d083df060c747805b002607840f78075006621a41a942db807209ec16d8064848b076416c80b31d960cdc06a824503063a3c765847103b21b7c16c866708920d2e3758abc83b33af40ec8eca859f00ec23293b0858b0b144b04273a57a47bc155421d88ca4ecc9d883eb00d21a943d1884f0915076e0ff803900d208743f987aa83b3060c74781db0cb207640ed83370166196c1538ecc83b70b3c766833703063a3c05982731d72076c3e680d51d76394c164807b1f863b048d8915d0f4601ac0c18e8f08d611cc7618ec71b52131c4f48ec884e709cc1678ecd066e02cc92f801309aa113c764834b006641ac12385068697060c74784710da201a43d68873277909ce0c18e8f04e6076675c82c703b10b76868824c84e70b3c76680b303b61f3475d8e531f8645743d181831d1e4e0413941db8582060c7478e5309aa133c7648ec50da211c49e385e303b607841018eb31d823aec1cc900503fe3ada167c33701660a9e16582a684e74f140c1c1831d9a09cc167834b1d6e0b7475c93d917890b7676581831d9a136c75e86df05b90d2e1678ecb03063b3426d8ebd04e61b7c06290e91d720b7615982dd10e21e641a542dd859e3b2c0c18ecd09b63af413986df01d6135c16e807108ad0e268878eb0859f3b2c0c18ecd09b63af436f80eb066e004c32c86671d720acc1678819103e46c4439823f03fa07fc75b804b06a700c416ec3f107f23b0c762846324c90b3e0c18ecd09b63af476586671d720acc36f834a84e7060c76684db1d7a135c76583371d6a02cc06a82af05aa0b4416b8eb91d763b0410182730cb208fc8d888190db909ce75a81831d9a0b5c76081d305a23aec03d84db1d7a3b2c16a8eb900be0abc07586df119a206440a91b100ea217426184c5067a3b147648eb107f245020c1cecb066e004c0c186590cb63ae48468ebb1ca6131c36882cf1d6e012c10290e9006203141f483f107f209cc7618ec508be4e92167cecb0306196c75c8659059e03149ec824c859f3b2c0c186590da2131c729865b1d72423475d82bd066e3ad4059827308be11dc23c8ec31d8e186427787ff10e2133c3cc925f1d7a09ec16e427380e639849d541838d46060c76586d104e63af475a84d51d9218541678b0515e60cd691c8620859f133c76280c71d9611243ec938b270612dc7449263158d09ce0c184cf1d8a01f475a84d51d92075430a8ecb0da2394c26080c70d460b6415b86eb160a)) (q (ReplayFast.packedGroup 6 0x1bac5f18273016512a62bc858f08aa1f6c26a8db50b22162c0c985790b1e1f6c22a84d51b6a162c2c88781095233ba75acbc319dd3ace08f812d0061347e0e78d1e9b4f073c6d3477780761dda758c72127111e563af87949747131c5d14e8f87663de2498c75f1261026e31e809a98ab12849f1406988e201a255bc58f156d16ce3808c548a0f173c2d9437d86fa141a134c69f04d139de078928e868f02141a3441d8ba6107219fd14f067d34be34b8d2e9ce315fc9ad41c385d6070a737c0351ddd39862ca93529a7b134c69e4ddb8aea376a0dec699037936d62e38db49cb313fc9a04e5389ae1d7463c932b0031273607389cc8c0f13443034e4d87623f12172c69905c924c63b289309c7b171495249538eba254a0dec3b1037938962e788069bbf0c249634dc58cfa480a6d9c6972329309e6138c350bc230c26c3cff1037d36163ed84ba9ab70e9c95d4d5989fe42f4882819e9a93133c70587db0a76392c20042d58b6e0b52691c0552185347e06d937e9a37075c9934bb38992128430a898317662352686c05307e612ac21c4069807201a2674c1e51cf1324e1ed877298d316dc83042d185a2365262ac7090e2e1c3c3394c0985a6094239cc73924a12f9634c8d32966f048434f89e6958f093483f86350ca12b0e1778e0692231a641758911037923be1d988ee956f04b4214852c842f091c10b45418a824612558c4190a512aa63ed848494f31a7c6d94a738d3241ca52ec7211c4915062a0887a947b1b9426c8fcc944f173c3124a258226147a359c64512ca272a356c6ad1a3e1acc69246ad8d4e1ab468d49f79a4634ac3528d2893eb0dd491b812b218d27ae2e9852893d301ec8db49dd96fa407a4e8c6312561272e17b831c85bb0d841b182d305b926f61d783810eaf0ca4386875684db120c136868c93730f241838dc4935f049c0bc4389829e43841c48be319d1261e66e91ea92e3010420892dd0125258610d88a9104624fe9b58644927b0df4849492f82fa19aa496c1eb0c11244611782330d324912482cf3d1f623c047af8fd7094635b2401c4631005213626c81ed109a4c8c04083b303963df45b3924d09b20b5c42681ed26460ecc7be808116ce47040cb91a491e700bc97048e99622239e3be8b1291cb1e0c46fc77f162923463a291f2919f1c141bc8bae918b136464d485d83a207ca426c5cb0ba24592371c6e30ee5210e38b830b0612207e48e8f6c903b0bdc4674819884a4cf2170c4d105c11fee0ce81a303ce16ea3fac7f50ff62b1a40ac3fd08a9200e2538641182d1ffe015802f25e236e421d47fb95861fd42038ab88feb453456147f382263bda3f8c4bf0b92302c25b47df86fe26a23eac37f13611dde234874fa2c6462c5af46dd94d2447c50b46c9881a4bca081c10323991af62fc86228d1f0ed41bf8f5287171a3c7bd838a8293110c3a084ff0e4210a423b8be30bd205245d790d100611ade1d88699268d1abe07f819e8cc3013c05446118c22174c3308591190d198630886610b224ad2339c3fd08b1198630885cd09be196e2c88d0c8c231e14308464384aa262460046118b9a2bea2fec7231856332438d45ef978634322f1c5f7192516ce37e87071f2115be015801f0461148634b903c8a0f166478544db8d32465a25cc3b518560cba247c40d0c8511ee217911288e70ebc6ef446b8c6249fa227c3af23d60154851444185fe0dd46e243c3877207121c7c14f0afe0d3412391eb08a20dd41a9838980aa012c0ba435380620474860434d85fe0dd45d743458686091c913934318aa0fda19ec2ff0c6224f468842e187e6302a13dcfef073904260848f0f1e0209ec78642db874e0f8216ac1e725f90ae638f8f34835b0bdc10d838f04b626940d6831c856715e46e9429182263c1428f42698eba1724122c7231fa9090e2118d62847b109c29687151ed908ee12d933683df156c90641dd82f6366a08dc11b1c7507663be8afa834307b430441838d3e2e320bec7170e120d7a0a2c4ab189105061d983e2821304247fc827f1f950426140827d1f9104160f281c0816f03a460440b3858e47bc102907f05e24a9c9598059045a01be1d790a28067014c3bb401380260ccc0a28eb9016e3ac40a08105021247bc75b93e9277d004e0c1810501e6051475c8141016e3ac4082817d1d82004c75d93e91d6e0814037401382fa3b040a28eb9016e3ac40c18e8f020a035c00980b3041a068475988e7006600e475b92270516468a0bec105028a3ae405b8eb103063a3c0a080bd0172035c1618b371d9a05f43d18e771f1906861cc904d1c9a43642e58ede828b050400980b305660afc15c8ebd1d823aec0a28eb30732413486c85cb07b6072a0a2c0b71d62051475f810503063a3c06b8b9d20de1ea423d806a828b050415f8ec105663e220a0c18303b2050405d80b71d62041406b81831d1e05140d08eb8828b060c74784c5098e3b247668667028906161809232828302dc75893e50282061475c81dd016e3ac408280d703063a3c02d90df000a00e48bf8eb7066608ea0eec105002602cc03d807d00f23aec7628eb3041a0e648268e4d21b216c476f4185816e3ac408280d703ba3af40c287a90f561fb43cc8eb505c207442204185820a035c0c18e8f02fa07bc001818483df02dc9f28eb0830b077475e80b71d62) (q (ReplayFast.packedGroup 6 0x11542a390a506f90b36409828284a7094c28c915315fd094e5889151157d08767b98fbd1e3635ac7a5406d841a007c010806d04a6087491792bd0686392a129c76f0eca1dc472583430642259c188421d80da08340108a9d043a1d8472583431cee0f8a10ec11f02da20040b082530fb631e446c85ad0439094e4008345055601b41068021153a007c0b6816102ce19a400c8e4b0686092c06780d308aa154c1668d610396172c12942cd8686092c0678019059a0e840cf85af0ee50b361a18473062101b61068021153a01b400f801d100205b40b38345023e498c39187670ed61c143b481cb059a17fc155839d18f2068c25f89f51abe280c7028e0d1c12119c50545ff86f24af2166c7690e0a1dac3b387ff059a4af42ff84a90b760e7c4a545ff899e1f6c2ff918c8fff0e74254821d897e202a106c20d00560de410e420d823e05b40b38073018e1154299866701e21bac06180c11002058433483450062083c10687ff0aa628943ae85f326ca392a512c2a30cce498c63c84b71a32392c3b5876921f2289268cc00f003128960e0872313ea357c0318a031c1127d66c78d990026365c9988d888fff11543338547070a0df6375862323e5094e0e0812121b1047e1a2804d08ee0fc408f8073018e059c0b68457121a115208fc477009a0fc41a2837d1cee047c81986a11932115c70580cd01a60344129802b041e1ffc6ac913907c9047e23b837d1cee01341a293d507e21d6c33486671a32115427f8579121a047c4fa90d1066e00c24fac00f268524363ad8dd31f261db47cc84388eb710ec21b869b1f310df6026847700e60fc423b804d1a3203040638be308ae1154123866312190d160258205275e0df4039821d0182031406390e90e7e198c3ad83f117c611541a2890da27e33aa3adc73f0182012c65d875b05fe0dd419389f5227e0ff23adc3751e6a43023acca2502261c9213dc27b21b10df63ac8167040a3d243ac804b121a1aa40b38f5d00961d641028477197604740b38f7106fa1d6c7bc4bdb9f4e406c7db8f1503ae2f6a7bcc44500612436102847725661d6465d8227121a059c19383e69ee305a43ac4bdb808206ac5ed49cd898e27327aac3ab07391d661028f5508ee08143ac837f1975025626184a309d2481404a4ee1a06a14ba675cceb1dc13d7e3bf8d148eb311dc102804b19761d6417f824b019611146154f5b9d6614b27aacc9f22d644cc8f04f21834e2512642c77d0f063212286c75d0a19143e81a922a8a1b1c6c287850d006132ee02582330c624b0a1ffc3ff19750ef67b78ed31eaa3c847b983bd1ee11d663ac832b0ede24a27acc55b0aca2b723acc2050d5208cc1da832a86fb1d641be916a9eaf13643054f53898e1b642774f49a266327c1f24f3d87620f9a79ad0c70ede193a787d01f27421952786c4b11ae532366468d09199e155c6564cc599ea33142f08d16874b0e947ad81cf1ead0e960eb81d11f0d09ee13d83a49e17134c24c4f0581d6118c9e849238106248a5c4c5351a350e5e0f28397271d2dd65c485e716e933e695c8cf89def177c2ee8c2e9ddf0e9c1ce4eeb9932415a76fc1d503be3d62766cb1d0e7a434210ec21d00e53b2e024934c9d9332bc54640899e923d3402080889d8f2ddc2ad8b709d8b1dfc669478b898e1e2a761c1e907c13b060e081cb0b962ef24fbc76d0c491ab635689f69d7f173c37684bb01de3ae2247c40d2446123a75ec1e709a2436c016926e9d771c3438b866a9d7312ec89584b484db13e40c0826c9d6f1dc44034e218b1614a267bc4d3173d33be2c78242998313fc2bc85291982370260bc583029e05cc60b802b0202112c6594cc187e23262159c4ff056615e475983f10a5131ce00e9328986f00b40118138982f053c0b9928d009204e25aecc170fd528c65ae8a3102262fb260bd1771a352dfe84193a094eb036453a48b589fe3882441cf05216d1fee2b98dee85bb1c5c16e42bf857e0aec7ec47a7962a1e0457c479f8a3e3e2c4e547259f160c72343c5f30c41196e3c28783197d184608393e689531fec2e040b38af2163c38b80b30e1a116410792e084e71e1c64140b3895215e42c78455019a3acc26a80d325be1f6c2c8858b0aaa0bcc32d91fd0d161c9c27c80b30c2230fc13985e7211214dc61b91791105184627c871705e61c642ee86870a6e1c9413b8271110643cc3d3847b217218ac60b40b38952162c2c785790b2211540668eb30cb61a2c27c87270aaa47f426a80d325be1c5c17987190166177434387870a6e1c9413b8271110643cc95487a708f642e43158c72816712a42c5858f0af2164422a80cd1d66196c34584f90e4e47f4063845925be1f6c17987190a261df4308852f080602cc94a862b0cfa4472059c0b30f06342a345c7850efa330a32dd1fd0fb6115426a8db50aaa0bcc3cf84f90d1617bc32d872d0e4a14dc6368883211245e467b468b8fb6115406684d50f3e034c96f85550bba1a2c3928b7f2112490a345c7190e5a1a2c6298be308f622d25bfc5dd09f20bcc38c87250d0e14dc13b888321e61e9c23d862b18e91e7e660878119a51a2e5bf873517b11a1e27c85dd0a6e220c44987a720621a1c345900c8e4b13e43cf4273987a30a461f8c39182a1c9427c85e70f3d02ce38b870d21124acc68881310d2a10cc054866b1a6a) (ReplayFast.packedGroup 6 0x3fc0d1483b860e0f248da9234902f048c01842db87920b6a392c3cf04921c941f2480f96ae3532392c73f05920b2c497467f8616380a2a8c78324490efe2fa894887430f4406a438b89ea044c392851a86eb0ed417f90bb06ea235c19442f991f228746298ba5102e4a6c5ee8c5318864bbc51b82f9077e308c1c58b630aa20e84594880f063a208441b8ae904b6312a1d0c3a106d23d721d0c83b186617141d8875d0d321dcc381838b16c60be41df890f104220dc8e48ae902f609542e081c308fe086433f8c4a871720ec61985c50eba0be41df8dcf07424c145948c4b04b618ac99b838b107a1a8c26e9267050920ee17c872f030213dc8e4883b115618ac6254817943a314c94d88f9143a310c40b88031105205e6298bdd15120dfc5b183690ba20ecc5d283bf102e23640bd8c76902f1d7490386c50e06178c40b83d6910728746118bdd15120dfc5b1836918662adc4418aa30aaa289c2d64ab7943a23e46298c4317ba2a241bf8b6306d217441d98ba5077e04440e2817b11b2481c5de8d7f22e2070a551c4f7101a479a54ec6971ea12a260fd8c7d1c6e07b44a44a258efa487250ec77d1581282e2aa85a28bbf309c2ef85e71851280e1dc80a50bae071a4fac781187509162e7824493b31df45d3492585f214be12d852e92170144119467f8632209c45f867f255114be24184f9030242ac2d3450597ca04820fac3b50a5e07d42828503044a412a482c2f72601240e48184a309423c42481d019094e3c4a47ccabd0f062afa46ccbdd101e46aa40dd0d92645203e4078b628bff0ee42ff480f84362ca2401c5d5185906160cf86af0ade0612056c0ef01591ffe362809a848b1a7c122467f8d4618fa334c69f1f8d198e39182ff1029185e1d993108c27096c50e42cd859a44322ffc69f014a0aaa166c2cd116116be3378aba8b5b308c4928c428aa34d646114541873244da22ec5510e7e1172296c247101d1466113869d1889144634d841d8b9e373a0fdc3b307cd07d620e832e816307ec05881f48a1f102c31485408937023c14444878b8a1892233c5c71bc1107638c852e87b31a7469943bd8772029434f82ac87431a64122439d8b9a4a221bec8a7116220dc409882b03590d3e38d839b263d0d0e27c90ac865b2afc5808671160d05961bf812f08e605942c78335075e431c485857906590cd61d789d8865b18441f381758fb205ba0b2c90b0e320ebc097837f218e11cc40d852d065a03040b2817508ee0f12196c12f08e6242c38c852d00b214ac2e9837f103636bc1828de91f9e0d0c3868903075e0cb419a803108420d3c46880591eba08c21a7c30503460d3c57c436581a60f5a1a7cacb09be28dc61981810c36185c7c14343a5de242c38c812f06ca444c91583430e1a240c1bf881b0f0a0d3c5ee4365825e11cc02c834306fe206c1d790c711f2242c3868903060a1c641968785066a00c45ee841d069f137c5f3434386fe206c485870d12063fca19acab7246e1064287432d8606242a11ec69b085a174c80b410d821a0712044c58f047901b63908b810a46348a033c635040a1942007c06d001e0224033428f809201ca08fc77d253d022633386eb1cee03c422982c700e6007406a8d350641019e007866708aa135419a8455018e199c00780730092200469a832d00da003c22a80c701a213541a186670dd601cc024811f100239dc7a083451a6a338493186e50eda0a3c34c834f00ce4864044820da59a2a0a044c20d07b1019e08f8e77068a498c3ed85bf023e20041a284b7066633841f0835500ce280c48280891dfe185477340898112184a033c4b707420d941ce806704fe3e6c1be8fa2874312dc24383bd03020e84632877d18c50ef624384b715460e862508ee31d11019e1ce80671f0218547d44067896e35041be87b3077a3e140338f2c873b3b5430a8ee486fb200c0448365841a3c8a1a1c6670dd601cc024801f1cee20041a1819d0dca0d3e1478988868734d4196c6e5062f1db40e542a39aae29b42e78484843b19fc68992011a4908361b281af03523b5a044c463094e28ca007c06d0cce0d1408f92631002083419982470492003c07882f100e647ac7a782790762007400f804904a60a8c0b1832d01a2133c26a8453120a087476f93dd07923b040ce83bd17b60174726876d051e18842df8343062e004c79c8f2d1e862f84044434396e62dd45bc432d87624024190c3d107c10a8e1d8806d05450b4e0a7817285474f7c0b9420f8b8a1734288400f8cce083c007820d069e091c03686630cd20d14151832d05a50a8e89a82a285a70834107880100da047c1a2835502e6199c007834f0666198c169837d0642404478a8f471ece3edc1408d6a86430df419083431f6a3d147b29013094e35b21bece0d1a9224121a1c37d068636ec7ba8f6f1a92129c36c84b715910df679c8fbf0db20c5c544434380ba0a0403b81d11ad63d3426391068643004c7798f011da6074424d42d3a4c63d3c12942a380923b2c0608072841f01b41f2420d80da39dc1f2866900da39dc10684550cce0c841a1834510024af4151866305a6092c010802b041e01cc75889a9018644d476693b90a920f5c3118173024204e21a1c53b07ca44d49a74321801e3322106c0d3018e3b42036c6690cce05b4106802100da0de473b824b01a6)))) (q (q (ReplayFast.packedGroup 6 0x646061819080cf019c4734a3d83da38da51cc2991c8528460bb93e702f203f40bb45058ebe14124fbc427128121862c7852b0b1e2ac475945c1a16e4df465c45bf996a2d8a0ccc1990b8216fc38c839e8b8306642e041c387621a6467c81c28a330ed428c406789b6019c4309299100e1db44ecca3d1a99251e0288946935b0e5c0f289259c2a0caa452c6950e3e423a430c1ef00ce4e1c94c47fb979615945db47f380aa00c20f7c0670efa1e1457d81ef13ee1bb20f7c0670efa1e1457d81ef075e0cdc224909706fe0f840f68d4c8e970dfc1d7833713520cc4222812b185519f637a864683df019c0f790cf2566344420182190efa1d2c3a48a1b151a1fcc56d41ef83de43d233bca111c2231e20f7c6770ff61df43c2874b0e9208bc5468b030436019c0f7858f073a2f94562867d142507be03392e7105221f42258adb159a07bc57247fb8b12392a33ec08f1df919de033877d08671e147128afa883b044c880406780ce19da0d1cabd1bd104de3be8bd680cf239c26d841d253219f42c480670b9a1a546ea8d1125660cdc1118dcf1ae204dc38388f11ad5019e688841d0e421a542e6896716c24acc3a281310c62357c2c480670dca1afc6fa81a30b12392c3be8a8d14362abc5878acd15de29f47688ae483471c842e689670a022df476940678e421a542e68967256610cc6ea8d11066e18c439e88f11b621fec033845300da068c2fd86c10e2644e49a140679a221a543188b1d00ce08b2343c58b144d19be0bd808726451076473866f09b64da433e8d11256601643a2833702621a54318841d10c21b9435f86c11b2a3784452441d8b1219f434a8d11135a088c6b8866f25661d1409886871ad61c1c6e789d9144a10742e2877d185e2cac6268a3917be30d44928c1a95d3323c56049ad8cde19f4688863121c22f044d685550aca289c3be8c3e935b19f431886951a2243845e092b30dca1afc201874502623b342e78ae9135a3a0a337c66f02293b4617a852e92c71d146fc466f8cfa344410c8745026216242b386870cde4d2c3be8ae51542286c54682f5071519be33e86950cde1a1c68892b300b21d1409886310b1221841118d711da235aa1e6c0cf079a258a430c6950e3e259c1d38b7d247a218487088cb1dde2f041e690249dab0bdc1c54ed38b8a12a2337c5670d0e19f468882192566100c34a85890cde088c6b88d6b0e1a381c16c837f1b9a044428f887b09ba1df453e8b0f05062aba768c6650dc935c68f79357049519be2c4867d0d2a1d1409892b308063444725863121c219bc5e08ebf16d62ba42e784ab0d7e26b46b8468789b61a1a766c7450efa1e143a5921124960a446004ecb8efa1e145e54dc585ee1d62343c67d0c621cf42298d11256601643a2833702621c7c94c8687044637142868e831d13114421b4e838d2a107c6058ebe8d0f1a548708bc11d7e173c3438c0a8cdf39dc1b5866e9cef2a343c08a829c971df45504e038c6e19aa6f0c3af06fe0f345b34dc5866e11446154d9982d60f826c7c41f26e12676846899c9adb014402a81ca9abb20ac6ae4d6b8c620fc49704d198a1634626afc42d26e135663a291f49a931744847412f85fe04bc80349f78b2a27da69ac35502dd2f167cc876d24c618946d486208b131624473c78311cd2c1e0678a0181860bc24cec24d058e0a921eacf5907a919be3be8d348b1316243378695133a113c03791eb044604745e245898cde4a644ce8589140203441bc8b069a6b2a3456d8a1b05222aba63bc5c51359267694c92ef133926b62fb8620933b26b44ce86770cde18c45e0866f07e24aca4cec2eb133926b63a2866f02624a644d6867725660fc463b4d2587a22d9a63bd2b31a220164318873f0d2a1c7c19b92e117822f8c1238b6b133a3afc28686bf233a43324d6c7450cde04c494c867708a2344434a86ed233a4acc02c863108a61c7c19b8bc1135a35c475f4bc5866e24746db864e957709345e292ca9497109c2c78c76948b0de41e8814b06b9092639f86c1049219aa421ca4b1489162634a892908561124688833710862b0c26d8abb045a0f440a580670b11251e053919d128d34663a08f2897831a547b68bc10ca133e691882a884e33a0c1384c779baa0cdc32787150c6a3d6a629c71718a5319638f83371b6e0fdc7b64c538e12314a631c7f124b612da629c36306c2019c64f4c2d8c6a3aca614c6331dd519de3be86771581168631785a093032dac34b89811d7d1ffe3af87fe97cb244c6ee847c97c32dac34b920b1d7d2606351898097b717143b94ba5805e008c1184b798dca1db42dd4b07900e2c1c6a684d92471220e00f80aa8cdf220c3378b758efa2c0a5b9c3b325d12d8e67c8cd48cdf1df43378b0883230ecc2e58191125516be6e285af1b8a2ae2441c88306f22d8c1e88b070d7e1b943b69299100e19f25b1c37925320f8475b867c960f0cdc84b92a107cd2bfe9678c3895d30cdc5b592f913392af628085c7095203fc2e04abb866e425c9ab80d4956f030c84e49118762244233ec77d0cf92a8e7ce833e87ab2b3c2af8ad087a70f4c1ea80d4943b0d7c1b183d31805205e3b386ec826f04dc40b492f87e24b7a485d3450c412366152890b055119f6560867d1605235e99f852a916b39642b98439116922ae0f680d49107154433c88e68347) (q (ReplayFast.packedGroup 6 0x35c6db828520fe1b1c35682f304ae057c5e686230c4a2e6c2d58b5685e70ebc1b489bd0e461ab417991390e861432179c369075e0c4c19982db06de24944188833106a0e9488b87eb0f5207e41798a751de90a16162823b06d20cbc28c83af07ce0cd416482f1018243f44de811d1b6208ac08882d904460db4508855516222b64571828514310db61d780c1246e36dc1b687611b850dc616291f286db1cfc288432f858a094c11d8369075e0c4c200837112160f9c19a907f059226f46fb811100aa0cbc51583330d5a1b0c807836d1fed0cbe6fb919d058a094c11d832f04620bc401780c708a90cbe2aa85e90626091421a848f0fb640dc197448f989e308c6238c43091e3062485c23b06d20ebc1f3823b06d20b14200855d0b360c4c83f890b06662af429bc28b25ed10061d790fc86e308ec1b483af06e20f9a141c28316010dc616282530bd208ec1b483af233a14dc8f7890b066a28ac16489bd1bee0c8c02a811d0802091421a8370880308c4178802f0416031c6a7840086e315542f482190e460c4c10f829b048a41cc2e2866315aa1f6c332832f86e20cba485c369075e242a29bc2530bd20da43918313066601bc22782ff0e7e0dbc08e8ba1106a1ea4531833516a214dc296851096a317a417f844f0e7e01bc08e815f06c6091c2884ad59846310c6198b971831298e2ae859b20564d74756490b8b360f2a3abc33100924394039466387fa41ac40a451185fe1c8c33183fd20d50f2e0bb8ec323210b161d7823b06d20f2c3aa870d065225a4361875707ce46742888ae90d420b1222dca6323b50b163ed845b018e0b14197846312151446189851115d1298e1f9822308751446350837186e214421e5c3af21fa0f2a2efc5df184e3bdc61f450d8a1a1aba500c84b0f1d26f6195861102dd26ee1d783e6929f03840fc490b9d363aa43448ea086e31ea441a8370905f015c02c83308a2329d423284711e310f2e4de816906610cbe7558e9d0d123aba179ce911d2a2e7474942838816488c4a7423b87961d5c14188f9066a0ebc1bf83e70a6e1d5c11d82f3105e4d9c2ac8cd3149a1a9c5008e57025614449458c5d1e2e0cbc0478b38905f0dfc1d783e7066a1d5c11d82f30a6e0b6472890230a221a9c9b38a6719a62804088832f05090bce8fa82f30ab23b1211dc335075e0dfc1f3875714c6333c6568d2b140213d42ac872d02220474728851b10f621d445684dd106e220411d45379efa188a141c3cb0eae23e41e582830aaa1d5c17992eb0aaa1d5c19a83af06fe0f9c16c8a01022205a43de851126ce0cbc762828589ea146c43d84dd050a1f7410c877f190e126c5aa42858a3621ec26e877f190e2d54630808f05090bce8fa82f317062b52179c4f51d890a0e2aa8757066a0ebc1bf83e7189e298c6678cad140213d4088811d02d2146c3de887b10ea22b426e8837110234ac396823b85e634541d7837f07ce34ac3968cad09ea0b641978b5105062f5411d8c110a6e0c043ee88cb079a176c4854283a3d60b6c10c828318210cbe1bf83af140a1a74113832f05d20ae478692f10fba3932179c40b105e3a3417982190fbd1d5e1d7837f07ce1cec2cb87570fb228aa1e5c3cb23e5137e26f8c82905f18ac67e43cb87960dfc82843cb9e9e0dfc4b486c3079630741bf83af0eaa1c343ef832b02d2057c1f38fb91d3e3da48ce80e103a23c5c0fc8035261d0f2e1bf83af197a20bc18087dd1b320f9c1e5915b1afe1e1c1d783e7193a26ec36187db200639748008cc50ce21e046904cbd86fe0ebc1c1870d06563664651cc4d08b532763c08c50989b034c8d3436583da0d940d04c3980fe021425b4a2b86fe284419a4a0193620cc44d6919d145526ee28c867b85e2031c22d4675989a1e0461c450f8a1e19ec33a8d0e8a1f1e1c65e8c9d19f6143c67948bb88160c6c8c2466d9a061e0469344bd87ce0f8471b82c91401123e3368629091d10b63ae8e10844326ec25e842d0ba61a6c65184bf00a23b8411080a7018e302c844463f915222ec4a692ed0c7d39967328db98c6e322a6a3c80b1a8d0cbe1da832f10ce089c5028329025636e2741c59b1fcd32862e9872114f112e6041807f05550cbe113869f065e12e438b8ca08973089c433832f09721c5c6e449259a962492739c57909fe27aa721c69901064e7a70ad3870261171e2e390409c231a7438f8f069beb1d747834de7966a156c59d4ca7994e156c6634de19a9a121c5ab4dbf8c564472233c42d08cd24ee10c893a9b73107c6154db1996a410c67c45158a2a25326c7c3190de61d42614c6311d6116be3188c28865b16bc1964d7181d63d4a087c4c5021d2f2e22f8bca99f332d46dc4639823e4902296c6390a5915060f2854092631d8c4984cb58c66363a308c3510c2102fe3b28761055a02fc1554c8f8eca1d8c0238049039514fe1cc853e86a70d4c1194c3580b6437a617c4c327492f7e02d8e7284b3017412c478b856e1e2a5ebc3bb1b7d2b1e1638ac686b7039c1ad40b783aa02da087c1d5021d2f2e2388de694874bec9b1484385fe475a2b2c8430aca157c5214bc18146015c25f4b6380ae10f2595c7450efa47d42ad8cd0963b2c74617855b18492c762b0856719212af6805902106da3fd2558c5d11b1a03fc991410d8eda1d8438d8b8102190f0e09485d50785) (ReplayFast.packedGroup 6 0x4b2217ccbbb18250b1699c82a485370a6c6528407081631d214dc4090816315a145d02f09c508962de85c30eda496c8a441ef8eba2f6a09ed21b19bd04ae5e185ef1d6a177466940ad86fe02b2091c049209d02b616280ad06fe07bc09381230a5902b61bf81ef075e02b44b5813d0e260ca4112812b06fe04f405681ef12d60cf2112c2271eba1b1a095c3af06fe04ac09ec13d015a0dfc0f7857f251904f61bf83af07ce04f4175851105de0b9c056837f03de0ebc1f0857f02ee1af4601413d86fe0ebc1f3837f03de02b44b5813d0656089c11282450e460a2c171829b1b9e14342e2833113620be42bf85aa86630c8c1d780ad06fe0f840f7857f02ee05348d7913886570dfc1d783e7015a0dfc0f7832b0afe05e2195c13d0a2202b41bf81ef075e1c8c1918055066a0b2417880c3065641142bf811d02ee188c2a783a48657451c2b7857f0cda44e209ec37f075e0f9c056832b048a0dfc4d483af06621f740f7896b05d2198419a89ad027a0cfc50288670e850cfe129843508b50cae1bf83af0fba12f209ec5731c6502b60f7861d027a0dfc056832b1eba0cf63af83af0e260ca45b087b90a1e1dd49858793035617a42c48a5f143e096c517432b827a0ebc1bf80ad0e260ca419581ef0d8e089c2878441023a261c19f90fb08a2410a10fc7630eba1d8400c934306d904f61d7837f015a04ae38983290a1e1d7463c80190f820cfc8f7813c815b07bc30e812b23d60cf4113821f015a07bc3a082ff089e1c8c0b28ba11872337417f87230a120d4a19ec1ef025647ac66e812b03de113c8f591f306c60cdc19e43638d520d32095c12b0509082e1bf83e682eb4a643d3412ba3e602b41bf83af05d614440958e0b04160cc4195919d02e9082e09591f305d602b434b92c51c1619d425b41758e8612da095d1f305d614441bf81ef075e114c84b8ec3025647cc1bf83af05d614440f78453212e3b0c39e80ad0e464b141b18055064605d4118820b02ed0d8e0f7845108a60bac2888697075e26a43a187f082eb0c8c3919045023a0e92056c1ef0c3a02b2091c54502dd02b68f981ef0c3a0dfc0f78723050a0bac05691eb00de113c17f8741024634b40ba874123d64a344c3833d06c505d601382312566210a091c74105fe1c8c27f812320d20e9411880cd0d2a30a47e640ad86fe0ebc1f080ad01a20a140f782eb0a220b9c1bf83af1c6e0f5c4d88055099e135c226811d246e410c840818524723552056c28505d6144417782e706fe0ebc06a8ec3015a04ae0ba8330815b0dfc1d783e1050a0b9c17782eb0a2203540b280ad03de0ebc3918b4303da079440593790bb204cc37182f9086a0bcc2a1853b0256047433d8e03065a116a3a1c82f19111c2e0e781d10ea6442c3c746c784a617a233dc2c713dd19d61f8897f08ae1b94816466d8c4a188c2fd93448bf317ec2fc90968417082c9dd45ab94a20bce2d5846d05e5198e5e886e88b570bcc230846f1d4d10ee016843a864b14a43b6865483df07bc1bf8325075e43f419841ef824e07ba1ebd1eb0fba0f5a296c37f135d0bce179846308ca3ab2271cc4f1832138c61e432583de049c19241ef82ca07ba28ccc490032453c87892308a23379447a450fa33a0f9a286c5cd20e5116e3fa83568797239c1c1c8df16210bce81584711d450a0e02b843a843b199c81b41ef875e0dfc179837f043a0ebc3918325023a0a0c09591eb13521f74386830307061c5c51087130e323d741f383e107960bbc8ff83970b36029c29084350fea1f6c7698357065a3aec35181ef16022b8c50c8b0d155a2b2c576862b04d90d5e7dd8fab1e3225d4753428385060c961bf83af137a0f82141c323023a01541bf821d075e1c8c7ae832507c20d5c82881770796116c141855d0a1a326c26c86228a1b41442ae92390c490a0e1ac905106261f24141832d0446319222dc35906aa143c335870f0a5a198a1abc45b06ae40da22dc21d0a1a0d5c91c8e5d0c410d5e10e811d06fe3d7419283af07c214341ab832300aa1c8c22d850f8fb64b7c3328f9d07f9116e91c86e50c421a5426a8231005e11521abc2ef0646015439191ef20fe1aa41ab83d10d2a4acc22d8ebf1a5a3f4490b802924bd14362cd821d06fe25a43aa870b075e0f8428681e50d5e1f6c81b8e5b16f1143610e837f12d23d3c1d783e11eba0c8c4658ca2891f289494e4401a3c62c321d2c05520d21c6c691863304610dc6560877d157d0b161d782f2843b0dfc10e83af0eae0b1410e423b963e332c65485591895087611d821d075e0dfc72383ca847708ec831421d843a1f7c386837f04761d54831421d843a08ec0c7421d84760874831837f075e25a43aa870d1c6a36641f382c90cf5087610c823b044e0dc46258ccb1952344c10e88ba86e3089c1bf823b0b2e25a433a850f0cd90d8e1bf806f05fe4a9c0af836286db12fc3d8432f8f061df45a942f38eae0b161bf8400850b0dfc4dd4283866641f41aa8abc8477239c11d8369075e0a1419889a90e2e1f74670812b0506146432988f519110a0e11d8369050a0ebc198812b050601cc1d790e4850708ec14282c5075e0da467087dd05f20cc40888253145615541418ad8850b0b1411d8369075e1c8c1978519044608ac1b8860d07ce0cd487e919d059226f483e82f10646047406080c3018e))) (q (ReplayFast.packedGroup 6 0xd7c58943bf8efa023c1df83d7155e239c50d83b10d3206f452e86b71aae4c2c0c08aee87af173439092d111cd0efe1df877d07ae2b3450d8adb161e044c5b786c91aba22c2295c313081a1924458882b2506170c2f7831e877f023c3be810d0f06136c68b433d92020efc19e43d787ae1d148f9808f0d1e4a5a1ebd297011e0ec41eb421189b6084458143d7815a0dfc19a820b0b2a0b241eb81ed0c45141695486a321c5140e3a580ac86bf17444808699240e18847478bd12551023e086835f23d616242d5877d0cb61bec657808f1662258446e878518de173437888b110560c6418f86f302221d444038502811f1df42d586fb06be47ac32d85890e8a14ac5a5878523e6023c2828c01120a341a047c6fb0b560d7c2c4877d195e14ac5a5878514b6023c38a88b1102620ac4d291d90c851c563a28caf0a6344348fe452b86be47ac2d5877d25de196a281c5cd0aaa14ac28185310872013498346fb86be19d68f592968cb716245468caf0cea196c37888b11056476497a8be88de34434640465b8cea2a3465785890cb6258c3c2840d103a4bd4600465b8cea2a3465785890de2258446e865b116220ac18c86f314161d42378c589166a103440e92f5164d19d654685890cea3164520862f0ace156c60d866d18bd19d62c48caf0b86209c456865b8c92103456d45c3a3b20c7c51885ad86f20b6a2d5c77d021a2c0a1afc067253216ac08692ef0efa2b6c53e8b03159a2a84546840d06be25947bf446b8b2a201c6a685c517ca3f4c98c8f0109463f5a215c40d0c91106e15b889686bf29f458192e715190ca616b83e2864b15fc30f42dd8e1219fc6db409581be025210bc71f09fe085c2bc814f084e0b741924237809e170a112d1f715fd085e2bc865a82fb13fc2bc8f5a826f13e488d40cb8e121c5c38f835f05ba051c065410d826e04240be83b3044a18c4931846b1f321cfc9a4876d178a04844778237042e3c7c20d871f17c6043448e422582fa04249c3874523e604dc1bc81090e3e1a54510894119fe2aec378870f0e2e1c24215867f029e0ca20bec6750eea19d4084874502fa27dc8f9417d826e05f408486fb0b5a0f7460b83db0cea0f241e888d10d2a28844a08cff15761bc467887150e1218cc215867f1aa21764835860904490b7638a870f05b91bee33a86fa84db262491a908d04d905f633a874502fa34448f9417d8cea1d1409b837923e61a545108cff157605f2371c783165519ee6f082f08ceb042433d88e68cdb0de460b465b89fe37040a78c990b5e108419246539016068a313d09f22ad0d762ea8b7285a7220c13a42ab8ba20ecc49541098e8a042409888e6821319b40844123829e0b4c2bf812302ed042632d810884db46bc1ae4109821204dc136869d07620b8c3a182ab27324d2466d870925c909b6313874523e619d413681370e3e1a5467f86550e1e1c5c3848cb30ce5189e084826d0c4e194c816863308ad189e13681370d2a195431986e308b109b6136874523e619d413685ad16fe042409b874505de4e2c0bc816f029e166a136c8e70cea16b45bf878f04da1dc43108e5d0c4909b609b877d0e3e1a540f782d31442189c37286a314362abc5728b0f159a09b4577478f821204dc4c48ee925e218d432947759a222342336cd1111cd085e18482168213381c33681088eaf13fc2bc8741029e45a23a1cce50cad042608486fb9c0e2342378cc530ca109d62e88ab11035042609b82750212195a371c14f0afe16ba084c13702120cfe1d99156821304dc08483791e79042609b810904eb1dbc8ab4109826e019c3be92f10e3e420c19f82751226042453e433f860e0e9c4b39235067e4d12169c57f05a51b1e3c28a250ac2330a35ec37925191a461d98df48ceb0de409bc1370d7a3b2a09bc6bd026e1d141b6c4db23e504de35e813706da1d1436388d086db1af4468867505ea1b8c35e813702421ca468887850d222b4457a8ac514e22a9c57984f706d919d635e86748dc71af409b85cb0eba229446846bd8d7a239a216c3b908591af609b83b30d791b1e4fb81308d7b1a5438f8b5b0e1e288209bce4b026e16b41b592968c5f044c37891a90ea104de31781368cf7344434a89d88c5f344434a86e509ae3f3209bc783026e196c6ac85ad0f062da43c1877d1a4e1e0c4688a6500ce1df4394890f1056238c3a88113105221f49be82f50cf61af46908ced0c5e13dc37d46bd8aaa17146f78cd08cf7498c201867b162e351c668467b8226203448746758b5a372a336d2ef11a1196e97792988c774a5c1b58e4a8bdf044c51445e38f0a1e0c32d85611875170e1628661018a09da2d6d1eb0b57150c2a9c3010fbd153e2b391088a871df4288921e8a5b315c0478b328a230dfc1d780ad07ce143e19a8a3d1a9914360ef8d86842319e458940cb842236dc065824c8a13009c014863a89c715e46eb447394322b2c0478a7a88cf1e0c635418586020ea41d192ab03090ede8348d38860b0edc186812706fe11cc18283e707c23b0422dc05114710886233822088830474111c223088111361ea8af915c6155c56c44419b6e207a1d2ca59148e155c526427384e631b214dc29b0b590db612d84832311040e018810301fa154a1a9cccd0ab632aa19fc0cf25590cf62f180d486631564523432b980e4642194c3fd20d6) (q (ReplayFast.packedGroup 6 0x48e0d6863d0416009c00e81231e9e47ac4ac8230841706b431e86a3041647ac1c78cdc841706b410582d306ea111405642d384161a8c0d6863d0e4647ac22780ad174a15bc2ca86250c6e1d8c1078c8a841706b443286a30c1a3d3c18981230c7a0da419991eb015a0ebc105833506de16542d6919d135a20cc24387eb101e35345e882d30d1e2bf43568fbf1e3a347c7d642d3875e02b42ca820b066a0b2411c867a856702b42258986835b3d3c091893503590a260578178835b048c7a781ad151508ee312867b0ee2455a0d6cf4f02460da40d68f5d070506b63518f4f024618f41b48289035a0b4c11c832d04760acc12742398b2a201c6a68eb7047248e41f082ef17a108ee40885ad0c7a4bbc11d862b0636260414d8647114e22c441b8813105619d218dc8bd1186209440988410ce90b4e7a7812307050a262d681fb0ba231f41d9832105b20eec144862105de2d9c5e885f516d60b4a0d6c1ad05f34bbc12741ad87060be40d688070a861dc435f8d2507c106b640885ad25de06b411dc23b068506b688688b1035a137c1be831b17d50df631586b306fa190a26fca4d09be291a1a1cc0d14be332c76a8ca885f30e0c408863d045e16b497786b7100e35343b885c50bb60f843d083bb0b821cac1a1862b221a229c475911b05f21dea1a1cc0d14be332c67382f706851ade5f0829b086a3f4a33ac675143106b6420882b102628dc5948c4b035a2f72351c1230d0f3d3c3d3467594f62ab40d68b0c8cdf40ec6bc426d84da1cfc41d466d9e9e47ca32dc11315b1190e5998113143d18fe2cc80ac8b9b1e0456d438d8c7e1e1c3bf8afa85130ecc2e88e2b21ba173410d82f70c86272c0888d8d038a021c0bd82891b5a0e32321c8271042137441b82890cde47922e6cc130efe30422e0cb551a52299c5c9837d18250c861d983208a634c84235437d84360df226fc4f50ab23c9a18dc8bb17e5026e1d9809a85171a5c06a8db31d71064e1458d0909be313a091c5cd0b1218f41b4812300de47ac1d7844f015a05940888219228e4a9c4c4834d03260f9c712859505b2121c3a6877d0a620c6c59a45318b8221ec4568649081a1bc218dcbed059a32aa0c9c12323d601bc0b2831b0e9a162410c81110e8a1e140c98df9216e21ec45685308637048c2e6863d23d64a9c1a6806f0b121d1418d8a9d23e50c6e10c811102ca1df43a287851bf2330c637937d081a0c6a091c12306d218f42e69299045e0c1471292ef049e162432141238b9a16241b483b325324bbc1f393870246190e3be8a8d195e2b0456d88bb15c90cf62e8827505be1c0c19e44bf900201cc02684be8c7f144458945cd89b6239a159ce590b9a49cc12382b28c7719fc01840cf819e0344366414b829605ba0ddc3c92305049e1b58099024e06ea122c0a50d3e09144989052824f18f41b580990766049c1bf8b8b013638ec6a2409980ce18ec04c462fa25e0f8228cc45509aa2522197c62f1a45026604c929881431c1c8cc409b824a028204cc36b0132026c052869f12922d042eb80a526461a7c2db905881370dac505809b065e026c814432f8c8623744b0832e81370dac04c8a27238e155431f85190c862374454882312c2026c32d910d23b22c9232dc77d195d190e3be87510e5219b4590463f814a481c42692a88a330dac04c8a270aaa2fe43a888dd1152471c34b89010bae0ecc04d8a87151218fc4a68da50d46100c0f386e90a3234ba317c02f23a1026604c88e68a2b079c4a442d385560b4c86c4099a5321454175836b0282023c31e83b31c8617446b6891101324aa45e889488a2b18f4219c22f011d0dae1b5877d030a10cc056436b8efa0dac03385148a9f38948f945158efa487c28a80ad1c4a061228ac77d243e0614343854f0cb61d143178df90efa19d428a924a8c5f372c2a7c1150a9e196c3be8a1b0efa0614321851585ea1ca4315890f0c5e209c41088ad0a2a1e4232dc1850cb61a7c35b85d30e4247a483946b78efa2a1c8e781850efa173c6558a61131618ba33aca290ff618bc5db465ba5b20614343865a8cdb086c48a465ba5b21df40c2854f17a62d3c39485cf12c223744c587508c872edc1df8e25174d153e0c285cf0efa2fe44c58b710ea2237449c8e2516c914ae1d8869f0a0b0bac282451d909e46ca28cc4d1212d061631e81848a231e0457b4185830a4a62108c40b0a9d0616108830511ce1a3c0568335100e144483e85c50309119e3c28466842308441828c8509b608ba1bec37d2219084628c8305042208ba28cc77d06d61df428e921f060a14ac473822f0762173417586b70d32297438885191c4114ae18282190a562b6a28ec305045e1d1426d8e2a846f08dc7e2446b881a1472182d29911ce04345ba810d060a023c1b492ef0c863d748f5824f0b5a162432d877d159a32bc56d840d08d5196e3fa877d14362abc6578b1d1b8a2b6a321c6750609093e2bf866d0246093a287c50f041517be54c8a84860b023c1b483050c75150e91c880686d72a341b58aa0860b1f742a141bb83760c122e1c02d1a3114fe3ae8c7900321354813876303da25e218bc76f062d0e4e1c9853e869f474c1a745ab87d630ba0e1c2eb03850f5e0e580ff17790efe2b3862e86bf0bd417b8a8e811f0434047835f04231df4108435fa5320efc3be808f0f06) (ReplayFast.packedGroup 6 0xe5406b805b10da21a48c080b700060192283c39509bd12067f484c5072a035c063807709023d8402e81df00ea1f0c43488a309d2127c25384a31fc63f9463d859d0bd613ae29985351aea3f9a240c4811f65137e9e98fea890301dc7f484c5072a0314240853309be02dc02d80011d2e03c47ef84eb1fca025413c828104fa3f046ca8fd889d7016c74b80710fb5137e1ca80d70f4621a427484a709463f8c7f287db08ee4c2474b44819fd2075403b84c5072a035c26f8075262a21a42ce84e9093e128c24044df872a016c74b80711322264c2a28622872b0e547f3846d1fd5132e79f844987223f921cac45f018e030470b8e191fd611c42318e971fc603c4076804d07e235d46d48fdf1e063ecc22b85330a8a14ec7f486df0c2a07547b0805d09960ad415b82b11fc23fb47ec865f1a760e5464584488997131403b80d70f364c5424f84a30b3a120663d8fe488930ad48778fe0888306bc5f7909a8877058c7b04391834e06ac7c780ff072110c67378e96883f246479f40e38fce038c35c42559b4636843b941dd8b02476204cc0cb013217ba0e4c1c904aa0772113c5591ec506968338b8e828b11bc591411b8e1e372408d88b90eba1d7c34e93491abe193c10c8227080610940d2919d028a200470387bb0bd21b7c1a8846d0f9236a43028c9517f6293c6e28b7a834b1d9420f8073271a03140d282a8883f1d7463c83df80322a8c876922707a3032c3de41f58f0a30720c1c70b0f25046e08d8085030504d62ea813503e90e9640380ac837b17441d981bd1ada24421c7c71f0caa1d8438d43899a9a02b21bed1811cdd0dbe4da884c86c31b4427542c18fd245643f5917701f6346c0c485330b3a1802136c6431631092e117932f1c19080e6b6822c80530f241bc826c801b008c0168029005e1d7c3ae800d043e080c367824b0f2e017c93680190f823e748788c4d0d6a2ef403e87bb015a3a643ca90e104f20b0416b8bd118061f448b680eb099245ba160c7610dcd080e729836f0046087c3ae83610046087c1b787970fa60b0402f875f005e1eec93680190f821ad426580ad0f721e543c980eb04061a24870870b04f227a21b7c75d005e4ccc63c801886c331e47ce424b8ec247fc6fe824a843f1d7c4008073018e43bc10f435186a223e21aac59725a50b6e1bd82da86a30e148288c510b2e27d21a1c6310e6e4b8487580d308a90cf62b283a4864f038403542f98f022b92178c0e903f10b7623b8928851701640298fc485131624093413d8256049c09e85bf198d093e6f186e484931dfc5ea42478fb61a8425a423d8c52197211dc54b0a8e41a2118cb1d1ba108a626184a111a906ee2a68e5e829703446ba413d8b7e04f20a3c01f0875032e06583691c3a0f7c49a412381923c943ab40cb82460acc0654123846206ec0658229024608ac22080cb028e08c40dd8229064e048c1b4814b23e6165419a83e7079e19ea118c0ad019508a68f580ca8377032c1b482ff1b99052e1da822719c1051e1bb80ca8247032c1b480ad075e048c1f383350b2a0b241e88487101e252c6a641238196048c1bb86388197091c0a583690462032c2ca84d50c45032e0a583b104521a74123871f03de0da41f083d107ce0ba417185ad0c1a0ccc06581a7067a3524127880105321e4c240920f01623e743a987eb06aa45dc50040cb82960ec4114869d048e0da41f083e725de0c6c065873f0c62051c7cc864f0fb235ac5bf8d34828f0ec42e782b90a7e1882065c69d0e3e0ec41f382e907c24bbc56381bb019610fc16e807326920a640a383f516fe24840b78aa31735051e28381468453091c1b4814b1eba1cec0918248819710fc34e823d0cae193c64f82290195046e65a811b0475093e1dc869f014a175c16f424996062dd47af423d8d3a193c319823c828f107c0d68431028d091e0a583691eba19b211ec69d0c9e195c38482290c7506ee21f83b10d3a08a432b8651133a014c38481bb1f8908ee21f8031045233e20a3c031028e19fc64f836084630ec41f083e707a2402210bc4431d65052e11e8369063608f41b4814b04724e1c71282488297085c0a58247021a08ec11890e108b1091e11e8217047608c40a587451c2a2f8211dc8e70295085e0a5812316e9052e144823d1e9e052c70a8382829708f4144836902960be410b8595048e1c9411d42178512052c118836e82970a2411e836902961d0410b824e829708f41b4836f04720dbc11e82890d2a052c977828b13ba2dfc32b428b86de0da411e82890d2a0bc4145837d148a0d0c1a883c52716195a1a8c77107c21d8c38f816f06b20d44339437d8d2a2b1a1a1c6210d2a4172145d15723c21dc41a1414b85120dbc34a823d06d2173c8e3837d14da0bc475c828b25b613440a5909685e30a241b7869505e10df68e3869520b21344178828b212e2b1c522428b8b9e47ec8f083cf05150bc61778c2084931654124837d07120bc41e78eb707c10e262ca862686fb1654062867b22cd0dbe7a783828687198c310431b8afe168c17c428982460da470e8b00849329b414442479586112468892b30c622df4124891d01aa091c52242d38d2a44940448dd5185908f634381d90f0a1a1a105c20b0c6a357a118c73f256634446b580592491085e10b85790711082e65a8eb3047906b620f843117c5))))) (q (q (q (ReplayFast.packedGroup 6 0x2e406b80ef1f66185400183e5016707543088533000f17ac45187ef03e5000e0008fe91f66185407680d71ec221743f591810569000605c839500063ecc14480011fc6001c74b803b11fa000c5ab81071e063ecc0858f8f03523cfc02780b9020200047f180071d2e4d743d1884f018a03042ce89831fca0fe461593a70166335a085c0011fc6001c74b935d0f46213c06280b90186042c0cf89450481041e0008fe3000e3a5c9ae87a3109e03147d980b9018606ac0d18f8f1fca042c0cf80498b3a260a003c0c500023ecc05c80c301da3c0c00381ab035e3e3c79f810b1a96067c024813902d2335a062c0011fc60e540d380c501e203b47ef8f03094e231c3db887317463fb41b783e4818b069c0008fe30172000c7d98289072a025674b803b11f9001e0008fe30172000c7d9828901ae03b47819155118d00060008da91fcd00060838e9701da3c0c0788fdf0172000c7d98289072a035c0618619018a069c0d581a31f1e3f940c5938f098602541c3839b0002001c4048fd8818b041c74b80c507e209ba062cfb30172000c1448a690fd2468430c81071d2e03b478180f11fbe035c54a8093018a128c1f98fe48513074c0e88fe10c223d82137c0ed1e0602e438687190182385c70c803f007a3f0479f81012091041e03081071b5205da0d1c1af086105666d38f8e820f01840838da902f1041e05c80030186041c0ac82ff06120c1c3088fe11f66057c4e38fe71fca01f4261826f034e4e840d18b5684df074c53480e30fd63f7c15880ef1e05031605c80c5018209e4140827d1f823f64104805921e609ba120c59d0511062e05c87170e1a1c640628e1704f209f41a5400380063f8c0c58e9726ba1e8c88b853d0a9a3f9c1208f608513260c7f2418b80063f8c29980b9072a035c06180f101da3f7c7818fb300ee129c29e854d1fce3d8430c805d03a211043c58f3f1fda01240c587b30f6a45dc42d87ed1a3615ac42e8f8f0a26069c6a58e26831702e43868e17118e35040d381ab04f209f47c78fd90726450a001c533000602ec2618fe51b5215347f38f610512062c1938fb286970d3c7ec43279d2e186415a87a30f52445c3f688c91a36278c07a8f211f1d0ad674b8395064d0a262a68f611b523f9c06b82b51d2e09047d991770c321fac7cf4003800614f47f3400380060a2415ac0b9018201341f890f317c643ba144ce97051215347b042899f66186406b81d122e609067d981d10a660e5406b88c9000a03ca001cfb31fc2000c74b818b81e20f92001c1d300063c0c1ca80d7006a14f40798fe680070e5406b80ed01de3a5c7ef8fb303a614f47f380f30006038a079c619225902e605c82b51e0612047f1818b01e6385c70c84c709863fb47f285470a9612ac4d340f3856a3c0c0798fe706963a5c7d9861901de3f7c120837d27390906002818b0a663ecc1a58e9701720e5406b854d1ec2074412040e380b6074c1ad80e2831712047f1834b1d2e0ad478180ef1fbe02e41ca83f118e219647f586df03161eac45b8288890303cc7f3834b1d2e0ad47818fb30c3203bc7ef935d0f521eb43f688730a0e02ec4a7444989863f9215acfb306963a5c01a80f31fce02e41ca861916be1e943d487ad23421fb44398d1f1f1e12047f18449093e128c15a4449872a035c0618919012613a479f84c3089112061a58e9701e63f9c01a839516be1eb443987a52342186405c80c3094e231c1148919099510c61c88f3e869703cc7f380b9072a035c06180ed1e063ecc30c834b1fc6129c21881a7035e06ac79f8f8f07221abc7f2859d098614744c1443181da3c0c1a58fe3094e03cc7f38fb30c320e5406b88c70f6a1edc3f6887309d202ec534434b81e23f7c05c8395018e385c70c83f108ee326422a85471fd634ec36f834a86a31abc7c742cf9f1e0ad698e8fe481e702e41ca8da90a7a3f8c7f580f31e0603b40778e971fbe359436f87ab059e22dc7f292af0cb20a2634182890d0903ce06380b91fd636a47f1853d072a035c25380f31fbe03c474b82b506c23fb41a892af1fca499436786ca86c3131c1b043519fc6129c05c839501ae385c70c8d3b279a3f9426184e90c1a2ada079c0b9010e386470b80c71fd614f41ca82d90dbe0d4423c80f286a3396c40a83510cca1baa05ccfe90172107e30a8fb286fb1b7c7f542b590da0ac61ca837c81733fa42628481056a3f941fc80b91e0603b40778e971fbe0adc2838fed10da3c2c8c084ab26ba3f8a05ccfe9098a0e5405c87b30f6e460443985071fbe03c421840b99fd2120415a8fe507f2030405c8e9701e23f7c7d982b705623fb47ec8f0b093e31e406e89190b923f0479f933b040e1fca05cc2b51fca02e4262839501ae031c70b8e191f66107c3d187a90f5a22743f6887309d213bc24f84a718f63f8c2ce85eb0bda14cc35892af1aea3fb469d8fe70b72458c0d58f8e883f0e5473742b5898a0e5426f886d10d646042f891a1056a3f7c07780f108623c0a15ac3951c2e386415a82b705623f847f68fd90a763c0c25180dd1f82081c2a08fe300b239bc74b8543083e3eca2a0c983118e16742cf81a70a823e3a2a1c0c701820fc423b803108ae41c432f8b808a770e54076818b1d2d137e1ca80d709d2128c78180ef09be3f7a240cfe9098a120478180ed01de3f7c2838e971f66) (q (ReplayFast.packedGroup 6 0xc22f81df0a6a042c74b80fb222e04fc7d980050e9d042e06b8fe308ee000a079c0f31f6503ee22f80e5222103ce03a80d71fc6000c079847702ed03ce0ea80e9098a01d47f3860f01ae3f8c001845f0002056c74b80b309d2127c6b98f03006a03ca059c1d5016621ba06bc0751fce000c22f80d71fd2183c2628fb301f63d840ad8e9726ba1ddc3d681a710e6025446a40fb83aa03a4262860f0a6a04ec08785eb0b3a042c7c780fb171228b43eb81a710e60254274410b81fe042c04a819f09d2079443682591fc245dc1e081428217069c0db810b1e0504ee074889f114621bc3f784e90296217206bcfb301ae3d840f584d517e1035e06b80751fce18640748f9e81af04ec04a800301ae3a5c03a8fe70c3203a422f81851c2e38643f587e90fde45dc8d0887309d213c426384c30d9e3fb47f28feb07f21b7c7ef834703ce2c1c7c782791a3635042998f03138a4fac8ce8503274d04ee0e880751fce069c53487e92342231c78181b705823e3a06bc13b00ea01840bb40758006117c00085550b0605a40af8fb31d2e3d8423a8fe31fd64d7419b87a30f5646044278799031a3fa40248f8f00ea3f7c36f80d7119a3c0c7f0804f139a2f447f6418da6ba1eb443987a90fda03a430a84c510ba23540a5c1a70129012626a82d503ce3f94024860280eb4d743d288530f46445c19b803b03a2016c07480011c2e386403c80fb1a36212c39a814b016e01d47f484c709863fb47f28bd1138a0fe47f0833b031a1e340fe803100aa04947e080951f4906361f683ef110d052e9ae87a90fda00ec0e88001055e052c7f082f10c2a3fa426a88aa8297000415f9317034e06ac781828d25b50256000849f094e198478140039f6602b40a58185012a057c7b081d1031a161461b800102d23a5c0018fe30076016c2aa81111c3206749ae8ab50f461e9488b88530372013c96d8661274e389c24f80f51f1e250c03c873504763f9425686688477213c1f58c551306104c20887890c5613dc85b82fb1dd906e67f1935d0f5a21cc3d1884f01c23c0c25387db25be3f9425b8fed24ca31543538c1a812b052c0b48e9700063f8c0d3809513323c0a04ac19d034e06dc7c781cf02d202520c6c48f0296000c0ce8fe28297000c7f18fe704fa3a5c234848f00063f8c000814b218a0a3c300859d1d2e4d743d1884f13063f942688c070c11052e7f490c51fce3ecc0018fe30fb63f940a58e9708d2177c2ce8bb28297000c7f1815b1ec214d42308ab48007015c0c28e171c3223b41f88437093e000c7c7814b031600ac07a810101fa3d840698631177e2e0439b855d1d05034e0eb83f11c16116422b8c9912fe3f9429980d309823fa468d859f0f9e45642f8818d091a0e1c13b8916831702b49d0414b830a015c47683f1086e1a6c2eb8e171c32423a001c18500ae23b41f884370d36385c70c80ff03163f9c00181b90271000e0408db707e230ac82193bb0296000a0c5c001030a015c47683f1086e1a6c04080ff1b6e15540c5823b1e1e354482187dc8477061402b88ed07e210dc34d8e171c3206e62eb81b883174e2c0bb4185831608ec0c28176851314cc29a845509aa3fa20d1d35d0f5a21cc3d4888d0ad608a429981a2830b061413ec001051d08ee0c58fe7047611bc120c15b1d2d08ee0c58fe7030a09f47f4860f0252056c1208e9704761f6a13ecb1b19ae41d2120cfe51fd236d461891af238908ee0c58fe708de144c299854d1fd2183c2b5885b1f661fac0ea894e841718647d9418588be062c7f3851300023fac19b812904162f3c86286611e06110c759823b111a1ea47378e9708ee335c8be8fb30eda18645258184847714cc70b8e190ad615b4307830504763fa2105c18b20a204a47f583370002090410590d7084e0b4c3308c7b00ce240c139424182523fac0c58fe7048211f466b8fb30c3206142e98c7904df12dc2428a6c830b355c63d890318da319c2c48184848304a47f5845f0316000421185230a4e10646b984771e063a5c06f8e6f0f5a21cc12092af27d63f947f684a306c1090622f8e971cde1ea4446833710c23f9c2898e171c32377c1958fe90c1e1d242b8418b8b1e15e40c541a38fb63f920cec46502d23a5a0c5c5251fc6144c0b487db1d2e3f94232803b26ba12841f58f330f49041e7bb832e81af129c3d9886d109203745d1827904fa3f047f682d11fb1030e25389708173128c27440039a621f740ce400180063c0c0768e9700023fa47d981d50c2a0e5406b908a800700047f48fb303aa1854262839501ae02e4274886f0fda07cc0838f3f1f66000c06181a703560d4205cc4a701723f8a083c0011fd23ecc30a84c5072a035c01e81af02163f8c05c8b3d012502e600180c7093e128c5cf8fe4800f48846a040038b3a000c0038f8f01723c0c062c1ab1f6502e600080b90e32167400385bd0b921dc43b691451f1e000c0d38fb303523cfc08080af274e0c8c1808303046d02ce3f6894e800f02e400181a7072e3f840008fe903c2035c7d98615018a07e2001cfb300063c0c0008fe9098a02e41ca80d70c2a07540838fe101663d840858fe3000e00047f480c709d5042e2538b3d118d041e0008fe903aa185406b81f3018b00047f481d50c2a13141ca87e70fde227443985ed11a61de43678d4f1fd9000e0008fe9098a) (ReplayFast.packedGroup 6 0x2e49a885451fd23d840ef81bf0f9e41bc8d087a91cde3a5c0268fb30af2407448c40b988be000405c80c501e502e622f80011fd202e49c580d08173117c1f987db017231ec2ce85b10a66000c79f84c501ae3d8420f850c81af117c001854501c6374c02684368173117c3ed85330002127c2558f0301723d849c580e28173000c79f81df037e1f3c8d080b881a33a5c062845f07e6133c70d87da818b117c9a8846f1fcd02ee07381f08103381c3ec8a208083000402092bf00820fc430680031e7e3a5c01b80e50102115406884c11fd611c44c28094817324647d940b5893e128c21b80531e05020674b80e500063cfc01b860d0002117c23a80651fd641443d487ad066e1fb44398081012a13042638a0d01aa3fb4360806705963fac7ef86df1621025619b800109de4f4c3688fdf054e3fb2040c60d0c4601d60018f3f03d6079c7b08fb31f1e06a442e40418c1a000c79f8fe3008201d40e680811d2e4d7407287a90fda02542628fe903ce3ecc7c781a903e5025674b935d0f5a21cc306804f1fca235424f8c7718f502060e68fe30c1a000c79f84790fb63f9403e84c309423ecc0b180e913e23d84781805d0546069c42e81f70fd21fbc2f8887318aa13b435586cf1e623fb203ac0411fc618347d980751d2e013c7f285950fb501d623c87db08763f8c7f284a1098601f4074860d00063cfc000805d03a227c4781807f0546069c42e81f70fd21fbc15785f110e6035462a84ed09ae1aac7f6404fa6ba47c4114404589aa02d2020c0031e7e3f8c0008fe700823d8407b8fb30c46074436e81af03523c0c7c781e713461892020c5a30c463ecc7f18fe700063cfc28b817900823fac8288067148d01060f580031e7e00040d781a91e063e3c02380a91346458413740038002000c03a804f018a3f8c0208f6101fa0254719815b1d2e02ec05c8f03098a130c03f92db274e3fa47f2854d07f20dd41954041808a3a5c02080ff1f1e03147f18e171c3202e49ae84c70f463fb488b89c50a66346a022c041010203fc7c78003009e0314016802b1fc63f9c03a8e171c3204747d98623012a03a47f580d7138a31c47f6865919761b441b08fc110da0114320917710aa222c20a8d1b0ab61a0206bc0410002000c02780751f6603fc7c7860d0a66035c06c8f02810303147f1804f08c23f9a020c0811f1e075c7d980c51fc6013c03a80030c1a000404a80e901b23c0c02081ab17590366513866081030204027862300050206040805d018a3f8c03a800109aa079c4a286af01aa3f942ce82af00fa3ecc0e884c301d24c3201dc03b16bd035e5ae8d1e818b000c06b85cf0a4e1dc43b6805700ea0fc4062843d2742311419b9043027102ee0278fe708de39bc3d688730f521fb406c80750006183427484c509863fa47f2894501763e3a06bc04f0c4a000a062c3f1009e3f9c03a80030c1a000407a80fd01fe3d847c781d7018a3c0c33080d3051204fc3eb887301ae03ce9c58e9681af01d40008661009e3f9c001860d01ca11bc07d40d388be11dc74b80e501f623dc43640c581fa3d8407f8f8f07e2000c30680d308ee3a5c7f580c501ad034e07e8f6101fe3e3c0eb80f5009e3f9c001860d051204fc8bb87eb0175013e03a80031c2e386402780f301a63f8c02b852507e2062c4768fd10202173c34d8d8526e618c45df40d381e605a474b80b9098a130c7f493511fc9013e001800100ea19842e792db009e161c2b985251551013e001800100ea19842e792db02d23a5c0278fe3090a02e42628fe90b2a4d42027c10f000201d4330849f009e0fc423a818b005603d407e80ff1ec23e3c3ad80d2821f000c00080750cc2173c96d810b9c2e386414f40f38b2a000a05cc0750006183404a935d23e2235203ac0030c1a069c03a8f03036e3ecc7c781cf01e63f8c07481f30fd646049ae80b91d2d03ee24f84ab089213a2079c0f3000501d600180751fc603ce2e886251b522522071ce9708de15147f340d783ae00d406c8471001239bc24f84a30f461eb47f2826710e64c942ce8b9f19ee13047f686d109dd02e600181690b4501d603a80db1f6501d603a8fe702d2069c4cc8e9680eb01d47b080b904823e3c001860d08d239bc3d487ed0177347c7d940b99f66020403a8f6101fa01040d380030c1a000470b8e190172127c04987b50fda07cc0ea81d31fd23f842a684d5037618441ac83d3024a4b241fe85b51b7102e67d980810082069c001860d0002129c04987af0f6a213c3f681f3017607540e98fe91fc213544e18ce917a23f9448b93e080eb000c02081a70c1a129c04987b50fda21747d940099cde03645fb4005855e0352001c0751fce082c06b8fe3000611dc7d980e901e63fa406b8fe300ea3f9c001845f1d2e00140048f031cde03ec0bb87ad03d621cc1c88fe5098602e2004c0e9000201fc96d8661093e12ac7f2807d098613a4436886b230217c45af932d00123f04245919d0526245c7ef8bd101c63f82002ce971f6603cc7f480d71fc601d4001845f034e03ec781800502ed03ee07480351cde1e943d491a10fda024c7438d1f093e0b3a002c1a71d2e03cc7f480751fce000c22f81b71f1e073c53487eb0fd246048ac8b5f000a06242ce907481e701d47f380f3034e03ec7b0815b1d2e3ecc0ea89fa81f703cc0d380751fce))) (q (ReplayFast.packedGroup 6 0x186403a400b802a3fb400b8fe100123fa4001800101d2002c02282bf008e248a005c0091fce3fa40028fe500063cfc02e800b1ec200ec7f185170091011e0f58172808b005c7f081d300123f9c0028e3f1fc900f602d803c802b00247f48041002e3f8416181d3000a3f9403e80031e7e005474b805b006e038401ecb3f16bd005600a8fe300123fa4001803b88ee00f200ac0171fc20b0c0e980091fce00147f2807d00063cfc28b803b1d2e005402e800b1ec2011c7818045009312840028fe507d6000c79f80430822214442b884f0dae122408b859d034e06a48d78f8e808f12945ca4015800a3f9403e80091fce005c7f081d3058600ec74b80031e7e00540228f0301b6129460f923a808b117c400401580123f9c00b8fe101d200147f2807d03a60b0c01d8e9707d6000c79f85170086464c91d8d7d0f8e21548cd87e70822127c2528f03008e355c6ee81a704f202ec50b8fdf002a41541328fd88077016c23480e1167e00ea00bc0091fce3fa40028fe500063cfc000809301d21864781807f17a23fb400b8e97006e013c2378b5f273a3f8c3d187ad0db2014c3ce88731fbe03ec055905508b609e47ec8fc10402099200bc0091fce3fa40498f03008203a430c800100fe2f447f681ed000a3f9426a801701aa39e415782c91fb23f7c6b886d910e216ac4508fe30d760fc423b8bb880833f9c001845f08c23f8c01ecb1b02e500260048fe8802f001400089b503da39e448b401190023a5a004c0051fca01f40018f3f1b5214f47f1804307d603a426184a10012117c23c8e971fd6013c9ae8f6b0c1a1e8c3d6864104ce213c4398fc100923c147c78fdf0a6e03e40e78187186a2f7c12e8fd88013000c29e8da909aa11541fd800904c60102004c53d09aa11540118003000201cc496816e800b000c79f8fb3000a002478140059f6601147f481d500a2011425784ad00223f8c70b8e19007a069c00280170f464d7474b907314d900160288fb3008a3fa430a84c501d2127c00293cf0fb613a423c80b31d2d01167d9800500063cfc9a8804508be11e47c78e971b4e1674032403d9f6603a47f4803d24a5011629e81e70089014600280510a7a01447d9800500063cfc9e78c7b0fb6270c2ce84791f1e369c74b40519f6603a47f481d50c2a07e401ec0111fc600143f587e72302005c9ae8e9708f21f6a019cd570d8a377200bc005222e14f40688fe88023000c79f8011012a3c0a008c3f3000a12ac0298011002e163c21e4017800212ac83c843f0066005c0298001095602a426881951891005e25589de8023014c00084ab015241e41f98e19086e0f646864005800603147818017008e00147f184ab08ee030a002c011018a3c0c00b8047007a3fa40028f8f1fce000c79f8001015212ac6b18fe308c2183c28b80510ad615c429987450082029c19e405180063cfc07c88890f8a029c50b4017807a3fa423f8016807b00f40628f0300063cfc7f384ab1fc6145c0218461093e00147c780f900a23f0405c8a170f9621647f58641082902e60018f3f014f06a47d94051807a03147818051095a042a028c0031e7e0314781803d09563f8c6b1849f000a3e3c07c800100a20044053405180063cfc7f385170086118402380511d2e3f049ae87a510a61f1420a8119043629aa01ec0031e7e4a8c7f184d1000a3e3c0628f031fce00f40118047092e3a5c2ce84691b4e3eca01ed2a31fc603147818001015200460d38fb300063cfc7f380051f1e03e40e786dc800b00145cc8fe8800b03147818fe708fe000c79f860f01ae3ecc0ea83f901d207cc3f587ef22ee21cc8c78f6103c600147f184ab0172234c01e8498800b03a430781d503e61fbc43987eb0f8e1f9c042847f00063cfc0008461142e234c0058011007a001405b40d7818a3c0c23f8017008e3f9c30784c5010a000c79f8001034e355c24f84ab1fc6010c28b846101ae13a4436917710aa216c8c78411082a15c47b083e906d6133c6a8845d17c6287206bc0e91f65005e74b80e5002d03160018f3f012b00247d9409380063cfc004c1af0011019626a83f91815005e7f38fe500063cfc74b803708de183c262939d007a005c7f1851708fa068a01ecfe509a61b547f640179fce183c74b846f098a000c79f803700ca1eb443984e9093e2e7c2ce8e971fce11bc0018f3f006e01943d19117231e3d8400b87ad10e6183c26280951fd5005e0018f3f03c605647d9400980063cfc01e8017012602e40628e97111e0022062c0c5002d030e1f990d318f5024e049801700063cfc01e8fe71fca128c0618e97018b000495f40c388de0022049c0031e7e00f406280171f66058c7b081d100063cfc6d480931fd2036430a8fe5094627c200bc0df1fc626644638e970f6a1fb400b84611fce058c7d98f610c36217200bcfe3118e1ebc42789991d2e129c0018f3f010e035c7f380170a2611e404980410fb62ad47f284b71306305451985dd038201247f44017918e1ecc3e380df007a030c00b811681af231c3d987c701be145c50b80170185024e06f80031e7e00f423c853d0a8a3fa47b080d101ee1f3c8d087c5118e024c08b8fe3093e144c0268a50818b3a5c4cc8fe301ae00242518fe5018a036623a87da81af3a5c2388fea81a3000c79f85330a8a28d47b040c588ea0fcc29980031e7e) (q (ReplayFast.packedGroup 6 0x155403387850e8e2a0c55382f70112090c6b1822114ee0894201804901a102260408785154e038407180d30efa0c143638089045d038e069878515060bdc3c185551bd21d142f18cbf14ae340c66c8b4719de14bc05940e18f0a1df43c18d0b01bf0de47ae40d992760c12040c5551b5e17541bc83b30101035e4c483c901ae04841ae828d23c1035e6f4802881a705941ea40d1a56e2ae2067d1e7154d033654380672219031682f81348187193c38f8bb101830fc401840bb81960dec3de40b98efe027205bc09d016b16643c086951e9e02b42aa8aa1151a0bd41c285910eaa136c56d87070e123db4510806d043243841c584370c2e286a04ecb13013a1442059c46704e502a61bc89b8808f1bfc45c87610eca1d8c48f820305320b7c0f2875d23f208cc0238d00814f059c87e40a18456088a04ec8e90c3a165c3fc8ae1160a2c4c9778ad709ea42bc2e785c515922bac2f38b0b180a1682046c75d001a341203ac37100ea165c5744075a5a60dc2008c695011a4acc03a84210021025677880371449024e1df8ad0811b344465a8342811716445684085890606040d88dc723ce074c4138821105222fc85388370fc640e42d28d9b03661bd427d84fd04be0984046808b0d1a133442f40838f0e2a9a040c66f038901d61a18f9880bb173c53c404989e636fa01bc0370b8a201c01b8695009201d402e85c501021c7c0f78083005a008c6ea84a919c60ea496890e0810700dc2e28695009201d402e85bb0bea3f3468892b300b24bbc21b405d8d2a46fc02e40818e3e1a5401b83b303dd01d628083f480bb00dc2e2804923ba1882028c407156900de024805d0d2a00dc2c580750c9e01b4978858b00921a5467180510dd901d601b863100ba15fc2d9406d9692194201bc0370c4501960b6861e80bb353401bc05d00ca00dc02e8f57255101960f6920680bb367c01b8b570d2a3d5c0678d1100ba0b741e2405d806e3d5c0f380cf009248b402e8b5717a2006415592ef0d2a1bb468881eb0e3e01943b883e106fe4e4c5be90e1041e34ea032cd110d2a1c7c6e78bfd13ba05ba01bc05d0bf20124916803724fa1a543b883e3118a1ba201bc73d256618c468885fb00921a5482e86ed01de00dc225806511e23754036406580b23a2202ec04900ba383c03a81310182020c0e1806480eb1a54372844b2709019600e8027015a08b4084893480bb0334064860a80a302b476d4049a38e01247078b6d1b3e32d426c8454809338548e385cf0d2a1c7c0248d1100ba07bc3b980a10e221c3c389811b071e0b84028405d809234445f087650b9e1c7c5394049a38e246c2e78695009212ec5a084d118ee49a2024c695233a1bb2023c29702360ae200ac0151541010e38f89d08083010402186970eba17240249281045d01167648b028087172434b8043008e49dc24a8c69008a259a02dd32f1bfd011e34b85c90976010402180471c3e3ae2028c6970976325c75c4047832e32dc022c76b0e0a0e8a021c043008e0112024c7231e11011e2db9276808b010c249808324ee01142fb9268808b01040218697092a49dc138802109261bb47e68045089606846ad4045842a084c01085c90eba01143e6860901de3ac43ad8b44808b0e9c1cf40438d2e010c2e4896680871a5c85f8703113235dc02083990b921a5c75c80ef0ed60f8a020c6970b920eac021804103320bac02282ad054a027449186e8808b010434b85c907561d743b9813304d2010c0228293217d011617587050756390c34b82a91eaa0274331404180860eac34b85c90eba16dc24980450ee60eac38282eb073e27cc1d18e79013a0102022c043092a124c2db808507561a5c015801f061e290c1cf83a31cf20bb404e82ad0b921d74099826922e1010e93b85c90eba0eac34b92550b7501061d5869705520ab45a2826b23b500f60658b5901962f6412480cb17b21e045e480ad019625cc1b4823880770de418d4037a566344431883df08ee020200bc5d7077202940e485fe802b1e0454b401192522e1c7cc400b921202b2004ca7b161a2ab49978bff151500160028d110d2a111c7e64005893a2064086838280070ec415c40019f66024c78180151fc60004001849f1ae6014c05583b9001600147f28e1907e202d421c85d50571000e0498f030016000c02d80108007002430a80e9000a3f940ea807d000602dc935400381263c0c00a8fe300a6002c03f80090bb6000c0008e171c320abc00b8f61006e3fb415b803b1fbd00de1f8897f09ae4b7c39e865f01aa300c2a285490bfa1c6c0ab8153121a43cc1048310802f002430a80e903aa00dc7ef803b1fda45cc0018f3f002a3f8c00580168077024c78180151fc6014c70b8e1905860af47f08fd920aa12cc2588c92806f000c79f80151fc6002c004861501d200147f284c903aa01f420d8fed06fa13b44369177002f426c299892e802b002c0498f03001218540028fe5009e0042005c0090c2a03a40028fe50992000c79f845f00163f8c02183eb0942013c2748e9710da11e442a915f1fcd002e22f80931e06002430a81d500063cfc00084771d2e002c06981a71ae5002e01b8b5f2316278a004c0051fca130c0048fe9008200547f680171fc2074c0048fe71fd200147f2807d00063cfc000800b1d2e00dc0708b5f007a1ea415f87ed1246) (ReplayFast.packedGroup 6 0x2de01b86cf016e2a0a020c0410c0e49da05bc0b7150102d601b8ad10d9e02dc56740498fb24e3432b4045942602d450740438efa011201dc77d17d900a62b48ad080371d1400d91f300361e0c2c480cb25de00a446086e30ea100a6159803a8037037c94c801b0afe006c94c803706f2289c94685a3060a0d14025834d175e082411a401b8f0a1624065877d0036330c39380290ea1006e06f80cb0b12006c3be80490ea21c9c59d89bf00862ddc05683730471010e10d8042803700dc3be8cc70e4e1d446538561073a2ae2008c0110035028e63f8b2f04b62f9a045c1270aa1020e3c08aee80fb0eb45c2407b81322a7a03cc65b151501de2e893230a2a09d2028c0a51b19005e0888016802300443be8936802300441aa89328023004403d80a325a618fc0288781139d01469698591052a16641c2861d0aaa1c7403c807d00ee020c44d87e51082022c4e480bf018226ac8548dab00a2279c47d40c18bba13e41c2861d25a616440418895110a15544b490c9124d022e0418895110a255c4a8808b12a902fe0418895110a25ec4be8977011717741138969124d020e03c807d1b0240c44d5407b802227844e0861d136e13e403c807d0016169c541889b1082272455389e505b625b403d861d136d01ee39792d30aaa01e403e84f90bce31042d4401180f201dc051871d25a60044005807b150618742cc8591136e2654568829524c21a442e488ff133e36ac448873280f70044005871d00f6020c3488781120d020e005829480f70e9c14a9261268e1724061807b0f0226ca03dd2d30aaa01e403b81131b561f8443c851f1c5a1664028c61d00a2266a008d2d30c7e004404180110e3a01ec14a86910116030c541408b80f201dc4e4883f0fc636ac3bf890680f74b4c045878700234b4c05f858d0c7e01e403e807700f6030454189e5154e275c47f89c9107a20fc45f87e30d2636446d5892713aa2b4442392d71e9e0042060c0c10f022632061c78112bd0306969807900ee1e044af8907139220fc3f185911b5626ca05fc58d07661c746fa82950eba185c2e583b3202a06441bb83810c5d028e4ff878113c101fe0658126809b47ac22783628087162406587511b1e1bbc4c74031879e0e82016c0cf1505009692282ac803b0094016801d076215e46e0812f09aa00c40218451009a1d746649027144e22d2026c4510e8213fc39090691eee45c41fb817c8087370426a87211982115c3b18ece8063370426a8579004a00b400e874109fe1c842258443076e1d743b180a319910096016893d004a00c4225804309b62bf2021c02509fe00c422587210e820074016804306f20522012c0250af242f400e8741076213fc3908dd70a5204b43b6876309720b141fe90771d6500c60128579029e00b451f930318e60fc47598031009a05c2012c579029e13fc5e7869f1ce629dc21780248087009c03f8509017e1c6a012c3b1097200b400e84ff0a4a4ed41f884d5193210e4012875d1992289c813402589fe1c840128e64805b0074016895b0086053c2bc85ae8087010c00e802d12b618d427f87411bb6109c2ba89970b8e05748b480c9042d010e00e802d12b618d427f8042805b15e43b190410e1e42e408d875d019613fc2948c49003200b402b834908a64ed4051c625204d015e3de913f00e500b63b18cc0803b1c5c00e92c1217a00741858309060e0bfc3898741076213fc39085791ce6138c29481070eda08da00ec2ff00760074184830b0246030200ec309060e0ec472c802d00ae0164214805305160074172876d0aee072c1828192805b0ec427f869f014611ec02a8fc4803b008c00e83b109fe235c3b6828b02f900ae18c8a82804b00b400f802500561d0408e8eb301ae030c841814701a2034c0b580d90205034e285830b0056032c700804281a3007c012802b01a2046c5be40c3823a142c0aa830b003e009401587411dba160c22380d301c240fc8b88d690c9a192c0618953208e409a070c02b08960c2c64f925881a70de406940d786f2035a06cc50b0616051c2e1853f1cc5035e10c80d28087010c65940d3861600b400f802b004a3acc659844b0eb5034638f81ad0c9633aa059c7310e6a2a6a04ac2f915b902261068781008902161d9909881032f441f1404980924bbc0144049810202240148095010a156c2b0855500ce049c06585ad0b4601243be8c251c4a0c1410c910d116220ac5d54095809200a404a81270b5a15542d180ad1c4a0c1410c828505b202142ad80670efa2fb437182cd05d6379a04ac081011102160408089005202140568e250aaa168c1828219024e01bc08892090efa324462f8531090e13dc65c4085a412020404280898efa329a042c0290aaa019c3a28127019616b43be85a317ea08c476382f71c4a0362040c029006e1b8a024c77d06a500a61ea8029024e047c87f868b0abe1e0c3be804905a6342a024c68b0ac20252014c77d0d8e1df43c187850aaa00a433b8d0a80531d148fe80d30f0a2a0c0658049022204a41828219063e209c4568067221a00a43a2878501a62a0c0658049022204a41828219063e209c4568067221a020441088370f0615543298aa71392022404290ff05a502164e98a55010a3352044ca5719b2276c04240818166319c4d082d2805300a486b811e8093155406b808101a6)))) (q (q (ReplayFast.packedGroup 6 0xa6033802900ea018401c800702da39fa030c56100c500a601c80070ed21c84030807502da059c6ce8625005101860118059800e003c3b58071066e0202027c0590071008e01c8007009e008c0b68061000e1c8403a80590052014e0b38d9c8047014c00387690ed604440e588010072001c0b6845f00a604440d3804f0e42003c38f802300ca39146f58e7b01d607542628ba915a207cc3f7887309d2103452940538072001c0b6803900a6013c390872300c22ea45688a83022637ca032c7210a2e3eba030c0690e42001c37e87031b3a058476e83d480471c840308dbd15a201940118d9680d3059c003406588ee001a030c00f0e3e1d9c7228ba90dda39fc36f8589024e33d2029c04f0e4200e41b480070e3e01d4014805900a6416c733405982da001a029c7210e3e1c8c5d4846315a2102c060404f8072001c3b480648073003c89a402f800e1c7c390905a804f4c4c5714007800e003c40b40238ab6018a003c023001e1c7c38e802f0cb2001c47480271a7e38a470980e51f8645743d1806b22a23922013c007005e008c013803901ca2f2c38e88e90dbe1c8c3b3800f0ed61c7c11788d903fa196403587a322ba4d7c71140398e3a018447440078e4600e491f82071ad2016438f822f04f21c74474800700c21b7c735935d0f4a46846a08d7a800f003c69f8d6f1c82001c9ae4039805e1964011800f0e3e1dac38e87210ece23a40138d3f1bf6384c01c81ff009e392413c82ad04a6035c8a8806903b611143d186790c82457456c8ae31c8208fc0298475017a10f4722849f0aae0512013c71d11d2009c030c6df1aa5009e38e802311d2009c36f8e22804f00bc38e88e900c200e432c871f26c21fdc8ae91a10f46452c22f9151004e4d749ca8e6a80c31b7c706404f805e008c38086fd0e3a19ac47480c30dbe1c7438f825311d21c8c00787690ece37ec9978099086619e469e84b5009e11d4722402f801e1c7c38e8afd1c921b844744023801e1c7c3b5871d0ece1c8c0178afd211a008c70682a511ce4cba011c00f0e3e1dac3b38723040a008a017c061005e199c74586d901390186017800f1c9100be36d802e809f1c7c38e872115fa2c04569844b273500be38e88e8804f38340078e490e3e1dac38e87670e460ab46bd932f016e127c06e402391b208ba010cad9081a2b2a007c00f011200bc38f871d04a60bac0338a7a801f00bc010800f043a009c01780210e021bf402792e11aa6008c827404f801e00bc0109036801f009c01780210e3e1c74007832d1aa603c4039802308b1003e013802f0e3e1c0437e871d0e4619ac0078d5304a6019c175822f265e34da007c0f100e6008c0074027804200bc3ed87690ece009c0458d84804f009c010802f0fb6018404480750e3e1c74390843505e6166c306804f04a60bac596404f9cea013c7354027804200bc3ed871f0e3a1c8424f8435004e0bac1298e75094239aa013c721004200bc38e807500c21c7c24f843505e6166c391822f004e021c9db932f01320c1406487690ed649346b040898e3e1c8c13c822f0111022e9ca84b48113022413c8027805e01d40458d7b1002354c9ca8026811700bc03a871f0e3a1c8c033932f1ace2004457408984f2022404580c38e3e1c8c7068043019d022e01780210e3e1c0437e871d065a3ba440288f281131da401780210ece021c38f87210112361421a4089810e00bc01087690ece02246c2802f0e3e1c74390829b04f21c8c05b40899c0a09fc718405b8e3a1c84226402f805e1da4403871d00b62be2017c02f0b12032c1bc8e5480b71e04068402180421c7c38e8723013239a43d3402181120de401080890e3e1c7472a858900b60bac069405b8e3e1c74391822f00b5022638f8723018608bc04580890e3a0364706877d265d036606b80208187030c22580208187036417489ed0112008438f871d04a6037c804814d1ce2064c22880e1018637c457c40e18ed21d9c25f40df88a6008206cc77d0115035e38f871d01a7112c129408b81121c7c04580d18e3a2c52044c71f0e460bac117871d011239546ff8067265d022617582ef13da0b9c010845301aa1c7c391822f1ce2112c068806701123832068c71f0e460bac117871d265e033c03a847108da34dc0b68e08819339542388d42818701d438f87210a7a0bcc14181708043008438f871d15fa030c01080c8819f1c7c38e87230495032638e86c30d5a3a2a061c02100ce1b0c7458f370e3a030c35288e881871c74831402185d61c7c38e8723045e00841968e0d0063010c99740218e3e1c8c175822f00421da438e8583100e00bc9978e0926aa2be2017c769100e049c38f871d0c71009e2328e6a8043233c01080c3058e093401785830ece093a010c2c7226603c4010802700e6094486a84470061030e16386bd04a101f63af807d02410306541809314a900a62b38028817f173c88a402b90461e1401540b7813210ca05ac299011d01b61d983d7264501261658328808b136c01b869525a63d3c2aa861d070a4b544848755015a02fc383870900da2884327923d04322df420184370c2e012472f93e726f602d405b835f0eb20112024d2d509b6242405683850eaa1c245108b7d0d2a193c383806d017e10dc30b93a11c0e01240b7408d8f7a0f7404640bf804643846ea8cb519c5) (q (ReplayFast.packedGroup 6 0x328400bc0170b92010c34f875d00cd005e02381270036237444988391046236c199849f0086003c0198017003a00fc27c862b0c5a1df45308181212a366c8f285a70bca078415d83c7091617c4422401d80761df40938043003a2b9201dc1270036237443b804900ea003c10881148067049c021803b003a2a94555805d0222049c01d80470b12006c46e88a9129a100c3158f95006627ac3c2858b154d0176093858900362374454805d00c600ec8898aab0c56049c021801d154a00ce38884f3008e0c4c093801b11ba208c46d80430e4e1e4418a8785006600b2031c1270b12006c46e88a9221a1df4607405d88062534555403b824e006c46e8877009201d400782110075015e021803311a101260248127003623842c480430e8a389429591fc80931d142a74047808e010c093869f00920dd405f90fe8093049c2c4801b11ba22a40218047076a477c10c910d031e0ed48ef886526ee02b434f8417168a12dc3b1849107fe3f32023c127003623842c480430d3e2a1c02385052051011e1d880438efa010c5a78043024e006c46e88a90b1218f494c8047015a47ac03782191c5e19242018d1d00ba056c5e34047824e010c2c480cb003623744b08a868087049c00d88dd1152162431e910d043247ac021403f8e4e04da01ac93f0199008620380748033000c1d9875f0ec21d743b1800f007e00641de82a5067e0f8c1f38c4d1afe409c3d881c502ce181200cc03f0eba003c1d98047014a006401080350ea61f442cf87fc80431d8c1d98019038a0f0c01f80470ec21d7438787070ebe1c4400181671002056c0b483e1121219440108a3d1dba04f42268e7c80430ecc01f804710021d8c00c81c502ce24240b483c302b6000c3ae87070e22032c1908e5122d2113200cc3b3007e011c05282e30e1e1d8438880032396442c0248801121244ec328801901960de47008efb0042393a00cc75d0ebe475463d80188093442c8e5875d0e0e1c4401a816f0fa20da41bc8385016a023476e812a808f1d8c3b0875f1f8a247c0e3403f8ec61c4c1d9830d007e0a6402381c6807f1d8c3ae875f00060ecc0d3833f07c63134876806d204e029414987b1007e1e4c0c187bb0f2e1f443e080eb2386017c8329274807f1d8c3ae875f07660f8c036829300060cfc1f383851ada1c4c1868761043e059c0e2891f23aa47a446c804909b60b7412b81f50d5900d63ae875f245a00641ee83d1147900be2c992d28007200c9c38003005e1fd40019387100600bc21a80ad2162174430682790766069c04082531f7639b405880670fd61fa48c091a100ae363478c80db012200fc01a8fd3014e3a9a02bce6d1002018c14e8ea71fa605448094003a70e174434e8003085a019403b809f00ae0034823857f0a31015e065837900ad008610c808f00422c02040c081037a20043df408b8ab201d2043c087160202262d1855501060f2a043c36901962a22017c245005d00ce34f85cf00cd005e8ec91e70432005a003c0070065020e00387fe8103001c3624073800e1482038c0071e5d01ae0038cb680d3001c5fe4067800e41ca032c00712cd018e003829e80c3001c59b405d85fe113c8f583730d5249ea02dc7450f0a4844049924a80b31724007405193f223d2017c0070ba20ec434f802f00a23cbc0528a031782247c1198fc480a74b4c05d8c8f21cd013e34c8b8c80531024014404b89c201d201cc40b00e900be003805c804b103433e846a801f003c0128aec80530e7403a4025a5a6165c0418ae680471a5440c91b9084a32d44a38c62801f1df45774007800e00e43b480250aaa059c3128023001e1d9c37480290e3e1c74390802f15fa112c226402f8046003c3b386e9004a1da43b5871d0e423a2c72482550db2018c2998c8c805301d40128023001e1c7c38e87670dd200bc12984611cd50096011800f0ece1ba402780231d02003c7228e7f0da60272011c02300c2001c01c87670ed6059c0b681610ed2095473f8dbb15663a12011c00700721d9c02c871f0e4608bc0b3800f0052008c38e87210dda398457e8ad91c72112c26b8477004a202c71d937502261134029402580c2003c3b3871f0e460164003822f0ed6012c6b480250ed212d402d8d5680c3001c01c87670ed6016438f8723045e012c6b4800f004a05840768f77068a00a437e870517a20d9c030405b80b2001c02580391ad2081c3b3876b0e3e1c8c11781670ed20714007802501da45c47bb87050e0616ec79880d505ae09ea02cc039000e05b402c805b00ca39fa02dc0630a661da4312805a80cb01640148023000e11dc0328069001e1d9c376871d0e42145c0338cad0dbe37ea034c0630a66003c3b386ed0052008c38e87210e46390436f844d270e0692033c71f0e3a1c8428b86411949019600787670dda1c7c38e8e451c12399c36f86411a29014e003816d00a5016601480230072001c3b4871f0ed61c743b381671b120954580864108ee365a014c007001e1dac3b38059005220041564059a6da001a014c0071002001c01c816702da01d401187690ed61c7439081cb005201640328dd91ace38240d7833100c50196011871f0e3a1c8c9974059801e36246c98281002500a603a80070e3e1c743908723169a2ccc136840b20b6365a011c02300b200a2030c00700e2003c3b58b910101) (ReplayFast.packedGroup 6 0x361d9800706aa048425e400b80023d3c00083b300320f9c0038b0706aa0184317400780020ecc00d80070bae185c0298085013600341f34007800e000430e83550129001e00083b31e9e136c3aa870d00a20d5404283e705920bbc0908c4d18060004299835500363d3c04283b307ce136c1778121008a25a46048005045e0044009801506ca1fd421a816f024a02ac00381c706ae002c4b780930bba0832008c001076602147a784db00364b4c4008169020a0c5c03e862e801b00041c292d30ec2003487380108047000400283551ced006e4848000802f01141c64013a5aa0002008c00107b6498451d8c4d147a001c047926f0c09002e03a80b71d49002605a804b1589001e0f2862e800b002c000c00125de05d2000c8e502ea0f2c01b8009005e00441d3875f00e600040028007186e2d8c5e3400780120e9c1e5875f00e600dc017800109b608bc0188081001e00ac01d806d081a004c4898f3a800b0f2c0078037000a00241d3875f00e600bc26d800702ce00a2004c017079617441d980370002136c0028369003607140bd80088037005c002816b0b45005e1e580370002136c01880111c4a02042008a6f0056013c949803a80230f2c01b800109b600141178031001e004434b85cf002e362c03980692541005e0b58a2680230f2c01b800109b608bc018800f00ca10d479d80af00da3be2002c00500020f2c26d8067045d00161e5800500ce05d41e584db000200c40408011003600fc0158a6f001e1e7c00b857b00710016008802b00020f2c26d8555000a05d40078016800b00dc002807e802f29bc00d803f05ee020401880250076289c0ba4011800229bc1e584db0056009c0ba8037001e02040188017002215540458807144e0244021803a802f00dc26d90f703f600bc00b82d9007e0774200401189ea29bc027851b071621fc17a882b00f60c7a000c17506fe0ebc05683cb09b600dc0088001009a143a000c3cb06fe00441d780ad00020ccc2874011806e02b426d83010fba26c402a91470ade0f3471e880680030c4c01e80ad075e143c0568e250796136c01b91eb174a113c8a3806f216a10041bf92a70002017c0fe83891e560eec046802b010210f4008803500b6015c12d840d1ff9004620083cb006e020400784f50a6213d41e580370102100431580ad0c1a0dfc26d843d23ba011c909807900823ff47ff872d081e101426180bb10da004417e8612803f146c7c5802c8037006c00f81210eda49f200dc3cb02ea008c34b801a80470f2c0ba80a900460e9c041803b006e43dc007808100d6086c01982f50092010e20680868067020410d800f0c1a01ac2998025063a2924021804900e2209c41088290e5e137441687e3050e126c0da81b305b2073c073806302fe37b44fe8340804b103418e9229105221f4012402980da004a011c3cb00520ea4180805d015a008c0ba83a50aa615bc46583cd2689008e1d483010ebe01ac01b8133004602c400288cb013e0282014c75f00d600cc5118ed9074e38ac908800f00e6020c94380291b0621ec431807724ad020e048808280d74bbc035407789061002035c73902e9007e00f806a80bb379402e402f803e04840448080803f000c1b6400fa5de003c03b802f003e01dc088806f0faa1654142833506fe38dc0f481728107028c1924077a5de003c0568355003f01dc027400f801e42c41e5400f876604446c68949001e0f9c0a089010b46007c04b8bd12165007e1d981111b1a000c2e881c51292003c0a0801f00e602ac06380a50aaa079c01b8083013202042be80a6814b0ecc0888d8d000617440e28949001e0f9c0a0801f00e602ac1bc90ee803f079c01b876121b6474c75e856f0f2a26d4374400f8ba20ecc0e281e71202425c26c92150ba20ecc0e285a30aaa079c4809097001e0bbc01b80031b1a01cc055801f014a020c2cb808080cf00dc0ba4029a50e00dc040802900cd02ee22f84e680eb11c403a40b788c601d205ac4e500e902c62ce85d8814f167430540a58b3a4362007c5f5001d028e2f9800e813f066c0074099832e003a049c5cb001d02462e2800e811f1d74007407b819601ea046c21923d600c2043d2291b06191c43f86f7248d005e00b80868103005c580407f802e158a03cc017014501de00b8078807b005c01e4009802e0022038c0170a5901b600b847280cf005c5044065802e0a6a031c01717ad017600b895c80b7005c5f94057802e3172027c0171431012600b8bb4808f005c6434043802e32c2020c01717cd00fe00b8aac8077005c5654035802e2ce2019c017163100ae00b8ad8803b19c403a401b8b9e019200cc01900e1005e3c2801703b22dd401b88e6802f01fc00e8165024e162400d88dd1152005c0158305043200ca015c127003623744548589003a010c1dc85d5005600ec3248403018a03347ca8111006a0a840e5403b843200d2015c04300561c44699801c806b005c047402b824e00740b28017003a023c01d85890036237445482190c92100c2048075132e191437b802a8067208c01a401d824e00cc00e801b11ba22a42c4801700861d1401d842b04320c1400191f28077007400b8c848067356400ec4db0085005e02181270b12011c189804900ea005c3af83ab060e007401980730082013c02d4033802e1d7c02b401d8086))) (q (ReplayFast.packedGroup 3 0x1c0048ad1152e13d406582db003d001e000800d0016000c01192d30aaa004c0038a911542281c05985e12142461a003c001000e0b6c06580030046003c3c08a1b1fba2aba007c0130b99001e000800300262424414887d001e1734000802325a61554003400f80020d5400b400d8002004c1aa89090c3a000c01192d30aaa2b745078acf1526044c06582db154a0a448f3803910522b7c43e851b00020114484861d0016008c96985550df213dc20e8021016a316c34d8059048d002e4b480008013003c0018023002629fc5684007a10a461c01c8a1480070034003801b0016000c004809c801b00040068f4f0001) (q (ReplayFast.packedGroup 2 0x8c969855510ea21fc440882b0012243c50d85e1226100260008875110221ec45984f5000e001439a890900164b4c2aa8781161214e419c8787013a0114581801d0479001e000800500260d54005802325a61554579800915a22bec27a851b10ea4a14578804501710016000801306aa4b4c2aa8005001a) (ReplayFast.packedGroup 1 0x20e14000861d06aa025400980070b9a001c0018023000a461c9c840058002001c00287350006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40321 : (runProg 6 (evenMask 217) (s40321,get4 s40321 0) p40321).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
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
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  intro h20 h40 h64 h76 h80 h84 h96 h99 h104 h116 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u35 := (R u99 Z1765 99)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s40321 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,Z7649,(R u1 Z3 1)⟩,⟨(R u1 Z817 1),(R Z4732 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),(R Z5571 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2448 u127 127),Z6364,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3716,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,(R (R Z5079 u20 20) u84 84),Z1088,Z1088⟩,⟨Z1876,(R (R Z5749 u117 117) u127 127),Z1876,Z1876⟩,⟨Z2687,Z6698,Z2687,Z2687⟩⟩,⟨⟨(R u65 Z421 65),Z4096,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),(R (R Z5181 u20 20) u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2115 121),(R Z5846 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2951 121),(R Z6957 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z609,Z4396,Z609,Z609⟩,⟨(R u96 Z1433 96),Z5397,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2276,Z6104,Z2276,Z2276⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7299 u80 80),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3563,(R Z7764 u116 116),(R u65 Z22 65)⟩,⟨Z897,(R Z4936 u127 127),Z897,Z897⟩,⟨Z1746,(R Z5668 u117 117),Z1746,Z1746⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6440,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z291,Z3756,Z291,Z291⟩,⟨Z1121,(R (R (R Z5101 u20 20) u84 84) u127 127),Z1121,Z1121⟩,⟨(R u40 Z1925 40),Z5772,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2821 u117 117),Z6857,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z473,(R (R Z4164 u20 20) u84 84),Z473,Z473⟩,⟨Z1315,(R Z5221 u127 127),Z1315,Z1315⟩,⟨Z2164,(R Z5867 u127 127),Z2164,Z2164⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7051 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z649,Z4528,Z649,Z649⟩,⟨Z1497,(R Z5430 u127 127),Z1497,Z1497⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6162 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3341,Z7340,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z941 u20 20),(R Z5011 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u99 Z1792 99),(R Z5694 u117 117),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨Z2576,Z6502,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z318 71),Z3808,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,Z5800,Z1977,Z1977⟩,⟨Z2858,Z6892,Z2858,Z2858⟩⟩,⟨⟨(R Z517 u12 12),Z4211,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1364,Z5290,Z1364,Z1364⟩,⟨Z2222,Z5988,Z2222,Z2222⟩,⟨(R u121 Z3060 121),Z7114,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z699 u80 80),Z4623,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1571,Z5483,Z1571,Z1571⟩,⟨Z2346,(R Z6236 u80 80),Z2346,Z2346⟩,⟨Z3388,Z7491,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z141,Z3671,Z141,Z141⟩,⟨Z1041,(R (R Z5053 u117 117) u127 127),Z1041,Z1041⟩,⟨(R u40 Z1829 40),Z5725,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2652,(R Z6596 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z339 7),Z3862,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5162 u20 20) u84 84),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u40 Z2042 40),Z5829,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u64 (R u40 Z2898 40) 64),Z6923,(R u64 (R u40 Z2898 40) 64),(R u64 (R u40 Z2898 40) 64)⟩⟩,⟨⟨(R u76 Z580 76),Z4313,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1390,Z5356,Z1390,Z1390⟩,⟨Z2250,Z6040,Z2250,Z2250⟩,⟨(R u126 Z3197 126),Z7217,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4667,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z5534,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2407,(R Z6308 u80 80),Z2407,Z2407⟩,⟨Z3454,Z7588,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3524,(R Z7676 u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R Z4907 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,(R Z5580 u127 127),Z1724,Z1724⟩,⟨(R Z2452 u127 127),Z6386,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨Z259,Z3726,Z259,Z259⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5085 u20 20) u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1893,Z5754,Z1893,Z1893⟩,⟨Z2735,Z6708,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z428 65),(R Z4120 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2123 121),Z5850,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2955 121),Z6976,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z621,Z4412,Z621,Z621⟩,⟨Z1461,(R Z5402 u127 127),Z1461,Z1461⟩,⟨Z2280,Z6114,Z2280,Z2280⟩,⟨Z3317,Z7308,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3569,Z7795,(R u65 Z30 65)⟩,⟨Z909,(R Z4965 u127 127),Z909,Z909⟩,⟨Z1753,Z5673,Z1753,Z1753⟩,⟨(R u57 Z2509 57),Z6450,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z295,Z3776,Z295,Z295⟩,⟨Z1126,(R (R Z5110 u20 20) u84 84),Z1126,Z1126⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5784 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2828,Z6862,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4172 u20 20) u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1336,Z5256,Z1336,Z1336⟩,⟨Z2183,(R (R Z5871 u117 117) u127 127),Z2183,Z2183⟩,⟨(R u57 Z3022 57),Z7058,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z653,(R Z4552 u127 127),Z653,Z653⟩,⟨(R u126 Z1533 126),Z5456,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2321 u61 61),(R Z6176 u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3355,Z7374,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3610,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z961,(R Z5020 u127 127),Z961,Z961⟩,⟨(R u99 Z1797 99),(R Z5702 u117 117),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6526 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z324 71),Z3824,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),(R (R Z5145 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1992 7),Z5809,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6898,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4240 u117 117),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1373,Z5296,Z1373,Z1373⟩,⟨(R u99 Z2230 99),Z5998,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u64 Z3088 64),(R Z7150 u116 116),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z703,Z4639,Z703,Z703⟩,⟨(R u96 Z1580 96),Z5492,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u126 Z2382 126),Z6252,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3417,(R Z7510 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3689,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1049,(R (R Z5057 u20 20) u84 84),Z1049,Z1049⟩,⟨Z1833,(R Z5734 u117 117),Z1833,Z1833⟩,⟨(R u99 Z2659 99),Z6618,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z3875,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u96 Z1222 96),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u40 Z2052 40),(R (R Z5834 u117 117) u127 127),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6934 u80 80),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u76 Z587 76),Z4336,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1394,Z5371,Z1394,Z1394⟩,⟨Z2259,Z6048,Z2259,Z2259⟩,⟨(R u126 Z3205 126),Z7256,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4679 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,(R Z5541 u127 127),Z1659,Z1659⟩,⟨Z2417,(R Z6328 u80 80),Z2417,Z2417⟩,⟨Z3470,Z7594,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3533,(R Z7695 u116 116),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R (R Z4913 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1734,Z5584,Z1734,Z1734⟩,⟨Z2461,Z6404,Z2461,Z2461⟩⟩,⟨⟨Z268,Z3733,Z268,Z268⟩,⟨Z1107,(R (R Z5092 u20 20) u84 84),Z1107,Z1107⟩,⟨Z1898,(R Z5760 u127 127),Z1898,Z1898⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6749 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z440,(R (R Z4131 u20 20) u84 84),Z440,Z440⟩,⟨Z1282,(R (R Z5190 u20 20) u84 84),Z1282,Z1282⟩,⟨Z2131,(R Z5857 u117 117),Z2131,Z2131⟩,⟨(R u121 Z2959 121),Z6993,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z629,Z4477,Z629,Z629⟩,⟨Z1475,(R Z5416 u127 127),Z1475,Z1475⟩,⟨(R u76 Z2284 76),Z6124,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3321,Z7329,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3581,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z913 u84 84),(R Z4978 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1757,Z5680,Z1757,Z1757⟩,⟨(R u121 Z2535 121),Z6462,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3783,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R (R Z5127 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1968,(R Z5788 u127 127),Z1968,Z1968⟩,⟨Z2834,Z6884,Z2834,Z2834⟩⟩,⟨⟨Z483,(R (R Z4180 u20 20) u84 84),Z483,Z483⟩,⟨Z1340,(R Z5267 u127 127),Z1340,Z1340⟩,⟨Z2188,Z5964,Z2188,Z2188⟩,⟨(R u57 Z3032 57),(R Z7070 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4579,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5463 u127 127),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2330,Z6192,Z2330,Z2330⟩,⟨Z3373,(R (R Z7409 u80 80) u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z968 u67 67) u84 84),Z5034,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u99 Z1805 99),(R Z5706 u127 127),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R Z2608 u116 116),Z6556,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),Z3835,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R (R Z5150 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2018 71),(R Z5815 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u40 Z2884 40),Z6905,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨Z531,Z4267,Z531,Z531⟩,⟨Z1379,Z5310,Z1379,Z1379⟩,⟨(R u99 Z2235 99),Z6020,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R Z3095 u58 58),Z7176,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4648 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 Z1585 96),(R Z5503 u117 117),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u126 Z2390 126),Z6280,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,Z7543,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3694,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1072 u117 117),(R (R Z5066 u20 20) u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u40 Z1837 40),Z5738,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2669,Z6660,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4052 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1231 u84 84),(R (R Z5172 u20 20) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u40 Z2056 40),Z5838,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u57 Z2940 57),(R Z6940 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4356 u117 117),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u32 32),(R Z5381 u127 127),(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R (R Z1420 u12 12) u20 20) u32 32)⟩,⟨(R Z2268 u12 12),Z6060,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u126 Z3209 126),(R Z7281 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z4715 u117 117),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5552,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2427,(R (R Z6342 u80 80) u116 116),Z2427,Z2427⟩,⟨Z3493,(R Z7603 u116 116),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3547,Z7742,(R u1 Z17 1)⟩,⟨Z864,(R (R Z4919 u20 20) u84 84),Z864,Z864⟩,⟨Z1740,Z5661,Z1740,Z1740⟩,⟨(R u40 Z2472 40),Z6412,(R u40 Z2472 40),(R u40 Z2472 40)⟩⟩,⟨⟨Z287,Z3739,Z287,Z287⟩,⟨Z1114,(R (R Z5096 u20 20) u84 84),Z1114,Z1114⟩,⟨(R Z1920 u117 117),(R Z5767 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2813 126),Z6818,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4147 u20 20) u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5206,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5862 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),(R Z7014 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z641,Z4503,Z641,Z641⟩,⟨Z1487,Z5423,Z1487,Z1487⟩,⟨(R u76 Z2288 76),Z6146,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3326,Z7334,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R Z5001 u127 127),Z917,Z917⟩,⟨Z1761,(R Z5689 u117 117),Z1761,Z1761⟩,⟨(R u121 Z2548 121),Z6484,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3801,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),(R (R Z5132 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1973 u104 104),(R Z5795 u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2840,Z6888,Z2840,Z2840⟩⟩,⟨⟨Z491,(R (R (R Z4188 u20 20) u84 84) u127 127),Z491,Z491⟩,⟨Z1349,Z5283,Z1349,Z1349⟩,⟨(R Z2213 u35 35),Z5976,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u121 Z3047 121),(R (R Z7080 u80 80) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z684,Z4596,Z684,Z684⟩,⟨(R u126 Z1546 126),Z5473,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2339,Z6224,Z2339,Z2339⟩,⟨Z3382,(R Z7452 u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1027,Z5040,Z1027,Z1027⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5716 u127 127),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2613,Z6572,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z335 7),Z3854,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,(R (R Z5155 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u71 Z2023 71),Z5820,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u40 Z2888 40),Z6919,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R Z545 u67 67),Z4288,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1386,Z5325,Z1386,Z1386⟩,⟨Z2244,Z6030,Z2244,Z2244⟩,⟨(R Z3121 u116 116),(R (R Z7200 u80 80) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4660 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 Z1633 96),(R Z5508 u127 127),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2396,(R Z6294 u80 80),Z2396,Z2396⟩,⟨Z3441,Z7568,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3710,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R (R Z5070 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u99 Z1853 99),Z5744,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2677,Z6672,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z392 1),Z4080,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R (R Z5176 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),(R Z5842 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2947 57),Z6951,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4380,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5390,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u76 Z2272 76),Z6092,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3231,(R Z7294 u80 80),Z3231,Z3231⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z4724,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5562 u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2432,Z6356,Z2432,Z2432⟩,⟨Z3501,(R Z7641 u116 116),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3519,(R Z7650 u116 116),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R (R Z4904 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R Z5577 u117 117),Z1712,Z1712⟩,⟨Z2449,Z6368,Z2449,Z2449⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3718,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5081 u20 20) u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1879,Z5750,Z1879,Z1879⟩,⟨(R Z2689 u20 20),Z6700,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4108 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2117 121),(R Z5847 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2952 121),Z6961,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z615,Z4399,Z615,Z615⟩,⟨(R u76 Z1436 76),(R Z5399 u117 117),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u76 Z2277 76),Z6106,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7303 u80 80),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3564,Z7765,(R u65 Z23 65)⟩,⟨Z899,Z4950,Z899,Z899⟩,⟨Z1749,Z5670,Z1749,Z1749⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z6442 u116 116),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z292,Z3757,Z292,Z292⟩,⟨Z1123,(R (R Z5104 u20 20) u84 84),Z1123,Z1123⟩,⟨(R u40 Z1928 40),(R Z5773 u127 127),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2825,Z6859,Z2825,Z2825⟩⟩,⟨⟨Z476,(R (R Z4167 u20 20) u84 84),Z476,Z476⟩,⟨Z1322,Z5227,Z1322,Z1322⟩,⟨Z2171,(R Z5868 u127 127),Z2171,Z2171⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7054,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z650,(R Z4539 u117 117),Z650,Z650⟩,⟨Z1498,Z5447,Z1498,Z1498⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6164 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3351,(R Z7341 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3606,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z942 u20 20),Z5012,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u99 Z1793 99),Z5696,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6512,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),Z3809,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),(R (R Z5138 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5801 u127 127),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6893,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R Z518 u12 12),Z4221,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1369,(R Z5291 u127 127),Z1369,Z1369⟩,⟨(R u99 Z2223 99),Z5990,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R Z3069 u127 127),(R Z7116 u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z700 u80 80),Z4624,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1574 u32 32),(R Z5487 u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2347,Z6240,Z2347,Z2347⟩,⟨Z3390,Z7493,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3675,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1044,Z5054,Z1044,Z1044⟩,⟨(R u40 Z1830 40),Z5730,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u99 Z2655 99),Z6600,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u7 Z340 7),Z3864,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1210 96),(R (R Z5163 u20 20) u84 84),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u40 Z2044 40),(R Z5831 u127 127),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2908,Z6924,Z2908,Z2908⟩⟩,⟨⟨(R u76 Z581 76),Z4316,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1391,Z5361,Z1391,Z1391⟩,⟨Z2253,(R Z6042 u80 80),Z2253,Z2253⟩,⟨(R u126 Z3198 126),Z7229,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4668,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z5537,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2411,(R Z6312 u80 80),Z2411,Z2411⟩,⟨Z3456,Z7589,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3527,(R Z7683 u116 116),(R u1 Z9 1)⟩,⟨(R u65 Z847 65),(R (R Z4909 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1726,(R Z5581 u117 117),Z1726,Z1726⟩,⟨(R Z2453 u127 127),Z6392,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨Z262,Z3727,Z262,Z262⟩,⟨Z1103,(R (R Z5086 u20 20) u84 84),Z1103,Z1103⟩,⟨Z1894,(R Z5757 u117 117),Z1894,Z1894⟩,⟨Z2738,(R Z6710 u116 116),Z2738,Z2738⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4123 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5187 u20 20) u84 84) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2125 121),(R Z5851 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2956 121),Z6978,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z623,Z4416,Z623,Z623⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5413 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u76 Z2281 76),Z6116,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3318,Z7309,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3570,(R Z7813 u116 116),(R u65 Z31 65)⟩,⟨Z910,Z4968,Z910,Z910⟩,⟨Z1754,(R Z5676 u117 117),Z1754,Z1754⟩,⟨(R u57 Z2512 57),Z6452,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z296,Z3778,Z296,Z296⟩,⟨Z1127,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1127,Z1127⟩,⟨Z1957,(R (R Z5785 u117 117) u127 127),Z1957,Z1957⟩,⟨Z2829,(R Z6872 u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u76 Z480 76),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1337,(R Z5257 u127 127),Z1337,Z1337⟩,⟨Z2185,(R Z5872 u127 127),Z2185,Z2185⟩,⟨(R u57 Z3029 57),Z7059,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z654,Z4555,Z654,Z654⟩,⟨(R u126 Z1535 126),Z5457,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2322,Z6180,Z2322,Z2322⟩,⟨Z3357,(R Z7375 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3611,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z964 u67 67) u84 84),Z5022,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u99 Z1799 99),(R Z5703 u117 117),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2596,Z6532,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z325 71),Z3825,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R (R Z5146 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1993 7),(R Z5812 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2876 u127 127),(R Z6899 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u76 Z525 76),Z4243,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1375,(R Z5297 u127 127),Z1375,Z1375⟩,⟨(R u99 Z2232 99),Z6000,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u64 Z3089 64),(R Z7170 u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R Z704 u80 80),Z4640,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u96 Z1581 96),(R Z5493 u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u126 Z2384 126),Z6256,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3420,(R Z7520 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3690,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1054,(R (R Z5063 u20 20) u84 84),Z1054,Z1054⟩,⟨Z1834,Z5735,Z1834,Z1834⟩,⟨(R Z2661 u116 116),(R Z6622 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z3880,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u96 Z1223 96),(R (R Z5169 u20 20) u84 84),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u40 Z2053 40),Z5835,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6936 u80 80),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z588 76),Z4340,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1398,(R Z5372 u127 127),Z1398,Z1398⟩,⟨(R Z2264 u12 12),Z6052,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3206 126),Z7262,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4683,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),Z5549,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2423,(R Z6334 u80 80),Z2423,Z2423⟩,⟨Z3471,(R Z7595 u116 116),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3534,(R Z7710 u116 116),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R (R Z4914 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1735,(R Z5586 u127 127),Z1735,Z1735⟩,⟨(R u64 (R u40 Z2462 40) 64),Z6406,(R u64 (R u40 Z2462 40) 64),(R u64 (R u40 Z2462 40) 64)⟩⟩,⟨⟨Z269,Z3735,Z269,Z269⟩,⟨Z1108,(R (R Z5093 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1899,Z5761,Z1899,Z1899⟩,⟨(R Z2745 u61 61),(R Z6764 u80 80),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z459,(R (R Z4132 u20 20) u84 84),Z459,Z459⟩,⟨Z1288,(R (R (R Z5191 u20 20) u84 84) u127 127),Z1288,Z1288⟩,⟨Z2136,(R Z5858 u117 117),Z2136,Z2136⟩,⟨(R u121 Z2960 121),Z6995,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z631,Z4485,Z631,Z631⟩,⟨Z1481,(R Z5417 u127 127),Z1481,Z1481⟩,⟨Z2285,Z6126,Z2285,Z2285⟩,⟨Z3322,(R Z7330 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z35,Z3583,Z35,Z35⟩,⟨(R Z914 u84 84),Z4991,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1758,Z5685,Z1758,Z1758⟩,⟨(R u121 Z2541 121),Z6464,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3789,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R (R Z5128 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1969,Z5789,Z1969,Z1969⟩,⟨Z2836,Z6885,Z2836,Z2836⟩⟩,⟨⟨Z484,(R (R Z4183 u20 20) u84 84),Z484,Z484⟩,⟨Z1341,Z5275,Z1341,Z1341⟩,⟨Z2189,Z5968,Z2189,Z2189⟩,⟨(R u57 Z3033 57),(R Z7072 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4587 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5466,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2332,Z6196,Z2332,Z2332⟩,⟨Z3375,(R Z7413 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z969 u67 67),(R Z5035 u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 Z1808 99),(R Z5707 u127 127),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R Z2610 u116 116),Z6560,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3837,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R (R Z5151 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),(R Z5816 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2885,(R Z6915 u116 116),Z2885,Z2885⟩⟩,⟨⟨Z532,Z4272,Z532,Z532⟩,⟨Z1381,(R Z5311 u127 127),Z1381,Z1381⟩,⟨Z2238,(R Z6022 u116 116),Z2238,Z2238⟩,⟨(R (R Z3118 u116 116) u128 128),Z7185,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z4649,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1590,(R (R Z5505 u117 117) u127 127),Z1590,Z1590⟩,⟨(R u126 Z2391 126),Z6284,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,(R Z7544 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3696,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1073 u117 117),(R (R Z5067 u20 20) u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1838,Z5740,Z1838,Z1838⟩,⟨Z2671,Z6664,Z2671,Z2671⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4056,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1235,(R (R Z5173 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2083,(R Z5839 u117 117),Z2083,Z2083⟩,⟨(R u57 Z2941 57),(R (R Z6944 u80 80) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4364,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u96 Z1421 96),Z5382,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2269,Z6064,Z2269,Z2269⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7290 u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z780 u12 12),(R Z4716 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1692 65),Z5557,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2428,(R (R Z6344 u80 80) u116 116),Z2428,Z2428⟩,⟨Z3495,Z7604,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3548,(R Z7746 u116 116),(R u1 Z18 1)⟩,⟨Z882,(R (R (R Z4920 u20 20) u84 84) u127 127),Z882,Z882⟩,⟨Z1741,(R Z5662 u127 127),Z1741,Z1741⟩,⟨(R u64 (R u40 Z2474 40) 64),Z6416,(R u64 (R u40 Z2474 40) 64),(R u64 (R u40 Z2474 40) 64)⟩⟩,⟨⟨Z288,Z3741,Z288,Z288⟩,⟨Z1115,(R (R Z5097 u20 20) u84 84),Z1115,Z1115⟩,⟨(R Z1921 u117 117),Z5768,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z2815 126),Z6821,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4148 u20 20) u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5214,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5864 u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2964 121),(R Z7034 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z644,Z4519,Z644,Z644⟩,⟨Z1490,Z5426,Z1490,Z1490⟩,⟨Z2289,Z6148,Z2289,Z2289⟩,⟨Z3328,Z7335,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,Z5004,Z935,Z935⟩,⟨Z1762,Z5690,Z1762,Z1762⟩,⟨(R Z2556 u117 117),(R Z6488 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 Z315 7),Z3803,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R (R Z5133 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1974 u104 104),Z5796,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2848,Z6889,Z2848,Z2848⟩⟩,⟨⟨Z493,Z4196,Z493,Z493⟩,⟨Z1353,(R Z5284 u127 127),Z1353,Z1353⟩,⟨(R u99 Z2217 99),Z5980,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u121 Z3048 121),Z7087,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z685,(R Z4607 u117 117),Z685,Z685⟩,⟨Z1553,Z5474,Z1553,Z1553⟩,⟨Z2342,(R Z6226 u116 116),Z2342,Z2342⟩,⟨Z3384,(R (R Z7466 u80 80) u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3661,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,(R Z5041 u127 127),Z1032,Z1032⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5722,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2620,Z6580,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z336 7),Z3858,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R (R Z5156 u20 20) u84 84) u127 127),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u40 Z2035 40),Z5821,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u64 (R u40 Z2895 40) 64),Z6920,(R u64 (R u40 Z2895 40) 64),(R u64 (R u40 Z2895 40) 64)⟩⟩,⟨⟨(R u76 Z574 76),Z4304,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1387,(R Z5326 u127 127),Z1387,Z1387⟩,⟨Z2245,Z6032,Z2245,Z2245⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7201 u80 80),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4661,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1634 96),Z5524,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2401,(R Z6296 u80 80),Z2401,Z2401⟩,⟨Z3443,Z7569,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3712,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R (R Z5071 u20 20) u84 84),Z1077,Z1077⟩,⟨Z1859,Z5745,Z1859,Z1859⟩,⟨Z2678,Z6690,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z398 1),Z4087,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1250 57),(R (R (R Z5177 u20 20) u84 84) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2100 57),(R Z5843 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6953,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z599,Z4383,Z599,Z599⟩,⟨(R u96 Z1427 96),Z5394,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2273,(R Z6094 u116 116),Z2273,Z2273⟩,⟨(R Z3237 u61 61),(R Z7295 u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R Z4727 u127 127),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5563,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2434,Z6358,Z2434,Z2434⟩,⟨Z3503,Z7643,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3521,Z7659,(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R (R Z4905 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1720,Z5578,Z1720,Z1720⟩,⟨(R Z2450 u127 127),Z6370,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3719,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5082 u20 20) u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1885,(R Z5751 u127 127),Z1885,Z1885⟩,⟨(R Z2691 u20 20),(R Z6702 u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u65 Z424 65),Z4116,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),(R (R Z5184 u20 20) u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2119 121),(R Z5848 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2953 121),Z6972,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z618,(R Z4405 u117 117),Z618,Z618⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5400,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u76 Z2278 76),Z6108,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R (R Z7305 u80 80) u116 116),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3566,Z7767,(R u65 Z28 65)⟩,⟨Z907,(R Z4951 u127 127),Z907,Z907⟩,⟨Z1750,(R Z5671 u127 127),Z1750,Z1750⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z6444 u116 116),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z293,Z3763,Z293,Z293⟩,⟨Z1124,(R (R Z5106 u20 20) u84 84),Z1124,Z1124⟩,⟨Z1931,Z5777,Z1931,Z1931⟩,⟨Z2826,Z6860,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4168 u20 20) u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1328,(R Z5231 u117 117),Z1328,Z1328⟩,⟨Z2177,(R Z5869 u117 117),Z2177,Z2177⟩,⟨(R u57 Z3019 57),Z7055,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z651,Z4543,Z651,Z651⟩,⟨Z1499,Z5452,Z1499,Z1499⟩,⟨(R (R Z2319 u46 46) u61 61),Z6168,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3352,Z7359,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3608,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z943,Z5014,Z943,Z943⟩,⟨(R u99 Z1794 99),(R Z5697 u127 127),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6518,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),Z3822,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R (R Z5141 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5804,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6895,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z519,Z4236,Z519,Z519⟩,⟨Z1370,(R Z5294 u117 117),Z1370,Z1370⟩,⟨(R u99 Z2224 99),Z5992,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3071,(R Z7126 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R Z701 u80 80),(R Z4635 u117 117),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1577 u32 32),Z5488,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u126 Z2377 126),Z6244,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3413,Z7506,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3677,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1046,(R Z5055 u127 127),Z1046,Z1046⟩,⟨(R u40 Z1831 40),(R Z5731 u127 127),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u99 Z2656 99),Z6608,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z3866,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1212,(R (R (R Z5164 u20 20) u84 84) u127 127),Z1212,Z1212⟩,⟨(R u40 Z2047 40),(R Z5832 u117 117),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6929,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z582 76),Z4328,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1392,(R Z5362 u127 127),Z1392,Z1392⟩,⟨Z2254,(R Z6044 u80 80),Z2254,Z2254⟩,⟨(R u126 Z3199 126),(R Z7246 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4671 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z5538 u117 117),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2412,(R Z6316 u80 80),Z2412,Z2412⟩,⟨Z3458,Z7591,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3530,Z7686,(R u1 Z10 1)⟩,⟨(R u65 Z849 65),(R (R Z4910 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,(R Z5582 u117 117),Z1729,Z1729⟩,⟨Z2454,(R Z6394 u116 116),Z2454,Z2454⟩⟩,⟨⟨Z265,Z3729,Z265,Z265⟩,⟨Z1105,(R (R (R Z5087 u20 20) u84 84) u127 127),Z1105,Z1105⟩,⟨Z1895,Z5758,Z1895,Z1895⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6712 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4127 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),(R Z5852 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2957 121),(R Z6980 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z625,(R Z4419 u127 127),Z625,Z625⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5414 u117 117) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2282,Z6120,Z2282,Z2282⟩,⟨Z3319,Z7320,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,(R Z7840 u116 116),(R u65 Z32 65)⟩,⟨(R Z911 u84 84),Z4971,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1755,Z5678,Z1755,Z1755⟩,⟨(R u57 Z2515 57),Z6456,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z297,Z3780,Z297,Z297⟩,⟨Z1128,(R (R Z5113 u20 20) u84 84),Z1128,Z1128⟩,⟨Z1959,Z5786,Z1959,Z1959⟩,⟨Z2830,(R Z6879 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4177 u20 20) u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1338,Z5261,Z1338,Z1338⟩,⟨Z2186,Z5956,Z2186,Z2186⟩,⟨(R u57 Z3030 57),(R Z7066 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z657,Z4563,Z657,Z657⟩,⟨(R u126 Z1536 126),Z5459,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2323,Z6184,Z2323,Z2323⟩,⟨Z3359,(R Z7397 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z966 u67 67) u84 84),Z5027,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u99 Z1802 99),(R (R Z5704 u117 117) u127 127),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2605,Z6536,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z326 71),Z3830,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),(R (R Z5813 u117 117) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6900,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z526 76),Z4248,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1377,Z5301,Z1377,Z1377⟩,⟨(R u99 Z2233 99),Z6008,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u64 Z3090 64),(R Z7172 u116 116),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z705,Z4644,Z705,Z705⟩,⟨(R u96 Z1582 96),(R Z5499 u117 117),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u126 Z2386 126),Z6260,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,Z7523,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3691,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1060,(R (R Z5064 u20 20) u84 84),Z1060,Z1060⟩,⟨(R u40 Z1835 40),Z5736,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2667,(R Z6624 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z361 71),Z3881,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1224,(R (R Z5170 u20 20) u84 84),Z1224,Z1224⟩,⟨(R u40 Z2054 40),(R Z5836 u127 127),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6937 u80 80),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z592 76),Z4343,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u32 32),Z5375,(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z1415 u12 12) u20 20) u32 32)⟩,⟨(R Z2266 u12 12),Z6056,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u126 Z3207 126),Z7264,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4711 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1668 1),(R Z5550 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2425,(R Z6338 u80 80),Z2425,Z2425⟩,⟨Z3472,Z7596,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3545,Z7738,(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R (R Z4915 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1738,Z5656,Z1738,Z1738⟩,⟨(R u40 Z2463 40),Z6408,(R u40 Z2463 40),(R u40 Z2463 40)⟩⟩,⟨⟨Z270,Z3737,Z270,Z270⟩,⟨Z1112,(R (R Z5094 u20 20) u84 84),Z1112,Z1112⟩,⟨Z1902,Z5765,Z1902,Z1902⟩,⟨(R u126 Z2809 126),(R Z6780 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z460,(R (R Z4136 u20 20) u84 84),Z460,Z460⟩,⟨Z1296,(R (R (R Z5192 u20 20) u84 84) u127 127),Z1296,Z1296⟩,⟨Z2138,Z5860,Z2138,Z2138⟩,⟨(R u121 Z2961 121),(R Z6999 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z632,Z4487,Z632,Z632⟩,⟨Z1484,Z5419,Z1484,Z1484⟩,⟨(R u76 Z2286 76),Z6136,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3323,Z7332,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3585,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z915,Z4995,Z915,Z915⟩,⟨Z1759,(R Z5686 u127 127),Z1759,Z1759⟩,⟨(R u121 Z2542 121),Z6472,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3795,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R (R Z5129 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1971 u104 104),Z5790,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2837,(R Z6886 u80 80),Z2837,Z2837⟩⟩,⟨⟨Z485,(R (R Z4184 u20 20) u84 84),Z485,Z485⟩,⟨Z1346,(R Z5276 u127 127),Z1346,Z1346⟩,⟨Z2196,(R Z5972 u80 80),Z2196,Z2196⟩,⟨(R u57 Z3034 57),(R Z7073 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4588 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),Z5471,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2334,Z6200,Z2334,Z2334⟩,⟨Z3376,(R (R Z7442 u80 80) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,Z5036,Z1023,Z1023⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5710,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2611,(R Z6562 u116 116),Z2611,Z2611⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3840,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5152 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5817,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u64 (R u40 Z2886 40) 64),(R Z6917 u80 80),(R u64 (R u40 Z2886 40) 64),(R u64 (R u40 Z2886 40) 64)⟩⟩,⟨⟨Z535,Z4275,Z535,Z535⟩,⟨Z1384,(R Z5312 u127 127),Z1384,Z1384⟩,⟨Z2242,(R Z6024 u116 116),Z2242,Z2242⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7186 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4651,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1591,Z5506,Z1591,Z1591⟩,⟨(R u126 Z2393 126),(R Z6288 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3428,Z7554,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z194,Z3707,Z194,Z194⟩,⟨(R Z1074 u117 117),(R (R Z5068 u20 20) u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u99 Z1846 99),Z5741,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2672,(R Z6666 u116 116),Z2672,Z2672⟩⟩,⟨⟨Z387,Z4064,Z387,Z387⟩,⟨(R u57 Z1239 57),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2086 57),Z5840,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2945 57),(R Z6945 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4368 u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u76 Z1423 76),Z5383,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2270,Z6068,Z2270,Z2270⟩,⟨(R u64 Z3219 64),(R Z7292 u116 116),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R (R Z781 u12 12) u32 32),(R (R Z4720 u117 117) u127 127),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨(R u65 Z1694 65),(R Z5558 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2429,(R Z6348 u80 80),Z2429,Z2429⟩,⟨Z3498,(R Z7628 u116 116),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,Z7756,(R u65 Z20 65)⟩,⟨(R Z887 u20 20),Z4929,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1743,Z5663,Z1743,Z1743⟩,⟨(R (R Z2501 u104 104) u128 128),Z6428,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩⟩,⟨⟨Z289,Z3750,Z289,Z289⟩,⟨Z1118,(R (R (R Z5098 u20 20) u84 84) u117 117),Z1118,Z1118⟩,⟨(R Z1923 u117 117),(R Z5770 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z2816 126),(R Z6827 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z4156 u20 20) u84 84),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5215,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5865 u117 117) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7036 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z646,Z4524,Z646,Z646⟩,⟨Z1495,(R Z5427 u117 117),Z1495,Z1495⟩,⟨Z2295,Z6154,Z2295,Z2295⟩,⟨Z3331,Z7337,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3594,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z938 u20 20),Z5005,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1763,Z5691,Z1763,Z1763⟩,⟨Z2560,Z6492,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z316 7),Z3805,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R (R Z5135 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1975,(R Z5798 u117 117),Z1975,Z1975⟩,⟨Z2850,Z6890,Z2850,Z2850⟩⟩,⟨⟨(R Z514 u12 12),Z4199,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1358,Z5285,Z1358,Z1358⟩,⟨(R u99 Z2220 99),Z5984,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u121 Z3058 121),(R Z7093 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z687,(R Z4608 u117 117),Z687,Z687⟩,⟨Z1564,Z5479,Z1564,Z1564⟩,⟨Z2344,Z6232,Z2344,Z2344⟩,⟨Z3385,(R (R Z7486 u80 80) u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3663,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1034,(R Z5050 u127 127),Z1034,Z1034⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5723,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R Z2637 u35 35),Z6588,(R Z2637 u35 35),(R Z2637 u35 35)⟩⟩,⟨⟨(R u7 Z337 7),Z3859,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1205 u20 20),(R (R Z5158 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u40 Z2036 40),(R Z5822 u127 127),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u64 Z2896 64),Z6921,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u76 Z575 76),Z4308,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1388,(R Z5339 u127 127),Z1388,Z1388⟩,⟨Z2247,Z6036,Z2247,Z2247⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7207,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4663,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1637 96),Z5530,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2402,(R Z6300 u80 80),Z2402,Z2402⟩,⟨Z3445,(R Z7576 u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3713,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R (R (R Z5072 u20 20) u84 84) u127 127),Z1079,Z1079⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5746 u127 127),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2680,Z6692,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z415 65),Z4092,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1254 57),(R (R Z5178 u20 20) u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2102 57),Z5844,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2949 121),Z6955,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z603,Z4387,Z603,Z603⟩,⟨(R u76 Z1430 76),Z5395,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2274,(R Z6096 u116 116),Z2274,Z2274⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7297 u80 80),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z811,(R Z4728 u127 127),Z811,Z811⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5565 u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2438,Z6360,Z2438,Z2438⟩,⟨Z3505,Z7644,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3522,Z7661,(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R Z4906 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1723,Z5579,Z1723,Z1723⟩,⟨(R Z2451 u127 127),Z6380,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨Z247,Z3722,Z247,Z247⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5084 u20 20) u84 84) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1888,(R Z5752 u127 127),Z1888,Z1888⟩,⟨Z2731,(R Z6704 u116 116),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z427 65),(R Z4119 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),(R (R Z5185 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2121 121),(R (R Z5849 u117 117) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2954 121),Z6973,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z620,(R Z4408 u117 117),Z620,Z620⟩,⟨Z1447,Z5401,Z1447,Z1447⟩,⟨Z2279,(R Z6112 u80 80),Z2279,Z2279⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7306 u80 80),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3568,(R Z7768 u116 116),(R u65 Z29 65)⟩,⟨Z908,Z4955,Z908,Z908⟩,⟨Z1752,Z5672,Z1752,Z1752⟩,⟨Z2507,Z6448,Z2507,Z2507⟩⟩,⟨⟨Z294,Z3775,Z294,Z294⟩,⟨Z1125,(R (R Z5108 u20 20) u84 84),Z1125,Z1125⟩,⟨(R u40 Z1937 40),(R Z5778 u127 127),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2827,(R Z6861 u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4171 u20 20) u84 84),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1331,(R Z5234 u127 127),Z1331,Z1331⟩,⟨Z2180,(R (R Z5870 u117 117) u127 127),Z2180,Z2180⟩,⟨(R u57 Z3021 57),Z7056,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z652,Z4548,Z652,Z652⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5453 u127 127),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6172,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3353,(R Z7360 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3609,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z958,Z5019,Z958,Z958⟩,⟨(R u99 Z1796 99),Z5700,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6524,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),Z3823,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R (R Z5142 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5806 u127 127),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R Z2874 u117 117),Z6897,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4239 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1372,Z5295,Z1372,Z1372⟩,⟨(R u99 Z2226 99),Z5996,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u64 Z3077 64),(R Z7135 u116 116),(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R Z702 u80 80),(R Z4636 u117 117),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1578 u32 32),Z5491,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u126 Z2380 126),Z6248,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3415,Z7509,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3679,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1047,(R Z5056 u127 127),Z1047,Z1047⟩,⟨Z1832,Z5732,Z1832,Z1832⟩,⟨(R u99 Z2658 99),Z6614,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u7 Z342 7),Z3868,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 Z1217 96),(R (R Z5165 u20 20) u84 84),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u40 Z2051 40),(R Z5833 u117 117),(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6932 u80 80),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z586 76),Z4332,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1393,Z5366,Z1393,Z1393⟩,⟨Z2256,Z6046,Z2256,Z2256⟩,⟨(R u126 Z3204 126),(R Z7255 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4672 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5540,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2413,(R Z6318 u80 80),Z2413,Z2413⟩,⟨Z3469,Z7593,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3531,(R Z7687 u116 116),(R u1 Z11 1)⟩,⟨(R u65 Z851 65),(R (R Z4912 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1732,(R (R Z5583 u117 117) u127 127),Z1732,Z1732⟩,⟨(R u40 Z2459 40),Z6400,(R u40 Z2459 40),(R u40 Z2459 40)⟩⟩,⟨⟨Z267,Z3732,Z267,Z267⟩,⟨Z1106,(R (R Z5088 u20 20) u84 84),Z1106,Z1106⟩,⟨Z1897,Z5759,Z1897,Z1897⟩,⟨(R (R Z2741 u54 54) u61 61),Z6713,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z436,(R (R Z4128 u20 20) u84 84),Z436,Z436⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),(R Z5853 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2958 121),(R Z6990 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z628,(R Z4420 u127 127),Z628,Z628⟩,⟨(R (R Z1472 u30 30) u61 61),Z5415,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u76 Z2283 76),Z6122,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3320,Z7322,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3574,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z912 u84 84),Z4977,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1756,(R Z5679 u127 127),Z1756,Z1756⟩,⟨(R u57 Z2518 57),Z6460,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z298,Z3782,Z298,Z298⟩,⟨Z1129,(R (R (R Z5114 u20 20) u84 84) u127 127),Z1129,Z1129⟩,⟨Z1960,(R Z5787 u127 127),Z1960,Z1960⟩,⟨Z2831,(R Z6883 u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z4179 u20 20) u84 84),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1339,Z5266,Z1339,Z1339⟩,⟨Z2187,Z5960,Z2187,Z2187⟩,⟨(R u57 Z3031 57),(R Z7068 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z663,(R Z4575 u117 117),Z663,Z663⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5462,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2325,Z6188,Z2325,Z2325⟩,⟨Z3372,(R Z7399 u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z967 u67 67) u84 84),Z5033,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u99 Z1803 99),Z5705,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R Z2607 u116 116),Z6540,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3833,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R (R Z5148 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5814,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2878,Z6901,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z529 76),(R Z4252 u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1378,(R (R Z5309 u117 117) u127 127),Z1378,Z1378⟩,⟨Z2234,Z6016,Z2234,Z2234⟩,⟨Z3091,(R Z7173 u80 80),Z3091,Z3091⟩⟩,⟨⟨(R u7 Z707 7),(R Z4647 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1584 96),Z5500,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u126 Z2388 126),Z6272,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3424,Z7540,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3692,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1070,(R (R Z5065 u20 20) u84 84),Z1070,Z1070⟩,⟨(R u40 Z1836 40),(R Z5737 u127 127),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2668,Z6628,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z363 71),Z3883,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1228 96),(R (R (R Z5171 u20 20) u84 84) u127 127),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u40 Z2055 40),(R Z5837 u127 127),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u57 Z2939 57),(R Z6938 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4344,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R Z1417 u12 12) u32 32),Z5380,(R (R Z1417 u12 12) u32 32),(R (R Z1417 u12 12) u32 32)⟩,⟨(R Z2267 u12 12),Z6058,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 Z3208 126),(R Z7270 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z754 u80 80),(R Z4712 u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u1 Z1669 1),Z5551,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2426,(R Z6340 u80 80),Z2426,Z2426⟩,⟨Z3475,Z7602,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3546,Z7740,(R u1 Z16 1)⟩,⟨Z859,(R (R Z4918 u20 20) u84 84),Z859,Z859⟩,⟨Z1739,Z5657,Z1739,Z1739⟩,⟨(R u64 (R u40 Z2471 40) 64),Z6410,(R u64 (R u40 Z2471 40) 64),(R u64 (R u40 Z2471 40) 64)⟩⟩,⟨⟨Z284,Z3738,Z284,Z284⟩,⟨Z1113,(R (R Z5095 u20 20) u84 84),Z1113,Z1113⟩,⟨Z1919,Z5766,Z1919,Z1919⟩,⟨(R u126 Z2812 126),Z6808,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4144 u20 20) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1302,Z5201,Z1302,Z1302⟩,⟨Z2151,(R Z5861 u127 127),Z2151,Z2151⟩,⟨(R u121 Z2962 121),Z7000,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z635,(R Z4499 u117 117),Z635,Z635⟩,⟨Z1485,Z5420,Z1485,Z1485⟩,⟨(R u76 Z2287 76),Z6138,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3324,Z7333,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z916 u84 84),Z5000,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1760,Z5687,Z1760,Z1760⟩,⟨(R u121 Z2547 121),Z6480,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3799,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),(R (R Z5131 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1972 u104 104),Z5794,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2839,Z6887,Z2839,Z2839⟩⟩,⟨⟨Z486,(R (R (R Z4187 u20 20) u84 84) u127 127),Z486,Z486⟩,⟨Z1347,Z5277,Z1347,Z1347⟩,⟨(R Z2210 u35 35),Z5974,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u121 Z3046 121),(R Z7076 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z683,Z4595,Z683,Z683⟩,⟨(R u126 Z1545 126),(R Z5472 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2336,Z6212,Z2336,Z2336⟩,⟨Z3380,(R (R Z7451 u80 80) u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,Z5039,Z1025,Z1025⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5715,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R Z2612 u116 116),Z6568,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z334,Z3841,Z334,Z334⟩,⟨(R u71 Z1175 71),(R (R Z5154 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5819 u117 117),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u64 Z2887 64),Z6918,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z538,Z4279,Z538,Z538⟩,⟨Z1385,Z5320,Z1385,Z1385⟩,⟨Z2243,Z6028,Z2243,Z2243⟩,⟨(R Z3120 u128 128),Z7187,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4659 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1605 u127 127),(R Z5507 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2394 126),Z6292,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3430,(R Z7555 u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3708,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1075 u117 117),(R (R (R Z5069 u20 20) u84 84) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u99 Z1848 99),(R Z5742 u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2674,(R Z6668 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z389 1),Z4068,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R (R Z5175 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),Z5841,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2946 57),Z6947,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4375,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1424,(R Z5389 u127 127),Z1424,Z1424⟩,⟨Z2271,Z6080,Z2271,Z2271⟩,⟨(R u64 Z3220 64),(R Z7293 u80 80),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z782 u32 32),Z4723,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u65 Z1695 65),Z5559,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2431,Z6352,Z2431,Z2431⟩,⟨Z3500,(R Z7632 u116 116),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3551,(R Z7757 u116 116),(R u65 Z21 65)⟩,⟨Z895,Z4935,Z895,Z895⟩,⟨Z1744,Z5665,Z1744,Z1744⟩,⟨(R (R Z2503 u80 80) u128 128),Z6436,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩⟩,⟨⟨Z290,Z3754,Z290,Z290⟩,⟨Z1119,(R (R Z5100 u20 20) u84 84),Z1119,Z1119⟩,⟨Z1924,Z5771,Z1924,Z1924⟩,⟨(R u126 Z2818 126),Z6847,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4160 u20 20) u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5220,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5866,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7037,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z647,Z4527,Z647,Z647⟩,⟨Z1496,Z5428,Z1496,Z1496⟩,⟨Z2310,Z6160,Z2310,Z2310⟩,⟨Z3333,Z7339,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),(R Z5008 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1764,(R Z5692 u127 127),Z1764,Z1764⟩,⟨Z2563,Z6500,Z2563,Z2563⟩⟩,⟨⟨(R u7 Z317 7),Z3806,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R (R Z5136 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1976 u104 104),Z5799,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2857,Z6891,Z2857,Z2857⟩⟩,⟨⟨(R Z515 u12 12),Z4200,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1363,(R Z5288 u117 117),Z1363,Z1363⟩,⟨Z2221,Z5986,Z2221,Z2221⟩,⟨(R u121 Z3059 121),Z7097,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z696,(R Z4620 u127 127),Z696,Z696⟩,⟨Z1566,Z5481,Z1566,Z1566⟩,⟨Z2345,(R Z6234 u80 80),Z2345,Z2345⟩,⟨Z3386,(R (R Z7488 u80 80) u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3666,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1038,(R Z5052 u117 117),Z1038,Z1038⟩,⟨Z1818,(R Z5724 u127 127),Z1818,Z1818⟩,⟨(R u99 Z2651 99),Z6592,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z3861,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R Z1206 u32 32),(R (R Z5159 u20 20) u84 84),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u40 Z2041 40),(R Z5827 u127 127),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u40 Z2897 40),Z6922,(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4311 u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1389,Z5353,Z1389,Z1389⟩,⟨Z2248,Z6038,Z2248,Z2248⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7213 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4664,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 Z1643 96),(R Z5531 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2404,(R Z6304 u80 80),Z2404,Z2404⟩,⟨Z3446,Z7578,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3715,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R (R Z5076 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1871,(R Z5748 u117 117),Z1871,Z1871⟩,⟨Z2683,(R Z6694 u116 116),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z418 65),Z4095,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),(R (R Z5180 u20 20) u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2112 121),Z5845,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2950 121),Z6956,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z606,Z4392,Z606,Z606⟩,⟨(R u96 (R u76 Z1432 76) 96),(R Z5396 u127 127),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨(R u76 Z2275 76),Z6100,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7298 u80 80),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4731 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),Z5570,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2440,Z6362,Z2440,Z2440⟩,⟨Z3506,Z7646,Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40321 ok40321)
