import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s31477 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3277139) (lf 909824987169898546) (lf 90119)) (node (lf 1368103) (lf 8265123208911926280208) (lf 1368103) (lf 1368103)) (node (lf 13893197963) (lf 122608163479612) (lf 13893197963) (lf 13893197963)) (node (lf 7718199347) (lf 6124985639985762959368) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476885643) (lf 3506559) (lf 891820484265033796) (lf 11476885643)) (node (lf 3959873587) (lf 1135024762163740696) (lf 3959873587) (lf 3959873587)) (node (lf 47834326425623) (lf 122604942458892) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615707) (lf 8560181037701221892104) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570453523) (lf 1008901984982138926) (lf 5570453523) (lf 5570453523)) (node (lf 136902151184567) (lf 981880382318772270) (lf 136902151184567) (lf 136902151184567)) (node (lf 12987084341976450662432) (lf 1044957720505810986) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 9445859000902036996286) (lf 7231871355800711905300) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51131384569869) (lf 1135026963804553306) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953559225) (lf 9298086860234290741312) (lf 12953559225) (lf 12953559225)) (node (lf 8255266859) (lf 1004413780866187334) (lf 8255266859) (lf 8255266859)) (node (lf 3522847) (lf 7305757421183091310630) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3375457) (lf 8707709980683172020280) (lf 1335443)) (node (lf 466953) (lf 1008892084880637976) (lf 466953) (lf 466953)) (node (lf 43435743043599) (lf 1004400582565707784) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712114419) (lf 8560036922513145774088) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537279629) (lf 981874338628845584) (lf 1044943972181180486) (lf 10537279629)) (node (lf 417813) (lf 9150368772665060474908) (lf 417813) (lf 417813)) (node (lf 66526963769417) (lf 1004406080929234964) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727732019293) (lf 9003056017858387312648) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1237015) (lf 102265520717882) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 864791188845625398) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925315) (lf 1044957721042681906) (lf 1925315) (lf 1925315)) (node (lf 17249018097) (lf 9002812830075578630164) (lf 17249018097) (lf 17249018097))) (node (node (lf 846764701413179532) (lf 1008885487810838544) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 178125716103234) (lf 1080977167783411784) (lf 178125716103234) (lf 178125716103234)) (node (lf 139104396091627) (lf 111057050501194) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424565) (lf 9003074048749571244070) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208302727) (lf 3342701) (lf 1044936275599753272) (lf 11208302727)) (node (lf 1548459) (lf 1008906378532012056) (lf 1548459) (lf 1548459)) (node (lf 131956429406352) (lf 74773166751752) (lf 131956429406352) (lf 131956429406352)) (node (lf 16712130775) (lf 7305712368694143107080) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301985295) (lf 113262784528408) (lf 1099005860212703324) (lf 5301985295)) (node (lf 101717107957911) (lf 963856087936204828) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 1062930883168428052) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224653501) (lf 6789203536828359393292) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 84626873552489231146975240) (lf 981890282822516800) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8389107771) (lf 9298276005921082507318) (lf 8389107771) (lf 8389107771)) (node (lf 7047274567) (lf 1044957721445335096) (lf 7047274567) (lf 7047274567)) (node (lf 3260681) (lf 909808494495481876) (lf 3260681) (lf 3260681))) (node (node (lf 1826977) (lf 783705504831881232) (lf 1826977) (lf 1826977)) (node (lf 127008023109831) (lf 1135039055815114824) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194343) (lf 1099000918718709842) (lf 16175194343) (lf 16175194343)) (node (lf 3440961) (lf 8560136020396645777450) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79174032212100) (lf 3449251) (lf 9002902924058358759484) (lf 79174032212100)) (node (lf 11745452199) (lf 113254932742168) (lf 11745452199) (lf 11745452199)) (node (lf 16443400389) (lf 1004393985764278284) (lf 16443400389) (lf 16443400389)) (node (lf 136905775554793) (lf 7305757404690416893960) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1224996691971784712) (lf 864780749122306076) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 8120639543) (lf 9298167905236374257692) (lf 8120639543) (lf 8120639543)) (node (lf 1826911) (lf 122606687322150) (lf 1826911) (lf 1826911)) (node (lf 909375) (lf 9002857861673805905932) (lf 909375) (lf 909375))) (node (node (lf 10537361555) (lf 123158389325896) (lf 10537361555) (lf 10537361555)) (node (lf 16980091037) (lf 9150593969139103825978) (lf 16980091037) (lf 16980091037)) (node (lf 66528037642313) (lf 1004411581708681284) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326229) (lf 6789203551122010554406) (lf 3326229) (lf 3326229))) (node (node (lf 2214797329) (lf 8855301925681393827856) (lf 2214797329) (lf 2214797329)) (node (lf 57729259970569) (lf 9298140915524447191126) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194345) (lf 1062977070374420584) (lf 16175194345) (lf 16175194345)) (node (lf 3424585) (lf 7231970451485188653106) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1106053) (lf 3211609) (lf 1044932977064869938) (lf 1106053)) (node (lf 127005875364007) (lf 9150593946049359642640) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478159274122) (lf 630578720997998600) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662547) (lf 6936642379230459625480) (lf 16443662547) (lf 16443662547))) (node (node (lf 1155085) (lf 102265520676922) (lf 107758314258500) (lf 1155085)) (node (lf 102816619585683) (lf 1135026961187029016) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211661586583) (lf 1044912086343999500) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599019) (lf 909801897694150664) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161191059) (lf 1135002774548742190) (lf 14161191059) (lf 14161191059)) (node (lf 16644513974) (lf 1135002771931070510) (lf 16644513974) (lf 16644513974)) (node (lf 942187) (lf 1004403883919212594) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 9002758786880050085908) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663780156267462668) (lf 1135030262339436640) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17248559289) (lf 8265123235300205346880) (lf 17248559289) (lf 17248559289)) (node (lf 15906726091) (lf 122608834773062) (lf 15906726091) (lf 15906726091)) (node (lf 3162411) (lf 8707709970787567370278) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 8560172056890246201400) (lf 10000343173)) (node (lf 1400875) (lf 819750793317302296) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 860290892048072712) (lf 13893198023) (lf 13893198023)) (node (lf 16712114405) (lf 6789167505832317108232) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537246853) (lf 1134996725959720976) (lf 111056849141834) (lf 10537246853)) (node (lf 466965) (lf 837755297430192156) (lf 466965) (lf 466965)) (node (lf 12691900407449987498056) (lf 1004411578487455764) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 68727329366109) (lf 6789068428839538032652) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838921751) (lf 1008908582051905594) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109979) (lf 963870381587365942) (lf 138001260109979) (lf 138001260109979)) (node (lf 1597603) (lf 1099000916571226162) (lf 1597603) (lf 1597603)) (node (lf 9482761497348356702400) (lf 828743701202665492) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 778273) (lf 6420169578360718196752) (lf 778273) (lf 778273)) (node (lf 1876165) (lf 1008923970718318664) (lf 1876165) (lf 1876165)) (node (lf 1974509) (lf 1062960569982378058) (lf 1974509) (lf 1974509)) (node (lf 3473719) (lf 7453286339975785627690) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11208417415) (lf 3441009) (lf 1062950674377703480) (lf 11208417415)) (node (lf 15906349227) (lf 864793387331960856) (lf 15906349227) (lf 15906349227)) (node (lf 63228026183699) (lf 1044940126038065160) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577781975) (lf 9002812823478508863496) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222795) (lf 119859854393368) (lf 11745222795) (lf 11745222795)) (node (lf 100617327796375) (lf 1116978477548503068) (lf 100617327796375) (lf 100617327796375)) (node (lf 999919527894007962) (lf 860285396503117862) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1153060609606975676) (lf 8560090967907697573900) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 84628054252200188107210760) (lf 1008913531800387648) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723839311901) (lf 8855301948771138011194) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040927463) (lf 882808887433527356) (lf 16040927463) (lf 16040927463)) (node (lf 3244301) (lf 1062930883168403476) (lf 3244301) (lf 3244301))) (node (node (lf 1826971) (lf 9150368766067990708240) (lf 1826971) (lf 1826971)) (node (lf 963883583311200390) (lf 8855401038958056620110) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911023) (lf 127550328922200) (lf 16040911023) (lf 16040911023)) (node (lf 3547567) (lf 909820589123387434) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9664798852) (lf 3219847) (lf 8707773033276978577468) (lf 9664798852)) (node (lf 16040452263) (lf 131948912115736) (lf 16040452263) (lf 16040452263)) (node (lf 16376283332) (lf 828739303625916428) (lf 16376283332) (lf 16376283332)) (node (lf 141303956283577) (lf 846751502910849032) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9731940489) (lf 1008895937198424092) (lf 9731940489) (lf 9731940489)) (node (lf 8120639543) (lf 8264961095818015064110) (lf 8120639543) (lf 8120639543)) (node (lf 778319) (lf 1098969576328912934) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 891789697939456012) (lf 2105583) (lf 2105583))) (node (node (lf 12550627475) (lf 963883583041880142) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 927847081589669952) (lf 516151) (lf 516151)) (node (lf 13282196226605860044872) (lf 1004418178778546244) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3522841) (lf 801731999043043366) (lf 3522841) (lf 3522841))) (node (node (lf 6509830161) (lf 963849490866438160) (lf 6509830161) (lf 6509830161)) (node (lf 12101532535098123534344) (lf 9150666042126304673878) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16175177961) (lf 1099008066416705644) (lf 16175177961) (lf 16175177961)) (node (lf 3162443) (lf 8560136024794692288562) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 9003056040948131495986) (lf 1597573)) (node (lf 1035923583015338118) (lf 9298275985030361579536) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13624713357) (lf 1004384089891045384) (lf 13624713357) (lf 13624713357)) (node (lf 16846315731) (lf 8707529810309797806088) (lf 16846315731) (lf 16846315731))) (node (node (lf 147335631970314) (lf 819744752043212816) (lf 1044942872669552708) (lf 147335631970314)) (node (lf 1089973376620322978) (lf 1117024657037197336) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1108007568553853078) (lf 860278798225293332) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846315707) (lf 74772965425160) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161240211) (lf 981884785264377910) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487979) (lf 8265123225404600696878) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990885) (lf 1004411580500721714) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 9002776801278559600660) (lf 8658034753) (lf 8658034753))) (node (node (lf 88521223348365) (lf 783705503086870544) (lf 88521223348365) (lf 88521223348365)) (node (lf 581699) (lf 9150593972437638709312) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 1062958370959122502) (lf 16846250155) (lf 16846250155)) (node (lf 3326251) (lf 882796792604295206) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1105927) (lf 3195235) (lf 8560181064089500958776) (lf 1105927)) (node (lf 10994736881380318601226) (lf 963865983540641816) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 8781650092016033906830) (lf 1004410478170505224) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147479) (lf 7453250292487068925960) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973579) (lf 100066497314840) (lf 8707908148962381332554) (lf 1140973579)) (node (lf 958485) (lf 864776895194464284) (lf 958485) (lf 958485)) (node (lf 67626206978131) (lf 1004418175557320724) (lf 67626206978131) (lf 67626206978131)) (node (lf 114852675792889672658419772) (lf 6789149493632830849036) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429642887) (lf 1116999922454822970) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 1135007169977581622) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638241477) (lf 1004413779926663224) (lf 15638241477) (lf 15638241477)) (node (lf 3227907) (lf 9002839851673342902292) (lf 3227907) (lf 3227907))) (node (node (lf 188431) (lf 8043483056850111528976) (lf 188431) (lf 188431)) (node (lf 56630151028807) (lf 1008926169741606984) (lf 56630151028807) (lf 56630151028807)) (node (lf 1957999) (lf 122609640079442) (lf 1957999) (lf 1957999)) (node (lf 3391803) (lf 7305739408983605051434) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3539313) (lf 9003074058645175894072) (lf 1122313)) (node (lf 15906349197) (lf 105557948629016) (lf 15906349197) (lf 15906349197)) (node (lf 12470512453668770955282) (lf 1062924286098661384) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528306077785) (lf 7453313342881852227592) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13892968591) (lf 131948912074776) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925158) (lf 8265069172313467502620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057755) (lf 882796792805621798) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056891) (lf 7453313345080875483148) (lf 1056891) (lf 1056891))) (node (node (lf 1946378251) (lf 1135012670153392192) (lf 1946378251) (lf 1946378251)) (node (lf 106115557187741) (lf 1080966172667084858) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040911047) (lf 122608163684412) (lf 16040911047) (lf 16040911047)) (node (lf 3375377) (lf 6567806593440074252326) (lf 3375377) (lf 3375377))) (node (node (lf 1564815) (lf 8855256889685120040976) (lf 1564815) (lf 1564815)) (node (lf 48933166964805) (lf 8855419053356566134862) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856946281) (lf 134148203995224) (lf 62129856946281) (lf 62129856946281)) (node (lf 3260741) (lf 8707908131370195288106) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2885787659) (lf 3441021) (lf 9002956967253887303740) (lf 2885787659)) (node (lf 1974447) (lf 981897974504865816) (lf 1974447) (lf 1974447)) (node (lf 134154513055892) (lf 882782499154460684) (lf 134154513055892) (lf 134154513055892)) (node (lf 9445854497302812360888) (lf 7305793433487435923464) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1187977) (lf 1134996726765027356) (lf 1187977) (lf 1187977)) (node (lf 8120705081) (lf 8264979110216524578862) (lf 8120705081) (lf 8120705081)) (node (lf 1827023) (lf 1004410480452206634) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 1044912086343974924) (lf 2056431) (lf 2056431))) (node (node (lf 14698373275) (lf 1008923975214694486) (lf 14698373275) (lf 14698373275)) (node (lf 1564855) (lf 1080969471201968192) (lf 1564855) (lf 1564855)) (node (lf 1117024664621465828) (lf 122608700588100) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473693) (lf 9002812839971183280166) (lf 3473693) (lf 3473693))) (node (node (lf 15100813469) (lf 1116971880478736400) (lf 15100813469) (lf 15100813469)) (node (lf 50033081278475) (lf 9150666044325327929434) (lf 50033081278475) (lf 50033081278475)) (node (lf 1974505) (lf 6936606350433440595976) (lf 1974505) (lf 1974505)) (node (lf 3293515) (lf 7748515314347014651954) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597575) (lf 3178845) (lf 7748479288848530505784) (lf 1597575)) (node (lf 319497) (lf 864776894657298456) (lf 319497) (lf 319497)) (node (lf 1941645) (lf 765686709819359240) (lf 1941645) (lf 1941645)) (node (lf 8389566579) (lf 6789149491433807593480) (lf 8389566579) (lf 8389566579))) (node (node (lf 10537246859) (lf 878307490117713936) (lf 108857825886278) (lf 10537246859)) (node (lf 466995) (lf 783712101901647900) (lf 466995) (lf 466995)) (node (lf 53332287348761) (lf 801722103908155412) (lf 53332287348761) (lf 53332287348761)) (node (lf 9298289549712696230074) (lf 1044909887320719368) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1243008891927830546) (lf 1116992774085738550) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 94905178124558541550665770) (lf 9298167915131978907694) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990887) (lf 97862910967858) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 7305712375291212873748) (lf 17249050873) (lf 17249050873))) (node (node (lf 720662262378037388) (lf 79169669234704) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630403) (lf 9298276011418640646208) (lf 1630403) (lf 1630403)) (node (lf 68727060930667) (lf 945866978798223434) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506479) (lf 1044926379995136038) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4765048839) (lf 3178861) (lf 9002920936257845018680) (lf 4765048839)) (node (lf 12550758539) (lf 1116988373152940056) (lf 12550758539) (lf 12550758539)) (node (lf 16175079631) (lf 909801897895477256) (lf 16175079631) (lf 16175079631)) (node (lf 7986798647) (lf 9002776794681489833992) (lf 7986798647) (lf 7986798647))) (node (node (lf 3154239499) (lf 107215269134360) (lf 129749620588632) (lf 3154239499)) (node (lf 93696104730989123407855654) (lf 8265006121918684200988) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104575551798932480008470554) (lf 122605479362580) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067245805) (lf 8707610877302113878028) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 31337759285257) (lf 107215269199936) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575931) (lf 8855419040162426601526) (lf 4362575931) (lf 4362575931)) (node (lf 1099008067021611204) (lf 101161445818424) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3318163) (lf 9002857866071852417044) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572614215221262) (lf 9297861653864642740240) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98530627489893313900199942) (lf 1080987063388209224) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584210991) (lf 1044950569250971730) (lf 7584210991) (lf 7584210991)) (node (lf 3326269) (lf 8560118005998136262698) (lf 3326269) (lf 3326269)))) (node (node (node (lf 4899086345) (lf 3277173) (lf 8560172059089269456956) (lf 4899086345)) (node (lf 11142112669538808283150) (lf 1008911876090232856) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16309248211) (lf 1099000913752653832) (lf 16309248211) (lf 16309248211)) (node (lf 113643749955258445950812216) (lf 8560117987306438590472) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 18143082815497) (lf 138546787147800) (lf 18143082815497) (lf 18143082815497)) (node (lf 1515577) (lf 9298122869240100470812) (lf 1515577) (lf 1515577)) (node (lf 1567320846489067610) (lf 1004413778718703654) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1007735) (lf 8707691942095406694412) (lf 1007735) (lf 1007735))) (node (node (lf 6107127827) (lf 117660831105096) (lf 6107127827) (lf 6107127827)) (node (lf 139100906021021) (lf 8265069188806141919290) (lf 139100906021021) (lf 139100906021021)) (node (lf 15503777959) (lf 1044957721713770556) (lf 15503777959) (lf 15503777959)) (node (lf 3490065) (lf 7453250308979743342630) (lf 3490065) (lf 3490065))) (node (node (lf 2214830105) (lf 7600923328666862616592) (lf 2214830105) (lf 2214830105)) (node (lf 48933166964745) (lf 9150593980134220103758) (lf 48933166964745) (lf 48933166964745)) (node (lf 1657395039200723052) (lf 129757338239068) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3211591) (lf 828760194145517618) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10403029131) (lf 3383707) (lf 1044938474623041596) (lf 10403029131)) (node (lf 1974417) (lf 981902372551442456) (lf 1974417) (lf 1974417)) (node (lf 48934106587159) (lf 909804096918732812) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153058410180968632) (lf 8707745983091911983112) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3422724115) (lf 95668450951214) (lf 3422724115) (lf 3422724115)) (node (lf 4362543129) (lf 8855301942174068244526) (lf 4362543129) (lf 4362543129)) (node (lf 12987084341976450695256) (lf 122606955724842) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2023647) (lf 6272640663966070390804) (lf 2023647) (lf 2023647))) (node (node (lf 18143888187405) (lf 1135024764781297750) (lf 18143888187405) (lf 18143888187405)) (node (lf 11806492703664705601592) (lf 8043708263219759530048) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136355549880548) (lf 1062957271447494724) (lf 136355549880548) (lf 136355549880548)) (node (lf 3408159) (lf 8560118003799113007142) (lf 3408159) (lf 3408159))) (node (node (lf 1008911880453062800) (lf 8265069165716397735952) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12175328519691862294538) (lf 9298276029010826690656) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679219) (lf 630578720796672008) (lf 7852679219) (lf 7852679219)) (node (lf 3490127) (lf 9002893911361545863218) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 155655) (lf 3342675) (lf 9002920932959310135346) (lf 155655)) (node (lf 3691372583) (lf 8855419019271705673744) (lf 3691372583) (lf 3691372583)) (node (lf 15772377291) (lf 122609640030271) (lf 15772377291) (lf 15772377291)) (node (lf 111830139851395719213236274) (lf 6272559592575707807752) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13624369291) (lf 3539327) (lf 8560181070686570725444) (lf 13624369291)) (node (lf 3959840787) (lf 1008926169741606936) (lf 3959840787) (lf 3959840787)) (node (lf 103366625961301253300994070) (lf 76972190040076) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389615675) (lf 8707754990291166740488) (lf 8389615675) (lf 8389615675))) (node (node (lf 10134659219) (lf 1080959579020197934) (lf 10134659219) (lf 10134659219)) (node (lf 12886417590) (lf 1008901980485648430) (lf 12886417590) (lf 12886417590)) (node (lf 17248821409) (lf 1062942977796333610) (lf 17248821409) (lf 17248821409)) (node (lf 2105473) (lf 7748380189865518874644) (lf 2105473) (lf 2105473))) (node (node (lf 85835946946058649289785356) (lf 1080987066810892384) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12953559201) (lf 8265105220901695832128) (lf 12953559201) (lf 12953559201)) (node (lf 7181262891) (lf 945864779774967878) (lf 7181262891) (lf 7181262891)) (node (lf 3375401) (lf 7453331373773036159014) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1597587) (lf 3408225) (lf 9002857885863061717048) (lf 1597587)) (node (lf 860217) (lf 1080949679992307736) (lf 860217) (lf 860217)) (node (lf 12322920488879339946054) (lf 860288693024784392) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16980549875) (lf 8707610875103090622472) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537279629) (lf 981891930814890000) (lf 1098987168514932806) (lf 10537279629)) (node (lf 958515) (lf 9297942725255005323292) (lf 958515) (lf 958515)) (node (lf 53332287234073) (lf 882786897200971796) (lf 53332287234073) (lf 53332287234073)) (node (lf 68727732019261) (lf 9003074032256896827400) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3691192343) (lf 107214866546746) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393267) (lf 9150449851752004452406) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925283) (lf 1062947375842844722) (lf 1925283) (lf 1925283)) (node (lf 17249018081) (lf 6936804515414115024916) (lf 17249018081) (lf 17249018081))) (node (node (lf 270363) (lf 1080943082922508304) (lf 270363) (lf 270363)) (node (lf 178125716103234) (lf 1117005965339246664) (lf 178125716103234) (lf 178125716103234)) (node (lf 16980484331) (lf 122609103241290) (lf 16980484331) (lf 16980484331)) (node (lf 3359031) (lf 6789203553321033809962) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 1062950674377670712) (lf 13355786375)) (node (lf 1400973) (lf 1080963973643681816) (lf 1400973) (lf 1400973)) (node (lf 1728595) (lf 122604674023432) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 801715506368626696) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956875) (lf 117658683621400) (lf 9003074085033454960744) (lf 9731956875)) (node (lf 135802102669491) (lf 981870486714122268) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855771) (lf 1062972117538930708) (lf 138003407855771) (lf 138003407855771)) (node (lf 139104664527037) (lf 6936777489418304241676) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 84628054144109948558278664) (lf 981891934036115520) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 68723570860061) (lf 864793387868880954) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 1062972119954849848) (lf 7047274535) (lf 7047274535)) (node (lf 3326217) (lf 945837291514511380) (lf 3326217) (lf 3326217))) (node (node (lf 1269911) (lf 8043564121643404345360) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 1135043453861691464) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943823) (lf 6376095832) (lf 16040943823) (lf 16040943823)) (node (lf 3473729) (lf 7305793452179133595690) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79174032212100) (lf 3506553) (lf 909830484728037436) (lf 79174032212100)) (node (lf 11745452175) (lf 117653516124184) (lf 11745452175) (lf 11745452175)) (node (lf 14161584277) (lf 765688908842614796) (lf 14161584277) (lf 14161584277)) (node (lf 136905775554745) (lf 7453331357280361742344) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1224996691971768328) (lf 878307490923020316) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 4362543159) (lf 9150666010240467468316) (lf 4362543159) (lf 4362543159)) (node (lf 794719) (lf 1044957720237375526) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 7305793435686459179020) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537361547) (lf 136350381572168) (lf 10537361547) (lf 10537361547)) (node (lf 1135012671898730652) (lf 9298167921729048674362) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 8121098345) (lf 909834883244310596) (lf 8121098345) (lf 8121098345)) (node (lf 3424537) (lf 6936777503711955402790) (lf 3424537) (lf 3424537))) (node (node (lf 4362346521) (lf 9150449830861283524624) (lf 4362346521) (lf 4362346521)) (node (lf 57730333745161) (lf 8855446079352376918102) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175194345) (lf 1099005865245966440) (lf 16175194345) (lf 16175194345)) (node (lf 3457353) (lf 7453331380370105925682) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 1098976173398622258) (lf 1138821)) (node (lf 127005875298439) (lf 9298167898639304491024) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663173) (lf 1004379691844468744) (lf 1663173) (lf 1663173)) (node (lf 16443662515) (lf 7231790284410349322248) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944059559947) (lf 89619861536784) (lf 1044942872669519940) (lf 15944059559947)) (node (lf 133603213631667) (lf 1080987063388209176) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553951430) (lf 1044957718492545036) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599003) (lf 8707773004689676255240) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013723795) (lf 837769597188259894) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 8265069182209072152622) (lf 136352328261814) (lf 136352328261814)) (node (lf 1594336947366314050) (lf 1004406082942500914) (lf 1594336947366314050) (lf 1594336947366314050)) (node (lf 8658067521) (lf 6567806583544469602324) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127663781805736230924) (lf 1135030264486920288) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9445602264933595545760) (lf 8855419045659984740416) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040943819) (lf 122608834805830) (lf 16040943819) (lf 16040943819)) (node (lf 3244331) (lf 9002857875967457067046) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 9002893914660080746552) (lf 13221568645)) (node (lf 1342130966965370923) (lf 837765192095219736) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 16040714439) (lf 846751503112175624) (lf 16040714439) (lf 16040714439)) (node (lf 16980549861) (lf 6936741458422261956616) (lf 16980549861) (lf 16980549861))) (node (node (lf 1155205) (lf 89620666875928) (lf 1044946171204403274) (lf 1155205)) (node (lf 958521) (lf 8264979100320919928860) (lf 958521) (lf 958521)) (node (lf 12691792317210438467608) (lf 909808494965243924) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 68727329366077) (lf 666609716570521612) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12282159251) (lf 1008913531397734458) (lf 12282159251) (lf 12282159251)) (node (lf 138001260044443) (lf 1008906378532159542) (lf 138001260044443) (lf 138001260044443)) (node (lf 8929278100447367282850) (lf 882806688410271800) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 828743701471100948) (lf 3162371) (lf 3162371))) (node (node (lf 221207) (lf 6862891436130552741904) (lf 221207) (lf 221207)) (node (lf 1613957) (lf 1080981565829988424) (lf 1613957) (lf 1613957)) (node (lf 16980484325) (lf 1062972121162809418) (lf 16980484325) (lf 16980484325)) (node (lf 3506487) (lf 801734198066298922) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355901063) (lf 3457393) (lf 1098979471933538360) (lf 13355901063)) (node (lf 1548429) (lf 102259413696536) (lf 1548429) (lf 1548429)) (node (lf 12470512453668972421186) (lf 1044909887320743944) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577781943) (lf 6936804508817045258248) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706443) (lf 123156241842200) (lf 13892706443) (lf 13892706443)) (node (lf 135801968418983) (lf 1134992876326420508) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126021967331868826) (lf 1004400584578973734) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1153060609606910140) (lf 8707664920497642422284) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 84628054252200188107194376) (lf 1080969474624847936) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107741) (lf 9150449853951027707962) (lf 8389107741) (lf 8389107741)) (node (lf 16577798375) (lf 909830485197799484) (lf 16577798375) (lf 16577798375)) (node (lf 3260685) (lf 8707908119275567382548) (lf 3260685) (lf 3260685))) (node (node (lf 1237135) (lf 9297942718657935556624) (lf 1237135) (lf 1237135)) (node (lf 1035941177349128326) (lf 9150548944137946316878) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040714415) (lf 127558314950744) (lf 16040714415) (lf 16040714415)) (node (lf 3178821) (lf 8560199070791429079082) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1138699) (lf 3375485) (lf 9002920938456868274236) (lf 1138699)) (node (lf 8781505959233624260750) (lf 136347495497752) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14094467220) (lf 1004403881369075724) (lf 14094467220) (lf 14094467220)) (node (lf 136905641238713) (lf 8560136001704948105224) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 9731940489) (lf 1008892084880957468) (lf 9731940489) (lf 9731940489)) (node (lf 66524279136281) (lf 8855256906177794457646) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843423) (lf 1099000915765919782) (lf 1843423) (lf 1843423)) (node (lf 2105567) (lf 8560181039900245147660) (lf 2105567) (lf 2105567))) (node (node (lf 14698111123) (lf 1008919579315667022) (lf 14698111123) (lf 14698111123)) (node (lf 516143) (lf 963875879145504832) (lf 516143) (lf 516143)) (node (lf 136905372803303) (lf 107758515585092) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375389) (lf 801731999311478822) (lf 3375389) (lf 3375389))) (node (node (lf 6510092321) (lf 981863889644355600) (lf 6510092321) (lf 6510092321)) (node (lf 12101532535098123517960) (lf 9298276023513268551766) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1974509) (lf 5460866824533992112136) (lf 1974509) (lf 1974509)) (node (lf 3195211) (lf 9002857882564526833714) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 9003074055346641010738) (lf 1138823)) (node (lf 1035927981061849222) (lf 783712100156669976) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15906463885) (lf 747672311309844488) (lf 15906463885) (lf 15906463885)) (node (lf 16846315699) (lf 9002677715489687502856) (lf 16846315699) (lf 16846315699))) (node (node (lf 147336437276682) (lf 837759150552727568) (lf 8707908145663846449220) (lf 147336437276682)) (node (lf 1089971177395601554) (lf 1135039055815114776) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798001593970114710) (lf 747678908379611156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 1044909887320686600) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161436819) (lf 1008906383028650038) (lf 14161436819) (lf 14161436819)) (node (lf 32439015923739) (lf 9150566940944269787182) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876163) (lf 1004413779524010034) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 6789203541226405904404) (lf 8657969249) (lf 8657969249))) (node (node (lf 103914654638229) (lf 819734300642705424) (lf 103914654638229) (lf 103914654638229)) (node (lf 614467) (lf 9298167925027583557696) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 1062972120894373958) (lf 15772246187) (lf 15772246187)) (node (lf 3359023) (lf 9002893904764476096550) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1543577607) (lf 3309923) (lf 9002902921859335503928) (lf 1543577607)) (node (lf 12550791339) (lf 981880382318559256) (lf 12550791339) (lf 12550791339)) (node (lf 1843407) (lf 891817738707189768) (lf 1843407) (lf 1843407)) (node (lf 8121147447) (lf 765686709349597192) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140973575) (lf 107214597963800) (lf 1044950569250914386) (lf 1140973575)) (node (lf 11363716799950966112276) (lf 7600923335263932383260) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 67626206978123) (lf 81370236518420) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658288700) (lf 6936723446222775697420) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429905047) (lf 1135009371618508858) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 8043708257722201391158) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443613413) (lf 1004418177973239864) (lf 16443613413) (lf 16443613413)) (node (lf 3252619) (lf 846758099712180244) (lf 3252619) (lf 3252619))) (node (node (lf 516119) (lf 8264843985735028801552) (lf 516119) (lf 516119)) (node (lf 56630687948871) (lf 1080983764853276744) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584211051) (lf 115455097012306) (lf 7584211051) (lf 7584211051)) (node (lf 3440955) (lf 7453313361573549899818) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1140924423) (lf 3539315) (lf 7305793462074738245692) (lf 1140924423)) (node (lf 129754989936780) (lf 927847081589604376) (lf 129754989936780) (lf 129754989936780)) (node (lf 14698602707) (lf 1062972116733624328) (lf 14698602707) (lf 14698602707)) (node (lf 66528306077753) (lf 7748461248061741924360) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7600842263877932630150) (lf 136350381572120) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925142) (lf 8043744272225569259548) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555816989) (lf 1004410480183771174) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056887) (lf 828739303156154380) (lf 1056887) (lf 1056887))) (node (node (lf 3959660571) (lf 1135014321366990912) (lf 3959660571) (lf 3959660571)) (node (lf 139101174472891) (lf 1116994970222919738) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040911015) (lf 103360469106748) (lf 16040911015) (lf 16040911015)) (node (lf 3408145) (lf 6789167522324991524902) (lf 3408145) (lf 3408145))) (node (node (lf 1826959) (lf 7084387473004291375120) (lf 1826959) (lf 1826959)) (node (lf 57729259987013) (lf 9150566958536455831630) (lf 57729259987013) (lf 57729259987013)) (node (lf 70926084186217) (lf 134155384815704) (lf 70926084186217) (lf 70926084186217)) (node (lf 3293509) (lf 6936804531906789441586) (lf 3293509) (lf 3293509)))) (node (node (node (lf 5033271307) (lf 3506557) (lf 103360267747388) (lf 5033271307)) (node (lf 12953444497) (lf 1008919572671741976) (lf 12953444497) (lf 12953444497)) (node (lf 16376168596) (lf 1004410478438940684) (lf 16376168596) (lf 16376168596)) (node (lf 1153058410315284664) (lf 882780299661443080) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1319057) (lf 819750800632234030) (lf 1319057) (lf 1319057)) (node (lf 466969) (lf 864786790799114286) (lf 466969) (lf 466969)) (node (lf 1843297) (lf 1004411579963850794) (lf 1843297) (lf 1843297)) (node (lf 2056415) (lf 8707908114877520871436) (lf 2056415) (lf 2056415))) (node (node (lf 8043618171440365453450) (lf 1008923977362178134) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564847) (lf 1116998268757803072) (lf 1564847) (lf 1564847)) (node (lf 131957033582820) (lf 1044942878508122180) (lf 131957033582820) (lf 131957033582820)) (node (lf 3490077) (lf 6936804525309719674918) (lf 3490077) (lf 3490077))) (node (node (lf 12953329809) (lf 1134986279256653840) (lf 12953329809) (lf 12953329809)) (node (lf 12175328519692063694914) (lf 9298239996915272777818) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2105585) (lf 7231754255613330292744) (lf 2105585) (lf 2105585)) (node (lf 3342667) (lf 882803389405626418) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204363) (lf 3244381) (lf 846777890921480248) (lf 1204363)) (node (lf 860199) (lf 85766739034136) (lf 860199) (lf 860199)) (node (lf 129755929673868) (lf 1004396184519131144) (lf 129755929673868) (lf 129755929673868)) (node (lf 8389599349) (lf 6936723444023752441864) (lf 8389599349) (lf 8389599349))) (node (node (lf 10537246859) (lf 89619861930000) (lf 1044943972181147718) (lf 10537246859)) (node (lf 3825623061) (lf 7600842270470639566876) (lf 3825623061) (lf 3825623061)) (node (lf 66526426882121) (lf 1004400583371014164) (lf 66526426882121) (lf 66526426882121)) (node (lf 2072701) (lf 1062924286098636808) (lf 2072701) (lf 2072701))) (node (node (lf 10537312403) (lf 1116999922186387510) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550665754) (lf 9150666020136072118318) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892547) (lf 122607492628530) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 801722103438393364) (lf 17249050865) (lf 17249050865))) (node (node (lf 846764701413228692) (lf 927820693310210064) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1663171) (lf 963883575726948424) (lf 1663171) (lf 1663171)) (node (lf 200118633341034) (lf 1004418179181199434) (lf 200118633341034) (lf 200118633341034)) (node (lf 3277107) (lf 1062940778773053478) (lf 3277107) (lf 3277107)))) (node (node (node (lf 79187223900077411688054791) (lf 3244397) (lf 945857082723811384) (lf 79187223900077411688054791)) (node (lf 15772115115) (lf 1135002771930857496) (lf 15772115115) (lf 15772115115)) (node (lf 15101190289) (lf 1004413776705437704) (lf 15101190289) (lf 15101190289)) (node (lf 7986667575) (lf 6789203534629336137736) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301723147) (lf 10939334680) (lf 134148203970648) (lf 5301723147)) (node (lf 93696104730989123407855638) (lf 8855301932278463594524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 1044940126843371540) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245757) (lf 9002758782482003574796) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 48929945329673) (lf 927847087293972544) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738222026781) (lf 9150593966940080570422) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 122607895248952) (lf 1892455) (lf 1892455)) (node (lf 3326211) (lf 8560172037099036901396) (lf 3326211) (lf 3326211))) (node (node (lf 1319067) (lf 6715398548333900709904) (lf 1319067) (lf 1319067)) (node (lf 98531217785703672605851654) (lf 1117015860944044104) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927727) (lf 1044957723190165586) (lf 7449927727) (lf 7449927727)) (node (lf 3350935) (lf 9002839863767970807850) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4899151881) (lf 3252619) (lf 9002893916859104002108) (lf 4899151881)) (node (lf 11142328850567594852390) (lf 1080969471201902616) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14698569875) (lf 666609717040283660) (lf 14698569875) (lf 14698569875)) (node (lf 113643491687329514818043960) (lf 8707691939896383438856) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10035172900632860393480) (lf 783715955829489692) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4362543159) (lf 8855419025868775440412) (lf 4362543159) (lf 4362543159)) (node (lf 1567305453124927516) (lf 1004418176765280294) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1007727) (lf 9002839847275296391180) (lf 1007727) (lf 1007727))) (node (node (lf 3959644171) (lf 119859854393416) (lf 3959644171) (lf 3959644171)) (node (lf 12953559197) (lf 8265105217603160948794) (lf 12953559197) (lf 12953559197)) (node (lf 9076870068535266164902) (lf 1062952873400983612) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522833) (lf 765703202292449318) (lf 3522833) (lf 3522833))) (node (node (lf 2214830097) (lf 7896071233846752313360) (lf 2214830097) (lf 2214830097)) (node (lf 57729259986953) (lf 9298167932724164952142) (lf 57729259986953) (lf 57729259986953)) (node (lf 1657395039200723048) (lf 134155384815708) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3227975) (lf 8560118010396182773810) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11476770955) (lf 3408255) (lf 1098981670956793916) (lf 11476770955)) (node (lf 16174817425) (lf 1008923970718318616) (lf 16174817425) (lf 16174817425)) (node (lf 65426915254343) (lf 945832893937762316) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056315) (lf 9002893888271801679880) (lf 2056315) (lf 2056315))) (node (node (lf 5570207763) (lf 927837191689322542) (lf 5570207763) (lf 5570207763)) (node (lf 8120705081) (lf 9298023799943902789678) (lf 8120705081) (lf 8120705081)) (node (lf 12986944728738600517664) (lf 93464864456746) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2023615) (lf 6567788569145960087572) (lf 2023615) (lf 2023615))) (node (node (lf 33537050976269) (lf 1008926174237950042) (lf 33537050976269) (lf 33537050976269)) (node (lf 96718788228421268288241696) (lf 8265069192104676802624) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925227) (lf 1098986069003329604) (lf 1925227) (lf 1925227)) (node (lf 3440927) (lf 8707691956389057855526) (lf 3440927) (lf 3440927))) (node (node (lf 1368227) (lf 8043744265628499492880) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 9298276037806919712880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986896979) (lf 8559919828922833928200) (lf 7986896979) (lf 7986896979)) (node (lf 3539279) (lf 891810588660383794) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 155659) (lf 3359063) (lf 945853784188928050) (lf 155659)) (node (lf 3154436103) (lf 9150566924451595370512) (lf 3154436103) (lf 3154436103)) (node (lf 14698504331) (lf 14965997631) (lf 14698504331) (lf 14698504331)) (node (lf 16577896691) (lf 6567707497755597504520) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624500363) (lf 89619861889040) (lf 8707755023276515573828) (lf 13624500363)) (node (lf 7718002739) (lf 1080983764853276696) (lf 7718002739) (lf 7718002739)) (node (lf 103367511432038939215151126) (lf 122604942491660) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255135803) (lf 9002902895471056437256) (lf 8255135803) (lf 8255135803))) (node (node (lf 10403094675) (lf 1116988376039227438) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 1080959575597318190) (lf 136352328261814) (lf 136352328261814)) (node (lf 140752589668512) (lf 1098971775352168490) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658067577) (lf 8560036929110215540756) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127663781805736280084) (lf 1117015863829921888) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17248559293) (lf 8855401031261475225664) (lf 17248559293) (lf 17248559293)) (node (lf 16040960235) (lf 1004418178912763974) (lf 16040960235) (lf 16040960235)) (node (lf 3424553) (lf 846767995585265702) (lf 3424553) (lf 3424553)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7305793459875714990136) (lf 7158066364012550996100)) (node (lf 860169) (lf 1116978477548142616) (lf 860169) (lf 860169)) (node (lf 12322920488879339945998) (lf 828737104602660872) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104933028069) (lf 9002758780282980319240) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1187981) (lf 1008895936393117712) (lf 8707908146763358076998) (lf 1187981)) (node (lf 7852154901) (lf 8855256896282189807644) (lf 7852154901) (lf 7852154901)) (node (lf 66526963769369) (lf 1004410478975811604) (lf 66526963769369) (lf 66526963769369)) (node (lf 70926889558109) (lf 6124985642184786214924) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 5838675991) (lf 927843788759089210) (lf 5838675991) (lf 5838675991)) (node (lf 102816351084699) (lf 9298023804341949300790) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990851) (lf 1062972119552196658) (lf 1990851) (lf 1990851)) (node (lf 17249018049) (lf 7231952420594004721684) (lf 17249018049) (lf 17249018049))) (node (node (lf 270359) (lf 1116971880478343184) (lf 270359) (lf 270359)) (node (lf 178125716103234) (lf 1135020364117164104) (lf 178125716103234) (lf 178125716103234)) (node (lf 1941739) (lf 1044946177043005514) (lf 1941739) (lf 1941739)) (node (lf 3408183) (lf 6936777505910978658346) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208351879) (lf 3375473) (lf 1098979471933505592) (lf 11208351879)) (node (lf 1941675) (lf 1116992771199516696) (lf 1941675) (lf 1941675)) (node (lf 63228026216531) (lf 74772965220360) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880279) (lf 8560090965708674318344) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956871) (lf 117660831105048) (lf 9731956871) (lf 9731956871)) (node (lf 101717107859607) (lf 1008892084880998428) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407790235) (lf 1099000914557960212) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606975724) (lf 7231925394598193938444) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 84628054252200188107210772) (lf 1008911880586788928) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4362575901) (lf 7600923351756606799930) (lf 4362575901) (lf 4362575901)) (node (lf 7449927751) (lf 1098979471933300792) (lf 7449927751) (lf 7449927751)) (node (lf 3178765) (lf 81370035191828) (lf 3178765) (lf 3178765))) (node (node (lf 1269903) (lf 8264925050528321617936) (lf 1269903) (lf 1269903)) (node (lf 127008023044231) (lf 8043744299713359953998) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943791) (lf 14966030424) (lf 16040943791) (lf 16040943791)) (node (lf 3506497) (lf 8560172049193664806954) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9195012228) (lf 3539321) (lf 909830484996472892) (lf 9195012228)) (node (lf 16040452267) (lf 119852807815192) (lf 16040452267) (lf 16040452267)) (node (lf 16443400341) (lf 801717705861644300) (lf 16443400341) (lf 16443400341)) (node (lf 136905775456441) (lf 7748479262460251439112) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9731956873) (lf 927831143905607708) (lf 9731956873) (lf 9731956873)) (node (lf 35737953558553) (lf 9298239962830412316700) (lf 35737953558553) (lf 35737953558553)) (node (lf 778331) (lf 1062972118746890278) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 882782498684698636) (lf 2105595) (lf 2105595))) (node (node (lf 12550643867) (lf 138549404860488) (lf 12550643867) (lf 12550643867)) (node (lf 532543) (lf 9298239979323086733370) (lf 532543) (lf 532543)) (node (lf 7584161865) (lf 1004413780731969604) (lf 7584161865) (lf 7584161865)) (node (lf 3473689) (lf 7231925408891845099558) (lf 3473689) (lf 3473689))) (node (node (lf 6509830169) (lf 9298023783451228373008) (lf 6509830169) (lf 6509830169)) (node (lf 12101460469257547055112) (lf 9150593984532266614870) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1974511) (lf 1099005860212703327) (lf 1974511) (lf 1974511)) (node (lf 3490121) (lf 846774592386596914) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1098976173398655026) (lf 1204357)) (node (lf 819750800901554310) (lf 9150666003643397701648) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1941707) (lf 860268901815189512) (lf 1941707) (lf 1941707)) (node (lf 16577880275) (lf 666607517815701512) (lf 16577880275) (lf 16577880275))) (node (node (lf 1206980094371930122) (lf 734172510832263184) (lf 1062957271447437380) (lf 1206980094371930122)) (node (lf 133603213598867) (lf 1117015860944044056) (lf 133603213598867) (lf 133603213598867)) (node (lf 999917328870719638) (lf 1062926485121916940) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980598971) (lf 945830694444744712) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161207443) (lf 864791194952532022) (lf 14161207443) (lf 14161207443)) (node (lf 16644571321) (lf 9298086850338686091310) (lf 16644571321) (lf 16644571321)) (node (lf 1892581) (lf 882803389875388466) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 6789167512429386874900) (lf 8658034801) (lf 8658034801))) (node (node (lf 86322065875085) (lf 1135039058432458864) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 9298140903429819285568) (lf 1597507) (lf 1597507)) (node (lf 16040943787) (lf 1044943978019749958) (lf 16040943787) (lf 16040943787)) (node (lf 3260715) (lf 7305793449980110340134) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 891813887195267128) (lf 10000375941)) (node (lf 1342130966160039946) (lf 95662343831576) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 13893165199) (lf 882810539452432392) (lf 13893165199) (lf 13893165199)) (node (lf 1135043461982863588) (lf 7231889363602151653384) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1286285) (lf 95668450738200) (lf 1098989367538155594) (lf 1286285)) (node (lf 499733) (lf 8855274910680699322396) (lf 499733) (lf 499733)) (node (lf 12691900407449987383320) (lf 1004413777510744084) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 68727329235005) (lf 666609716838957068) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429642899) (lf 1080966176089964602) (lf 14429642899) (lf 14429642899)) (node (lf 7010609527555859234970) (lf 1080963973643829302) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15906709733) (lf 1004410481391730744) (lf 15906709733) (lf 15906709733)) (node (lf 3187075) (lf 8560117993903508357140) (lf 3187075) (lf 3187075))) (node (node (lf 221199) (lf 7084252365015470014480) (lf 221199) (lf 221199)) (node (lf 1630279) (lf 1117010363385823304) (lf 1630279) (lf 1630279)) (node (lf 1941733) (lf 1098989367538212938) (lf 1941733) (lf 1941733)) (node (lf 3522871) (lf 8560090984400371990570) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 8707908139066776682552) (lf 13356032135)) (node (lf 1941693) (lf 1080966172666970136) (lf 1941693) (lf 1941693)) (node (lf 12470404365078690807826) (lf 1044957718224109576) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577650871) (lf 7231952413996934955016) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222791) (lf 123158389325848) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418967) (lf 7896134290838605381660) (lf 135801968418967) (lf 135801968418967)) (node (lf 1126021967331803290) (lf 860288695038050342) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1139548161054703804) (lf 9002812825677532119052) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1269787) (lf 1080971125838446656) (lf 1269787) (lf 1269787)) (node (lf 11658900736126696767516) (lf 9298023806540972556346) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 15638257863) (lf 1004413780195098684) (lf 15638257863) (lf 15638257863)) (node (lf 3293453) (lf 9003056024455457079316) (lf 3293453) (lf 3293453))) (node (node (lf 1564823) (lf 819734301850910736) (lf 1564823) (lf 1564823)) (node (lf 1035945575395639430) (lf 9298122896727891165262) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8855513644349823500462) (lf 129749620613208) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3195205) (lf 9002920928561263624234) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1006739467) (lf 3391869) (lf 945859281747066940) (lf 1006739467)) (node (lf 1581231) (lf 138546787188760) (lf 1581231) (lf 1581231)) (node (lf 16376283284) (lf 846753702135431180) (lf 16376283284) (lf 16376283284)) (node (lf 141303956185273) (lf 8707709954294892953608) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1187981) (lf 1080953531236483100) (lf 1187981) (lf 1187981)) (node (lf 532537) (lf 7084387489496965791790) (lf 532537) (lf 532537)) (node (lf 1827035) (lf 1004400584847409194) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 76971988680716) (lf 2105535) (lf 2105535))) (node (node (lf 12550627467) (lf 1117005970372755534) (lf 12550627467) (lf 12550627467)) (node (lf 1581247) (lf 981890277923422272) (lf 1581247) (lf 1581247)) (node (lf 136905372803301) (lf 122608700555332) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391773) (lf 8560090982201348735014) (lf 3391773) (lf 3391773))) (node (node (lf 10805813393) (lf 1008885487811231760) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 8855446081551400173658) (lf 1663051) (lf 1663051)) (node (lf 17248952553) (lf 6124949611188743929864) (lf 17248952553) (lf 17248952553)) (node (lf 3244363) (lf 7305793456577180106802) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 7231970454783723536440) (lf 1204359)) (node (lf 8486322024707295297670) (lf 819740897712504856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1941701) (lf 1004393985495842824) (lf 1941701) (lf 1941701)) (node (lf 16309182643) (lf 6272640657369000624136) (lf 16309182643) (lf 16309182643))) (node (node (lf 147336437301261) (lf 864780748316999696) (lf 9003056050843736145988) (lf 147336437301261)) (node (lf 1089973376418857106) (lf 1135043453861691416) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332287348809) (lf 1004393986301149204) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846250171) (lf 1062924286098604040) (lf 16846250171) (lf 16846250171))) (node (node (lf 1220629) (lf 1008913531129298998) (lf 1220629) (lf 1220629)) (node (lf 67623924949035) (lf 8855446057362144362542) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876131) (lf 1004418177570586674) (lf 1876131) (lf 1876131)) (node (lf 8657969217) (lf 6936777493816350752788) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914386137229) (lf 837748699420622864) (lf 103914386137229) (lf 103914386137229)) (node (lf 680003) (lf 9150666030031676768320) (lf 680003) (lf 680003)) (node (lf 9224444023324234301610) (lf 1098987168514957382) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440943) (lf 1044926379995103270) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2617319431) (lf 3342691) (lf 909828285704781880) (lf 2617319431)) (node (lf 11745452171) (lf 1008901980485435416) (lf 11745452171) (lf 11745452171)) (node (lf 1974479) (lf 891787499385962504) (lf 1974479) (lf 1974479)) (node (lf 7986896983) (lf 8560054936911655288840) (lf 7986896983) (lf 7986896983))) (node (node (lf 3154255887) (lf 107214866432024) (lf 1098993765584666706) (lf 3154255887)) (node (lf 1499191) (lf 7896071240443822080028) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 122605479329812) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672121417788) (lf 747674510131773452) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13745439023113) (lf 105564055601216) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227823600260169882) (lf 8265069186607118663734) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906676933) (lf 101160975851576) (lf 15906676933) (lf 15906676933)) (node (lf 3285391) (lf 846758099980615700) (lf 3285391) (lf 3285391))) (node (node (lf 778263) (lf 8855139796094808195088) (lf 778263) (lf 778263)) (node (lf 47834057990151) (lf 1117012562409111624) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584211047) (lf 122609640112210) (lf 7584211047) (lf 7584211047)) (node (lf 3506491) (lf 828755795830571050) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1677860873) (lf 3178869) (lf 882808886963765308) (lf 1677860873)) (node (lf 1433647) (lf 963875879145439256) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 1098983321566609416) (lf 16309215443) (lf 16309215443)) (node (lf 66527500640313) (lf 828737104132898824) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1187857) (lf 136352529055768) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 8265105201110486532124) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 1004411579695415334) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056879) (lf 828739303424589836) (lf 1056879) (lf 1056879))) (node (node (lf 6107144219) (lf 113260637044808) (lf 6107144219) (lf 6107144219)) (node (lf 12685107357) (lf 1135009369000837178) (lf 12685107357) (lf 12685107357)) (node (lf 16577781959) (lf 122608163717180) (lf 16577781959) (lf 16577781959)) (node (lf 3440913) (lf 6936741474914936373286) (lf 3440913) (lf 3440913))) (node (node (lf 8191210140627507527822) (lf 8043618164838932889616) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 40136939708425) (lf 9298140911126400680014) (lf 40136939708425) (lf 40136939708425)) (node (lf 13577380161132323242088) (lf 127558314950748) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342661) (lf 7231952437086679138354) (lf 3342661) (lf 3342661)))) (node (node (node (lf 5033517067) (lf 3539325) (lf 1044938474623008828) (lf 5033517067)) (node (lf 1581201) (lf 1080977167783411736) (lf 1581201) (lf 1581201)) (node (lf 1761367) (lf 891789698409218060) (lf 1761367) (lf 1761367)) (node (lf 1121531563521933496) (lf 882780299929878536) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1204243) (lf 837765199141748782) (lf 1204243) (lf 1204243)) (node (lf 991289) (lf 7896071250339426730030) (lf 991289) (lf 991289)) (node (lf 70925010313305) (lf 1004413778987139114) (lf 70925010313305) (lf 70925010313305)) (node (lf 2056383) (lf 9003056020057410568204) (lf 2056383) (lf 2056383))) (node (node (lf 1286173) (lf 1080981569252753494) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 1135012667535720512) (lf 1581121) (lf 1581121)) (node (lf 136355080093924) (lf 1044942872669577284) (lf 136355080093924) (lf 136355080093924)) (node (lf 3522845) (lf 7231952430489609371686) (lf 3522845) (lf 3522845))) (node (node (lf 15100813457) (lf 7896134284241535614992) (lf 15100813457) (lf 15100813457)) (node (lf 12175256455500754599946) (lf 9150666047623862812768) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1990771) (lf 7305541231908302716936) (lf 1990771) (lf 1990771)) (node (lf 3359055) (lf 882803389674061874) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335435) (lf 3277149) (lf 846777891189915704) (lf 1335435)) (node (lf 3825524745) (lf 963856087935844376) (lf 3825524745) (lf 3825524745)) (node (lf 1695823) (lf 860285394489851912) (lf 1695823) (lf 1695823)) (node (lf 1675407239156768882) (lf 747672310840082440) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 1155211) (lf 107212047974416) (lf 1062958370959065158) (lf 1155211)) (node (lf 499763) (lf 7895990175650529263644) (lf 499763) (lf 499763)) (node (lf 48934106505241) (lf 828743701672427540) (lf 48934106505241) (lf 48934106505241)) (node (lf 68727732084845) (lf 1098953083654471688) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537312389) (lf 1135007172595253302) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550600218) (lf 9298239972726016966702) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892515) (lf 1044940128856637490) (lf 1892515) (lf 1892515)) (node (lf 17249050849) (lf 8560090972305744085012) (lf 17249050849) (lf 17249050849))) (node (node (lf 846764701413228684) (lf 963849490866044944) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1728707) (lf 981897974504865864) (lf 1728707) (lf 1728707)) (node (lf 200119438647402) (lf 111057050468426) (lf 200119438647402) (lf 200119438647402)) (node (lf 3375413) (lf 8707908129171172032550) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9597689991) (lf 3260781) (lf 8560235107285029503032) (lf 9597689991)) (node (lf 129204361715851) (lf 864791188308672536) (lf 129204361715851) (lf 129204361715851)) (node (lf 1974497) (lf 945830694914506760) (lf 1974497) (lf 1974497)) (node (lf 16712130803) (lf 6936777487219280986120) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154239495) (lf 13086818328) (lf 1062977062656868440) (lf 3154239495)) (node (lf 93696104730989123407757334) (lf 9298023790048298139676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 1044916484390510612) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719085) (lf 6789167508031340363788) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 48932092846101) (lf 927848738507571264) (lf 48932092846101) (lf 48932092846101)) (node (lf 68723839311931) (lf 9150666024534118629430) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449944167) (lf 122607895281720) (lf 7449944167) (lf 7449944167)) (node (lf 3457287) (lf 9002893894868871446548) (lf 3457287) (lf 3457287))) (node (node (lf 1319063) (lf 6862972500923845558288) (lf 1319063) (lf 1319063)) (node (lf 98531217821732469624815622) (lf 1135030259721961544) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449731119) (lf 1062964968028889170) (lf 7449731119) (lf 7449731119)) (node (lf 3375425) (lf 7453331375972059414570) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205143287027277830) (lf 3375481) (lf 891816086218522684) (lf 9740205143287027277830)) (node (lf 11142328850567594852366) (lf 1116998268757737496) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605361377491) (lf 1004384090159480844) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445145505848) (lf 9002839845076273135624) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1224988445433233416) (lf 819744752848519196) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 466999) (lf 8855446047466539712540) (lf 466999) (lf 466999)) (node (lf 1567320846287716380) (lf 91265841168422) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 974959) (lf 846753701665669132) (lf 974959) (lf 974959))) (node (node (lf 6107127819) (lf 123156241842248) (lf 6107127819) (lf 6107127819)) (node (lf 16980123837) (lf 9298122885732774887482) (lf 16980123837) (lf 16980123837)) (node (lf 1908841) (lf 1099000917242314812) (lf 1908841) (lf 1908841)) (node (lf 3227925) (lf 8560054953404329705510) (lf 3227925) (lf 3227925))) (node (node (lf 4362346525) (lf 8043645186436697161744) (lf 4362346525) (lf 4362346525)) (node (lf 57730333745221) (lf 8265123247394833252438) (lf 57730333745221) (lf 57730333745221)) (node (lf 1657395039200706664) (lf 1062977068226936936) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3260743) (lf 8707691962986127622194) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13624254603) (lf 3441023) (lf 8707908141265799938108) (lf 13624254603)) (node (lf 131954281660560) (lf 1080981565829988376) (lf 131954281660560) (lf 131954281660560)) (node (lf 48934106488855) (lf 1004418175020449804) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389615731) (lf 891787498916200456) (lf 8389615731) (lf 8389615731))) (node (node (lf 5570224147) (lf 963865988708352046) (lf 5570224147) (lf 5570224147)) (node (lf 66524816023577) (lf 927837185985019950) (lf 66524816023577) (lf 66524816023577)) (node (lf 106390194929471084095537184) (lf 122606955757610) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958111) (lf 6789149498030877360148) (lf 1958111) (lf 1958111))) (node (node (lf 51129237020685) (lf 1080983768276009050) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705601568) (lf 8855365002464456196160) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742795) (lf 1099000917779185732) (lf 7315742795) (lf 7315742795)) (node (lf 3473695) (lf 9002839861568947552294) (lf 3473695) (lf 3473695))) (node (node (lf 1400995) (lf 8265105194513416765456) (lf 1400995) (lf 1400995)) (node (lf 14698537163) (lf 122605479125012) (lf 14698537163) (lf 14698537163)) (node (lf 7986896947) (lf 8707493781512778776584) (lf 7986896947) (lf 7986896947)) (node (lf 3162451) (lf 8560181060790966075442) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 1161964988953346054) (lf 3424599) (lf 97862709608498) (lf 1161964988953346054)) (node (lf 100617059360903) (lf 9298140877041540218896) (lf 100617059360903) (lf 100617059360903)) (node (lf 129207314800843) (lf 860264503768612872) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846332147) (lf 6789068426640514777096) (lf 16846332147) (lf 16846332147))) (node (node (lf 7453250302387237781643) (lf 100066497421366) (lf 9002902928456405270596) (lf 7453250302387237781643)) (node (lf 11289920815357227327506) (lf 1117012562409111576) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 103367511432038939215052822) (lf 1044940126306500620) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599027) (lf 909801897425715208) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013707411) (lf 1116999921649516590) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 1116988373153153070) (lf 136352328261814) (lf 136352328261814)) (node (lf 876647) (lf 1099000916034355242) (lf 876647) (lf 876647)) (node (lf 8658067569) (lf 8707610881700160389140) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663781805736280076) (lf 1117015865977405536) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953526433) (lf 9298122889031309770816) (lf 12953526433) (lf 12953526433)) (node (lf 16846266603) (lf 108858027212870) (lf 16846266603) (lf 16846266603)) (node (lf 3506473) (lf 8560136018197622521894) (lf 3506473) (lf 3506473)))) (node (node (node (lf 9463472261) (lf 3473761) (lf 882806687940509752) (lf 9463472261)) (node (lf 1333122668064718856) (lf 1134992876326060056) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 12322920488879339913230) (lf 1004403881100640264) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980582645) (lf 6567806576947399835656) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537246853) (lf 1080953530431176720) (lf 9003056051943247773766) (lf 10537246853)) (node (lf 499769) (lf 7084387479601361141788) (lf 499769) (lf 499769)) (node (lf 66526426767385) (lf 891794096455729172) (lf 66526426767385) (lf 66526426767385)) (node (lf 70926889492573) (lf 6567707499954620760076) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 5838659603) (lf 981886984287633466) (lf 5838659603) (lf 5838659603)) (node (lf 138001260109995) (lf 927841584031531062) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990819) (lf 1098983324385181746) (lf 1990819) (lf 1990819)) (node (lf 17248821441) (lf 7305739396888977145876) (lf 17248821441) (lf 17248821441))) (node (node (lf 270351) (lf 1134986279256260624) (lf 270351) (lf 270351)) (node (lf 21743837250) (lf 981902372551442504) (lf 21743837250) (lf 21743837250)) (node (lf 16980517101) (lf 1044957722653294666) (lf 16980517101) (lf 16980517101)) (node (lf 3424567) (lf 7231925411090868355114) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3408241) (lf 1044936275599786040) (lf 13355835527)) (node (lf 12684976269) (lf 1135007169977434136) (lf 12684976269) (lf 12684976269)) (node (lf 50033618214931) (lf 122604674056200) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880247) (lf 8707664918298619166728) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892722831) (lf 119857706909720) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669479) (lf 1080949679992668188) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126021967331868874) (lf 1004396186532397094) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9445872513900345131196) (lf 801717705391882252) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 84628054252196339615170568) (lf 1008911876090257472) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8389140541) (lf 8265006138411358617658) (lf 8389140541) (lf 8389140541)) (node (lf 6912794663) (lf 1099000916973879352) (lf 6912794663) (lf 6912794663)) (node (lf 3195149) (lf 1098959680724205588) (lf 3195149) (lf 3195149))) (node (node (lf 1564827) (lf 8855220860888101011472) (lf 1564827) (lf 1564827)) (node (lf 1035945575865442498) (lf 8265105228598277226574) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911055) (lf 127556167467096) (lf 16040911055) (lf 16040911055)) (node (lf 3522881) (lf 8560181056392919564330) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9664798854) (lf 3187075) (lf 8560199080687033729084) (lf 9664798854)) (node (lf 11745419407) (lf 123151745351704) (lf 11745419407) (lf 11745419407)) (node (lf 16443285653) (lf 1004400582834143244) (lf 16443285653) (lf 16443285653)) (node (lf 141303956283625) (lf 846751502642413576) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1187983) (lf 963859940924637212) (lf 1187983) (lf 1187983)) (node (lf 3825655833) (lf 7896026214343152943150) (lf 3825655833) (lf 3825655833)) (node (lf 778327) (lf 1098983323579875366) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 8560172032700990390284) (lf 2105591) (lf 2105591))) (node (node (lf 14698127515) (lf 138551552344136) (lf 14698127515) (lf 14698127515)) (node (lf 516155) (lf 9298276008120105762874) (lf 516155) (lf 516155)) (node (lf 8121032777) (lf 945863680263340100) (lf 8121032777) (lf 8121032777)) (node (lf 3490073) (lf 7453286337776762372134) (lf 3490073) (lf 3490073))) (node (node (lf 4362346513) (lf 927820693310603280) (lf 4362346513) (lf 4362346513)) (node (lf 12101532526851584983048) (lf 9298167937122211463254) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16175177961) (lf 1099005867393450088) (lf 16175177961) (lf 16175177961)) (node (lf 3539273) (lf 846774592655032370) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 8707908135768241799218) (lf 1335429)) (node (lf 1035927981531652258) (lf 9298239956233342550032) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663117) (lf 666607518017028104) (lf 1663117) (lf 1663117)) (node (lf 16577880243) (lf 8559955857719852957704) (lf 16577880243) (lf 16577880243))) (node (node (lf 1206980094371930122) (lf 783715955024183312) (lf 1098986069003272260) (lf 1206980094371930122)) (node (lf 837769598262853778) (lf 1135030259721961496) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1108007568553951382) (lf 1098955282677751820) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315739) (lf 8560235080896750436360) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013756563) (lf 107214598111286) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 8265105211006091182126) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 1004410480989077554) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 8560054943508725055508) (lf 8658034785) (lf 8658034785))) (node (node (lf 103914386186389) (lf 702640708586242064) (lf 103914386186389) (lf 103914386186389)) (node (lf 565315) (lf 8855446067257749012544) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 1044957722384859206) (lf 16846250187) (lf 16846250187)) (node (lf 3309867) (lf 7748515307749944885286) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 891813887463702584) (lf 13221666949)) (node (lf 1342130966965346314) (lf 927837185984806936) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 16040714383) (lf 882780300131205128) (lf 16040714383) (lf 16040714383)) (node (lf 2023543) (lf 7305676339897124077576) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 107214061027352) (lf 1044946171204436042) (lf 1171471)) (node (lf 958525) (lf 9297996768450533867548) (lf 958525) (lf 958525)) (node (lf 51133398278219) (lf 945837291984273428) (lf 51133398278219) (lf 51133398278219)) (node (lf 68726792364093) (lf 6567788564747913576460) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12282159239) (lf 1116994973108994106) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 1116992771199664182) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443580645) (lf 1004411580903374904) (lf 16443580645) (lf 16443580645)) (node (lf 3219847) (lf 8707691946493453205524) (lf 3219847) (lf 3219847))) (node (node (lf 778267) (lf 702640711539064848) (lf 778267) (lf 778267)) (node (lf 47834058006599) (lf 1135024762163740744) (lf 47834058006599) (lf 47834058006599)) (node (lf 2072813) (lf 1099000918181838922) (lf 2072813) (lf 2072813)) (node (lf 3359035) (lf 9002812842170206535722) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7305658333200028598407) (lf 3506545) (lf 9003056044246666379320) (lf 7305658333200028598407)) (node (lf 1941645) (lf 1135009369000722456) (lf 1941645) (lf 1941645)) (node (lf 12470512451469747699730) (lf 1062954524547579912) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2039929) (lf 7305739390291907379208) (lf 2039929) (lf 2039929))) (node (node (lf 13892706439) (lf 131952334995480) (lf 13892706439) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 8043708243428550230044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 1004403883113906214) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609204256956) (lf 7305739392490930634764) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1946378259) (lf 1116999922857476160) (lf 1946378259) (lf 1946378259)) (node (lf 12953559227) (lf 1008908577555415098) (lf 12953559227) (lf 12953559227)) (node (lf 15638257831) (lf 1004418178241675324) (lf 15638257831) (lf 15638257831)) (node (lf 3326221) (lf 9003074038853966594068) (lf 3326221) (lf 3326221))) (node (node (lf 1826967) (lf 8043600150440423374864) (lf 1826967) (lf 1826967)) (node (lf 8486466157489704943750) (lf 8265123242996786741326) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974385) (lf 129757338239064) (lf 1974385) (lf 1974385)) (node (lf 3227973) (lf 1044928579018358826) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1812045835) (lf 3416479) (lf 8560235109484052758588) (lf 1812045835)) (node (lf 1433745) (lf 963883575726948376) (lf 1433745) (lf 1433745)) (node (lf 134154513055892) (lf 1004406080392364044) (lf 134154513055892) (lf 134154513055892)) (node (lf 1153058410315284712) (lf 9002857859474782650376) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10805715081) (lf 1116982328255512604) (lf 10805715081) (lf 10805715081)) (node (lf 4362543129) (lf 837765193034842158) (lf 4362543129) (lf 4362543129)) (node (lf 1827031) (lf 882798991828877354) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 1044912086343942156) (lf 2056439) (lf 2056439))) (node (node (lf 14698111115) (lf 1135020366734786638) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 1008911876090298432) (lf 1564859) (lf 1564859)) (node (lf 1117024664621465828) (lf 107758515617860) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440925) (lf 8707664934791293583398) (lf 3440925) (lf 3440925))) (node (node (lf 12953329821) (lf 1080943082922901520) (lf 12953329821) (lf 12953329821)) (node (lf 58829979639883) (lf 9150593986731289870426) (lf 58829979639883) (lf 58829979639883)) (node (lf 17248952553) (lf 6789032397843495747592) (lf 17248952553) (lf 17248952553)) (node (lf 3260747) (lf 7453367409167124955186) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 7305757431078695960632) (lf 1335431)) (node (lf 466983) (lf 837755296490422296) (lf 466983) (lf 466983)) (node (lf 1613965) (lf 860280996443275272) (lf 1613965) (lf 1613965)) (node (lf 2007157) (lf 6567788562548890320904) (lf 2007157) (lf 2007157))) (node (node (lf 9731940491) (lf 864770297789153296) (lf 8560199086184591867974) (lf 9731940491)) (node (lf 8929061901273685835922) (lf 7084333436405832597532) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526963769431) (lf 1004396185324437524) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846119099) (lf 1098953083654438920) (lf 16846119099) (lf 16846119099))) (node (node (lf 1946361877) (lf 1080963977066709046) (lf 1946361877) (lf 1946361877)) (node (lf 94902964506261946789871642) (lf 9150593962542034059310) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925351) (lf 122607492595762) (lf 1925351) (lf 1925351)) (node (lf 8657838145) (lf 7231925398996240449556) (lf 8657838145) (lf 8657838145))) (node (node (lf 6936696433977169445004) (lf 864770297587499024) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1614019) (lf 9298239982621621616704) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 1099000917913403462) (lf 1941613) (lf 1941613)) (node (lf 3457327) (lf 1098969576328855590) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764803079) (lf 3211625) (lf 909828285973217336) (lf 4764803079)) (node (lf 15772016811) (lf 1080959575597105176) (lf 15772016811) (lf 15772016811)) (node (lf 1695889) (lf 1004411577682149384) (lf 1695889) (lf 1695889)) (node (lf 7986896951) (lf 8707628889501600137224) (lf 7986896951) (lf 7986896951))) (node (node (lf 5301739535) (lf 105564055535640) (lf 127550328897624) (lf 5301739535)) (node (lf 93694038668630720082395158) (lf 8043645193033766928412) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608357357961290) (lf 81370236551188) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792886373586534460) (lf 8560036924712169029644) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 48929945346069) (lf 105557948653632) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548349) (lf 8265123229802647207990) (lf 1548349) (lf 1548349)) (node (lf 16443547845) (lf 105015709204536) (lf 16443547845) (lf 16443547845)) (node (lf 3293443) (lf 8560136008302017871892) (lf 3293443) (lf 3293443))) (node (node (lf 778255) (lf 9150287701274697891856) (lf 778255) (lf 778255)) (node (lf 98531217821735768226848834) (lf 1135026961187029064) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7584211023) (lf 1044950575089516626) (lf 7584211023) (lf 7584211023)) (node (lf 3522875) (lf 828755796099006506) (lf 3522875) (lf 3522875)))) (node (node (node (lf 40133852274697) (lf 3228021) (lf 882808887232200764) (lf 40133852274697)) (node (lf 61026049810471) (lf 981890277923356696) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430134419) (lf 1098953083654496264) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955258445950943288) (lf 828737104401334280) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9346855575561) (lf 138549404860440) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653868811560468630) (lf 8855401011470265925660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057693) (lf 909818390569893926) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056863) (lf 8560117989505461846028) (lf 1056863) (lf 1056863))) (node (node (lf 3959644179) (lf 117658683621448) (lf 3959644179) (lf 3959644179)) (node (lf 16980091067) (lf 7896134307331279798330) (lf 16980091067) (lf 16980091067)) (node (lf 16577781927) (lf 1044938474622804028) (lf 16577781927) (lf 16577781927)) (node (lf 3457297) (lf 7231889380094826070054) (lf 3457297) (lf 3457297))) (node (node (lf 1318945) (lf 864770298124697616) (lf 1318945) (lf 1318945)) (node (lf 57730333745223) (lf 8855446074954330406990) (lf 57730333745223) (lf 57730333745223)) (node (lf 1657386792662171752) (lf 129749620613212) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3162439) (lf 828760193877082162) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9597722763) (lf 3359103) (lf 1098981670956761148) (lf 9597722763)) (node (lf 1974465) (lf 1135020364117164056) (lf 1974465) (lf 1974465)) (node (lf 48934106587207) (lf 1004411577950584844) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315186360) (lf 8560172030501967134728) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1543675923) (lf 864786796906020910) (lf 1543675923) (lf 1543675923)) (node (lf 8120639513) (lf 8265006131814288850990) (lf 8120639513) (lf 8120639513)) (node (lf 53332555800609) (lf 1004418177033715754) (lf 53332555800609) (lf 53332555800609)) (node (lf 2023663) (lf 9003074034455920082956) (lf 2023663) (lf 2023663))) (node (node (lf 15944730714125) (lf 1117010366271782998) (lf 15944730714125) (lf 15944730714125)) (node (lf 11806208975238779568160) (lf 7896134310629814681664) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136355549880550) (lf 1044957722250641476) (lf 136355549880550) (lf 136355549880550)) (node (lf 3359007) (lf 828753596807315494) (lf 3359007) (lf 3359007))) (node (node (lf 15101075617) (lf 8043708236831480463376) (lf 15101075617) (lf 15101075617)) (node (lf 12175328513094792527882) (lf 9298240000213807661152) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679251) (lf 630578720528236552) (lf 7852679251) (lf 7852679251)) (node (lf 3457359) (lf 8560172053591711318066) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597579) (lf 3318163) (lf 8560136028093227171896) (lf 1597579)) (node (lf 7046750217) (lf 981870486713761816) (lf 7046750217) (lf 7046750217)) (node (lf 61028197556295) (lf 801715506838388744) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104933028083) (lf 747672311108517896) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731940485) (lf 963859940119330832) (lf 1098987168514900038) (lf 9731940485)) (node (lf 7852236851) (lf 8264925057125391384604) (lf 7852236851) (lf 7852236851)) (node (lf 66526426882073) (lf 1004403881905946644) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727732084829) (lf 8707908112678497615880) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 85771907383428) (lf 864793393975787578) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916399648939) (lf 9298276001523035996206) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990891) (lf 1044932977064927282) (lf 1990891) (lf 1990891)) (node (lf 17249050817) (lf 8707664924895688933396) (lf 17249050817) (lf 17249050817))) (node (node (lf 846763051944411276) (lf 981863889643962384) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1613893) (lf 1008919572671742024) (lf 1613893) (lf 1613893)) (node (lf 200119438671981) (lf 122609103208522) (lf 200119438671981) (lf 200119438671981)) (node (lf 3391797) (lf 9003056034351061729318) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10134560903) (lf 3309933) (lf 101161244491832) (lf 10134560903)) (node (lf 8633913991695749628042) (lf 100060390408216) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1843345) (lf 1004418174752014344) (lf 1843345) (lf 1843345)) (node (lf 16712130791) (lf 7231925392399170682888) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301723143) (lf 113260637044760) (lf 1099005860212703320) (lf 5301723143)) (node (lf 101717107957927) (lf 927827290380369948) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 1044957719029415956) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719037) (lf 6936741460621285212172) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 48932092846089) (lf 963875884313002048) (lf 48932092846089) (lf 48932092846089)) (node (lf 4094124061) (lf 9298239977124063477814) (lf 4094124061) (lf 4094124061)) (node (lf 7986815079) (lf 1044940129259290680) (lf 7986815079) (lf 7986815079)) (node (lf 3227913) (lf 9002902902068126203924) (lf 3227913) (lf 3227913))) (node (node (lf 1319055) (lf 7084333429808762830864) (lf 1319055) (lf 1319055)) (node (lf 98531217821735768159698950) (lf 1117024657037197384) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194347) (lf 1062972121699680338) (lf 16175194347) (lf 16175194347)) (node (lf 3408193) (lf 846770194608521258) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79174032212100) (lf 3424633) (lf 8560181066288524214332) (lf 79174032212100)) (node (lf 11142328850567594819598) (lf 1135012667535654936) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8929206034056095482002) (lf 747674510333100044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955257345633878072) (lf 7231970428395444469768) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1224996691971784716) (lf 837759151358033948) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 3825655833) (lf 9150593952646429409308) (lf 3825655833) (lf 3825655833)) (node (lf 1567320846489067548) (lf 122606687289382) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 909407) (lf 8560136003903971360780) (lf 909407) (lf 909407))) (node (node (lf 6107389979) (lf 123151745351747) (lf 6107389979) (lf 6107389979)) (node (lf 139101174472861) (lf 8265123232001670463546) (lf 139101174472861) (lf 139101174472861)) (node (lf 7584161895) (lf 891820484734795844) (lf 7584161895) (lf 7584161895)) (node (lf 3277077) (lf 9002776811174164250662) (lf 3277077) (lf 3277077))) (node (node (lf 6509830173) (lf 8265006115321614434320) (lf 6509830173) (lf 6509830173)) (node (lf 48933166948361) (lf 9150566962934502342742) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507192107241) (lf 1062977062656868447) (lf 132507192107241) (lf 132507192107241)) (node (lf 3375433) (lf 9002839868166017318962) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11476787339) (lf 3473791) (lf 9003056046445689634876) (lf 11476787339)) (node (lf 1466419) (lf 1117010363385823256) (lf 1466419) (lf 1466419)) (node (lf 65426781003847) (lf 76972190007308) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615723) (lf 891787499184635912) (lf 8389615723) (lf 8389615723))) (node (node (lf 5570256915) (lf 981880387217866798) (lf 5570256915) (lf 5570256915)) (node (lf 8120639513) (lf 963865983540854830) (lf 8120639513) (lf 8120639513)) (node (lf 12987084341976450695200) (lf 1044940128319766570) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958079) (lf 6936723450620822208532) (lf 1958079) (lf 1958079))) (node (node (lf 51131384569877) (lf 1117012567442522202) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705568800) (lf 9150512907644345892928) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315742763) (lf 909835982755938374) (lf 7315742763) (lf 7315742763)) (node (lf 3490079) (lf 7231970444888118886438) (lf 3490079) (lf 3490079))) (node (node (lf 1466531) (lf 8855401004873196158992) (lf 1466531) (lf 1466531)) (node (lf 15772278987) (lf 122606687084582) (lf 15772278987) (lf 15772278987)) (node (lf 8255332435) (lf 9002641686692668473352) (lf 8255332435) (lf 8255332435)) (node (lf 3227987) (lf 9002902918560800620594) (lf 3227987) (lf 3227987)))))))
set_option maxRecDepth 524288 in
private def p31477 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf3e119832c832f05940cb40cd809a15641e740c9819a032401240198a3600648a45193a36a0be48c951b594a20b9c59051b382a606123bac7c90ee946c6346832e8a03138c28051af8a9e15d22dfc5c10b7e14aa8d5c82510bf218442f4e0da35638340bf81811bd53836706817b1bf146b62a78570a35738246f8817d1cd146a602091a78052017a8d2c6e70dde1b128d1ca6b00aa27c28d0c51b0032084a198c36f0661467e2bf80710a1608b441a87918f761e428cec0110032017a8cdc01500bd46662ab85530e01465e34683308e6715fc399511f8e36447a8cac71f0715464e51f82e314a146460fd854f041d43e605a83690b721c4c89e85db0f2743e43c9518f816a097a199c36f066546361b7868d0665462e0b2819ca3131c1430d86b2a30f01c42bf808d230b45f484d51838b921714295509b80e208ba840d09b21160f6c840509b87c20f5484d5181894e2ea28bfc49f093212745dd517da1ea1d128bdce291e1a04ec7da51798dde1b9433b51778e0e1aca876c3930b0643b48bac075045d44a62bf838f00e244a23e9c81f0fa545ce2f785e30e0145c629986c30c591d863dd8760a2df145c28c8698a1b3156486c516d8dea1bc4377820905ae072c135516b86da1c9c0fb838aa2d31c7c36551678b720dac05a825c908f21b44378846a2cb1c2c1bd516389c61c4c27f5161a2961c64380515f873213c427783cea2bb19943368700a2b701d41165159844208647ba51578226117a15dc369057544ce1b29132842307ec02682690421455615f90d8a2a71ef48a8c8790f25453e437876ca26318cc898514d8bb643e43fa514b8d121a1c295514983f6084286cc1fb21b1451e1b6824d0715451629786270ae1450e297866b0ae1450634586caa27f16e42ed513d8b72080c12f513b86c21b3289cc4e303d644cc27f91378f8a20a64158828a26b0da4171913383d60dfa898c369040616e412f81b1057944ae342815f0635449e1b78695223f16fc380450589d61412794c4ed06de1a5c380483b8c4e1b220d0c61502260a4a0cfc19f03760682399c50b225616721d2c54700720ef200fc01f208214b4298852f2086409c8229127074a3b4a00fc01f0e5b089472a46798d1a1c0233ac6790dce19d229ac6a90b390e96157883a84a31f5c3e5401fa23e410c1d29045003e3b4c15782512035007e1d290450e5a14d4813801f07421f3c399874900d6006c0058093056205d408f8f28a25f142c895c83910ce20ba88fc55d0b2e0e9429c904522560a8c7eb472d874a4114396911ea25b15f42cd511f8a2a144c15882a31e523f5c0148107004943fe2bf859a9077092c80d43a3874616743f4c7cf0f13216c41d472d8082086c7bb43a58fd244b429b9027071e14cc82185150a1a34dc69d821b044a3ddc72a8041223e08447da825504ce15fc87f8f29055a406c1d287cb04961cb4769878900e208b287fc5150a2600a401290ff01de017a3f4c537204e0e3c29990430a2614341e983e1205a395402183cb083a10a481a87e91f6a447e28a850d0436447a3f4c57d00ea0fdc3f485650e5a20e42cd512d8a6e409c1c7912d003e0e8a896c533208601ac00985150a1a1f2c396878904363ddc108826104aa20047da512b8a62410428a85130a22143469b8d3b05623ca4112821b055e00bc0838e551eee0a54149901b00820b241088321004a03240ea8193023d449e2cb90450a2a14441c7839f0a72449c1588fd71e520abc083829520360c3c18f8fb500e215fc894c22f0f121cb43e583a6a24f14bc88ec2a320890ec6326813305a5007e00f903522461f3c399874900fa3b4c035911d0121007e1c7850d00d6007c00991230f961f3c39687330fd220bc41d9127208214b42979043208a15f42ce83f70c32107428583cb076240b2893c01300160f8472a912581e2018a891c38f074d44863f488670f95447e7bb82610421447606a8013001601640318e54a23705f404951198026002c88bc0eb00c1445630986970529444e3268133091d1d7e421875ea22306e4407886f0ef1443e3f488670e89443633086670e01442e0be8094a21304943188149220f1974431c7671056218a034c68b0995019e034800900cd44162a782c50092084a881d0ff023d44062be859ca1ff041408181d48d9f13c42e584308d9b1b3437286cea1fb012c01250d583fe435287dc6e30bb621dc87cc879108943de43387e88faf1cb43eb50f590ce1e22879c381061943be2bf90ee900315fc11647358e6a200241bc54107751cbe39788368f371cd43cd47d98e5e1f62878c7ed10b61ffa877c8390b3943b61fb90eb8e721e3a874c59d0fd2219c41c50e78e0e176a3f8c5f10ae51ce639c87f08f17216c3c550e581c6438e4138757909a1d5a870c12d0262009286fc12f0256009286ec68b02ce132a86dc0b501c14366026821286fb0d941be50d780fe098c11f4b23820e0a4a522ca4516460bdc1708a3c9647291459182df14b9291617882db05de291286ac1070c160a4a869c1bd03860672145c16505160cb2868c1bf038a0672867c2af209543361e983e107ba39f2865c2bf060d43260fd851905160852863d0c92196431a770cec305463b82865c2ab05323faa864c2a72191431e86390c9855e0a747ef50c79fa60a8c81143a1871e0e82862c1eb06f5) (ReplayFast.packedGroup 6 0xc72937c16102c6009218ec343063949b609181488be717cc8d0526b82ce0672934c2c90525499e0ea82c904d51dee3ab877aa4cb1c9c28252638aca01648e15261a432038292fc1610236066a8dcc5012372052a92ec6e70dde1b2a92dc59d24b31d3c4205257815a16bc8c5819d0d96058c3449255847e094a929c71d0d1a1b2a906c70b067a4832928c6450e01493e2de8424a49b183c380524b8b7a0972924c1ef2315491e3e2924590521402921c7390ef949060218060a47f1a54199523d83ee48ee38e8504910702d42dc8882a3ff0d248ff5239816a037a91bc6f704d548d626b870909fd48ce413884b0eae20848a880b50b7244fc42d821f01c148c638e86caa4130d24904431d8d060c72917c70b245b0df435a922b90b21efa3f1c7e3104d48a64188807090d489e02b80e0a44b1a2c911c16723e544c60f59130a44347642ec521f83d2015c251921d8a0246e40a4521b815204740cc52198ec61d5290bd0e30a0148568a88750a427437c16a52118182109a904c1dd2411027e34b84ce812f027c04b8024a3cf16dc8f3520f816a48361be91eb01bd1dd63ba8874a417057c342831ca413135c898520782be12f2902c3fd0991480e2a79148a40304940a451ff8e160df28fec167099947ee2db8424a3f315641e651f782aa13548fac681097947ce1fe84cca3e30ff42eec1710d2e13322ebc5dd0daa175a8f7c1dd23db1c541be51eb8eb21f128f4c71706f944c638b9130a3cf02dc21251e58eae03828f1c84b0bb547862db83af084d477e3e38850a3bb0be41bb51db83ea14128ecd1d10a011d9e3b387c4a3af0ebc1f451d58aca16dc2ed51d389fe4746414884ea39f220407051cd8fea1d428e5c27500cd47260788066a38f159489f51c58b7a097a8e1c0e11102176a3b8c7570ee1470639a87d0a31f1a0425d516590b2208a8add1bf2273438c07051358146066288fd11f06f544c61be911f8f8a20a427f51098f221dfa876c03d007e0752872c7370ef9436e87291bea18b06e4419488381be1764440c75b10a121fe05b80e090fb1c2426b84fc90f71edc416487984520c7243bc1130c2a0a521d1c38f074521be174913090db127c884486986ca44e21e7c36f079d219e344911e90c301d4876485b86d6463a426c36522c920ee2c1915a906f0e4441b482b8e2e44d240fc71910750dfe1b2837e84bb0dac12e43fb87260fea40ac1e721b513fe27184fe85170dc414543b787220eda1dec39107790af61b482bc84bf0dac12f425986d609621fbc39307ed0ae61b482b8856f0da415b431986ce0c6212dc36b04b51f261b290c486f70d941bd437986ca0de21bbc36506ed113e1ca844e87730e441dc43bb87220eea1dfc391077d112e1ca844a889b0e5422644b989ca12e225ec4e5097910962748424896f139425b47778f921dda3e3c7c90f8d1ede3e487b68f5b1f243d647698f921da23adc7c90eb506e641581b88ee720ac3b947f990561fe23f2c82b10291d6641587588f7720ac3f2476790561d9a003c7bb000d1ee63dd87b88e9f1eec3a747438f761d0a39bc81f0e6d1d3640f874c8077213401d484b909a212a3fbc84d0fed1f8e42687e28f2f21343cb47a190c21e82403c861100d1f8643087e090b321bc436480f90de203a3d8c86f0f611e7e437879e905f21e4417473b90f21cea406c8791019201643c88048feb21e43fa47af90f21eba3d1c8790f45210e4218858903b210c40e480b9086202a40dc85b10351fb642d87ec8e93216c3a4480990d220223c0c8670f011cae433872a8ffb219c3fe46e390fe1b8a429c8830dc520d643d86e290672204371483190fa1b8a417c8770dc5180e42986028a1720c42854781905e142a3bfc8350a151df6419850a83731dfc0dc477b8efa06e23bbc78103711cf63bd81b88e771ddc0dc403b8e7a00ea003c73b000d1cde39b80068e631cc4003472b8e56001a3b6c1df09c613fc411886f0eda054c0c2886d0d061acc41088790f5e0a9418d431786ce0c5a18dc36706350c761b3831c8977139425d448589ce1212241c4e70905121e2738486884713a4211442789d2109a1fac39307e90fe61c983f887e70e4c1f94451872a114227ec4e309f913e627184f889f7138c27d51b186de46c2034c4ed00d146561b69194a32f0dbc8cb51558ab245528dfc1e922c544ce38b9132a2eb160c8ba51578c2a455a8d0c1f10a0944560ff9114a2570d9c89543a587220e92135c37304d510c62788430898f13b4263440987361022591c1ff16450b461b882d085ab0dc416a42d786e20b5a19ac36f06690cbe1b7832e865b0dbc196421383f6084a107c1fb041d08560fd8214a1af07f486b428f83fe0a3a149c1ff0525117e1ce845e841b07ec10643cd87320f32249c4ef092512462778490891f13bc24742cf86e20b3a169c37105a50a5e0ff8296852307fc148429583fe0a5211fc1fd047d0f2e1cc83ca878f0e641e343c987320f22245c4ef09151236277848c87170db41c544cf89da133a265c4ed0995132627684c8899b13b426640cd87320332294c5292341444e2779112834307fc0d043b186e20ec2882c1fb2209466e014919b023d46f6297862ca37705148dcc8250ec721843b142118ab208423bcc779037146de2978571236b1464316478590c21e123d3c8610f4d)) (q (ReplayFast.packedGroup 6 0x2922916c70b0d0248b296fc57d1b1947e602691f8943f287c96f8a20a6eb1c8433b46798e3619e29b9c54f26a130b60398c2c8f631ec418d537185460ac4702536f8a1211429b6c54d07954dae227800307794da634584c6a6cf14641095365883a4d629b0c07301214d66039857d07ed4d5e1ed909ca6a30afc109534d8d1a1b1a98fc2a11c924c7c9a0c21b1c494c7e1548293057e397298ec2bf0525124e3268492a1d301cc2be90e907ed05b611c816d065949d68e09122a41b129c56f50e5a3fe1cec3de4de383ba49d26eec1010c0211426e3c7110cb221943e3837e9b6f1c441bf4da5816a079c9064d3f842e34fa2bac5190a2215d26c6d1230fd2166a6b9c3a12382113a67fc4e7089d32461b78371254d321e13c8572989f301c10b8219184531260139116981b1e246064c338afe14d2616c4af07f130760be9328980f301c6248c91044a4c749aa8c1c981b0fe404984d52201301e648931d180e312411282a3054231542338c0c982f0dcc1b6827c980f31241128c87189232449a0836f06e20dcc627829d041a083c98e8c071852004c28b8c2d186608fc1d08c170faa1f3c2bf80710e9e4c7a643cc49044a324414e931d049630a2627d34d19224d5c6274c07a63a301a624cc91263a4d346488c4926ae3772624d34d1892321c67f8d731b1a1f3c3c4936506e60db42cd85cf1a3b029413e4cff882e321e9a68c871bba3124648822126aa347414e9358997701cc1fb4c87a69a321c6248cff1b4a01cc65d4d8da6c20e8265dd34d26ca32449a08d8d006e0e441b88373041e4d5429d8d1d05460a846f18cbb08ca36dc30090e499ff4d346438c9126a233fc9aa8d1d0816371c1508cba9b8f4d346b98c9118924d5468e8371044234fc9a08d8d039a1bec37684911b8e11941e88db7225211dc1408b28a6cb15fc2be8cff26a236929b1c78f0e9a4ca29b0d34d19224d041f083d51b194d7e3eb935d8f960e82619c3d307c230ca9adc86302894d5e9ab829d05324c749acc37106da4d641818d3ea6b308941268c28a6af4d5468e8225263a3072376c37106da1bb29aac36f06e20dcc10ac291051e146400a8214a6a701c40484c4fa63a313a9a8c36f06e64d3e2c98085047d4d3699e8c90a697160c1fb5245a48a1eaa9a4c4a517b94d1e39a87dca68b12645f7534389d203040dc534186e20dcc99fc559009a085299ec37106e6464299dd27303094ce61e883a0a66f15041db533580ea160c1fc533380e6024a998c66b06154cbe0898615052d4cb63058290a6574964049532980e2024a993c57f21354c961ef83a0a64715341e653218c020404227531f8f120dbc1b6859d01261a6c0ba83628ddb1bb41824ce786e60db40788ccd8be209f2664c37106da0c0a376c6ed0df619ba648cc9119920dc41b6829906063332648c36f06e20a44953860b19220ac4673531d86e20dcc020820ca63716e42ec52eb893e4baa98cc34710994c5e1b38683105d4c561a0834716854936309924ca62718cc14082e105714c4634186b4a49f188c3159182a46b0304927516589a21a0438481df246a0d2c8b2530f814607b40ce50fd83aa043487e530d83ca05143b188250a014c2e0b8869709954c2638c86270ce54c1e3918672a60b079402b91b8a607030c0628024a6031c8c8d052ffa3d60dfa97ec15325f71a0c18d518d86ae463297cc71d0b5e0d5c36552f78c960b5a97ac70909a213fa979c7230a0949c60f49270a5e307a428052ef8c7604a415e52ed89ae061a975c1250c621212974c7a70f6520d63d88834a5cf19f43c04beb894a12645f552e58b6e176296ac2eb25a94b8e17581230c660af296ed17f151a4606533849b14f545fe8bf918117c94b6696c92dca5c3128c2508a249d5705fc0c08eaaa5b3128c96c44938266124a90ec1e524394b7e2688a26a5bb4b6c5d684a514c54b6e24b849914d54b66250849514fd4b5e3188658a5ab048c966410d822204340ea52d38aca0fa2968c02b00c94b3e229848aa59b1c3c0f284a524394b2e0f183470e160bbc1bd52c986de05940ea52c782ca0cca936c16708061332934c05724d943268649268a58b486c0b08024a53b04a494e52c3a54e431a960d15304b947a60f591e8a32f1a14903457982ca465a2bbc5770a1a15e2871d0e301bd1dee3bd80dea57f07a427180e10ea21d5c39d8827026e140295ec453091d1cf639e876302814ac6958816b051d4aee299862ca573015c0a452b183424ac414852b7822e07640c252b583be48d2959c6810d694a4e9498184a563184c26552af8dde445416952ad815a0d548c5416182c2046c0cc52ab835a0c6a954c28122554a8e09492a2a54f041c14752a5826612428b2d1650d654a8e27383670c760a0415d92a18f5a214a94dd29b08a61bbc265529f873a0e6c264529d8c760aea94dc4530992123c20290e0a533005408f47778eee1fea94bc16b03a947368e680e08ee303843b88184a52b1dd40c352938ee61ed23b6c4d70ed94a462299112a51f0804113528d81224a2e3a787d48e6f1cdc3c752898e5e1f32943ce6904323e12942c7630f820dfa941ce6d04323e22940c71d23b549fe24c81250a02120c4038824a4fb203c411527ba3d644ca872c10121c949e60f0927780aa038293ac37d030e49ce3b987c4a4e302dc06f431d82a6) (ReplayFast.packedGroup 6 0x366c6cf8d6522461f2c3ea87fd19e2142467a8d130c1632fc19991710cee0b6410d841299eb11946cd83951b3e13bc2788101089e001c23b803107923602678c7fd21ea0e540388c01197e344c0808601089e001c3c08477006214ec8af8d8081fb160c07e8d69095e30b43f987ef0f221cd46ee8d0f180232fa07ec58300e2448c3e587d521ea43dc3a78c2d180203f404986c3044605d41b183811a6532fe3058c8b820e0a52600c30f213529de27784f119e233d467b8cf919fa12bc89187cb21ee1ff46168509089611dc67980cd0436331a46cc4670112091420d47798112106a2c4c181012503f63e587d521ee1ff43a78223043608943bc80730126024406a85891aaa353c25780fc8ef3353414e841281fb185c6ee80fd082733646988d1301ff0afc86a40fd9bba01cc1fa809307f2024428480d503b602dc22880fd01fe104c2c4c181188e46a4670441389c23004159879f0ef102fe2c493bf1aee29dc46c80bf02ea104c65f84651b76448c3e587fd1bba348417990d5020e350415f8de7023d104e05f811711b102fe9df8d772246104c05f8dd5197e322c3ea874f1b1e024c6808073277902fe2c493bf1aee104c6458a7711b211946dd8dd51b9602fc1d087cb0faa1f443fe874f103a024c26d8005093211322c4cdd5277e35dc2098c8b1ab216241d087d50e9e01cc53b84af1b76119488d8cbe9bc30e846d3c7d50e9e024a2c4cda71baa104c64585931a0201c46ac93bf1aee0e843ea874f1b1e32fc2c48de10afe024c26a83a28b13104c64585931a0201c427684f10b121024049800b003605d408f4d8f882630746454d59a77e4ed46bb4c4da6524a2c89144139b96375453b84ed09e24f043e587fd268a104c6268465005a36ec23b8d8f274e047a209c8d9268a12649e087d1103a4efc27784ed02ea136c26f8413197e11ac1ce915705423482209ca7708ca06546dd8d59095e1abc6d384131bc14d169e087cb0ffa43dc53b8c4d08ca00b46dd9345023e06549cf84131b4e12bc226844b000a14241fc534594ee11946dd80f5020e4d129cfcde10de61bac27584ef1ab21b2c3578be7015a4e7a9e0d3bf1aee02fc1d04c4d89da4efc23584ef14ee182422f801511b232fc09d8c4918994efe20b8a7708c236ec6e588d908ce32fc09d8c4d26fa363c23b8dd509d613bc0e081c9191606640be8ad509462b029dec5931b4d4d2601c854707754d166908601089d379e67180290432313253bcde7269235dc9a28a770816369a53bcdd5072e13bc27684af1b76455c2318a76959f12bc5678ad3075e2b0a9ddc7310fda4d628d5d1ab0cb94d269a48443073e11a29a4cde709de13b46dd839d22ae0a8c690534591b21bac27584ef0df213b46e5866f26924d145ef534989d613bc276849f269146ee09281e509321c248dd84fc90db0bfc43653b9a242448a9dbc04322bd4ed605f8dcaa6fb13bc278937c817f02fc1e88d8ea7674eb423453af89362ec29d5c51f08bd4e3e3a5875f0231164e27684f1010b02142c9840894ff182c14a4a779a420a9465f40bf89de13c41ef83c90086313205dc0bb017e1caa46cc8d9271e13ac5478a7f1b96125453648d99baa13ac276938f143e07040e493af11b2092c0cc48d99baa4ebc27584ed271e287c0ca8a770b2e236453f846508ce372c6dd841b08ee4eac6c74a7794ee4eba9d8c4d114ad4ebe6ea84eb09da4e3c50f81c1039235640ce86af049e3782544d22b0d6123666ea8de7276223643548a77849a378246cd3af197e375427584ed271e287c9d881951916379c0ba8a7f09e22a2446c8a7702360a8c69093ad1b76111c2578da727660a5428c851f081201ac009808522be34046c79329076a4e529d9cdd5271e13ac2768a1f06aa4ec66ea938f09d613b450f81c1039202b40ce53af8562379a9d6c4ef09da4e0a9d5c4ef09da13c41e383c90a2e004c20453a780360054083915f1a42145c6ee8409095e369a9c7d38f274e1bcc37593ab0b5e1b129d5c35d2753189c18653a78de61bac2d786caa7432a3417d8a58a71f4e3c6f382ab1a81287e50f93a11506135c54453a189a61354547538f94fe35040e784ef0df213c41548299197e348486a8dcb08ca0b540668dbb08ee363a53fc6eb09d613bc0e084ed271e350453c8a7b1baa134c2688a1d15024e843138a7f05e229541af838aa7431bcc37584ef0df219c43648a7f06be0bc452a524b8182492a9cfd39f09de13b49d053a583be4e8e9cb84fea7432f842698ad8a73f13bc27684d109ae2b4a404c4ab0f9b20243e652c1818216f4960539da3c60dfa9cdc5af22d14e6638991bf272f47442ed53958e921cc29c9c71506f14e3e27784eb14f613b453c82d90dd607049c78a7d04e209dc52a871710d2134c2688a1d15024e461b09256a71f13bc2758a7b0e2613c453785b709da29e416c81c10392176c427885110521d643e3913314aa0e0413a899d237e49c42698089033a28728f1d1e30f854c660f587170d0213441a39319271b48ac3594c6f8c9e13ac27784a522fd302e6378c8b043608946308c0b271701049c4c02922494e1e084845e98df317412682ad18dd4e1615f8302a7070e748ab538184ea0c329bfc381060d31de63b80cd18c14df602183c88d6f1c2435b537b8e3a46829bcc69702e20cca9bbc3490686))) (q (q (ReplayFast.packedGroup 6 0x17fe2ff88d918162f7a2ffd3b7054217fa32ac041189117fe66a855d0bfd150e2ae853b0a8615041128835276e335432a85ff81fa0fdc29f85fe98174edc61b46558a86150411288350a76335415082a911b2302c32a4c5d857e0a4c00a935091b313bc27888d8986f3354605c04126a12ff6112883497bf088c32a48d99a220334665483589de13c461b80cd1829195627784f11a5e033466745ff89de13c463b407b805a1bcc0e48107197e009403d8333032a047a2fdc47717bd17e607e824f181514fe07491a887ef03f462e83f7049e330a1fbc0fd18ba14fc05f85fb0bfe0fdc66285f9017e23641c9877d0fa619541d08ca48cab03f420b8c5c87ef02fc2fd85ff07ed01f627684f100fa10222ffc57d0afe32b42c98c968bf7195465a43f7817e03f462e84ef09da0fdc658839d22ae118464d8ca50a7e0e843e590f511b20e3c3c08243192e0a148ba43f781fa317405f83f7082e32921fbc3f70a7f103c65643f7872a23645fe84e107421f2c3e790f521ee1e043c485ff0bf6180464d853f192e01d48ba883b07ee0fe42cd83a30682057c18d85bd0ba620d229fc2230436089464f8c950a7e30422fcc4ef09da17dc2fc8cb12706326a60dc3d707a635b2606c1e921b52fce6d584af1b7d19f65f98ae4874f0e3c61987e9074d03f605f8d5901fa330c606821b27163392093c01b023d03f660d80fd017e19f40938cb1072a23642bf8d770f02331c3008c9a9aef32e42bf84eb09da1d1441c93290b36167426a84d70aca2ec2663c39511b215fc03884ed09e243d43c09327045a17d41878255052a03d400d80150e56102428b915f195200e48a48c94824f19f460d80fd017e0e6c27784ed22ae326c093840b1949049e46c838f198e0e8409383d31951331e2bf87cb21ea1e04142932698a71f543a793528cfb306c2bf80fd017e19f4994874f0faa21042cd8225043615941d0840b18a519f607e8d591836331c2bf80bf081635dc2cd859d0afe0894111821b0aca157c629838f07421f2c87a8781264e19f4142861902a60c6c15987a10f6535de41f87d3044a086c8918c5297e72fcc2698bf6998f164c044833704a5306e07e8593192e164c05f82250436306c9c58cc69ab3103407e4d4f820e047a6a6d289074135066d391228ee3076c3b84d01a1ee4d62629cc312716334a61dc3e1074130361128c52950f0f741d0469fa5160e82093c4ef09e20f841e48043182103f604481c1039203f40938cb903321a7a46cc4ef09e2150c2a08c95019a32a234fccc5017e1bac27586f9196a19bc3288a8707de19561f183d718224df465443ef9592134c5dd412781fa23641f78c3b0caa118c05f86eb0df219bc0938463150e12bc3bb83e307ae30fc9be8d84824f13846028dd31b623404093465591b203f41f78c3b08c602fc32a86511b6217dc05f8d41181a150c34f4d418a821a7e34f8d018afa10546e7465589d613bc2768dd31b8212bc32a93af17b9195627784ed092e12845d346538caa194c3288d3a8cab374c32a8d46987702fc6d78d01187619446cf4d018dd61be43374c3b817e367c3bb83e307ae30ec9be8d808eef13ac2778bbb25b62eb2212c777084933de284850726d5210e05b81e90d4b485c070469f8726490c616453f80820afc130820c824f12bc2fb8393185a1fbc39c88430e6a1df430e844b08a214f429f85410d3e1a94093922887df236407e80bf0dd61be433783ef1aca35f46b6865109de13b454384af1ad20e748ab8c018546343a543c4eb09de13b45ef8bef09322a1a210c4eb09de138427684f117462eec5da8bad0842107c27b84f5096a12cc23e847b21890fbe07e88d9017e0fbc6008651043602fc66f938b19e308946214c0199ee3002606c4ef09e2337c0668d8887df02fc1f785430a8233c21f7c0bf1ba60f7489187cb21ee36bc60687d7071e30042348ca10a3234043c083ef19d64e2c1128c589a43010403243ef89d613b41d29349092e127c1f78a829a0313bc27883c71b2d33de2a1854119e211a427784ed09e20e748ab8cf5019a0a8c6884cf58546332a678c4ef09e233ac0668d9698030e3c6008daf22461f2c87b8c0d0f0215f42c18de9048a341a650c4ef09da4e1a606c4ef09da14242fa8c2d270e3702600d1230f961f444218469071e13bc276839d22ae042422f85f50c3a1aa435682a30f0234946898d0b0b06092467648d981fa13bc2768ddb11b236d41ce91570546346a46cc0fd11b2110c2344a7781e2110246cc0bf1bb61bac37c84631b6a19bc6e2865111b20f8c1eb8c4726fa362a46cc4ef09e2236423b8d8b019a4df4670821f188d23662778bac882733840668d8a81fb02240e081c901fa32e4656819900e6104c66188d908c2329489187d50e9e024c0c0824d1941236620a846a8ef312bc6ee441380e615f42098cb108c2329489187cb0faa1f3c87b874f1819104e2be8393095e30b43f987ef21ee1e4439a87cb107237741d38c9b194a14dc2098c9722021abc1208ca08827182c37586f9264e4404187869b0d5e3284148862d06c60c0433b40fd88ce1de405f846708ca236453b807101fa37146da8da31ae20e542c191230f961f5487a87fd180232fc68d81010c02113c003878108ee00c429d915f1b1503f605f846708ca236453b807103921bcc37586f901fa) (ReplayFast.packedGroup 6 0x1db6384876ca1b72fd4548849917d1433617f8a5aa193012410950c590ee0b5a6b6c70f1ad9426e0b883349e7f01348a44d1b8c66441c68d4f199d2643347394de79d0a3a841e98e7a9bab0c8414a4dcb894612945df4dc58ec61e9c42f8c97028a0a9432c4dbb8e0a186c32c4db58e1e079425285009aef07ac6bb47e38fc614026d3c1e31b4d36ae1d784868d3f1a7c04a4da7894a35da6c7c3db07c242126bbc717248e1f226b9c10d08bd35b625091ab0a0135a6021936c9acb217c4244d5d802a0a5a6acc1e5237130de0f38c369a87128c9824d3f80924322690c1df25d9346e0f092689a2f079c907476d86821db2434c1e910d1061e26981868cf30dbc33c4d1586d64d0a683c1e7247133de0f091dc99cb0dac89e4ce386864bf266dc68d25f133660ee91fe8f931c5c3e44cd389da4372665c07b19c5331e6638ccb12660cec4784ccb867a0d2446f4cc7923e25441a188e0996301c44004cad8c9a4a92652c5490a961c0264bc633057532562298c7d82ce132a63bc04b079131ce0e181bd033131be2c5840898cf15441e54c61808e075261fc2ad053a3c6a61bc37722a6216a618cc3105460a8479f4c319e320ac47ff4c21984240441588f1c98430a8c1508f4c9837421c1518fec982b301c10d8d3e9817493414a40c789e2031c0ea4c0583c60512462c1fb073215648a548c3918623142954c0383ba079c0f1898e97ff193c8bf918088fb125c23e4bfd90361ffa4bbc977093226125efc1e315192eb6721829d1ccd2b3e58b80b51411236614082b28b87170c2954869816a438c8df477b8e2e21a23bbc0b70b6e109a0fbc1f724c91d0e37486f10d89150e38c866e89c313b494b44b983de0e2a0c3c155030d12060ef8184830f077c0c3447d8e1e4b5a1decdaf0b26341a118c4eb09da2ec456184d7176d022e1e983a080fb17fc0e081c90aba01f4230808b046232046d880fd022a06642ae80fd1b8a05f427784ed09e2102c5678d9e846301f423082311b6a01f423385ff08ee15741fb85ff00fa0f5c118807b076a13bc623813b14c508c62ff83d7011601f4118847709de07040e483bd1582119c0cc43bd88ee13ac27784ed174e134c5d442318bfe0f5c045807d08c201ec0e081c90aba31f407e817d022a066411883b580824b42118cc3f0276286a045c41700fb17fc1c885430aba306c118808b01fa0fdc2fc8465076a0ef46408dcf1b62345c300807d0f024d7203ec57b0afa01f46cf44218c02040423b8d72877b0ed42ae808b07ee1194118855d07ee17fc60d807b27160e843e587fd044a30fc610847726410ed62ae808b07ee03f403d90d5057e0ed41118c6a876b17fc60d82310aba022c2fc83f700f6435415f8465076a150c20782231a66350c69884770afa0e843e587d721ee0ef400083f9095e34f21dac2231a7502ee304845e811701ec04584ef09da2364304845f001a3482045c115011611ac67884ed09de0e748ab813b05423082045c5ff0aba08c460d83a10faa1d0c3b087cb00f61bac27584ef0df213b42788a6314ca298453384210eee022c07a80fb01f236c468a92db0c164c7433b408b876a0e44270811901761cac0ef815507e211f46028c431b620174240808b0ef511f6270847d08ee300c88884b88eef13ac53384ed14ca13bc53183a10faa1d8430b860908be371407a92db0232189c8b28a6c8843045427784ed09a611ac08c860901ea117a118c5ff183613ac27784ed1ada10841188c310276298c5328a6725b6189c53684d11ae108c611884219ada17fc60d855d01fa0fdc63984651ad211dc6b884ef09da2e9c257840f1ac909ce305862c80f701ec66f40a9895e4dbc616407b8aba01ec669842101fa105c630407b8bfe0f5c2a186eb0df2157405480fd07ee318403d8cdb08ca19bc139877680f70e44277847712ae25641d087cb0fae1ff467b83bd0f0200c42fb860119d601ec66540a999c217fc1eb83a10f961f5c08a854309d613bc0e081c909da2eb45d38ba9077a134c0188037158230540cc80a9014601825d6c5ff09de13b423b8cdb073a455c1508cca91b3045423544218bfe0f5c08a86eb09d613bc0e081c90df213b42ae8ce1084233642088c61033205f45608ac51586125c26883ef1596189c33744218bfe0f5c5ff811509de07040e48ce1084233ac46c846118c2066466d817d08ee2b02210c3d70dd61be42ae86170ca219bc21048d98822336427784ed19c2118466d847711b109ce675865119bd08c637586f90aba0ac415682a9054208c46758d5d1a8e34a415f866f26fd08c615082a904622eb46698d2d1a1e0afc3058293001a09ca5d6c5ff07ae0a8415486eb09de1be42ae8bdf1a1219dc9d68d3308ee298c6378bac97bf17fc1eb82a108c22f7c230802b0bfe0f5c5fe827319b52ff601584ef09da11dc1398ce108162e9c2578cd884e7010415f805f041a09cc1814bdf822a13bc0e081c91a36345423b8bdf1a2610440cc8c6702fa2b025efc4ef09da23662578ba684630a8415482ad09da13c469d8cdf1aa2345c02093ad0c160afc9a8820d1b620a4c148851704aa006c187831f081233e46cf858300ea08c43c787391b8a30b41258c80906b0e049c245ff97fa03c49be8cd5008217fc28b84eb09da13c422085cf0bd6018c6c9800b005610246b092df1b01)) (q (ReplayFast.packedGroup 6 0x1fe441792110c6218cc1d689fb195a273a923c71103d644cc2509246a89f15b42b5914aa89b01f405f544b8a9a15ca9d2c7132749427e85f83db213d2d165598b4506862e029ffc33d15c94f469ff93d0a8931c4c3848b96a88f2ae4a22cb9309aa2e229f9cbed17ee135456e53cb977a2dbc1a48ac48baf15942eb4d3f821634fa976c1e127e54b5e32292eca53f1c349e552118b7a4842936c68f25ad444632691109e7f156479f45798d2649b21acc3590af143f61cc90fc884b13a4212529ba53e4a6a933c37324cd4e5e9cb91aaa887510c17482fb1641510e59782e316e5319e2158c66a843177ca10544197722ecc2698ac698a7088c10b8f9492ef1c3c27e497198a60e82469c97112ee234a4b8d4411196127c4b85441894a125c46145498a9250fe2988572a87b15242e6543b82921d9c1bb54398386132aa1bc81b0f9d424683f821b1f153e66002808e9f233e4410d90909c3f387c11282191f3150d62a9820ea8673dcc10c8e4aa213160c884883aa3a71c4c8e985d8a3bf477ca0854318afa15fc7d94e23a862088410b8e22a863396c10c8f7aa85f3a4c10d8e1c9f3b50bc7ce82191d3d50be112821b1c454f0e2a8842b0b994f069e193c0a3db477c8f6542d9bea0f4c6fd542987c20f5485351dfa3be503a9a5c0752695387e70f821b1d313ade10c8eb69ef3088410c8f7c9bdb37b410d8dfa92eb233c4ba8499130538867bc94290446085c7105429a85239627bcc221044a08647bc542b8aa64522a14c21b1c31509e3e590f707f1509671a821b1c293e1e7c38e6b0436386a7c3c219044a3e1aa11c56523c550862a4941f8a5a15ca7bbce5504323ddaa00c33b283d4e8e38993a29ebb089410c8f5ca4b715fc038925b01214e7ea00939ea72f1c4c9cb51e38e2a478c8f7541f82a6378a32cc2eb0cb14e7e9e2939ea83b46ac2b09396a83715842ed541983d6078c533541783d650560f188caa82705542698480a8231c541bf540f8e2a1762a06d2472265502e1ea8eeaa4431c4c9105409894a129c5b7540783d644de38b8501226e47a2a02d1df23d9500e56284a5143550069e281e303ba28829ffd3ff067a0d2455553ff96c60cec57053bf8d02055426a84ba90f74ad443d831c96cf0ce45b348538a6609ca3d8c3d51dc91bf63d88c9680ff1bfc37e858d047e4efc03f81d48f6f0d9c31982e10502214c3d687b727fb325c9fdc1ab06354fe61a589e48f631ec43d253f7837a14129fac33f06822af25a5c34706822d2a585c0b7016a2c2a4d5c33d069226aa9f9c1e303b226b29eec11727b94fc62688ab6a7df3c8c1508fd2a7370d749cd53eda7da278c17b8996a7db0bbc17889a4a23700e488d53eb868e0d144dc53e98786013a9f3c3d5213d4f9643b9112a7c7042423453e186822aa29efcee907b63bba9eec2810b8d4f6e816904107a6409a9ecc33f16854f5e68a87c4a77f02049df53d5817a1caa3f1c7e307d1261625284a712b9258e4b189850946234a9e9c71106f54f4655c8b4706862e4a15bc123056d4f3e19e8aa8a1b7436c9e893cf15154f46252849f17c54f3e24b8a7ca79b182c1495371a6e22d2419f8abaa7971c3c3888b8e9e3f0a8c78f53c9818a013a9e3c457091d4f160f581df03ca28629e1d3c307ba0f8c72f53c3a0b20f7c73553c1a0ea41541f08e66a77f163411f53bd995a4b629dbc551078d4ed6062812f009d4e1e2869386a75f2e5c55d834316914b7655e84d317194b6696c92dca74f426485b83db1d212abe19c8345068e2aba9cfca5903b22ae29cac7110e2a2efa9c3c50f0b994dfe0ee8345260a49cc0c15371868a0ce4556536f868a0d1c572407980f201dc0ea536b808e0f2a9aec281253946a68e891a8a6b70e741cb8468a6a30f846fb4b5f8d022d7a6e2c6331b8a20c26b2cd650cb5371609186331b894bbe10192eea68b15242b95343802e0f2a982c1dd068a0dea97ec5190a3e173232cc1230c66196297cc2d305a204bc8a452eb8886201c97541458e12045c26b8144a5db115424752e3838601a222cc45907fa131a96dc02d023d43760fd81ff05a105160ec84fd104a208c3b1914f21ba0512949c5490ae1171e671834302a64a4a2e1c5c70b854b5e22c8c7ca5a31154952c48f091604c41e552a1873a0e64245529783fe0e7430a852a8da7444c181465f80960b5a32dc65f0da6196a944c45522251dd634081550d661dd40c24da785fa369a934d395012519669ad8658a4cb1c3c280524582660b5a921c11706964ad426b882510461d8c8a781430356120291cc6e90dee19ba914c3690c764a84977521785463912907c1bb0995372e6e58bb9094e2fd2063c1ed018d47fe091921ca3bb070c16b511f8e2e447a840c70f210146e63188486a103079484051ab8e2614028d4c71309f146063d382bca1034b8c25292449e33420478c517f8dfe1bf437b82d7064a07528b8c4a3094a2dca8afc10f03a9455e35786ab209544f634e882ea237151c1df48638292218c32c511182660b52883c4a325e1424e74f909307aa429284ecefb05463c226eac10f1ba942360ee83491099203e40787bea10b421474a8e8307a239e2842d09d210a0f64846509d87aa0f7c84e418b822e05020c4d3711c260a84724414b8312068c0c54147829606940a350dd83560612765c2a31d95) (q (ReplayFast.packedGroup 6 0xcc23eed4910fb93c5628c85110add376e2f885769bb3153c3f84dc588520f2a6ddc2a3055e0ac478a4da39b460a841568fea9b473ce414e8f209b1747ac06e4d718c62126c6e24d5583be134c8b1927d09752a9e55793f5154d162603985889a7b0a047e94cfd89de494222dd24d052d05ae0b5845b0991038e133914881bb03740d380e299c31c2c0aa84d51bc532e605b91cd0eed328627f927d0979321636c831a988f087410f865c94ef1a348b440078682001a4eac1672282093c0ce48eb85f644ca42ec203016a16e442d8803a42a03823dbc3010f67190c33b451f8a2e147c14a92f88f5b078c942479da516023a3c8c1fd04a51dfe78b8ff905423cf23aec2fb2199180e54882f9172914fe28b850f0ae114f628e85150ae1142e0fe9458898732b479f911088a30dc4095915f0827190c1694319885235a2170c1e303ce26820d2c57f0b39056e92c932881d701c4395407b89de13c4a564035806a01ec20b8d7080f700d40758c4702b606942e7807b07421f3c3c485e91bb243fc1218cfc834b03ac623803500f608641108ce11a7a153c8a18ddb055e092c6aa40eb80f600d427584f101d6069206ccca108d100d603d85f109e200d462384eb14ed00d664282e11bb60c646d18035081635c201ac59319fa01c40ad8035019b4a341d0403582b613c4277821919c203346c583910b2633f4038803501b210341d08dd90f9615fc1d190f50e5608bc1588c4d0506171a18cc2e11bb60fb403d821919c2153c18c82af1aaa0ede126841a863314c43f8403589de13c401a803708250b8603d82190442338469e82b98a9e06be2f89142834b17c4220415b89de13c41f083d5017e52b46c5407b817e089410d8c47289a01ec6ed82b1197203f429f8c8482af17dc228403b898611aa003c2e1050218cc34187050c3627549fe81a50f3a2174435884d11b236ec32b86b1022a0ae43d98ce322560c6c18c81ad035606bc0a6815702b615fc64b87b70f521eb42e8853d0ace089410d800702321d743c4859a800f129424f83b7000e1f743ec87350076142a1dbc3b711d6251c0f7835b03350ede0fb8936800f001c401877f0077113430140078f22001c116803b0b7a0eda15cc61b0d061c1414082e127fa18cc42e86570f4e086c15c41a585c20a040d253fd8f461ebc9fe54bb9e7e03442b654b98c82122aa5bc5f10ced52d631486210a5552b62a683c682df05bca565295a52a1aca203c68f0a56101c26654b38c0e182463e54b182e21a5c198487590ea1f1c1be54af907243fa878d0f1291d52b60b58024a54b1a3c22e94ab0a55117622e8645254952ae20184c69a370bac68d409f82e2027a347c68f0d2614aaa54c2611e7d529e1378f3ea94b523c89083a0a94713a427280750b060fea40cc3f310325252a50c72128e101960218064a93f00ac920549da1ee526e41c9100a91f13a4272948ea9330e848e094978bee1394273844a97fb139427385f7292a2ff4225549589ca138ca4a549389ca139c2fb94932245525635484d8a927470422543f389d213942be83f2a66f13a42739336a923202c255548f80e60fd2a46c17d29122ff426d548b82fa136aa44c4e509ce03ec226548787ea206687b8818a90b00dc1dc43f98afa0fe288fc1eb223d3f161b886430e01346e2538d1a90db078402a886c8adb0134a42456b8ada15ac2954f1785620a8c78b4fc39f863f141ed8e2ca90b15641e554838c921242618c3d9186152069268290a8ff390c72083d11c7d2f5602a8a1a8c232edc1d78bd48c1b18443068700a8fb153c10946058c0e181438044598d1e1162a3dc68d066951e608d811d0191471606091c49a770d24a094d379a7634dc0ea540d8e2e5032a3bc6dd0cb950360f5940ca8eb18fc31e852aa8e70dfc0d887c10ec64ae297fc1e725fd51c6320866ea8df4d848879358a8db079c02a92ffa5fe03828dcc125093e46e28ecd1d9227d4ae60f092b8a8d7201424147678ece5042978c71325e151a638c86c48f27158c38680b5227e1e4c672511d85fa44ca7ebd11d1fad1226244804b0799519e3208490a5470b6c95154658b7202d49315463878e4edca30c5550e01517e652856ea8374c54a0d545b8b6e16e457e53e7a11e4f9c74b545983f609aaa2bc1e723d935962b08d65268548de91b82d6817711cc05d846aa8ab10fc13e4047808e0f22a28c1e706f9506e5ba833916a94fee2dc825f0f264d0e386941a9b8b158432e4a058a3a4d0a4fdc3610dfb16bc36641a5834a068c37e49d58f821ef43d387af27f60aea451c6e50dde19ca1b3c68b114627741ae8367140a273e31386cc86cf1a2c45189dd04ee1a2c45189dd28a2280c4cf870d138616e434689d506ce19eca2c9455139e27ec318849f105e2084a2b81e52355273e345870d133e51644e185b90d1a27541b3867b03ee28040f284a527ca37144e753e5a7ca0ec2a0ec70d2839515634588a313ba280ca2c89c30b721a344ea83670cf61bbca2a856328b618c44fd945d826632b48898f3f2189516e38690faa8b3138ca2bd23d140151563278308a8a31a2c17f899e9147228c1ba827c91471a2c4e19451140a1a2c45188a1289e1bbca29c6270a85514617d868b13d61c44345868d13aa0d9c372867b248e280421c89f728a20dfc0eb8504a8a316f427487c50f7a) (ReplayFast.packedGroup 6 0x236c7858f11822e22b26d1c1ff1b453c2e0ff81fd07320d3c8d8832d037607140e48f0b1212236c1a5891511fe135479a4f0b86da003c8814dab9f1608647374d3b83fe0084007811f1b7524560b8891480470d2426b81df004634ec24088f511fe053448a4d1b8c2e189c46c890511e611f48af88fc9a2b1c4497f4c978ac6262a402c3af0fea201421386dd1b55262e0f589878b6e23221cbc499072d25fe5de8ac509aa2ec24b9c63f0ab525ae385938d06f125a638b92fe92cf135c3bd496184820cd24acc0110d221a542b549499126248602c8920927b237c49484d3124d24c6454805912c924ae2bf83a29237077c0ee81db13bd24560ff81fd0d2e0cd2483c1dd03b6225246ac4d70d692336601837691931c549ce48c39c363e041ea8f7e9183230472f83db20b123061ea83d31cd51d9e0f18767180922e61ed9024916b393c1e98e5891670f541f09030915f10c42204899a42a216a418c3e11f8d1e7e392835b09711e6e1b2815521c91a1632182d48a4b1c2427e451b8dde1b22289c70d0ac2346a249c1e328210e7608b941287373c2c1518f1087330d442944397824a3012143c79b050d0d660f4913885d70e047c34023868646ca00cc32d065e06ec372838a80230064011839700220e742358115023e146c45c89490a3622e41cc839d092614940118397052611a41ac861705d60b644a18a4485d70bac1cc839d0a3612340de92a10dce141437b839b039610c446086ef098e048431788b90926144c46a891b12fe24c40f2815f05020aec3d587a51a2a1e7c48388d906722262289c2eb07320e7428d848d037a4a8437385050dee0e6c0e58431118213a437784c7024218bc24984a50e1e22cc46488b506d21a141408c970f4a1e9c3cf883111b216f419c8899115d0bae1cc839d0a3612340de92a10dce141409086ef1172124c0118397002223344c3891505d611a42358617022a4354289898b023e0d644958281192e1e943cf88d9066e1b2c12790d28a270e741cb851b117211a429285130d3618b245ec2dd25dd1486176877a8a37146c2908973127a4dec98089488a4324f4290896726f62522290d301119a12744b0451b917a149428985210a36125425188c2917b22f44ac48c192d625a446047cd8f9a0e824b3c967130d3d1e38592fe917b126445e4f438e2a176a7a0c349256e49cc9654e7d868e44c24b8c1e100aa21724b3c49f119924e63de941092474ceca28490f8d021c2c35945c783b6171a44ec1c90e011de693a87788e57190c168452982ca0cb2223d0f5295d0fc63a290f718590e3615782ad1e8d027e88a84c68033027c0788018813f467400cc513072e146c1cc80190fe23c6201cc22504323e5200cc397003239cc1cb822507e2422a00cc039013e006414e822507e241d412582411dde3f3c1c68970813f00e404f8225044208641f89041057e3e521f8c5130a36321c44e838d80aa22f200cc5130a36089410c90091ed215cc1388018813f14940118293013e08642948f68813f243c1cd839d05420a0404f838d1e823d0c2578f44871b243c140809f05460e6c1ce838d215a42d425790ba871b243c1408923013e0a8414c85250a260e344b3862d117225641f88939117a258426891ba87e3008c008811e871b1494011829300220d6408f40398a4a008c1cd839d1d1a3a1c01c890f0526390c14093fe8073507472a8397073600e45d6824b076d00e61cc839d092625641cd8e871d1a39f42928023071a0afc14a8e1d061e00e404f844707421f2c3eb872b07e24d22a0ec39b1d0e0e74746852500460a647218295061e4ffe04f84af1d214d6e2cd87e90741470e03a8583284d438e05a81e901bd3ade05a81e921c613fa44cc26f11313a3e6dd8da292db1c3405b85b70ac6470a4b4c4a5093225b445c896892b7049424c921c813f0e6c1ce8923013e256a4a9c2251d6d253e2cb85d8929b3e7470f86af1f0d25262928513072e0e743168468928707bc1af9194913309b444c493d80460e5c008839d023e11aa436c56310d9226613888989273149428993010c59238e250941c917319049504899a97a24f44a685b7113202dc47189530e0e22e493189389173078445c48e387360e7447193691285238e8ce889927fe2534a5e893d0b6e02dc4a789490e3a3a3c8fd87fb0eb603840ed91a111c53a3e4a685130a360e7449c85730aca3a642578e8e929f07a438980e10eb2213c2ed8563129e189c9ad54bd8b960e641cd80d1086151660e181bd03354ffe44c8055117149c6938921524951b3e06886ce90f721ec5a14d77855e368a178c4a105e235da0cbc355032d4ff619e9310a78f12842b387e2a75f0c0c53f82d68b0b16142c387009e373d1c1518f1aa6c70aac1539076a69b16b42d2852aa5d3190c9844b658e3219da556d3af25d22ab41a48b64a5d30cec9ff52d38c824f1a312c6f70dd219da30fc61f0c4a14aa3dbc7250f6d4aa6373848e9493297c1a08a48969b0d2c5a6528d8c821934184528b8e3e4d32942c19525b549f69469122a4cb190c16b52518c82123a922c23304d535560aa8d54a3d7077c26984fea3b346ac41287e125a547462b28713094647628e6d1d1227d211e0f492648bab211c2ea515f8c9a4912866d363264d3cf61a0828125524ba494e4f21885215b278bd34f0482))))) (q (q (q (ReplayFast.packedGroup 6 0xbe4a36418581a2172c28540238046061421e8900830b0aec13d88db0046061447b81fd0e2e07d448482ef0e36169c47a82530112500426986cb0d1623fa0fac18511ee1c5c15d827b11b607740ff81fd0692135c0fa88f5122a0cbc47f867b19c248bc04485970f2107d615d818511ee09ec46d81dd03ea0224a0042bb830a23dc13d88db03ba008c19b85a906f62424177871b11ea054c15d83770f821f143de87a10f4e217c3b987af0b022404431847d0d8a19ec150831a88fb061447b8717057607fc0fd86170c4e241423e88fd22be23cc31993130436195a431c2bb03fe07eca0988ff0d16346c3624147822e01540a3437b84f61a6c1bd4581887a008a223c44719610dee48488db030a0d8c46c891511fd09ee011827b0be6240213dc02304f60c5e05685a90f2109ee0c288f70e2e0c5c44783611212218c3e2882904f50c5e13c802283eb008c0c288f70f22165c2d38909067a1a0c917419ba0f60a8c7f340238336008c0fa89fb11b507d6788818511ee0d140ee89030e2a0aec1bd87c310961ef43d7802305de23d40a9869b03ea4dfc18d83170db61604038822d21ea20e40d2940e85df07fc0fe8357236107d601181ff03f60a0447982ef12021c740fa86ef27ee0b5a177c1ff03f6457c47e818511ee0d140ee89030e2a0aec1bd87c10ec60e5c45641f583ea008c0cd871d049a1b120fac8710047066c481818511ee24240fa88db10c61f143de87c30ee61ebc42588d911fe245447a836319c623e401182ef120123e608a82a51b4523660c288f702aa13547a088ac85df061447b834903ba1c540a9818301121e44219859725ca23ea0fac1f50577061417688f683eb242448182bb04960bbc3e288290f82217c484818511ee1f2447a89030e2a07d444788d904f6240246cc18511ee1c540ff81fb2602241400388f322be23f46b888f883eb0bbc3e288290f821e843b189090f9223d40cd81ed030a23dc21f890103ea186c4828c9511fe23644564c9583d64bd246cc18511ee07fc0fd8167033204541cb88fd22be325418188a283eb061447b833d03fe07ec98c88ff02ce0664456811503e90bbe484818511ee1f2447a833d2726240a15dc18511ee1f2447a833d27263cd43e488f50d06061447b833d0e2a1f143df882910b21ac435a861b120a4c0448084d111fe059c987888f04f722b488388f88337240c0cd89090c2e061447b852703fe14540fd862d068e09ec48087232602236c43187bd0f7e1ebc42c82bb11fe245447a850519c60a040de926511e50aee26a890e84f7061447b8909068e1454293862d0c2e07fc01081fb04f6236c3e488f50d06218c3e087bf0ec61e843d3885922ee134447f80ad115a0bbc15d88f322be1cac32188fd275e0e5c08a8c728577061447b88ad05de048c14088d926ba0aec08a88fd0c5e31cc95e4863830a23dc96588ac8f9307fc0fe83550a5109ee0c288f7241224220cdc19b0f92218c46d887106ae1afc47a850504f62402438c1fd10e2029469dc5af04a5218e4318871830a09f2431c3610f9207ec28e80f1228a3e1a3e4c18511ee07fc0fe833723620ce447a419b830a23dc0ff81fd037651ec47a819b12020ce40c288f7115a369c313890484f722b430b818511ee07fc0fd82ef022e1f243e087630f4207d61cb88d911fa457c479419b830a07d413e4185830a09dc4314185833624241ae827b11e634ec0c28f0b11ea07fc1408fea90c7240c0cd890904f623cc3138e168edf017c7c3419b90c609ec4798d3b030a3c2c47a86830ede236c0f7835b04ee240c3838f350d6221c443587a10f5e0a0446c831b022a05340cd4f7f8e4e468279ac1fd0b2e02b4129486384f623cc17388ac8edf22b40ec827b11e63c2c47a8f3527b909ee69d827b0602218c0c285150a4e18b41c0851503f614743b7909090c722b40ff81fb22be23f413d8301120a127c69d8017001e0d7413a888f00be0154733427b83fe07ec8af88fd0e560b44167862f0dce06f41c58f7f115a241424f8125030a149c01080170a2a07ec007869b0e0a09ec1ad82750c5a047c02f853d05ee3de4798931f1d4109ee456818504f6223c0f0805505fe218a7bfc35d1211385e78588f5120a001c48482811a7607fc2e785630a7a0d747f44d3b915a09dc4818275111e34ec16c818503fe07ec0f080551c2e23cc8af830111fa24143188125093e1c344314e179e1623d400b800f04ea017c44780551a7606140ff81fb056a0a041848e491c2e19ac10d8e449ed338d41888e449a773c2c47a833f0682236c4a18908990b078402a8140830b0abc78588f503fe005c007818511b63214484861b120a09d44478d3b060223cc456805f050201541ad8e3c9a77061446d861703fe0d6c8634c8584ea061446d835f03fe005c0fd800f05463d8c10c805f1c791dbe13b8570830b22b40c2890502ea008400782f7022e047c3b781ff070236ea3b7c1ff05463c4a0c2cf111a76242491e8901030a134c47f876b8d164e6a0c2cd3b121248f448081df1e1623d40a981850ed61ebc3b787a71e1623d40a981750042003c456811f1efe0b6418088f302460a0464282ba9a7705d4010800f1ed222b408f81751e1623d47bf83811a753dfe0ff81fb0e5623cc16f8281022e3c4a7b4c61b12093cd626b81f712013c2e0ff81fd0732) (ReplayFast.packedGroup 6 0x4c4443987e5240e25040b38f85261e086c13e85e920f10816011808901423adc44a415182960e640a8893311e226248f487c310961ef438b802303fa09740448253040a165c13c931b1319097638b84e300460dac0ff81fb03fa09748698eb31d7e3b0c1018257062a247447b882e84bb1c5c01180a11a2e22a20a8c14b0732054405680890046237c05281859b4a22320a8c14b0e1606143e1884b004607f4129859702a216a498d88ec82a307f412980df0e1606143df885902a207fc0fd90d3040a4c3c12e88f9059d09760b3802303f60974101840d1f05097648984d1122108160fe825301be008c12a801703f6003c13e85e90edd06161be91e928290546385814b0732008c0fe81510d6a165c1298089226224a447480a1102d054634191311251053e987827c82970e6406f802302ea331c0c287c9090206b40a98151029e247c444892919b2135c3e287bd0f7e1dcc8a8885902961b6c33f825f04ba081439b822e82971c2c0ff81fd0e4e1acc2cb82530112052c08a8dba8903037c1cc8175198e06143e484810f8a21cc66c89450d6e453c41192b48903037c1cc8175198e06143e4877309021ebc3de886b19b21ade0fe891f128a1a0c3848d2112a62352240c82901be0e640ba8cc7030a1f2424092b5128912063b981ff03fa33643df8859114224a426b8d210902022408a82530b2e36ec35b48a199b21efc42c8ce300461a0c38581fd084a135c15186b10b2e094c04480a5102f369445247c981be10f4011825528a91cf6011825503fa3474129442599b21efc42c870b02a607f49fe89531bc5061606f839902ea331c4a88933030a44c44c4843d01be254489889890046263421991ef12de1f143fc9234830b054c06f895103ba07fc0fd873d123a457c4bc8185131244dc24a8964830b037c4a88185086625ba0c2c1dd004603042de836b03fe07ec91a84250ff604843e38185059d1cf606f895103ba008c0fd820305c63e0c1bb87bd22a247144b7873d07fa260221dc439087609f239ec4d3086626221ccc0df004607fc0fe8915065e0cb41cc867b029a059439e8951123a260447882e303ba080c3e4881711f612f240bc0231026205c3cb87c7238a44cca08896f131210e44c647c980461cf41cc891d0406037c4a881ff03fa0cb40b288f1061e1f241a288a091f7008c12a84d31312233e21f88a7887a09f2450c1fb03fa3d547c48883a2ea43d4a4d47c9861e1cf41cc891d03fa0fb4011820301be07ec12788831eaa3acc3e4917491071cf40ff81fd065a059447880df068a254239ec0df03fe07f419681650e7a220c1a388e08f931e3c3a687c891070d2c39e47c9804609540fd81fd0b5209f406a9353012201cc7ac473d81be008c39e82030f911cf60ff81fd065a0594197867b0732245448689110e7a23723e4c1fb0732037c16e83031ee51cf60ee84d519c2254c917472783ba48ba06fc27501bd17560ff81fb12110e660ff81fb03fa0cbc19686ef23b9057e0de838a81bf008c0ff81fb0e4e23fc13b80df115226340f4871324664bc446b8055093221744bc915f1239037e2c082770e4e23fc06f88a702be25f448a892d03fe233c02a82f3068238f447d8281122d057e0f48023016a138c0ff851503f614741cc8571119e0154179815f1c321cac101891682bf233c28e85150ae2008c1b581ff0042003c8a183010312245c08a811f02461cf43e4815f12590e660ff81fd05d60d041a5892d073223b206fc5810e4e23fc06f88831142175448282ea8bab134434080230b721c240ff802103fa003c2ae888b120a07942ea859704a60224056888d023e05546dd92948bab175495948838e4e23fc2c080df110607ec48292869107135c44685d9815a325206fc0230b721c240fd80b503d248cc95a92f50bb2022444180df0b2e1d644a6884f05dd176601180b50b7207f412985970bb2213c3ac9279118e22ac64ac1ef24d5254e2cb808904a52426180872a920707ec0fe82191ea91c9e3938277131a07fc2c0889b05d62594498856512051c9e28a851d0e4e09dc2c0857305d5226e28a851d0ae5223e3fc92108e4f1c9c447889b00aa22ea393d16b002e003c02f87270602008c01081fb001e0d2c98088dd023e080c1568e00920b07fc0fe83410696224c1cc888c92070a747224727801e1c9c29381ff004214543168d772342047a480c1ff03fa3da247fc98911fe07fc0fe8341069624a41cc88e891ff229400b81fb001e09dc47f88fd00be386a47fc055119523f60118017001e080c10b82191226017c47dc5150a3a0bac72583010ae1061616c83768047008c137818491a714742f8857085d707ec1758e208a4707fc0fd915f0a4e1454291851d0e56234a177c55d0bb5061647d8023030a0bbc22048fb84e2008a47cd265061923de31782d691eb251445b8499127d23ce05b92fe91b723a419d892891b32254449833b11190bbe21f802304da0bba456c56123c5142e0f3941085df008c21e850b05de14140ff81fb03fa06f40df9236911f016402d888a8a17142c28a851d0ae6003c00b806303f60c2c710450b8a2a14742b992f3037e142c181862490e30bec2b188c890c707ec3c8c9531bd9160600b800f00bd11f60fd837b9d6208646f742ef83fe07ec0fe86e70dd20b5c15dc1cb04d509ee980830c83eb)) (q (ReplayFast.packedGroup 6 0x1a41b14793817219fc177476f89ae4e62177c2ef00c7005c0fd800f0ede018c710447d84363cb202fc89103fe008400b81fd001e22c402f805508fa38a471d82a305423974703811f08ce05d46268e4c8edf17c444d42ef8f26008c1018275121a0bb40fd876f01720cdc13a890d04f2245c38a83790f86212c01185b905dd1e4e0ff81fb0e561cf43bac2790a7a1dbe0788e208e7b07fc0fd800f002e017c71085150e56234a393c2dd05e622c236ac1fb03fa1ade7ae94248d6b078ca1d467f87020c0a2eac1c7113916060ff81fb24c9120617d8c9688bb16e47a1442583ca47421ccc51908b90c7634586c482a318f40a843178c8a0542170c1eb05c10bae38b94488193004412a802301910b6e26a877484af077c9214145869605120a8c51925a103e6273922881bf0ce49fa40db917612644ab40b98172036c05080df03fa34ea06dc0db062e02e206dc0230172095406f80f903de1c7c92b40b98046095405c815101b609f205cc0df250202e20a8c43d017103e6011825504f903a638e914081b7037c91e80b983fe07f406f91b1017203e406d8151017207fc0fe80df236224b419f88ec81b7036c13a80b903fe07f406f91b1004619fc129808901d221a4449833f111903a606d827503fa03a405c81ff01be46c4011939b0d9a1a2c49e8627067e22343c988ee81b7036c05c88e103fe07f406f91b104ad054607480b903fe07f406f91b104ee169c13c825311b202240a888db004620ac3e287591a0d05460fe80df04ee02e40ff91b105b503a605c81ff03fa037c8d880db02a203a413b82db91c2095e19f891e82a302e40ff81fd01be46c407cc929067e23a2074c0db017207fc0fe80df236203a407c833f125903e616d80db01d2109405c81ff03fa037c8d8827501f20c7448540f983fe07ec8af85d501f20cfc44940f98e26008c91992d925e103a60ff81fb11c2237447685d504ea457c38988ab11de223443688e681b707f406f80b903fe46c406d833911bd036e1a280b983fe07f406f91b101d20e6405c890b11ba036c486871705b61c6c2d382530112500426986cb0d16244206dc0df11ba1094011827504ee224448b8713246647ac3b5891081730e6421280db03fe07f406f91b100460bac46f81510172247c13a8277112624b442e822521f102e60118203004647a42c087c5035a02d405e80b90ee603e20a8c1ff03fa037c8d888df0732036c01181fb0daa16e42de8257125a249413b85a704f2247c129815101121f143b98861030e3e0c1fe892685d707fc0fd848105d519fe2d780de8b0347a48a9825e8903080c011442583d607a40ef88e104ea22321ccc0e91226008c0ff81fd01be46c449481fb04060bae1408f628307190ca2940f983f607fc7b180df0d3607f42d782531f120224052857f030622142ce80f90f121cc2074c2eb01be008c12a80e904fa169c06f802304aa07fc28e925d0d9a4ea497c40e981be16bc07443158b7247b2074c27901be07fc28a81fb0a3a07f412980e91f0e15c439591430d990bae00b800f0baa09d413b805f0a7a0baa06dc0db04ee036c0ff81fd01be46c413a8315125223a419f81fb03fa23f47aa431581b607fc0fe80df2362008c13a8399125a224c2dc871322ce4544422894f06290e6600b800f00be008c28a81fb0a3a07f41cc8e151c56080c10d8217120238a42b8830106390e6601181ff0a2a07ec28e81fd12063d742b885d5063a080c1408f50863b0cfc46e431581b609d40fe80df03f614743668581062a45147ae431583fe07f4713829d1c55036e06d894505b6037c01181fd04f2169c44a8253011249c421a893a81b7036c0ff81fd01be46c40118315067623a416d82790b4e2364129808924e210d44724315862a0b6e16d80de862b09e40fe8017001e240c0318e2a81b707fc0fe80df236224a40ff81fd01be46c418a891f0046095413e81ff03fa037c8d88023112602d446f81df0b4e094c044831d04b2080c48583990f8a1d6449080da873307fc0fd913311d60b64395892e863b008c44980b50f321d644a480da862b037c13c82db8b5e1cf20a5c339029505468f494511149052e16d8d3c81bf052c1cc80df004605444a8893304f21cf43e4898d0b2e26242dc81eb067247b20a8c39901be0c541a38150862b052c28a851d190e07ec102c0f11f0d0616a0b894503ca22da0a5c39901be008c12a81fd04fa0c5c2d482530112052c47088f1030a237a0a5c023029622a405a839901be2544483825504fa0c5c0fe85a904a60224663820501b61d5c3e18cf711ad0816498814b81be0e64011825504fa0c5c66381fb02960c540288204862b008c44a80b5123e054c483825503fa09f42d482530112036c3a9914f10b2233c35b414b81be241c1cc802304aa09f418b81fd0b52094c0448cc70296336467087c50eb20c5444980b501b6240c2c18075266a43ac117431599b21ef43d787c50eb21dcc67080df120e0e4c011842502a610f4671831d09ae060c03a9335114a03e43f680b501b6014c398425d81da094a0a5c7c9029508162f88f8682970e640a5820506720d1c499420581be25440a8c341123d053e0b3930e8297052c1cc80df02a22544470891f128a0814011825509a225040b38317029d081606f89510e121a0c011825503f607f410282530b2e) (ReplayFast.packedGroup 6 0x1f2c06c85f50f0215f42bf83bc8c23184466184631b7e373c23b873308162fca308c6eb0de61b143088cc51ba6118c6e084770e6612bc2058dae8e6713ac27784ed174e2f742518a788c230e4427684f10d5223ac66f8cb50a8e118c6d885f711de184445f85930e6633e2477c4ef09da2f8420588be91d713ac27788eb11db2f9c46b8a8091d713ac4758bbd093229b2475c4eb09e212541d78bda91d313bc47484a1092e2eba474c4eb09de2f9c24d8bbc91cf045447388aba75a22aa473c11508d9239627784ed1a264e0c6cd48e18c9e376a46fc4ef09da34949c18dbe91bb332c46dc21b017d23664dc89b109a226ca44fc89f1595235e24c84a3175d234e120826a918f35441578dd2917f367c2578db09163049498648ab915633141518c9a91570ac41508d2881b3036423945fb89de13b425785fa9153189c8d248a5815a067a450c709243d227e9e78ab0913b4ddc50b833d1431057e392815f082522561588f1e9127168c2d5852691233cfc656488d9736126453045838b060fc42c4488ba3860e82322c645025a1232444cedb05463b02443c2b11e252216320867290e71c4c2ed478d89aa1e32436d33521ee43ba435c5b91191218e0b3886290d3012c63040a383da028c29e819890c707b489a482d905a1f1c88e42b78f4e0ada415c1ef0e3e0d7c4ea480f819e00923c9c45325c64af23c6c155231e203c846477583d2456a322c48b195a1914149473d84e24d3a398c51d0a9e153402780248e4f14140de92bc8dab078402b86b5a39e4d0a347c361033d15462a894608c3f1c3c0f2805b278d0046008861e8caf00449a645c3802252d22dfc0112549101e00884068b030044347416f802205ba2b5c01128f114f6008926e8a570044a274527802251d228ac011242510ee008856a872f00442e143138022493a177c01126050ad600892c4850f00448c140978022025a0fec0110b7d0616008916081b700448a540bd8022437a031c01121c10096008802480bf004429540178d52167a007c00f056a017c33f80b8801f018c05e80b901b607ec12681ff1ede017c00b800f05463e8433591251f3902f60fd81ff0172036c031824b017a3abc0c282a31d75061605c824b00be005c007866b224a218a05ec0630172017c06d867f0b020e0412580bd030a31cc0fd81ff22be02e4293802103fa189c1b1830f122a117c1778efb1df23c0c99381010c020a1c3c642ef83fe07ec0fe82a11ea243340be8f6a830b017c05e866b0c2e02e433f8581024207ec0ff915f070200840078115023e1194313846704f605d405c805f0702061416c833705de0c4c1bb88b712a223d44a286a726190c4e05c805f05b2036c19b8017001e1f043e287a105660c4c89286d48627008c1b581fb00e23134866932919a23e3c14183130e8a0e549ea81b885df036c0fd81fd1eb631347c840bd8172017c33f858103860e0416c80db066e008c0ff802103f6003c05e88b7072e0bbc08f827b02ea0d840c288cb11ae0ddc3de9151238a22fc21d86a905463daa21dc39705de07ec0fe8f5f263231344638f9307fa118c264439783fe07ec15882a11ee102f605c805f0cfe16041c0824b01b602f41cb82ef022e31cc470439781720e040fd81ff0cfe457c49f82d90042003c08a811f04f60d8447a894512a246ec3548f96817b02e402f867f0b0204840fd81ff22be0b6412580db066e078c1bb87c10ec602f41cb81150282016c4ab439785de045c63988e6817b008c06d80b9066e017c16c81e306ee1ef48a891c50cfe16041c08255017a0bbc08b8397260210ec4724397822e02e419b824b0d6a31cc47442ef83fe07ec84e40bd81720cdc02f82d903c60ddc3e087630cfe16040908021001e045408f8c05072e4c0424e895c80c702e4879805f8172092c12680db03fe07ec0fe805f00c60b747b08f531d623dec3c982ee80bf017c0fd877480c71cf402f80db0172149c0ff851503f62464031827706ba245c29e862d0ac63db415182f5209d018e0118891016a017c48c80b901b60cdc0ff81fb121a0bec0f383770e223d8461b87c10dba217c1518657044a345202fc1ff03f61cac39380db03f607fc3958063017a035405c824b00bd0bbe15082a31dfa3df423391231ee902f605c824b03f63ac40fe8f5300e209347bd81ff1ec2221c19b8023112209e413a882b122e24343a287490b724e4c87a87bd264e4544141825f017a1cc2031c0b90496093406d81ff03f607f403182dd1ec23d4c7588f7b26a60bbc3a2482b83f607f49a98f5280c7035403147938f960bbe87a8281264d036e06d80b905de0e043c9802304aa229a3c9c43f01b707ec0ff879322be02e4177838105b2008c06d893f128a20ac13c894b0e2622dc0c288f5024a4874280821f239920ae05c82ef0702036c0fd81ff0f26457c4a2889503d2008c05a893f05b222dc47a8055024a49840a440db81720bbc1c080db0f2607ec0ff915f05b202e419b8023030a0ddc3e287591056222c10c88149057008c4158055102920ae05c8337114a227c35ac499280d036e3c980b905de0e0416c8337004609e418681850b020ddc09087c31096036ca0388cb13061ad410f845c902f0d5408f40db83f607fc3c9915f04f225d405c833705de0b641c0818506ee1f0c425802308ba159406d895c8f93))) (q (q (ReplayFast.packedGroup 6 0x135c9f84b298b2a192a57acdcb152229a42508a8a95af042c48f4ac38d2e426a54ec5850d3116ae2d585a30c9529e60b481d502160cd250bc605257527561d891f8937300d41e649b191ee08324d5c1ed03312636325848493131bbc19182d292f325e4a1683e12815260e18682d493031c6446d497d8bf6084a4bccee31dce0f6c6f94977858e1212322c1a10c8925d62c3896f8d22017a4b2ccfd0c92017a16fca6d05be2cc24b0d3df1bed25660f289968aa31a5402f43cb8aa20f2a325c64b0c8e017a4abc255004617242e285c32471254e2c7848492a3198c3348484929f0f8c1eb8df49297219c59140d981b22dba49fd0931b1e39e41e98e8290633f0c49f88311c5d24fe1e983d51c692306460893f20a5252677793511dc92516109853d017a07524a0c6ef0dca19c249fd05f07c2398249ed02305623c8a146c28d00bd24ee35e8604926746149a9419783da065a498ca7f052204ac2a5492f81b61b12496c23b0b2924a62c084c68a971a1416a854b0add249e40584a891db23b424e849514422a3c1a48a5891db249c494834911d924a652a8af5170a10945c14927943a2b5454e842515ad2496190832504a524861589076923f219c14944c5898a245a48ec49d17cd24662f19344922f163c20449158d5e167a0c2c8a903090cae195823e92270dbc4ac8484922321dc2ee9382921b05bc202808692173c6c15882a12015242613c8576920f135c2688ac2920b05a401249039cce0f5482e482d905a36d2480c0cb0186110247fc1df094a25dc0aa8823229e4ada47ec4532955179e2f388fb8a5a512a18fc31f10ed23e6064826a91ef012402281d491eb044c30a931c81df03bc0ea48f1a5ee04ac22f48ef816e16dc93148eb83aa14f427548698c8219da01ac03510d1154601a855091d300d4a404585806a161222dc03508b5114601a845091cf00d460548df806a517a03cc03500f1183601a860c8c0b00d430248dd806a518a46dc0351f89231e01a8ca4915700d48b94679806a19e2433c03524991c0601a90fc8df300d4964410d806a0432375c03524cd194e01a90ec8bff00d443345fb806a46622a3c03522b9061601a818489df00d488644ed806a449a275c0352205121601a870083ab00d40ea4411806a18346b943f78a4e19ca1dac035031a440a118c03510d20f2a0e9c4450c6a1212020c0412405073e28c85110ae507262a38780838309b410740fd84c2094a06ccb6b0932294205fc9d7135627ca03ec3d911b901ee0049298806b00d403d807d11b6513203ec07b017e088c06c807d1a8e4ecc1518d0881b301ec03e80d907ee03f41588d4681fb01ec11180be81b303649be807b0df201f43758671017e045423180fd0ca6088c03e81d3039e07040e48d2f18d634cc69b84110bf634c206cc0d900f601f437584eb09de1be433b92d91885036603d8225017d02a687b87fd015101ee03e81d3039e07040e4807b076a34dc69780d907b2472461340d98df201f427784eb0392074c0e781c1076a34dc06c92d92612327c276823103320a844558d0881b301f403d83b51a5e07240e981cf038234dc06c8ccf0df20b5437585ff118e19cc23290d51a66342446ec4770b264d1c99048c780fa0ed40e481d3039e070469b84eb09de4b622ffc07d00f60ed469781c903a6073c0e08d370dd61be41e88d2d08ce17c43398576876b01f437c81cf01b20b5437585ff118e237c46e8ddb076a19ca46ec07b01b217fc46388dd00fa1be427584ef11ce4c2496c48e789d613b4472ca6514ce134453648df81b201ec46f48dd80fa1be40e782d50dd613ac27792d90ce623741da88df842e335246ec4eb09de0b7c59584991651231e2ff88c7027a04fc8e48c10918f17fc0e481c109d61be403e84ef25b24c242768a1f03320aa414c8c9b11574e0c399c41708d51bce13c80668bff036410b8cde8bf317a42bb43b588ce43541e882991a1d03662a780d90fe1055e17982ed14a1036629780d880fb055c100807d0bfe0ed405f42b98052047a0cac96106c501f60ab86eb09d613bc37c807d27160ae445580bf0cde1ccc96c811501fa055c15c86f30dd6231c64085f9032a1b1411848ab82ae0ed615c854f0fe20366288853101b10ae610082b9289901f60ab807d017e23740ab83a9235e19ac455407d876a055c10086eb09d613bc37c855d00fa19bc96c8cf0876b055c10083b5289a22ae455846c876b0ed446ec2b908e522fe2a7857290af2ef442ac8d714d91cce1eb83db188518469d5840882af184405f81570c3b19ac6ed461182ae086c03e43ef87de2ed22fbc26b04f9164e23b83a489e300541dec0ad25b508c627584ed12fe08c426984d11595055e27883bd11ba055c29680d90a32321a278c3bd02ae019c23493ad049a13c4675821918b113c615182af1a150ef620a815791ba13bc27883bd02ae52b46cb4157877a239c37586f30d8a2374308873300f632a46c984630d5236146c485f711d2187442a885721ee1ff43c485931b0212bc1fc800502ad164e2c98c3319e51cce27784f1295a3582308c39f077a2374151846909de13c49d694ad1a210ef64738611077a0e4423480d908864eb42fa87330a8e33d2399c73322463002399c7cb0f020a8c46f857d0afe23942c98cec877b239c308839119d637a46be85472246) (ReplayFast.packedGroup 6 0x3f0c1388fd51e2610f496c4fd58e4218948bc88db19013f1e1388f3e9f2f3e5c8208e5507c2409a7e2c6230c56017a7e1c5f11c413e5e7cb902907c639327cbc3dd07be39627cac72b1b4d3d4e72e82b11c0d3c7e15582991c9130de7ea82a32055232e78f88cb1c99240e4819054928b0cc456244ed801e0dbc27686ef128a219c197489d913a30dc52f833b149d34567a982191c5123de00a88f685c70b8c68a4f918b221a627c1c56d1f053c3e9b18f0e9ce30f8c7384f8f88ce106a7c6c6ef0c7a25124dcc54d13713e26890934a9daf37bc1128ed69f0b231c02f4f7799aa3dda7c1d111078e31dc2aa82d49efb172c7be43cd8c820f32396c72d1ed3088c7b44f81a17a4d5c74a4f7d81a209aa47bc01302e623da7bdc64b05a1087610e83d907be3e327bad2f9232115c629785709edf32b47a8492780aa07844b646518fa219444934f6d97f2127c5f3477589a24bd43ba8821035a20348c74f6984423a4a7b0d05105620a8c7978b231fb93d7648884689eb723dc9014f55a406005428f4f51a1b24324a334f4589aa280279ecf3123f13cd616e82f3147d27a624c89e89e63444c86c848b091a155c8644f1f87be0f447274f1b8c864dd2789c4c3041a3cfc107813129053c4672b86a91cb5043e08783329e1f406c15790449e17345c14a4f038e4a12e260dd30b034252c20f9c1f30e4a0e2a590cb2118353bde11290b29dd3247c0d0810708d92d765278b6309322d72771cee316ea0d2c558439b87360a841588fae92a319a430289509dcb2dcc2b18b709dc70d1c1a28aca9d972e5c2688b8a9d872dd45b784d116d93afe5d48baf09a22e9a75bcac3048252c2759cb4706822e4a758c95704d52c2e58592fe9c6b3b2c77b4e278b7216dc54d49518d32254270dc2af053a3fe270bc67508c252e270ac58109952ca637b8b289bdb14348da4de9852a4bf44734d178216345a6f1d04f05463f6a3d9c7230f65374e18683030e46373e321866e9b83059c4d54d939b264f6a6dfc35b033d36ee79682a11fb525ce10489729b63177443b46c7821e042c36382909b5f21fc44092e49b4f0bcc17682dd147933f638f8cfc9b4b0d3c9a74953a5fa18122c5c58b12a532561ad8c9498df245c63788da9b4715fc499497d91b625f2578cf3d15e132163b18c849b3f16442c689509b37236c1814d979992254256bc66915ad364e6c9902907a240c26c9c3d707ba40926c7c5670aca2e526c4c7230cdd361638c86c89b0306fc218498d86e22632171c2f905c6291a6beceed02f63d12301c75d0c0535de28b850f0ae535ce0b285bc9ae31bbc372866e9ac34d3ca5880849aa30d245a14d4da2de17ea6a3c64b0a2934f669e82ad053a3c7269ecfe905423cda69dcfad05423c3a69bc83b21d64cd256bc6630b0a170a33ec4f30cf9244e390891291631264458479b83ba1e6a0e6c1cd15ad342e38a91d491fb184c68546918e1a1a4243ec1df10f91a4e34988fc82bf0c040af42978c260a5a096c12d25a517ee10085fa9a67155c242492383b6248a3cdc4e50f3534c6078803891ab1c2446a4d2f87264422696c64d28b934a61d88209252d0a3615682af1e6105a60b4828c9a4b4de49c14945801e251268dcd1b1a3b0d1c68e4adb85da0bcc52c42cf95b607ec1674d2194a2045c5584b91a7420be417f8b909a3b0d2c55c4d1b95c20d145c94515a1ba14524c2c35712c721dc23548cb87b2409245dc963130a232c25088ba851b02e414683329a2f043c0ea4d15996a297a61fcc3f068a0cfc5a34c3f95720ce45554a89987e3ccc1508fe4909b1c2c544884c969b296424e8b828663288424e8ad4851b08ec146833081bf037c5a64d1380c6123a688d0b7044a3a42608c33b16a925160fe8944964345c46088a508b7b020411f40f996d62bcc5908b690e1216f407c4d0f88d6043405d48ff89a623fa4b2c9650909342e19182909a1323dc8a44d078646239a54ec167153933f6345848499f30be4a064cf78de21b2a01cc039285d2a760e385d502ca2a7267ad151238933ce11082171c3533b66768cf1844608847354ceda03e08947254ceb9c12086477f4ce39cd60f5c7304ce1980e08646144cdfa2b23932396c72d2081335611082171c393206100820f0bf7301c2fd497f98ee25fa32fcf3f0a9a197c1e6497f9e7e4bdc1e348919122457a358c70b0d6248ac96542fb9902294417d8a6a920f25fc4838acb09a62eda667d47108c24942665c16f0991331e734822520f133160e1808701791e763ce83a0852f0ca4087829699870ccc0b4891f065d32d61738b249953395c1129046994b35342b44c9f946a080c520406585e60bb417a8a5c805700ac0324c9b8c92156a363c36f03a9004605c80110d8d325e313946899030bfc17c8b7298d71c8433786fb0e4219bca5086ef11b931862b683c718ee4bda62cd15f0ada32b2621d2d9277a15b48af4c37913a289a613c04f0a79306e52c9409172130462508a5c98170f7c1ec8c1a97ef242c3bf83df03112b6e32582d28b0f161c34c49458b2a017a382c54f11ee251232ec70d0cb91a46387870517ed154629786bb11bd0cd619a86910aa11ec66fb87b11dd119f633e84d709a22b6a600c6f70dd219ca4b7c54d290513b61b7848509da25ba5f9d03f0276395a594c6ef16512f86293866e976b)) (q (ReplayFast.packedGroup 6 0xec0fb827a85170f7c1ec8fec84f700ec13d828a86530b0416183290baa0752145c24d048a16bc8e4803b1f5a0a2c9e080df1f561ac4429858325e60afc46781bf1d611ac623481a10586362418645598ab21ac2461c9f314da2e944938bc0916322c49f08aca91630d2c19f8b54913f227c6088d51061e0d0c44f485596e22f041a48ac6865f16dc2dc8b451c4e0d24586428b851600ec2d781f71dc607c419746b1855e192e75082191f3d156615784f5844a4d02145c03b048a3eb401d84f5239209342ac80b91f0e338456b8553087e07dc145827c8ab313d401d8723049a19bc31e80b90c7e195a27acc3f007511665248339068e293a14fc21b1c01037e5538aaf01bd0a2e56b83030ab225ca01dc28b0b5e4724122824d049e00ec14f836d04ea0e241368301088216b4206877908b219ac47d89190ae63ba421881c503964344196896f09ea411c5ae833088b30a7c136803b04ea11041458301081a16942d6824d07120e1c1b685af2392093c9e087790172149c45a8be10c422b5c1cb8c9b00722a7470f818106630cc4251849514390a7e01d828b0b5e47241268245049e165c325826f053e116433588fb039e1034239846902120b6418193b5195a349422f8911273e4de427a88ed152d13d648188c312920864151947e88b30c0c127824d048a4724145803b0c9609bc07980e70b5e0a7c21b80b90b5a169429393c106e2165c22c86690c422b5c35884f51d9223aa358c371195a04cc44883291fe913d6476803888b322d405c852708d2116495690d32189116616c939f1a3611649bc8e1f143e0604251900088b322749e884a300710a7e14f852d117d0a7e79f80f30172230414f8f1906063cfc1008c07057e32b447588ec853f3cfc1008c0715ae379a01dc28b0b5e47241268245049e0b6401d836d04ea0e241368301088216b42d2840d083a1de422c866b11f624642398ee908620454823819b038a072c868832d28ce0a7c1d087cb21ee21545558b5d09ea1ac456548559b560a8c7d2934b1fc51166220840d0ef202e422c47799e7e0834a1a8045086100ee14585af049a0914127803b0cd623ec206864b08d203cc197830301aa32b4488877880771034325843701e6039c01d46b189ae286c4588ac0807709bc12680b9051616b42d285270b5e4724122824f065e00ec7c3432fa8364ab4771403b8402301c79f80d50172165c16c832f0c2e19a456b880f0cf60c0c65682bf058a23ac0ea8ee3273e401401d811510aa2ef45b786b114cd2156175885514a22b864588b6a90ab50344268854865f35c423488f5065e506c3bccee11fc20e843ea874f01224d4c757464b881a093405c8245088209f47598f7d0d9e08248fc92890cad11665f0858308b23e1a2c1d0d5034211aa22ccae108ca1e4470f81810b050a2e2d791c9049a0914127840d061a0db413a838904da1104184828b1bda11a422c92d91222411a22cc3c119590a2e05c85a50b5a192c2bb840d0cae116482d828b1a5a4b6480682730c123b1c663905520da418c3bc8fe4a01b11a469686152019416e2bb905b04e6181c3048ff5277a3c644838ec7198d416e234861508aa403696c9046a00b3b8c4838cc6944b2a5426b8a24a003503455d8e2724413d9626b8a108d231a44384871317f5203e7b284848197032c4074ff58b0a4f0c2424d2581724c3c08e853c95530ce45544c3f83ee0c32576cd2510ed23ae05c819f21a6434408e92f7041623aa54bd371187e503491085b915da0cfc54b4ff18dd2156a28dc6e70a35326e1e08c9a9bcf0abc6f3429f9fc23bec14f8e2c9ecb17ec2e64e2d9c7e08647b24063810e018a4c6c2191c59084686c821113193f867f082a320b5184e30992c6865307541948f0a817b02f416b4fef82f63bc26a6cd4d22913eb629681f70aee1c8c28291db037e09f448c85730a9e09aa7d5c32f065a1b940dd85049f4f45b413e4f6b9efa09f2608cc1116e902fe44e805b00aa02fa759cee704f92d8e759834706722d8a4b2c6e712c93d9e2b1913e9dff059c26448af881a22ba14bd355052d3bee73d82191f25259637786f712c93b260cf918b19152a7654e819c9d8b07a4919419ba01a066a14bc20f13620a5c2fd4aab96ba2aaa757c0731f79160e14e8eaf1d8a3fbc7f88ff50b063e9a757c3a10faa1d3c757821b1d924ca47d64eaf9ed63d9c2c48eae9d8f0a747638fab2002401c2c1900495c32b8469e8efb0542086c7b14efb84363bfa570c2ad1a7a0a7410d8efa95572b841a08aaa96bb0d2c19f8b5ca01b0abc14e900ca08f411c830c2af053a402a823d07705463f9237dc6ef0dee1bec4b246c78d8e0a4a773cf7d21b21b3a6f3cde72852421c1ed9094899f160426749499cde0f648304231806a075411880cb004922e608388e685770aec34248b5929222d46fd83dd1be522d61ef83e31dcd22ce45c88b31169232e4658e55208e409a849c01501a6345a1e6c63f0799424635484dca0bb455c82886ad20913e461938f909f1b18fc7c649138e42003c48988e6819f04c4067504787aa40b2067c0cf27d140a69f593f9135922e681488b91c9940c62bf8d8c998b072c6624b4d8236063401a802483bf07a40ef898e81b303645a684a3092a2952812ca81151e125c54a4fd58be23f543964fe7a05208947264fd58be2) (q (ReplayFast.packedGroup 6 0x194e8e48e4889e347241128e48808301047669203049613c4747404180823924347865304423f7a347c4df202612c613084b11f5e1e3c038874d0fa602442f88059074241ac7fc46538ca61a3c1c08ccc8d1f137c04482530ca6333490180450a9e418c8828d27070e0e247ad808100fe1be403d8e8e8ca744140fd826f24063cfc7ff900b07b2194c039807120063ebc12084371ac1194e00a80130012035406687311ff112c612a82610961137e2a785e9283d13762a687f0896332c47d740ef80f600f400481c70322194a072c0e501dd11fe038878b0e921e24993809306860692227c44f1d4239ec1ee8e96889f113c1ef83e1217d113e84a83e3211d0d864fd869f0b5e1a3c1b0869b02ea250c69c90431a6a409c0568ed30e3640d481f819f08ca334c81d9123189a1f2c3ea87d10f9e3ed43fe874f103a1e240428093012a137426f859d0b3e10a400292f109621c4c28485b3205a2084227847f105d41ce232848e928702b44a14d8b9b16142a4a1c9fb0b5e146c1b0937b24ba434c0cf8b6508ca123c96c471b80e64cac880469f928616bc1b086cd0c4e01922fbcfe70d3e3b5a295c2430bed146e1b0868f0a56189c366851b20e64c22295c52b0aed1a3e20b868f08ce27ea2d3c5a7227514ae2d3871b06c202e4365852b1bb541ae29888be9f8b16547e25069886602127c5d4372245067605c819c9f0b4ca492c81a49ec73e2c1518f6298bb4bcc220493b9b9e0c0a363c171158634fc0ea432986521b1a2efc5110a1a31722d0c71b0a5e1ae42d085df12763e127a7c1a126164ac26a1d0690d5241aa450c6f91e9d06ce38488a10366350a84bc827036247920d9c1b1035606cc95f4dc783c6127c31882fd1b8d421e18084c2a0f7078402b84a70e220bf4a3992fe900b02dc43f88050ea11cc6177827901e21cc4a1f422f8afe08ba7cacf9500c941de600929299ef501422e46e98dd233da6e2c54d1b8917b633685ed0aed1c9e22987270a0a1bbc90750738b4e00ea836c3c109213a061ef83d11d01418e163820ea0b717ac01d4ac18b522b02564d0d91362070ca33480fa8062b22262c2c5058e0754262880e9e6715945fd497f9e7e25fa76eca51261a2dba6b2c5b91ac93aae1ec83e3212d35f676e8eab1af93b767998edd02fa41ca7f2c6dd1ad93e4615f86c69e9f3c2c16b4c0b90ce3e44242491788360c7448b86c495533f941a28aa8954f411c2eacc0b154d0cae11182211ced020604085d50b220caa32dc5610cb5225644a901305423d3a82ac1fb009a0092806c2251c2125d605c8974901f162c4075007a70e4d12802cb71280e2ee2800cbbd280e2dd26c4c30f197d32a66c48ca89ff72b14a038ab092ef09a44bb4ff5878632b27f2d3d91561390614e82af1c912a9ea3f8aa71c820a8c1e893e69fc3101420d4ee591524c22742c0df1f0d18464549452898347e41358f7d276d044633584728107044404184c10c211f2698587c899c33a146704e479c8e0a8c7514e859d0a3f941ec8fe099c3338477282a31c860f6c7fd4ff3a0e60a748034ff18a8e15da7f2d2171d413f8685382a31ff93a161eb83e31c8339041518e849dcb0a8c8044d519aa250346c7cd8f1dc935467f28fe11aa13f962b3856317713f8e75082b11c1d338e67183e307b2417a7f0c565177525662e8913c85c30b844ac4fab85c23eac0f089de9ecb3d945044fad9e520b0ca584fab85c2256452c4fa58e1214027cfc9dd13be13444f24bb5976a4b7270dc40300bd115e00d84571a251916656864496bb386c7f0495983d2256248fcb5d123d3e260c7811e80ef01dc0694f399de208946fc4c0398062862774c4e309ce13a45e34ee180c6519a613c643184d2d7e3738ff0920b1a0c5af432d88c213220b6c32d02da2412699c20f286a45bc6994ec9844a3cda6c4c22104463a6249ecd89054e24f21daccc50d09071e0e383b49d8f4b0c1464dbf815a36fa4b9c5c912e5341e3728d069d671c4c8e34eb186a24922348c4f30d2121a6391886899fb0db467e4eaf8142065a713c3532515131604184c48e0b07ec38249318c1624c22a8c6bf0aa10ed60dd83b49a5334a48884d078de2341a008c719002138062d985b50f01018e0e181cb00c508b6038932922fa08b2093c00b024d046e08e811b0049043e149810f0521309e66282d283bf07940ef419da1a2434c613819c8c8f146432392f89aa32fd4a068b94927b0aac83d428d9aa20a3449e46fb8dce1bea6f5d1491c41379e1198c8a9b13433c80e497592ea0cca6a8c2a9054e0aac79c4d258dce4fda642c1a108d9248668b828e871b0e344904c318e2a0dfc0fa87c103623212560c415007524864908f32928b0624618890a925337ac1588dfe86630cc44a28ac10932286a3bcd0d90d9e1de20b7c9290992082c0b74ce1a13e3a5a64dc32106c505a61a7816898230b0c191848496bb0dbc14744cf82de133a5aac8cf01bd2d36a3f8ff307aa3fea5a2c3d31c8125fe8af897e95af11a4527845e955f10cc1e44aab864e22e2553ce7b054638fa54ec19116992a5e7c483a091bf1ae435e88de949f4f8c2394a4982fa060479b4a1d83e24ab24a4c72317c123c60ce918b0b7923ae28c938311e1029e04c80a70049085615f8214919f00b496d8d4f020a0cb2358c055146909ee0d0846e8077) (ReplayFast.packedGroup 6 0x1bec5578ce080cf019c1cd475f8ebe3b6a033d25b00b2019c0c44c21984208940c4436d857e23f2141c36d05051d261b6874881af0db406b40c786da031a2d0c36d0b4103961b680e491430db4450465386da194a38dc36d0e351b1e1b686c686530db419444c586da1312564c36d1591302e1b68c0a92ef0db44bb492186da2482608c36d182134261b68d089a1f0db47f84ceb86da34ca54ec36d153922e61b688b884630db4118495186da2542648c36d1e1526e61b689b891ef0db447b4c5586da345a555c36d1b3d162e1b6858a92a70db44a94a1786da343a2a8c36d0aa123a61b68a168e0b0db438243cb86da0f2a0c2c36d030910461b68410806b0db401a48e786da23a222dc36d08b523761b688e680f30db403c460d86da1832302c36d0c09231e1b688dc89c30db4270470186da231a2ffc36d0e0104361b6810c8a8f0db42ff44ef86da151a275c36d09dd12161b684ea858f0db424241d586da0752040c2c704c20202462c0f123350846462821092270d8c0d747dfa3ae0ebca3587de8bdf0ff436745e3a57a114ca1c453f80863122217c29905523c72192c2ab1a710c161b68de90036424a0e8c1e1244d01fe18281071286244c3368c9100fe0e1c079827c80ff09041828325020e250c48981d10cda3244217807f039e2c8a192c36d0cda151c45c868d064901fe16082bf22fe01fa192c36d020e250c4a588b91f5a302a182c36d020e250c6738305058217bc64885e31e2a14fc6458327064a12140ea842f287922ae6ff82191d75178e1b685e3155622aa2f7d3810bde0e2478a8de704f90c1662a83890609339e1c3830c92270db42f1891299230db4119826511713156591894b0bc63c52627c8e30ac23f9217ec2fd27a5311e32092bc9853325c313868b0d0e2b5a611c53303f6182c429805f0d721af42fd4c0787fa10c2481c903180e0f641e88e5e980f414c1ef8e60980b17c483541af835e472470441af9d9201441108ceb1e46153c0d7854f1d1e0afc9b9820f002a177c1388269123e19b48d645e98a62512a01dc03b1e6e47241128e088077472420a85e900763c8c1108e08980709a49014bd5805e353a510c4d50d021efc42c9188901f08ec11c8d468c2b1854310804082db02e412180ab02d901f606f807c8f5b1eb46024373901e4b849068a2086e30e4c03993ba83bb07749768c0286db0dcc1b8836d188e4cc46038bd519ce30a41538c22988f301c5ea8ce718520abc62a4c078432301a5eacce706e219fc6274aeda67a3d6a53cc54f1ee91d7e15882a31d522c8c7604749918e19da23ec47d1df91d063228aec8df71bec689473f87c604ec001405d82fa3a6a001c73f00ba0004001938f01191cfe3a0873f0ebe1d247cc8118936326c40bf817d1dbd26c67f7907890df3e3433747a3883610d404245c797aa26ba2c2c6ad1e910e463e9912286230c4444141c987220722141c2c5136106e68c0879482f336d4412885f094a1c3c8408633188e4b520bbd1510f4621ba07bc5b904bd03ae8948c4d0b8e4d4a06dc28301d5035e02f80db0b0a1b2a019c071071e15fc0bc817707464d6c1d080cd0e0e1f2c06b90f5196216e42ed884f037203dc01980ea921b1914488401d803a24324a5cc91129507462c68d2681df0744077436f86de29e222bc00d08ad071e0e281c692871bdc4a140e3808a038a34fc2d90d3d29de1a98a768c9319248364d079f560b8627982e08deb1bd46834b55866e2d527a2cf55232124c6297893082df07ec0b74a9d805a2a72108c1fb0421330e1b78cc2921b004c486414785e6051a25bc68109a212da784c167001e489491183fd086610d45e086f11dfe05ac5dc8709086e110c2298ed313de2eac21881e9075a49fc5344ed3837e486c0654c95815a3252766c3ed23ed3a8684b92cc83bb07640ed81dd132d3a5e67994329c933e0c656488181c222044394e138562425269ccd391c263d3269cc2251a71384e8e48e13043239247844027804e4902724c5f1117e14c42394d39a392384a664c2990081305e1e094b8956707140df8198898313545594047a3f23df402384c08cfb19f49f94c1589ae3d1237fc4570dde1bdc2ca86fa8ddb1c84339407da0363f4c7258f73203201f480b41d181da305c2f881d10dda30520e8c1d106e7332460a41d186e20db499881d101e2313a0e8c37306da074433591c91faa09f20e8d1c903a20db418641d1980e080437f81d106da3f5429548dfa0ba408c80e86a92041168629985a111bd2416482896a9a6b44b4039932a9a4f0994a1e4105820a3e224c6ce5d054638ea433c98d1ead0ca6433832899a715fc89790fe902f041c40b92a692fb2ed4a2349658dde1b9c2fd906292871b9c161891e906b08647d0478b894e3a4a352c70f0942016435247318452094a38dd1790c4a25f2329c965091513c66628b2905a908ae32984f11eb208841128fb304563f2a329c0f11c6113c607882191c6108ae13c854f228608ac7e644b19faa15da115c2af05463ef441a8fa8808301047b882190ca501360268dc480830104278901104e24724724822b20d63fe4992900a845713c4808854f008209c4a0f9013239239242588ecd04963fac1308faf0afe09543e587cf21ea1e241158341034912c6278901109620102347c24d218d010602084f12021)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe5c0cc83c11b01160e26c8c7303e206640b3804d09ca139c5d384612552468226ed10f266513660bf840b09ba102c65b8cab291e1fbc39a880b103a013429b84e509ce138c23084d9195e32cc34d844b095217d4327862c89bb013423083fb02fa36cc6d090f129110fee27484e3157e10cc56242498a5e1372123c2470491094627484e717fa0ee461780312711091e1238251239230ba128c247009a17c411082191a5633442a791428493091c6ba8249044a30ba124cd7504364e2c668424788ce01320bfc04d02fe316c123846718e1091e1288c75048e092463d839f02fe316c02684e909ca139c1d087cb21ee1ff46ee844b089a31942848005197e160c1fd930b222631e42148bc484a309443eb87cb267231fa128c17f18b6341401b8c5f27163022123cc7f07ba0f7c6448247181109260bf8c5b08ca0132080c601020233fa0bfc17f18e2139c27191230fa2202c63f825109560f741248c8884a331fc09d91c9181109260bf8c7107be0f44604824718e905fe026846118f652243ff87ed081631e4a518c631036320c27284e309b605fc63683f304923232123c31918f220f42f38c8c81170f4c128808a809b19446778c69191a091c0268c831032102c63c47dd89ce138c09d83d90fba2ff2677c417048d2ff627484e72909091e68c8cef17fa103c1234bfd9a3233bc6348d0c848f013489187d1103a1f2c87b8c6909ca138c5fe84d91b521ab4a518d5b048e340a68cc04d18d235e46b788191ac619442078c709a1b375c41e840f1b4133be026865118d232346418bfd9f16525241ed3b907e519460268651107a524c89187d1103a52546d9883d009a194489187d1103a52543e590f5055e0a8c6a98d1910ee0c7c187932719f520f60268d7b107a102c5fe811519dd2ff66bd883d08162ff42318caa99df0ac46554bfd9af619440268bfd1b32525c3ff881b292a36825fec40b107b194441e804c85730ae4617483d907a359c5fe8d6e907b35bca4a881d107a0abc61982a31a9233bc18f8d0c9af7013432886df09d206a40db86d709ce138c2be93590fe61fbc87b874f101620e46bd8d6b26c243a42cd861b24c612a26bdc4e926b21fbc40e94950e6a525c6d982b108c632da682c4e909ce446a62bc07309d21394a438d048ca331a43288d79081636a40398c690ca235e402684e909ca0fd43f78735103a525c6de8463198234146eb465198d201346e6865118ae377c6d48d951b220c646bd8c511b7a0f7ca4c4d9598d20f441d087cb0fae00dc8e48c509af713a427283190a9a10a462883c707be35ce2298b9c9a8f114c774465189ce138c3284d0589ca138ca454ce987ba370a128c251266d19461ee8651074131a6127804d049a103420a8ac119d231b41538c6899d333a41578d4899d3448c3e590f7055e523c6a54c8f8e46221262bd3b9291d013662b8d731af601346ca83d526be00da026cd05191e35cc6bd8c571a8e529410c82251b5a33a40268de49a8f315c6b98d7b07be374201bc4e909ce00dc1ea83b89a0b35cc6bd8c5709ca090c6828dd107be222c6a34d739ae637942988c57043237646744d9f8be217a26b9c22518af472462b4d47881e36b2213c7f5101a109c36d84ba9a67015c0e89219028506e60dc885a9a4f369c20980649a2f0d6c13e40a181e20282557c24d033d0286050894984ea369a050c275129209bc16c80650c860284557843f1a2d2abe0f6827915da29e40e78dd481432524137869f014207b416c8aaf19da4ab417984589a2f0b64261872d19c30bb406c4aaf84f2153ca0f825303da09e45768d771ae508ae03880730455252616c81ed04f23e54032868503964ab464881cf1c4124be53682f916e9231e865826909dd0f261e483c7118e05948b748a79e321bb637683dd1d011bb637683d907ae39da376ce7121050f2601a83c88d8b015c0f08825104e1d8c3ab81490362074231ec1cf0c7a1bb22d0c8b315510c1e36180b90b41019e335857680c30184033843d0c4e15da033c0610c4e10f42d78061075210fc91e871d0866105c2058505037e019c18683068ab70f241e3801514fe4bda183c605001e0c1c13e86c504c2156c12946c5801e234c168455b8d7609042fd8fc4860f527c2b68e2085a349742ad80d680cf018421e843f247a003c189827c80c316bc03082d1247a4694033830706064c1a183d23d23261c7436286cd11fa0c1c343c6871a72221e15080408d0f0a8c44340618e3a1b1436682d1247a4dec1d4843f001e24bc34386890e864694033869b005e049c03d846300c21bec8c98433082e102c1e488a71292156c1838f610ebe083412082552862167441c90f519623ee41128e28914f10f491e82d1234a0c0c983857685a31c74362843d247a1b3434683a9087e003c4978743234a2abc45388dd02560b444c148a784823e9a168c20904f9019e2d7843f001e019c1d591a50e3a1b1434683a9125e48f455787430d120b4202ece1100ba37f2168c00f061a0b4410488a685a3351c168801b11b92abe1d4800f0e3a10f491d84150c2206f418e86c5125e153c2a681cf28ce1a3497b8c8b11d611b2033c6fd00ce19fc2d791a5260e376a033c6fd0e3a16bc36288fd0d0e1a241258241075210fc007937b247a1a6c1d58949060e29147b0875f00ce118c093807b234e) (ReplayFast.packedGroup 6 0x32bc1ee8037009604fc64e404b809a13942738c3b0f961ff4226810101ea32649e682bf011500ee297854d0add00a6007804d005214bc01d83df000e00b400084e509ce138c1d087cb0fa21ff440584a90c9e03bc6c1854d009615bc6e2936d099e10e45d840ef89ca139c226844b01ea17d4003804d25b6146c8de402980760f7c0148db907421f2c3fe81010572347a01dc029043e0004003803b189630d42a6804b1b8a30e441e841918a100ee00091a7008600ec6c1404b801e00b400a811f00960054016818d032208c201dc00f000e00b488c8001000e13a427284e7081e448c3e590f70ffa113400280f507ea00940218d7e806f139c27187cd095500a60148007005a03bc88b800680530f740268225187a0e843e587fd020200ec60f40018352001c0008d6b036a1fac3ec8d0502fe334465187dd02f50006003840f036e00043ed87ed26be0f446e683f31b390006003840f09d2139427380371a0a00a41e883b900020e843e590f707ea30e432a8cd684a30c1c35c84ea843f03b400341b7849e001a0dac0070832103c6bc83f31ac506a620b800682ff34146688251000e0f640bdc655185d031e20b8ca28117087c649403ba1aa160c65f4029800e310432a8cdc800f00ec00380c702f632cc01483dd07a20f7c65e8ca70632303a014c08b005213a427284d88117001c0bd80c722461f2c3eb808b194e00dc8e48c0e81170134003817b011632f4297803b08522814a56854d0732386a045c0c7000e05ec659803b005213a427383dd0116329c2df8429173505ee01481a90b7e001c01481a907f610f421981f7018e05fc36f84e909ce2b345cd8b7702f62f220d4c029087a10cc0fb803b018e05fc36f84e909ca41a45ce8b7917a206a40bdc17b02fa33a48f141a9818e05fc89187d1103a139427184db189a33ea045c08b018d00ee0bf803b291e43dc3e59123018d00ee00380c702fe13942718da1195605f47c584da805313942718029176213a45e786df035206dc36b8437086a0b92014c0290b9e06d400380c702fe13a427284e709c610d456885a9067600ec8918d8d0f9614243fe844b195e05f46d9403b805210d46a34029807610dc014403b818e0e7c22083fd083606d436f81a9036e1b5c27183b700760d0c56289b324c62b721dbc0c7073e0ff41db403b800e05fc6a5803b18ae354a1a1c00702fe05ec0c08cb68677001c0bf8cc102fa375a0dac007155e06d421b8435018e0e7c36f84e5035206dc36b84e308360ff45d882e597da498c50041b589ca138c2748bcf00533ba400380c7073e114c2354007836a00a400380c7073e013436f84e709c611942ee9369098e132477f86ef0dca06ec0e192bd1dd22b545f38b5b086e10d47c7834313fa2f8c2cb945720b6451c5c141b58052001c02684e909ca138c5e78437086a3e3c5f6804d09ca138c500846509ce2f748898b37176213a45e7897b1506144c5f78621182e195a014c433009a119408a80290b7e10f419d4029809a07dc23284e909ca139c5388bc516f2444c01482e5166500a627484e5009a07dc5bc80070dbe06a47c7843d0b2e477c5e84007822a013430b84e503521b5c2718465000e00a488985e7036a10a4a5c848b091a1bbc0e184cb166e2fbc5418659094e2ec20dac04d08ca001c08a80290bce13a42718bd722262cd40638b9f088206d413a8b7a836b13a42718a7305ca1b7c0d481b50ece0f7446445e789d213940fb833d085216fc5e88b79087e2e744fb85e70a0a06f4538925120f62f4a2f3c6df09d213940db872317a61b5453845bf8e4e1b9c2f3433d89163494246402980520cee0fb80c70dbe13a427281a9036a06dc2738433087e2f145e489f517362ddc9858b57067a46845668a6f0676478c1ee8d32867b139c27484e5178a4c2c5ab86df0dca1c743918c7d179a2f2c566833d115900a627284e709c63ba41fe8bdc800f001c328843d07fa3ba2003c43d001e013423284e909ca138c21a8bcf0d26001c29785bf0a9a194a003c4e309d210d4026846509ca2f3c9858b59080a1a4c8898b35173e09e44fc800f0b9e103415c80c70c02448c3e7878921fe001c37d8a730052015c39e8c18800f013427484e30c5218ac5ec800717b5194627484e509ce138c5ee8439178918060638dbd1a4637346ef810123822a1a2c1c04d09ca139c232930b22262e9a15cc04d197e435427484e509ce138c232930b22262f742198bc4818f05fc06382b9009a119c205841508c219442c186008ca313942718da1195652346cc4601998236a462b8dd685730ae46ba85f1009a14bc45f8cd10aee013433582171a550ae6063817f057235e46b583e3185e35bc1eb8d5f008610346b18c572712328a2f3c6e50bc50ae66b780c702fe013427284e709c6179c39a881d09b605d40be8ca308ca359c6b5844d07c603d415c45e7818e05fc27487ef26b2358c10d8cd11ad63c841eb8d5e8b0713a49ac90f710721fcc3a786df035206dc36b936124c644b2203c43317350fee0b381f10331031e1238407194605fc0638d6f02fa0fea063c24709d2139406381f10332059c26cc4331739031e1238c7309d213940db86d709c62ec45cf8167018e066453389ed03de07d45b74407848e013427484e509ce138c29b84d90816160c5d88b9f17522574a598167080e)) (q (ReplayFast.packedGroup 6 0x3132024c54f0092480c025852f09c1012e882854f0092084c16486872716138c09590c7250a07ec0e19203026609841348c37131a431c7eb826d04e209341ef804b09ca4ba42bb44e5832a0d8c3728eb70089012e61b83a10f9e1e240ba811b00d6012c6f08e351db630cc75e44e38a9e0124901853109c309c42b944db831e064c0ea44d984821652267c1e509361c3c2808825100e46e43b1863124020f6c6b644cba2de1c0203ecda700f90c7638c831c895744c451a8cf7151512365408495151d122e13c85e8827b38ec09e8e4288fb0ac40fe821a88b72f5c8e28b14889b0a3c309829288970b1c19188dc88733cfc70f44079bfe089477a43fb855a0abc69c43f58d2214021f9c2ab19910a5614a8d2687a706bc355858487734a1c3549282876f123c245813126d90e660f48880863f08dc13e415b82b643fa054c17d0151086e10d91c91cb9086e822828d006e04ec825846d082e3b6c0be868710ee0c7c0d0830f06aa3eec50d83d92066102c7c19039083a2182075c225209d00de1cc83b91e4e00dc1e9821b076e03ac10c88fb1dfa52a412943d387723c9c2f88fc708f90ee61db8f251e560fcc2e785eb0be23cbc79683d307424d6c3e7857f0f123c342cf824107710fce1db8399044a08647968efd01d622fc297828c876f00dc2f883b6806f3cb48e48036876f14c41db43b98d5e3c8a10dc21b1e5a105c1dc852f08e50ee62f883b7917e3bf410c8399a392381a10dc21b1dfa089432a8e0686871af416340eb868609041268f0d01d63cba1a1c0511faa14bc10c88bf1df903ae69c8f250d0e09fc14691230faa1f3c3a78789034a1aa4075824b1d510cee0458dec857b080c42d86dd05790c962a68701180e45ba18cc1fd1ea50c4e319817a860f04940f0805710090b961d69466859b01548ff42b99d220f7474c428b84823df2144c47b0131091e205843082db46a4439409181aa08ac0484077886e01da086ca6114ce29a44c58a5080ef09e41379006808b11a43068ad6800f02b420b80070e4217c413b816d0c8619bc02291c9021901160b6864304ee092c12185e50be202b421e840f082e01dc022416d848617c42078417049e1c840b6853910dd05b613b85f1015a105c003816d0de6043631388a7021905b62f8840f0e4209dc1278303048d01de39082c7049e09e4007820b03f201dc28785c30a7101de00784ed0b0223da022c279086a093c1388045013a02ac056843d0e42003c0128077049609dc10682c5057e07e40b684e1139e353203bc24f081e1c841234045808a01da123c24704e2034a123c62926ea090c7c640d38ce22504013c6431901001e29f8007086a009a003c007086a034c31382770ada02b4086cee304963e1a069c66b1ad23f52003c435000e009e2f88c6a800f09c420b8435087a09e4013856d1faa19ac31385e50cc61c8406987b712fe02ac056800703f24dac19440d384f2009c1238fd4800f009c00780d3081e092c9e0824b04860c0c086846b000e2d52086c8eb08ca244475b92f728b2037a069c00f078a0f04056809d03f2344c01280d302190a1e4a78eeb07b237ea123c277060508fe2aa83c508ae0092118cf131c41087ea3f828b169902a60548745266507fe46c8c15140e134c50541fd85520c920dbce7507a239fa0dad1510f5e4aac07b41ab83d21c3c02a84a505fe4e5c9668d590dc206c40d592be83231fa40d2410b80360a2411f40e58d861aec64b81b70216022c16682c303fa182c6ea86bf0d8606440da827923b6154496c80e50e5906461ab8cbf1309042e35f860b0d7607fc1ab86f7052a0054085819105aa0e044c141ff83fe0c4a0fed11306ae21da0dbc357265906d60fe860b06ae0a440db808b059606d41ae82411ed507f60da8061088106de29b860b06ae0a540da81ff072e189c1438291002a042c22081f7061a1bdca1582d4836b182c1ab853703fe07f4045829103fe09042058b28835314bc3808572832317ec8a4418d8596155c109801508b500ce186836080470954011828680030004019417f800225620bdc00121f50406000931681eb000439d40ef80021b8a063c00110650266000882e81171afc35d82c6807f00fc8d3404d92823612025d04b05463f6201dc435157d00de1128e068053506c2948ee2800f026454e40018002001c2a6804d0a5e15cc2f88007800e00a41128dc8800f00a46208007000300a40008d86800f14fc00340298052012c0268037189614bc01d8c250be222fc10b8c12807700dc014804b009a18746254029809600a401d84e709c60f74543808b0fa204ec09e880b184a12a432790f3055a30aa045c03b09ce138c1ee8809150d012e003853f000200dc8e48c34806f00a401d83df027600da01dc001000e00ec20b8d5e807706a4003803b0a7e30ba01dc1a9009a012c6ba803b0cd60884695403b809a17c401d404b805204ec0d484e907c6022c0258d6308522982045c0290276139c27194910fdd012e1f981b71af100a60038029018e091c014c04d0052119400380ed0096303c1ef80ef09ca139c2718ba901162ec2077c04b181e0f7c27484e7080e012c60783df005213a427284331ae5022e2298028809700046538027000d00a600080070052329c10f80270052139c2718c0f00960f7c65e87cd11c212a2025c029181e) (ReplayFast.packedGroup 6 0x13ac28d84cb029e1184498807c8a37198430e930889d702fc13e80a5083609ac05f827d014a4d3c129426b817e09f4078809723221984333861d0a5e24642b981a91e5215343468da703f6138c13588cb07b2119c272901684d710fc05284e309d6519ca5c81c3037a11940cc8ee308c209aa275c48d01b20d1ca19432f913a227c556832f0ece4f4204bc0970cc2187429788bf05aa04ac0de872b2392199c0d48919017e130c498844b222a0e2c13e852f0ae606a4346861d0716153421f92ad04d63b8c4768f7684d7240c48381572039025e330861d0a5e22fc16a812b025e06f439586670352246486e80bf1262112c193838b04fa105404b40bf8a5e246445f826f017e234c14584ea817f14bc13788bf123202fc119868704d613ae0df8c5c817f187429788bf12621874136852f0cce22fc3308629261218748e481fb04da14bc2b9854d04de22fc265804b234202fca19447589c640647e990150842405a20cc5c30b163e3a04bc09704a50c462db8310874b02dc2db914d23f50c4638685da8493313471441fb874a39341888def1cae07ec72d840d049239441d0824d0faa392c3a7858883f70e94188859703f6106a1d2c40b1cae0e9472843118832103c72d8e571ca2092c1218e4b1c520ab43578311110600dc6c48e3a8813090c71443a588ce105c01b8def0152118472942498492232a0fdc52f081607ec465854d1faa15ca0fdc5f11c9a0e843e587d70a5e22fc70c84b1123235dc2b984eb0a9a138c7278593074a4d247298475083a119425f8409003602ea054c0fb015104460fd87dd06ba0c3430992030a3601ec29881108c2714c429685110a9e146c13885770c261fac0fd827104d2343c34585770e32177c298843318b201123f5c7dd03f60d7418147e99f760a8c7d141fb9bb61c640fd87d88fbb14b436647db80ca15523eccc010ce6228c2b891a48f9b02d493b477582460af21a9ca7706a62b048ca461989ae2354359861919a51d9e0f284a3272d1d2636886db0bb51cf604583628e7709f41c082528e6b30444a5472781b22134246c857091a235c48e463f95e650345814251a1823a741ed90a281b7014c06d404d8e320134a0f94210c7e0944339404d849a013238dc5af0c4e44ea2d3c6270b4d1a1e1198f7c8b93159443545c59e7e43648fc8d292225151e3928546883f1c941fb43e187c22d1472243e187aa0f847fe43d38a62107c1e98572883f14c40ec8ddb0ae619944ae8bb920d6102c2ae854d083e11044f680cb0d9e015400d8113160602f442e8b2a883f0b6413a843716de261c5cf43d3882a105c1e982d9088607642e2896709ae4ad4410880d277e107c1c08b6c883f1534205855d02d6114c0658275086e03645b88b69272e42a420f90988b8b105420b83d3066e1534221840b17821bfc5e184ef0cf635545db816b08a6032c42b827520010f4e2308463088635f4706813b1a720f4c5de8bc10dfe215c5e1845309de2edc33d8d548a2b07bc34342078b8a30042e485c2818b16bc1ae89ce81870d14178401383da071406180c5056900260048013040e1452387c26d16111bfe37f89f304ea1c3c5de46ff977a1bfc387c82d16e91bfe5de827703562f0237dc269267d1bb626d807a82e709e457a403582e600d2372c223044237ea343c0ad231519e615f88fd118d0a6e34382ab0535151e29386768023151c34686790b820042371cf3317851b86126824106c6388c68a830f1b4513b627680648dbf2d2c5b38b9887730ee46d546d787f2424485746d5815e06b443c826a8d871be449046bf91820a9c45946bd83d607a44f146bb8852106a352c1e90d49196617c86588d730fcc7eb46938d2a24b20d5c56303550c1e24e8306831b1b9c0c646918e1a3d9a141c1c3050519c631f8748803b002c00e431d8c4e0c722f0c0e504e50bf60f182fc88af17842a440218042115a006c00d0dfd19660f18c308ca707a43ba465187e630da314c2d91f290a1e14389608597247c165844a853734e4020829b0d0d184e527847325b601ec20d91491e4209bc7b7804b15ad18361f988888a4b1344292460183de1c7c136939082ff185c383855d02fe18bc33741698b72078c24988c90f8a0f5c447413d827600da09cc1692799007e09e81390276007a09cc139027917ee0f381e114b517d626484c703864aba2f7c9d50e5516362c6859109dd179e2ea821f843e0a8c9f345a99e421bb2042c4370109161619b80df0b0708cc12945818be235da2b8c71911260b1a065c00f019611022b7c621072e13aa2aad2d909c5154606a822b011d14fe25186c5220d14a63858875121d0c6e341828106820c6a287c05500b22392154c1af05524fba065c0cb048d027e0b5809e86871ae41a141c785b233cc2878cf304420b64676853f0aa20a6471e81c70a5115461558e6e8a7f0b642f88cec8a73119473245298a9e14bc05c860b00be15c42758695197e144a0e3c54f0a5e02e4305805f05b21bdc011858d18063d14004923f04a6071c289c2a9035d143e26f8cec88430f44210450991624c2c48344ed8d0a369a274d3c512362ae2273c6e70dde1bdc96388dc809b189c02644e5855a00da271c01f23923952270c7230e35007e00f84e1208201442f888bf1eed13862ae80510e590b262338036809717bc22040018002))) (q (q (ReplayFast.packedGroup 6 0x9bc21b837f0f7a1f0c8a8884b062a0c2c516431584f20c5451b8d0b145d0c5613c924b0b9229d2152c4e30aaa0cc477289670919086e1378314803f118c230932f043600dc152801e862b01cc271807d0932128c252871703d608a420a843704f20dfc3e287bd0f8620a48a8884b06162c145838aff28b6176c77286410aba2c248bc92f50bc62c02185c43704f2492c5d08b2728b6080c12d4215894e0c2a03ec07d04de0434114807309c610dc21f808f094e08540b9830b97b205a458b421584f210fc21b807309c60434137807d0452023c10a8295893a2f1c587816917c5085620a8ee51e2610fc21b80730452023c07981e301e209e41208641082e08c402d837b286617a405f8e5d1cae0edc18a407d84de01cc2718415087e03c413c8b2101b23b945c982411e26388403e88de833b2fcc01b410d845201cc2718437087e29cc533826f087e09e45458a59146a492c3cc91510ff2211490883d708b9023e13c8a6716de2c0c5dc8b9f2582124a039c9490756102c20b8073011e09e483580f10c86437421b8f83017e033c13785310a9606f42ae8275087e0ed4120880f033a0cbc679408f81e201cc33a84670c8610fc21b8e4916ca45e413a84170816105407380f308c2131c0478c73021a019c7b4410d81e232a2047c4510cea104c0ea860b124a0a52039c27500c9019e198848d143e241c26b84d5093a2f7202ec05d05b210540788279021a017420a80f100ce088474f40678446017620a8437087e03c413c805d0c9e15dc033827506163e7415f8c431aa209e402e864f0aee105485e405d80ce09d402e841501e215047ce8073270a391a039c415082e019c2a0856901e23e7402e840b01aa089486190b100e60ee40ba808f0e8a43d4157907d04823f4441d9175054609541878215201d0ee620a8541044a0174861806701e23e7413a826f12ca0abc158907d1e962f541dc830c8ad308947794541882e1054078827920d615046fe82191d71150602e80670a86105407885411d46039c07985690b0f0ac47084569805e12122a0c0670a8609e483584150a8208647cd454384f2226c0e789090cca41ac13a84170816150c0f6827500262284181454398e6434c0178241198a0c0a1dbc417076e519c23181c30331150620a805d04f241ac41a806704ea10fc9cf84170a6209e42b9889b20d617b403b805d08161054078830301ce03cc137832925ee150412083ab198915063669283062b06043568aa315962b942e48abc80cf1054078827900ce4134086d06b1c45019e0788415044a396a02ec417082a03c406a846700ba396c76c9049006e05f405f904d0e7e138a02ec417082a03c413c806700ba3bcc1128dfc80bb09e40338543082e119c078843f04ea102c20a843701aa3e742b68587021a3a7c02e8e8b1d0601cc1eb8541055a023c73687450e8e19fc12090f50e5e32b471b856901b220eca0c8314821b10dc20a80f11f3a15b421f82790276089485283d90219161e8068f4a8a8710540788e95044a42f228dd02517d63db2275c26f0461137e3d98643017e4c1a200c48d2262134453284991d7d0ee601781050702119c2a18d7103290e6620e8d60852f0afc1c38389052d0cb61c08044864b01c439b8cb084f720b4534421da762297a0f9ce4d22b2137c7f3419b8dca3b5a08dc2331585033e38c87d8808b02fc022828d0602011405f821d04f6011405f8e8e8173390471e82a31cdd01162f880b9008a02fc56086cd0e4a033c28a85d9099615ca067c045043a02fc52783bd1582106c18084690342472403d8dc504ea07dc56086cd088207cc0cd40b9808a02fc10e8a4f077a0c0423481a103ee2b0436691c9017214342888275088207cc56b8f51019e106c21484010236066e0cd8aa7120d07ce56085d907fa4b6c20d4045817e0874392916b03e60e2c44281bb0be211044518c0123e6011210ec2770bd2087439282750a62105c20a840b08ae15cc1298701017e35dc0fb84410862435c1938e8e84d70fec11ac1af056236aa10ec235082e087211ac7250a6202e413b80bf1aee0fda10ec1f723922b04335830104a6118c2c6807f04ee09b41c388f10bd24644a5c90470d9a0cc4246834b077106760cf811d033906a611a88f8817f376c2f8808a812f29b4532852914a1022e30e8097011606a48b58325017e087413540bf817e08761798324817f47241928097017e0b7452140bf811609d404b8325017e0b744c940bf8aba02fc10e8097064a0cb416e8a28865b16e405a8398843b02fc04b9191043a18747bb421d817e025c045861d04ea06a48b583250882199c1c581bf232214bc48c85730a9a10c4205821d1e690c9630e84e30cce022c0d4838b037a45ac05f879f012e4644330852f0ae625bc19893090c3a138c8e4848d069650ca0d4c08b069e0e0c126824b06ba09d4333852f035109ae16e8a40835324642b984cb18ba0c941fe81c5065a106a045c52f0ae601f43308919011602fc120824b04fa03c406a8097232218746d381a906aa1b841bd41a98c3a03c40fd866709960d8c0ba8dc108ce34541bd8c4d22b101f605f827d012e1984333861d0a5e09ac21f89190ae606a40e7854d0cf601f42cb83430b0e053c9cf8617259e369c06f872709c501f629780bf012e09f413585730a9a199c07891910c3a) (ReplayFast.packedGroup 6 0x9bc3a2874f040233ac10583791082170c3e1857b1096018c112859b1a7611741164063891a1a9c1bc87c10f0a1ef41b282270b3615942e8855f08023afc4af80630c6a1e020b4c41710c610fc006807303da058400f805d082a11b42a1845f0c2212343548d3905421852086c08b001a01f420b801300e6007c1d5827500ba102c20a843f01aa119c23183030a86184424686af0d5202446a1810d20e1024626d82411989022e00682750116118c369408b803e190421b815100fa0ea41d584170816105463980a3033e494424883c508c2122c02f818f1ae2136203ec073003e003413a840b087e01f423384610c4e022c369833100ce06040be85dd1225022e00f807d0c421184006827500e6185c1d482d9081610dc21f82790116024406c833106ca1c2c1a4908d12ce1ef43df8859121e1acc36c867b0db6365c263806300462f3c5418bed02d22c42048c2750da5022e03e800d0c3a085203ec073003e0eac0068415087e063c03e808b0cda02440b9848d063a039c0798411036905ce0b9800c8123003400f848b031e01cc13a814b0d36003413a843f273e0eac16c80d906620d244b380e701e606d421f827501b215741d582d9086e03c413c826f09560a541e9408b803e063c03e800d01e201cc13a82d900ba102c21f81eb0886085404580d9066206743c68241045602443a290f707f23a2411290ae842b007c20a861100e610fc246808b801a007c1d58417081610dc0788e1f01e615b404541eb875611b407380f30909067606c83310692331a0c7c077247101f60068073003e0eac02e843f01ce03cc03e84ef0cda063c198817d033a06d6242846c833b118c2088d390d161aa4246418f801a01f40b9c48b04ea052e656830280fb10fc20a840b00ba007c03980f104f218446b8807d0c82178c4838a1f0cfa052c24784630aca016c7f1414b801a09d409983028117519c7708261050501f61988067091a05f426386a908c634e2039c0f301ce003400f807300ee0eac2a1866d090a0ca400680730c3a242a039c07d001a09d402e840b01e203541818d31057e022c6888073021a3bdc746407380e642aa086c57d07e24d82045c46308c2242a03ec41701e237dc1128eee80e70894743401fa702003613a807309c6102c20a8437087e09e40068f831c924ef406c8ee5091a007c03e8967094612641988b9b17561dec4c58ebf0aba45e48fe407d887e01cc2718437001a392406c801f03c610541d483ab0a46105c205827901162ee45cf807d282213c413787bd040233d4581408b803e01cc2718437001a392421f80d904f212745e38be302d209bc587401f887e01cc2718437001a392406c84151f064ef4772848d0e160ea41d5852300ba105c205827901aa007c5398a8b14ce29ec2cc83af021a3b3c8178fb1184e13c413789330d5e1a8413f8201146a0de40da87bc803f10fc03984e3086e003472480d9082a3e0c9de8ee5091a1c2c1b2805d04f209bc3bd91330d421f143de87c30ff2212c00f8a6914c2298c516945b0512484200fc279092a29bc6858a7c801b003403984e3087e2c8410d80d8801b003421b843f003e29cc533808b151a052c1378a34829710fc13c8a8b04aa030464f93fa811710fc006827915161c5421b8a730b6e299c520836500e6017420a8ee504362a3c53d83af0c7609bc51a92110ff61fdc3e380ef0d464e4a00fc00d00e6138c21f8279003e1274045817304362f8a045c07309c6007c253849d031e078c006808b00ba105c2058415087e03c4a0887c50f7a1fe40b4819d03d616dc0a58ee5043612320f5c07309c610dc21f826f0429067621f826f15d1063e0068437087e2f6410d8bc682971c541b284e302d2052c04c86370c72063c354819d1a5e39441ec8422833b3eec233917a831f3b5481b8fb70726467a0a5c6a10d0240dc69b8fb6803f078c1b2800d00e6102c20a8437087e09e45dc8b9f16561c542db801f1dca086c5de8ba90c7624e4031c10101322d3c34085dd1761007e006843f04f22ee421b8b9f0b6e078c4388bba801b022c03984e3082e102c20a843f01e206740f584a509460eac1d482a525b222ec1858b2f001a018c5e182ef25ae259c1b981ed255a1b0c0ea862d003e2d4c0a5818f08d90a9621f841500e6138c0ce81eb0946102c0788ee50436123415281ed255a4c5400f8eff080107ae0ce808b082a07ac772830b8d3601cc271805d082e102c20a843f25b222ec1d583a9001a0d8408f8373068a00dc88f84d302fa3b444368ebc83d7067403984e3086e10fc185821b02e607ac530848114d507ae21f817303d6128454a896706e607b4956826f0dbe28e42b28cf6861701cc271819d0e2e07ac02e8415086e10fc13c848d054a07b4956826f08b2447c350830b092a28c42e48a7c861709e45348a3f14c6292ca2d92a28437022c20b840b086e09e41d583a9043614745028c871c2d0676045807309c6105c2058415087e03c413c8b2101b2067445b83ab0437018c770925108c217a433a419d8c82138c251893507563b940319251257a118c761819c811701cc2718415087e01f410d8b210616128c7728b7504f210fc03984e301b22c8420a80f101150c2e21f807309c60364590841501e209e47728a5f011709bc12088df011608c210dc07d045201cc0f587170436)) (q (ReplayFast.packedGroup 6 0x53419b843f273e004c05f861704de003407894a7114e241c04b808100ee3c4c94684908103004c05f80f11a2101de06c848d1e820cc2033c013017e03b4039827500c600340788067038601dc06f892500fa529c4538ee280fb388418683030cc60b5a03bc077002602fc1024077802602fc078806704de09d4031827904ba33b41868303155619a40408553086e1732033c013017e09bc07980e700e609d400680f103aa019ca538283114e3b8c676406781e6039c0ea8013017e09bc13a80f100ce04cc181823080cf004c05f826f00e609d421f80f104f23e1c01c88ed1dc5004e03180f100ce022c0098f9c80cf09d40438303002603c41868dcf0e0601dc03e811504de03cc0738073001a10fca5393850506229c65681d5029a023426d836300ce3adc483808f16de2ef47a08ac4811f1484570408d81e6039c13780870506075413a8303294e32b4078800d0026229c03e938500c601dc0768073087e0974114808d00f63b8c8a48517208e16f421b80d91d6e1004047408d8df24d3c20d408b8116004c698408b80c603c413a8087061a0c0c32180131ae201f413780f301ce03b4039800d087e03543c88091091a022c7c382410d6e01c405181c3058206540ba808d1c3e1d3c35487d51df6113c1d040a383aa136c64d82d6812322440998d2d124a0752045c0d9068e1232043c275002601dc137843f01e2021a03bc2d90cea0192009c26f04ea09e42bb808b00260b646d386290c8629e2009c08b04de09d400680f10026224418184e300ee020e61b83df131901de13a80f104de022c0098891060603cc13c85771592073c00680ed01aa1d7c8638c37048203340388d148027022c13c857701e2003403e855d022a09bc073807304ea10fc03b84e30606199432f821f0c7e41848239001200a1c1c89f885100261f1c26d939302423b7203bc08b001a03c403b8437295a175203bc43f04ea0364039848d0e16022c03b8279039e15dc03e855d04de03cc07380ed00c60034078941906fe1f0c425809112ce0cc4234841b15ae10dc25f811d01063c5c20284ef0e0a345466f8c4d06f502465dc845d1605022e13c81cf0aee01f413780f301ce03b413a8063001a10fc07880d516463244321892503aa2bb40908133058226e433987030116138c46580d906ca50641bf8cdf06f61ef493e806f00da03d2045c0f300fa03b40318279039e039c648892516460754099826f15da09d421f80f119c23352043c6750462155203ec00d08e501ce039807d270101ce137807d00e609d403280f1017e08c421f855480fb189c039c27500fa01cc032407d84ea10fc078827913f601f418685550aee13aa039c07300fb018c38c800d086e029448b812708e501ce89d806380c614b41228ac101e209e425881cf117e09d403984ed0c52070c0de81cb192202fc12688a3066501ce13c806311f601cc078800d1582232a039c06304ea09e429688bf048a003407880d501da093456094331a2a0dec0f980710b5e1e740ba8ee280c7093413a8ac1001a03c471094a700c61afc0ab4063958203c471094a7049a33b413780f301ce09d4122800d116616bc0148ee3283634fc37c405d9c9a09246f7401f9202021a009d39f1ff6213c42888290f8e46ac8f78b6e801b003c20b80f104f2004c02e8df9001a41ac10c8eb4801b004c078841700ba37e40318073003e003413a82d9082a10fc3088ef107c6019c09d8ead08ce118c0f5406794da286c528896714cd0176031801300e6007c1d483ab001a09d420b840b087e03c402e861d08c2189c1818791222605bc033405d80fa018c0098073003e017420b8415086e10fc078846d012218440458453120e1e442b68286812301f4006846d003e004c03982750916052c1d480f104f215cc835827500ba105c20a843f11561aa4246831d11d60c0a03ec063002601cc00f83ab001a09d402e8417082a10fc078827908ce118c03e906b0cca2f5409380bd060501f6308808b1e621e42031c01300e6007c006827500ba105c20a843f01e2018c03e846708c60c0c2a191130c22022a03ec063001a03c40098073003e0ea41d5805d082e102c20a8437087e26ac639819f02c601f40c785430c2235c4051808b891a1aa4203407d882e067c19b89ab029a218c639806301e207b40098073003e003413a82d900ba10dc21f861d0cd2189c66783c901b21234143826f0d4e100475f8b9f160650641bc8a67024a4f5a031c00d002603c420b85431e71004e039801f0756003413a84170816105421f80f100fa004c031808b08c60c0c2a191130c22024406c848d068e331a045c06300fa01cc00f800d04ea0b6420b843f18e6218c0cf8197066e022c30b861d0cd2189c66780d9091a1dec482408b882e01f40cf89ab02c60534006819710c631cc031801303da05d4039801f07520eac2058415086e063c23685430c2235c404580a382a21904248823f09b2017a045c443066e09d416c805d081610dc21f80f104f20364208848d0ef6387c3818905040209041bc869d045615443e287bd0e8a1d2c3f2915104de43dc40e84bb08b62ec42b286d680c7105c03e810d033e0cdc00680f1032e218c1d580a318e610fc13a8073011603640f6816102ea007c16c805d081610dc0b4861d0cd2189c53f8241079212342a893c90d4e) (q (ReplayFast.packedGroup 6 0x21416c808703ba10f44f68a67158a015406387570f860d141bb40118bd60cdc0088aa8810f00ec2f9800d13da299c02a808505b20dd418685a7177a03047a340858076021438880870be600344f68a6703ea030605a80c0818f21fc21a8b9e810f0dd4042864f05f600ec00681dd1b6e1f143ac843d13da299c02a88150181021601d8085087a2eea042c0850e4252da042c3750c860bec326843d0aa900ee01d80850be2060a042c085281a13cc1ba92d9086a0332042c37505b201d617d85f11e3500ee0068717015213cc1ba803b05f61deca0684d125b210d49488b9d13d6143c479403b86ea055c006871701521dec268803b14ca27ac02a843511e62e7201dc00d001e5034321871701521dec26880070e4200ec27985eb0b9e10d403a8579010e02dc06381f524da10ec33780850b8628b42e0820912e63ca463b855a8077003438b80a9241226bc2e38a1b05f223cc01d40a9815227ca066c30d1c91031e06a800f11e61dec4b3850f0102171a060c271160502a621a8a6d03ea02dc5d240a197861bfc536409183c22942042d133281a1f1404387f9246a0fb48fe841b1dfe11846b8407580d209e40078085010227aa037c0bf10d101a60548ac700ea030403781bb00d20d2c5e08a77048a4632037c075018202a4563835317820d2c034ca69014201a403780a9288201d4048827513dd0306050806900de02a4563807517722ecc5a8833f018209fc1408b2d02be2efc47f8a68818301a403780a9158e2d4419f8bb3177244ac3da8773073a29a2050c0a9158e01d40378bb906ba0d3c0508bc0815301d40f7806f177201a45d9835b255a09d45348b5113de18045e084d1068202468e580551cd101d60378bb900d22ecc03a8bc109a239f45b8407580de2ee45b8806900662b1ca208345226100ce38d803280df02440378bbf03ee2dc453481e305f636dc3e2875900ea21fc2198ba080eb0154534406fa60201a45d981f714d22dc40548bc100ea01bc5d040a983ee003c313843300c2033c5278ac10d9a325c61486f518b20c0a034c06901522f02034c0c100d216bc07440c180d216fc5d5800f066e02a45e0923d0d1601840608c970c4e2b046008570818329a40928b71177e0bec9ca849f1b8e0bf43d686170f8204549758470815302440548b710e1601a42198ba1016e07d453440a983ee01a604880d5088201a45e08bb91e1247c456380a18eda2d42034c0a116e20d744158ac70e3e1a2c8b4881f0d922b045df9195037629a4034811705ee119401b40a1814202a41a38bc08153028419b8bb90d16207c13d8bbe81432ee4a0380a101522f041fe936908a62eac24c8a68815302840488bb903d21c5c1be87c510524ad47848ac68143024406a8440812300344f74075958e076426a81550e160d2466c800d0f8a27bc3ac80b7124621fc09a879a80df078c385869b06ea21541be87c5158e20a495a8433177101b61128005a0f200140d791c91f0e01b47e094a900ea01bc83f407581224164050901f158241f48e48f8700da3f04a5488c107421f3c3c48261001a005c15185cf1fd20a5c13e406fa0be024482c80a1203e03fc83a8fe908421194837406da39200140d780750142407c560907d012241647c38e6b071e01c41d3907f01fe4f047f483a1019a44a406d87ca800b01d404890590112355c4d891230faa1d843a78d4122160014037806d0232078402a80e10ea241d409b80f4812301d404480a1203e2b0483e91c920f202440cf8a49015241fc36686a91f0a3f04565907519c652a47c340a980ea41e42059067012206bc054846120dd02468e4809080eb3b7c2078075082e416203ac24320f23f04050901f158241f48338d5722461f2c3e790f70f124d2c99a84b5096643d403a857d25be4404117883b0b6e1a9c06090e702f6213c42287f922a21ebc908825f25f617f40e440a59e422302050d1c919e1025e0c89122812333b4560907d1f0e119c231907520fe41bc7988cc70d9a1aa48fc8ce320be11dc5d7408f80ca369c8bc88da811b07a493d887e811714dc2f0408792aa29845cf84a5111a02045d1408593d22662040c167188e4a6c0de921a80fb02d41388af280ef0aa415384e480e7152491c406b88fa00da005c01b001606a2033c633018d018e10b8e24803b0d8c92a400d81e6039c076827500ce01ac0b381d5001a0c0c097814f04820074009c00f056900360338175002602fc0768063001a03c406a841b01421cb471085a90bed01ae0358013017e00340788073114e529c710407380d6019c0ba8013017e03b413a800d01e203540ab85f680d7019c07992ad01e2003400980bf01e609d4186866900e6019c21b806301da039c137830300ee02441e488a7283609e44a98c8b087e3e3c637806b001e198c20c853b098a02140ba80d50f221adc01c8f9d012a1e742bf918701b21d1471682850802257c3c0407784ea0c0c033826f01e6039c0068eaf1a5a285a033c013017e09bc07980e700e609d421f80f100ce01dc03e83630482020434b8eb70d8e0dbc9e682c11c4102064838ca90506387a03ec27500e6019c1b1830f01e203b40068241002602fc03180d5114e22d4a5386b71b463e7203bc06300ce09d40398363002602fc07980e701da03c40ea892500fa09d4039806706c603cc07381d502e2) (ReplayFast.packedGroup 6 0x4ac377860722f2003a01fcac1007e472405f8533021e1c943168ded04da191c1078e2080332b04087803f03ee091400c91c9017e12e41c581bb0256107420684cd0342229c21588e9058e0f34320801500f602ea0d0c8b1120e41947df8a9720ad04ae01f85eb03ee085a01fc5af0a6617ac01f812b0c5a37b43048f15082a07042198317078e2b040d08a451b2507062f5812b082a14cc3168f150c1200fc39491c9042e23a421588a70343510c0e6412b817e17ac10d812b0bd6091401f839682572b0431291790e4619c43028274807f043c56083b10a6617ac2d282ef059e47e40e181bd039604ac0d085190c1207048db8379082a02ec01f88a705f607360878ac1048a09340148474838317ac56092f3017e189419941a18a66043c56085a5076e0bba087c27303420a04149828f279a146408781c1143a084c03d846c8383043c13982810526073428c81c0839b09cc14093cd15820a4c28885eb021e22fc33a8291021e09cc14082930c1e144428c828f034217ac322848f267e1bec0e181cd04c225d43608728852329142aa4281821e005413982130a2e51f410681a10522041c2f58233072e2b0423684e11845043e1228ac12392388413985eb158215dc0e7824d017e228c087427384e62b041ce87b3077248ec2d18281074606f461182d4877309cc560839d0f66214c1d143b78bd6082413a43b588d22f5423643a39582105420684331c923d721cecac109be17e2139c2730bd62b042d6839d117e152c88881c3037a072c4dc85f918020cca1cec273158219d41ce85ad0b4a472456085c5277a1cb21cecac10733472471042738bd62b0429980bf0c1616bc122827322f2189446d87b704ea08248888b5f008e086a104c20904350e5e10b83971ef90d661ac92f0872f10343bc409f9b62027a1c9c6070d2a017a148c28f052200549b3437b94da01540c742d18b6e4d0a054c269043500c637482d0801f003c018400d801a02a2040c00f01010de60078e14840f003c1034373801e151a1b7c00f083d0d9e006873a86a7003435e4343801e15ba065c00d01950cd600783f6863f003418f404b801a012a0ffc00d03fd029e00780a686670034457403f801a00fa198c00d1a2d0b4600782d0860b003418241dd801a0772197c00f1da5035e00780d6862b003429540bd801e02f2185c00f11250bf60068d0685f300347cf42e1801a0b8217bc00d1ec90bbe0078f7a856b003c66542a9801a230a0efc00d03bd0a960078334852b00348144289801a468a142c00f1a250a0600785aa84fb003c5f04185801e061213dc00d123509e600688cc84eb003c32b426f801e170a12fc00f0ad50976007853c849300341b3423f801e149a117c00d27d908ae0068ace843f003c2ff421b801a09f210bc00d088107e600681f8842b00344d14205801a26f20fac00d112d0096007802483e700344e941ed801a265202fc00f00bd07ae00689c283c700344d441d5801a26ea0e4c00d1395071e00689be836b00344e241a9801a266a0cec00d13b1065e00689a6832b00345044191801a275a0c7c00d13e5060e006899882e700344e64171801a279a0b7c00d138105a600689ec82c700344ff4161801a27820a8c00d13e1053e0068990829b00344e4414b801a26820a3c00d133904ee0068992826f00344d24135801a2842090c00d1359047600689b4823300344c74111801a26da086c00d141903fe00689d081e7003450740f1801a271a076c00d132d03a600689da81cf00344ef40db801a278a06ac00d13c9033e0068a02819b00344cf40c7801a2772036c06d002d030644892d8814b0ac481540878ce602fc33b4085917e02fc08840639c4202fc7bc80631cb901be0378c8e806314cc95d83970685005e00b8e5f006210547364031802e397c0638df11cd2102c731857d0062021473786a90b3a20e423190f7185a3992042c0171cbe119c018c0c71c1a005c72f840b1cc615f46f88e6926661d143a790f7108230b429a8e6508c239ba00bc39f018e37c40608ced1f0e2b047368e69010e0214715841b2952098473080a501820e7c0638df1158239b40428e2b000a0e843e587cf0fae1e2400b935b0b3e39bc283869b194a193c6f69149041e00c415f8399106d021e0608ced158239b47c380c71be200342e780871c5652a41308e6104fa0a5c71e82a3054239bc0d78e67084214e2063c0cd01823e1c1218e2b018e06bc1508e3d082e45543a0846a818f2b04736857f0182103c73184171cd2397c9e0888b074612bc3548e6508ca39ba060c0c11bb6031c066c1c71c95031e05f8e6f008a00345608ccd0546094c71e826100fe09aa060c0bf1cde0a8c71e82b1035e00b6056802d1a9d021e04485970e6102162bf8e5f21fe4d6c41c80a5118243dc73193650ad9009e390937522f209c4013407d9aba083203ad05105463f7201dc3e11fee3fb41ed8e3e802310f400882d904ee01d2008c03b04ee294401d801104ee00344eb809116de01540428b730b4e2dd4384895b16d601f40708757104e13fc9488ec280fb003403e89d6802309dc00840859d4236d2008c00d007613a44eb8a5100aa004443f843516d1004601d8a5115622dbc00689d70eaa1d4c3ab8763229e209c95a8db516ea2dcc3218011028e0e7406c879316d900ee00683750076))))) (q (q (q (ReplayFast.packedGroup 6 0x1954021803d000e1b3431586230dd200c438f8314804f093c36680bf24621a24315925326f61c74026923d00c20c3403291c91c4233b410885a080230a74020400d80b601640a9814b248e03b2003c00d04e2009c003843d1e260042013c00d23923f0a006c2770019004613b87da801b0c34003c27700fa001c2f58253239217c4013801101be17c4130800d086a15b48e485eb01c624fa006c7210bca2594163807d001a17c4003819f08ce35c2071c07d001a47242f8806d086a037c2b6800701c61aac35788a7033e119c12840e380fa00348e480df04c21c6c21e8303057e038c5d6805b021d038e448848c81bf01f400691c90e3617c42f28721087a388406f818106061bbc085915f091a00e206fc5eb12990046008830280fb00348e481750be2001c2f5824100fa1e447ce86b70b9e056a03ec7210bca17c4120807d0532060433d830305b20cdc00691c90e3605d421a843d000e17ac2e7856d01be102c6b88287195a185c071815b1a6a3f247558e3081c70bf43938f8081bf001c2f585cf127e25e40ad883080fb17c400891c90606009a00ec3631d0900362f8801d2392387c2f280df0be201f48e48fd51b2e19ec16c86270c2e007421a843d040215b44538011001a09c410782132906038c4b5877b2795038e07c8b6e81bf17c4390866f239219d411c801da39217ac2f8861100fa179421a801d18d63f546cb80df000e17ac20d858f04e2038c202869724a9038e00385eb0342094a06fc5e51b2e19ec33182d90c2e10d4390843d066e0d8c794827101c500762f8807d114e004400385eb083610f448382711fc2100c7a78eb7003901f62f887210816037c03e81e684730a3c70f407d81be0cdc8e4829905b217c42f2843d086a102c30b86271b2e0d8c33d82710bba038c21c823900fa4e9a11cc0110cfd038e9cf897d03fe038c1bb87c50eb208e440a887f161908e6385896b1e8e23cc58584d7016a2a6a06fd1c905320b642f885e5087a102c00385eb009a01b411d86171b2e198c2338d1b1dc6037c14a846104a608e419385dd00b20eac7068285151212545698ad926322ad211dc7210be235c48e4806d009a179406f83a904750a662f891c9004f009c71041e78cde09041d481e68217302c2c8911504e2042a149c4f50c950a3e1388964812f0164749407d812e01f485041fb80b603b20c6c6c5108d06066cd830c816702cc07040078de6001a0a9c05b00b204da006cb75177a1c5c0064007800e3f5413b830c81ef316463040e3920e01640ff409787c60f5c73f407d9d320f6485b4071a392012202ec2b1006d01260248e4d00ba105472d405d8092393407b82c900ba0904071405d812e37bc714807100fa095402e880080fb38a407b80491c9a0b2407b861700c6025c6f78153264e0c3c03e4153812e37bc02ec78f21ea1d3441c805d1cad01f60248e4d0a6e07ec15682a1002e38ec2f0860b00fa06349ba87b7043503de18c8e5d012e37bc2cb80491c9a118c72b8f111ca6102c728857d293a30b204bc049082e393202ec57f0092393429a8c1d05923972024c049001e396a024c39f012e0174024818100c5025e72b824b002e1abc04b840881c70ab400b405d80ba39740fd80491c4101761588e291c9a37bc1d38071224644a402e927d0f961f3c0a990f508fe32c405a8770809339342cb8def051e03dc05f80490a9e397407182b1006e0604714829104aa480c3768252852332c41c8878e83030904157801681ef173c1008e4d05220e843e587d521ea1d3c3dc80f71c520984120821b002e0dd4157829d055a397471d8037020e29fc1878181069a1abc72b41818302395a07bccb126a64ca405a80f703b6200a148c5651cb10a3e72690311c5252a41208017051e245472b428f9c9a20fc3e988cb074106be0d788c5002d00ee14c803a85071d543a887a722a20af2139c563000907662b0870d094e0744428886528ee4d0a0e8c75b0ed207440d892b8830b0a3c560871b0c4e0c7430881d905061d0c181827307560ea483585e9030a32b447583b508da049c05e42739582189c3a18611009a1c642398c2904e602148af428f801e3b92141c5f10c4e1c6449d86748503085c20586ce809b273c56085eb009908ee46d82c7198608ec11f42758d6206d2139c735117109161a8851483cf17ac7c6409183ce02420fdc61d03f5063637b818c842706f414141d9861622a20e6d1c91d4507161a48a2080530cdc014418b83b2062a0e0cf1f131906ce31e8574834317ac3d1405780ae06ca0bdc52f068504ae0e2832e821f01640cb40678866043c391806714b9043e8d08a19021e297c38381dd01da294c4778a50821f05d491d81bd00c2019c52e864128ce189ca298473010701ec9b6406794a6019c528856114a603b41d687770fea21141884067995a28f41b48a51067a110c2db80ed016e16fc52b808303ba28640aa80670a0a06f4a33849114ba18bc2b0870d05a21ad40bd83a5108a1a04259842714be0f641ea80612111019e2df8a570e061c743918a5f14ba1a0403393be810732b451e836914a216dc2df8a5726f64c048d08a5f14ba1c0c34085610625019e2db80ed10261f943fb8777075a32b451e836900cd00fe13482ca801f2b04007810f0d1d00661f980830d71003e12685af082a2b0401f80bf0032) (ReplayFast.packedGroup 6 0x472474940cb81fa086a061c6bb042d01d61f9807480bb07f402e9050813702840b540998a1a145c2a785530aae0dcc19d405f801e106c1d483ab0196017c1e091f8810301146ed4025818602640768365004a077404d8081019a046410a83450256052c00d8723032e10cc0d485b7245a14a40b48cd88257009408c809901da0d1404d91308187085404c80ed0e2a026c01281190102033409b822f068a4c140e281970036447c0a540998132026e04080cd004a046426984d50296006c0cb40998136030c0cb809903ee052a061c68d2735026610a826d029e16e41b58081019a1a0401281df042a1c4c08c91eb1aaa20842218099018604dc39293a323a605fc8b240c38c6618c409d9113028d026e0f680250232026c0cb81f70eda052a04dc00f004a0464062835d026e1b3419f8215017e09ca040c0250136052c10a8081029e07dc07681dd05da17240c1409b842a026c0cb8081029e009408c92b5104e212c7598182810302040cb809b8036052c007868b004a04640c18c97273604dc06180ec81030854040814b086606a42db80250232060c0fb80ed0692508a040c0250232482413680ec804b0b440a5821503060bc401281970d3e0d7c38d813709421bf430b8d65063d009619782d10306052c10a884910be009409b861b09420bd432d4025909e1fe44148329034e0bc40f782d1030608540a58713001e009427c84d1019a059c040814723c206a409583fd01360662012c2f10652068c1688183029613dc24a8147025a190442287af109e1f940f78081019a463c2219113091e04ec0e181310636486c0f6802501363ac2194c2d10306052c19884a1092a04dc0a3832f109e20a497a832886630b440a58fa5104e212c197c2f103060b440a5821504da3acc0a742f185a203b417e832f05e2065a197c18305a2052c10a869f0e36313c09b42f185a2060c0a5834705e2501c8988137092a13440a3832981020332168cf7f0036065c10a80ed068e4c0409b822f27261f0c425818305a210cc0d4431f84da053a18bc42d06510a0e8bc80bf114502ce02980b2843f048c141416b82ce0c5c0cf412ba4461bc40b3920507fa486c0b5812a83330c5c0cc412b8256087c21843178992118c20d431188a6311c0e184c885bf435491c894a85532b047be831c84bb0cb46ed40618622165200dc01b0c4e48f4186801b017e336c2d78061247a189c9bd869b04ba2aa417d91c9009233b412082a907423f9a154c7cf0f120aa40d2822520990aa61128fb884bb472400d80bf0866018491e8627114e3e0c5228f9680371c74030843304ba006c2d786fd0496245a12ec06108e610cc030871d26f616bc96d8127122d063e2dc876e82f7037c17382768267384c79d408d810e159c18b408794da0bcc0c78069010e2dd428587c50eb207841bd887f174a007c2198bbc810f021c0c7806904ba007c5de84330551021e8e4837b0091007e1bd8a6d00d21c4c0c7813306b206c490e82d9011a007c39280870c860b7a099c08d003e1c9453688d70c820c7c16c82df110a19dc724813327ca01144c4817a863f47240248a6d00d2063c00f808d04bb0c0459889710e1d007e4978b7514da02348e4837b003e012211ec41b01430ff410b408d89e6028200fc31f025a01a438984f3031e078456082d90ef644cc6c592ff011a1f0404481b1016a2e943b18b09028204540be8acb18e6519c32492d70786007c239841b07fe09ba00fc3a90756017c12e802507fe08f400f431f80d21c4c16c8baf06f6256a154c2a9178505a68f1817f0f7902a6034816922ce2c0a003c0070151082600382088503001c1404085800e0212034c00700d1007e003801e80e7001c039431d800e0d9a18bc0070dc50c5600385fa8197001c0654313800e0fd2188c007063d012e003804a861f001c198430b800e41da182c0071b1d0aa600382a885df001c76541cf800e073a175c00726dd0b56003860285a7001c3ae42cf800e0baa165c00721b50b26003929e857b001c6e5421b800e086a10bc007042d0a860038728842b001c10a4299800e2932147c00715f10a1e0038a36850b001c5be4277800e2a420b1c00702c505860038160823b001c08e4271800e2aea128c0071729093e0038b8e8477001c5a44239800e29f2109c007148508460038a228417001c5c541e7800e2c6a086c007021903fe00380fe81e7001c07940f1800e03c20d0c00717d106060038aa482b7001c542410f800e2baa085c00717e1040e00388d081f3001c5fa40e3800e2ce206fc0071679035e0038a5a819f001c5c240ab800e2b8a04ec007152501e60038b9680ef001c59f4043800e2c72020c00717f500f600380ce8063001c196821a804f092c0558007007a009c007804d0d361b34374925d0c56188c05f8041061a0c24136871f14ee33f41c380d7008600c403b88dd18aa10b41824077813a02f2021c00706120c341c3826d017e090c00782971e7e084c1058cad00f2009492f804308ce229c03492d91fe60fbc2b190bd1f9e24ac8454043a5b22a2201ac0350049010604e803d06c2009c00786cd24ba090c0268041008601dc06f87410e65037e79f94bb20aa09b40fc8c5480fb00dc1568cec808711946a7811f00f6040c79882d3041a09b43ed4041801e1b3430b8062807b003c36680bf1892)) (q (ReplayFast.packedGroup 6 0x84167819100d224dc048801f1d862db4340821700ce16640678191009e01a2067c41d25e2209c3ab80b3019e328426e8cba819f05740ac9268805701a42cc800715e606441408d9f0056033c19b86ab114a119c52880551d39033e0ba806d045a0d549058b4280cf003c85c404f809e303200ec067003a025e02c804e803b019c00e8190811f0b3c03c80d515f63b14978406780420b3c04b81e9011e140441288270fc21d5c06e8089019e2ac4138856500ce0faa067c061012e008416781e90a02209c3ab80dd01120384057821b1086003c0678069050a035c2e583fd24461b14603841b05b2367c8bc40cf800e085c04b8021059e07a428088270eae086c0b380e1036202bc41288070b9648146038443075a4764241845316d5025e01082cf043600840038161032215940c882fd01b61f8a047c021059e001c13d808f02c2035443e8827109606442b287e31d660eb402581c6811f00841678843000e09ec28088270eae038405a808f00f22e0457d83fd0d9e021c1d685650fc5023e003827b00c200841678501104e1d5c07080b501ba20943f0808f012e033c2b283e5051e036e1d6804a819f028410b82cf04f6140441087af02ea2bcc2e5804b23e20c445a1889f23f21a0c36a40978112019a047c02109ae0184167800704f61404413875701c202d4421808f042e09ec28088270eae03840d880af104a201c1fe8c07075a1f8c03493970dba121c1888b6a811f16c49cc82850b960a3a033c007073e003c11e402180c2001c073824f00ce05d413d8b6f030a01645c9870711de51945bd8af70042023c1fe91f100964f4418880470482472400b408f81ce093c13d8b930e0e519457b88ef16f601642b28947171251140aa8681011e12f49df83ed0d9e0eb41f487e70fc21d6c42480b301ba175c87393590b3216d41b8873908921df2047c70711de01642b2881110261f84403875710960fa41f580b301c2439c0d891230b6a1f2c3eb8e0103a60efa010d1c9000e01840738b6f030a2e4c03381751a3a09ec127870711de2deca328af70b960164007801706c60a2c8f894450496020c21491f91e7a1a4c320802108aa017a041c281036d019e0418007049e018455c871b17261c1c0738a5903c201545b791c901b21594477946516f62bdc04782d9060632b494883ad1712019c19b835505162d1c10082270f0e1e0c3dd87590f5e0f9c06e8c4d2415019e00b8b6302ca019a047c00714b2039c8e4805515b60122041c007049e018455c871b1726039c52c8b6f05e615948e48055009207443f3885107d20fac2eb83ad073e3a4474986a90c3a4f9a033c3cf057e1a1a030c007164201840b0824f00d20944169818d01ad018600391c916420c146ed806101b6025c5b94061800e01840738b9116de076452c4061800e0b2417e91c916420c146ed8501272e209436e885f0cba0bec00e8e92800f001c00e8191009f0154528401d80b207ea003c061000e0e7c03393010866472400e8e9105720f4408c80831cfd007610d806125e606fc8e484332602019c003839f0036013c4ab88a70ada04dc00e404f819e0184391843325e606f402791c9260207740338565000e0e7c00d8581017e04c42348443295a4214076808f004a03a424e81250fbd03b65c08a5316ee1aa424e93e6809f4c040ee801b0b7e519c02783ad197203b42608b80811f23bc65c83af0e0e2e1a033c06100ce033c00d80870e0e06440488061000e0e3c047859901de13545b683a1086616fc3e58b6916d616dc43f8cb907661d443c087f50c6a479c08083ed0bba2d0a077c0cf011e006c04380cf0b3201840038707032202441c7864f09e60e8421991c91d2231143e587d116d2202c2db887f197212a43ab847b07664b9c077408f8036021c3838191012236bc2198b6880cf4c04558406180c22dcc06780db00362e643838a5d03c223bc2198b7e80c347241828ddb019e019c74984a708660182033c3051bb6033c7498a510936019c52a4061832202445b9896d16d1013e06a80c709aa0482003d2f3037a04ac3918007199e367ca3340078256472402792f30752105c205841503e206fc0de8723003604ec030846d0c42051c0038625011e0122003c66306060afc0034147803a086c0118136800f0c0c16b821b000e082407e897707261cf2030c4611ae248e4030827c8277301409d846d1222062209dc6170c3a018a095c04f2392033c0958e7725e6159470581f11a4104ae0278119817e11ca027d2f302321c8c8e4801b037a06fc095840b08ae367c6028531005e118c02787f1056a132c09bd245043504ae06791c9023206f40eb85811cea02fc73d8e730e46006c219812b026239e435480d514be2e0424e8cb905ca2e1a098cac10b5a0cd2095c191010e2da438386a91b5d046697981f10376075c8e480cf025604642338dd30ce904668e48119019d04ae08a87230036373c3d9861708ce2b0473b8e790aca3b8c23285d3010e2ac400b82db0f922db208cce770aca464c1818048819f0464105806902c210cc14280d70b7e0c1c067411982c201a402c801b00f2472418a80d702324c0413884d502aa3a4424e80cf08664bcc14281bd016e21fca3392510ea20eb422184268233035c0b091c900d201641288ddb060a1e2a076c0c716f2295c02a8cb8819b) (ReplayFast.packedGroup 6 0x2fc6ed800b1802020c14d8c05190a1a148888643039604bc9919307048e085a005c00b010647240098d9f1289004e6ed866d010614c43f88d9f0e0211b4322890d097e4e0a005c013010e01e460280832392002c00383470469002e00a8ddb00161994336808300e6112c089846c802b376c005866d00f2020c2988e8f048200c43f8870122da0c0a009cddb0016006c0188d9f0501002e6ed8083051a0a6c4518c010016021c38c83571302239a005c06900f2020c0058013011e294438a802501220a3419b837d0f8a20a43e087a7053609fc6ed801514ce4bd4205809f14c9005603784df14c628fc8c9929c8027020c8e48318801747240418c051bb63ddc3368073039e1994018800b12160e34225824b11a6375400a8113037e004c1da408f827e04f2046c1fd09c501e629880bf00f1020e6028ddb1b3e020c01882810106119c039853100f200c40058665005e4c041818bd50179020e298846700f2367c2c0821b047e4c1c140407984ba376c2c0836e80cb05ec17f82e9042501869858f4f269e17d2004c243014e1134273800880b310b49b5403b807622ca006c0eb0091001600291c90042003461f8048801b00140fb8064800b376c00285672392008400682f51cb10036006800504da008410b8389070e0c2403084a117fe4ef40608ff500b101866ed85670199016663383168043016402d8024801b00848e4800d061a0122002c061000a01e42b2804080f300846ed91c902a60c3472c4067821a04440ca82f722c500161368061001e376c10d800503de0c3c8e4815325b2005c02085651d3e18049568e991a5a1abc0334005800a010615e8276800b00142b2804104562c5c0ca8adf06d616e402c81db10ba03849318b3b0ea21b443838bf9010620340ca81db02aa12ec07a844308f2444c5f240418e26128c0208111154207a4a324041a74a16e451c40059bb601042b28004808303e405584d309ae042c3b58040800b003c002871309ee01e40889465154101e638984d309ae0234a328078811b04d4124939a800b003c1158b17032a2b7c2dc81db24c61c1c5fc835d14ee001419f8b6081071dac5f74079963e1dac589406180c2086c03585651bb647240a98e9280d7003c07c81e7021a02d402c81e901c21d5c413831309f61c7c1ae86cb0d16042c26986010155018603080f904da001c16a940c80c301e4035806104da0082035c06b04c2376c629407984da001c1a98bde80d7376c136826104ca098c2b28007026e234ca068b6106720012030c56500d609b4030406b8e2a0dfca0689870f8206545ec878500b24a3c7be406780822d040468bf9026a43e458f404f8b0e073201ac1fd00d500ae1958fe680430bb4003401f804a12640b1401d801e030a003c01d000e0364030812d00f2008403381e9009e0b3c00e8007001e086c12a80b70b96472404b808f09fe3a6c41088270f5e20343ab80e101ba06b404480830946007c5b680690ca647d422183ed24a2444c79894b9083606f4063800b075600ac01a408380ce025c003802103d2013c16784ff104e1d5c06e80892392007400780d714a215940418e991b3e030a047cec30946087203cc06100f2190494885e306060a0a03cc01d000e0362033c01d004206442518024803b0074027c18500c10076010801d009e02c40338ab7171a295c02a825680cf00841678007009e4e7c00e8bb509fa209c3ab80b100ce0254033807900420b3c003804f273e00745da84fd1042203413893bf088647dc1f680b10eda08ec413875700d2016407080b5051e1b3c79e868680cf001c033841d042d019e057808f016200841678007009e4e7c00e8bb509fa209c42587571042203441287e10166024c2eb856500b20fac89180670f9634048fb40b3875a00841678007009e4e7c00e8bb509fa209c3ab80b1016602ec3eb87cb0042001c027801d176a086c1d08281211102ee1dd88370a8a05b2057c04f004200745da90990042001c027939f0162033c167801d176a13f441087f50eee023c919880d16d22ac457993bf08863cf47be8687045221ea047c0b10042001c027939f01aa0eb406d8b870042023c02780b1059e001c9cf801d176a13f44138757104a1d8c0308a5f03f2015493c895b024a21fc05782d9196a050c5c08451022a1b3c20580ba81b702c40278021059e001c06d83ad195a297c17182cd1649036e9cf80d5803e033e02c91d8818f08cc77340b1809e048401082cf000e4e7c00e8bb509fa208440680c701aa47dc0b088271096208c8a780b7083a06442eb946f016102de003821681630a540c34095850a02dc93b80d6809f013c0038175003a008404a82ef05f24bc42b28059104a209c1ac87e10eae02c41f58d41012502560278175003a008416784f9104a209c3f08757012a082c063856500b2024c1ac83eb0162350204ac02105c2013c0ba8067015a3bb2049c05901b9019e01082cf09f2209c3ab88250fc2019c0b0807900b21a0443f80e1050a02bc0d680b50162328414783ed0b9610c41d68d4107c9019e01082cf09f2209c4258821101a159475985d7272e16dc03381f501aa02540e3819d0e8a43dc7009359096e465c221844503e603a4798868680cf15949cb85b30b6e13e4413884b0e9201641ac81ad01623284049910f1975013e0038175003a))) (q (q (ReplayFast.packedGroup 6 0x1c13c87c10f420acc30b821b057e0a2c8798dcf0e46085a01fc25f09b500360008107239200341c2834f04da0d6c65f8c8b11ba1464288830b00f637aa006c001000e00fc86a8b23254e0d5c8e481b30cea013c17680870092015c006403f807e086c0008241039e376c6458dd509be081c1aa82bb04ce07e4375403f800200fc23291130c1637548e486170436001c1208115066e09fc02388a700d21c541cc826704d21bac0eb837d0f821e840ab82b2807f086c0008241020e19d41cc826704d200fc028832106ae1bac28182a080af186c144405190ee11a2027d1c9089e0aac7cb400180020e0418680010cfe000402783810cd2086c30e89571822258a000c24b009e02fc8e4860b1baa039430b8001070601cc13680631bda3422000c04f017e47241268241000e0bb40cd802b0e5a01241ef91c906ca0bb40248037044a41340008fb8809f092c028838100ae2b0402d805d0aba086c0038241009e09541b2821900ca019e2ef8dd880cb01947528f0705223be2032c2b11d763e840008f5e80bb01441c080571582013c112821900ba472414982b11e09013e10d824104aa013a02dc0510702015c560821b04820954010804fa392013c49491230f9643d46588e03056238e202bc0510702015c1128219043604cc33c805a80bb23d4237405b9f260ac47804057a392382c1588e7a80a3472418c81fd001e00dc02e82b1014a3b6c6a2808d07be089412080011f7501061e88df480574724015403d8562221a012c2a70a25007e2178dba802713cc007841b002a007c012821b0b720244009803d008201444109163063a003c9a78da514ee091403381ff0602306a028c015003e16e4007803d22a2024c12d404191321f3201ec00f004a007c00a8013007a1f343a891510126459a01ec01f004a005410d8203084a00f400f8025002a02442128150807b0c040b94025802a007c0078025007a213c422875922a2438c8b38089012500f6048801f0e260054009802528ca02d401e87990eb20384144801f004a0054389913f0aba004c279800f0c22086c180803d0f321d6487180b501c2014404494650082102c10b8a6d063a1de4120894c8083007c012801500261c4c91991bf09e6003c308841b0142143a01ec01f004a005405a800f22ce3394114831d0122086c00f8025002a004c3899233237e0104013803c808303141808a47256a02b450a403d815a289200fc0910436007c13b80c5013a00f416e82130f6e01bc040403d803e086c04882770082005401e8071004201a201ec0c5013a1c2401280b50472040c1808213040604a431d88bd03721eac3d287a90db616ec41488590f2e096401e82110696186201ec01306b6176497a815a803f086c0208091002a004c02b810d003e058c06282f301e6138c0418301023a03fc1ad88bd0f56176441485250079015e10d80150026015402d80c505e601c4180805680b70bcc02084f3059602440d08125002a015400981490eca1d5c3e64041812a01040038cf9094601a202bc7cd0eae209c10f807725ea4ad40718c950301010604a804105e6421c0628015239201a402d84a300e20e1c5648e1d040603fc02b8076808300540488095002604343e687550f4e1d448a88065016a015427984c305b225a4003804100d601a2032c10d00ca1dd406f409580d2005401280b5012209dc009802101c21d5c413821b018a027403792f5256a056c2ec82108123024400a8013012a0bfc0bc8db5104e1d5c3e680ff012e058c65683ad0c3e01a204bc4cf00d102560488015004a02d43528068812708a418e40918122158c00a85b909e6003c0098691272e4e8c438884f108a1294003875922a2009453b916721c608a40448eb1143e0d3c9bc4091802600542dc88e30ac61a449cb8845094a125c0bb8a3f1a5a298a041c2d9028901ce8e4872504da388406987b70132083a037c34f06b60a643b682108087003c23386cc802b086c03780c5002a025451d8073043603140fb8b1900861c4c29f808680e701bc10d80c5002a0bcc51d4015843607dc00a8073050e28d40488083239228b42b28e988107024c039c21b00de025402a82f300e20c041c38381018a07dc0418663012e2ba4039809f015a067c8699072812f025417980570e12086c02a8071070e0e048e4801706960d0454c92ad012d020e10d806f012a0154179807106020e1c1c080c503ee1c9400a94710106027c384805712b62bfa04fc21b161e01cc64a92ad15e22c42039c073153d020e0878ae915ce1c1c4ad407380e6045c0d7406f8106001458340159bb6086c0fb832d002a472413a80a71469005610d8045069e0d6c062832d239201bc04f8a13002a029a037c06f1476029e1798048813f1c243b68097812a28ac57782f30a7d0256041821b029a07dc0da80c50392025c04a832d008a1e7c1a781e30eda081204bc4d709a2078c64a81ea812b009410d8083029a07dc0da8013012a03c438984ff104a1d8c3db81d502460b9c0a0818b022a36fc0f14095804205ba049c0211459024626b84d11426325451940838122193c002808281230244327800500d102463278005145a05bc493843315f9020e5168b0702de01a40d58b0280f33c1410c8e0e80e72c641a58a9e80df072402a8a3a802b078c02a8a12802707a40f280248017) (ReplayFast.packedGroup 6 0x1d430686510d720e843e587d50fa21f3c87a874f10161e2400e8cb126524d4c0d2818f00aa12b200ec00107e61fa200cc01304824724015819b00e60e84003821b0f960bb412a90f50031006e009801f048247246ed802b03361cb41d087cb21ea006c13681f706b6010200dcddb04360bec12a80198046413200ac00d000600048e480050032185c05f8063007617bc86c400d80060034009d1c9044608940244003803600048e480130c3a097400180b9019608647b14013804a006c00e804d010e00c41298229002609b41199315009d004e16c8001002a086c0fb815f00262cac054804f14ce080c3ca829d056d00760188025003600cc6ed91c90002086c1848013009e224414e801d175a07dc96c401d9bb600041128289201207dc5ff4009800234f41128008801700740058001044a013c69e8467000500ce136830c8063006c00e800b000200c423382251a7900c600d800b005b000c0274025800a006c129800123920094010826d0466099411b802d005f18745ae80b907be411a016c04d23924f04001858512a24c0404d4021800a00048e480310042013c14e8bad1c8a0f7471f40258042007600091c90172119c004401b8702001c19b82d90482006c00e806927261f0c4258715039e160430e800b0aba0c7412a8001005e00b42a6804700b21b4c244810909b6176c33f807b0b6203dc012915e805b090418e801b1bb600741c08007066e0b6403493930f86212c38a81cf0b0215742ed85b109de00b4019930106aa012c34c402d8036090400e80690702001c19b82d927261f0c425855d0e2a000430e85db0b6e00f4016843302e21964530402d8702001c19b82d90482006c00e806927261f143f2800b063a012c10b802d010a0aa2017c001007a1dfc1cd88951a720a441518ea6803b073c2c0861d00160c741c0800123922fdc00e854d008e016436984890212136c33f807b01ee457c60180259b8a10cc02f401d800247242f3401b84820c7400d80470002009433f80f708660072012c67f2226118c23080248037090418e801b21e61844017930106aa012c10b841b055203442e583ff0cfe0b144a884db004900be16c838104820c7400d91c9114e43cc3088007066e01a49c987c50fca00041b1811b005a10cc391802f083619fc0938c6e805f0b641c08007066e472400d88a700d24e4c3e28241063a1f94879861100020d8c08d802d004a198c33f897308361c8c2c5826e805b021c483913108362b147668bb080370e04120831d000243cc140801b26020d8c979867f1ba606ec4b985370549009600091c91841008e6588fb8801b007c005800c803f000414d80bf003d005e8e48017054e0122008c29d1fb50036233800107e6378a004c0012392005c156829d1c09000e00082af0021000600084170002002c001800908ce00340128023006e0ab402740238002000c004800d0c16119c005838700a20a5c1338f90801b14dc005808b07020dcc3db91790a2e04e49964009800600040058009001a45ac146800f020e118c33a8043127a0014136825300c2241c25c81ef1d6223c4373851f1d8d003600480030002002c0068023239200b2011c389057e0a5c134894a801b0004005800907f6013a004c00300020e0401a835b17a9000e000800b0012119c007821b000603f402840038012182c00085370436008c12a8007001e472423384610016022c120800d03360bb43968ca900e200dc0be808f044a0084001904d1f7240f4029839501f60c92006c0e51b2e0db419188d315660d8a004c001001647240048ac1001a086c07e802d8ab2013a006c00915820004005821b04820c0c16182c1057e00340178107019223e43a180a32472339a006c00906060afc000800b23920a4c0048303057e000400582b100190026000800b007e00040058035005e086c120839904d2041c0648817023e04140c986ea8003002402280670012000401c800f01fa02fc016828c808b0004004800f017e011402b810700fe0ef41294057a39209aa022d1c91d2e0abc0314009801200e41368044809f47240364045958200e400091c906060afc7c382ad0ab200340838cbf077a160a006d1c9009d002601c800104da0034083800f007e32fc119825300124b6a01fc00723920bb40248ced055e03aa01cc03f1582015c083803900fe0ef418e4039807e015c083894304360a5c1c48ac10002016c022805d197e43541de831d064e0b1c8e4803908ca253437481f72226146a02ed1c90ab1016e3db82de80af00fc10d82970002472402b80bf04d5015e01f821b052e0004028d1c9008a0ab4027c079044a0a7a022d1c91f0d00fe000803f2392086c8b58f0301021cb48e4823125b100fe00091c9007e086c8b5804521aa02fc3db80410e59011601f8001043645ac00791c91e1e013c02285751646322c2618e2700f6146c9018e2300c61aac74b404f9e1e45ac33a8041a39201ec7108f3f277a083201fc001051a02fc006d1c9004a01f2000c00d0cfe003416083810436000401f800d21e600341c0821b0002041c37a804f0cda236c2d882bf03ba01ec2ae82d9066e001c13c87c310960a2c12a82410496003c1e580411e8601a2020d1c9004242144648041088e219c71783d11c6501066f980410f61013e000800d05b2045419b827f0702)) (q (ReplayFast.packedGroup 2 0xbc003804d001647249e082ad05d60a541a283470cb2289a002c003049602b412180011bb60014027802d0012003413681f70612119406080270a123fca006c02923622aa2001c0030002472400690c7002e02fc008cced00260884008400da392003400180010482005403480130036193c00c80bf0382) (q (ReplayFast.packedGroup 1 0x2b4121824b001600140268007065a09b402780211162233c00440078496013400580ad048600040038029009e18747478a4f0779001e00580012392) (ReplayFast.packedGroup 0 0x1e0004001824b000a431c05f80012392004400b40058006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31477 : (runProg 6 (evenMask 217) (s31477,get4 s31477 0) p31477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h26 h76 h82 h84 h86 h88 h100 h102 h104 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u26 (R u20 (R u18 Z875 18) 20) 26)
  have u2 := (R u26 (R u20 (R u18 Z878 18) 20) 26)
  have u50 := (R u26 (R u20 (R u18 Z879 18) 20) 26)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s31477 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3703,(R Z7607 u108 108),(R u1 Z8 1)⟩,⟨Z917,Z4894,Z917,Z917⟩,⟨(R u102 Z1901 102),Z5910,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2932 49),Z6732,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3885,(R Z7736 u108 108),(R u65 Z237 65)⟩,⟨(R u26 Z1236 26),(R Z5046 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2204,(R Z6084 u108 108),Z2204,Z2204⟩,⟨(R u63 Z3127 63),Z6853,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4354,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1427,(R Z5468 u100 100),Z1427,Z1427⟩,⟨(R Z2479 u40 40),Z6340,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3263 127),Z7058,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z691,Z4706,Z691,Z691⟩,⟨(R u88 Z1643 88),Z5731,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2718 49),Z6572,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3467,Z7344,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,Z7641,(R u65 Z31 65)⟩,⟨(R u20 (R u18 Z984 18) 20),(R Z4917 u76 76),(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨Z1990,Z5980,Z1990,Z1990⟩,⟨(R u106 Z2994 106),Z6776,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u86 Z287 86),Z4030,(R Z7791 u110 110),(R u86 Z287 86)⟩,⟨(R u26 (R u18 Z1296 18) 26),Z5100,(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2259,Z6128,Z2259,Z2259⟩,⟨Z3185,Z6882,Z3185,Z3185⟩⟩,⟨⟨Z512,(R Z4474 u100 100),Z512,Z512⟩,⟨Z1479,(R Z5598 u100 100),Z1479,Z1479⟩,⟨(R u113 Z2535 113),Z6440,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3295 127),Z7106,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z723 u110 110),(R Z4747 u76 76),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R (R (R Z1734 u2 2) u38 38) u42 42),(R Z5765 u100 100),(R (R (R Z1734 u2 2) u38 38) u42 42),(R (R (R Z1734 u2 2) u38 38) u42 42)⟩,⟨Z2781,(R Z6615 u110 110),Z2781,Z2781⟩,⟨Z3566,Z7397,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R Z7679 u108 108),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4987 u76 76),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6011 u108 108),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u127 Z3050 127),Z6809,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4092 u76 76),(R Z7850 u110 110),(R u15 Z320 15)⟩,⟨Z1370,(R Z5151 u100 100),Z1370,Z1370⟩,⟨Z2339,Z6163,Z2339,Z2339⟩,⟨Z3218,Z6959,Z3218,Z3218⟩⟩,⟨⟨Z586,Z4534,Z586,Z586⟩,⟨(R u26 Z1507 26),Z5652,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2597 49),Z6484,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3355,(R Z7147 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z746 79),(R Z4803 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1808,(R Z5787 u100 100),Z1808,Z1808⟩,⟨(R u127 Z2837 127),Z6672,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3616,Z7441,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3861,Z7704,(R (R Z189 u76 76) u100 100)⟩,⟨(R u88 Z1156 88),(R (R Z5013 u76 76) u100 100),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2170 106),Z6040,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3099,Z6830,Z3099,Z3099⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4146,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u26 Z1398 26),Z5189,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2401,(R Z6280 u110 110),Z2401,Z2401⟩,⟨(R u63 Z3245 63),Z6991,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4576 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u86 Z1546 86),Z5703,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2664,Z6536,Z2664,Z2664⟩,⟨Z3420,Z7320,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z763 15),Z4856,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1834,Z5856,Z1834,Z1834⟩,⟨(R u104 Z2891 104),Z6704,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3654,Z7578,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3726,(R Z7624 u108 108),(R u65 Z19 65)⟩,⟨Z961,Z4899,Z961,Z961⟩,⟨Z1923,Z5955,Z1923,Z1923⟩,⟨(R u113 Z2946 113),Z6737,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z247,Z3927,(R (R Z7759 u108 108) u110 110),Z247⟩,⟨Z1273,(R Z5050 u76 76),Z1273,Z1273⟩,⟨Z2230,Z6091,Z2230,Z2230⟩,⟨(R u127 Z3152 127),(R Z6859 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4366,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5472 u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u49 Z2518 49),Z6404,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),Z7067,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z696,Z4718,Z696,Z696⟩,⟨(R u88 Z1650 88),Z5743,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2732 113),(R Z6584 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3517,Z7351,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,Z7649,(R u65 Z63 65)⟩,⟨Z1023,(R Z4953 u76 76),Z1023,Z1023⟩,⟨(R u104 Z2004 104),Z5986,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u106 Z3005 106),Z6781,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u102 Z291 102),Z4046,(R (R Z7808 u108 108) u110 110),(R u102 Z291 102)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R Z5128 u100 100),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨(R Z2263 u42 42),Z6136,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3194,Z6889,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z531 15),Z4498,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1492,(R Z5611 u100 100),Z1492,Z1492⟩,⟨(R u113 Z2539 113),Z6448,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3316,(R Z7113 u108 108),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z730 15),Z4753,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5775 u100 100),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6623,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3577,Z7415,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3828,(R Z7683 u110 110),(R u65 Z128 65)⟩,⟨(R u86 Z1111 86),(R Z4991 u76 76),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2102,Z6018,Z2102,Z2102⟩,⟨(R u127 Z3061 127),Z6817,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4104 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1381,(R Z5155 u100 100),Z1381,Z1381⟩,⟨(R Z2343 u110 110),Z6242,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R Z3226 u110 110),Z6968,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z590,Z4540,Z590,Z590⟩,⟨Z1516,Z5660,Z1516,Z1516⟩,⟨(R u113 Z2621 113),Z6495,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3375,(R Z7168 u110 110),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z750 79),Z4811,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1813 u100 100),Z5825,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2850 127),(R Z6679 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3620,(R Z7463 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3868,Z7710,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u88 Z1162 88),(R (R Z5018 u76 76) u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z6055,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨Z3110,(R Z6835 u110 110),Z3110,Z3110⟩⟩,⟨⟨(R u88 Z391 88),Z4174,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u20 Z1403 20),Z5439,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6291,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7004 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4628,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5709 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2668 u50 50),Z6548,(R Z2668 u50 50),(R Z2668 u50 50)⟩,⟨Z3439,(R Z7327 u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z767 15),(R Z4862 u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1843 u40 40),Z5860,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u88 Z2898 88),Z6712,(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3661,Z7585,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,Z7631,(R u65 Z23 65)⟩,⟨(R Z966 u84 84),Z4903,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1957 102),Z5960,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2955 113),Z6746,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R (R Z270 u2 2) u22 22) u38 38),Z3998,(R Z7763 u110 110),(R (R (R Z270 u2 2) u22 22) u38 38)⟩,⟨(R Z1283 u90 90),(R Z5054 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2240 u108 108),Z6106,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3163 127),(R (R Z6874 u108 108) u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4450,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1452,Z5499,Z1452,Z1452⟩,⟨(R u113 Z2527 113),Z6416,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),Z7081,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z708,(R Z4736 u76 76),Z708,Z708⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5748,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),Z6595,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3525,(R Z7358 u110 110),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z88,Z3767,Z7657,Z88⟩,⟨(R Z1049 u17 17),(R Z4960 u76 76),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z2029,Z5992,Z2029,Z2029⟩,⟨(R u63 Z3024 63),Z6785,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4070 u76 76),Z7815,(R u15 Z302 15)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R Z5138 u100 100),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2301,Z6148,Z2301,Z2301⟩,⟨Z3199,Z6920,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z556 79),Z4508,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1496,(R Z5616 u100 100),Z1496,Z1496⟩,⟨(R u113 Z2570 113),Z6464,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3321,Z7117,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z735 15),Z4763,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1771,(R Z5779 u100 100),Z1771,Z1771⟩,⟨Z2806,(R Z6656 u108 108),Z2806,Z2806⟩,⟨Z3591,Z7425,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3832,Z7687,Z141⟩,⟨(R u86 Z1122 86),(R (R Z5002 u76 76) u100 100),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2108 u42 42),Z6023,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3085,Z6821,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z346 79),(R Z4111 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1389,Z5168,Z1389,Z1389⟩,⟨Z2351,Z6255,Z2351,Z2351⟩,⟨(R u63 Z3232 63),Z6974,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4550,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1529,(R Z5669 u100 100),Z1529,Z1529⟩,⟨(R u113 Z2632 113),(R Z6516 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3392,Z7294,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z754 79),Z4835,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1820,Z5829,Z1820,Z1820⟩,⟨Z2860,(R Z6687 u108 108),Z2860,Z2860⟩,⟨Z3637,Z7486,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3876,Z7722,(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5031 u76 76),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6063,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3119,Z6839,Z3119,Z3119⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4186,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u26 Z1407 26),Z5450,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6312,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7031 u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4678,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5714 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2695 u84 84),(R Z6556 u110 110),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3455,Z7331,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z788 79),(R Z4866 u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1886,Z5866,Z1886,Z1886⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6720,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3668,Z7591,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3742,Z7637,(R u65 Z27 65)⟩,⟨(R u20 (R u18 Z973 18) 20),(R Z4910 u76 76),(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5971,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u26 Z2972 26),Z6767,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u86 Z281 86),Z4008,(R (R Z7787 u108 108) u110 110),(R u86 Z281 86)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R Z5092 u100 100),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2249,Z6119,Z2249,Z2249⟩,⟨Z3175,(R Z6878 u110 110),Z3175,Z3175⟩⟩,⟨⟨(R (R Z481 u2 2) u42 42),Z4462,(R (R Z481 u2 2) u42 42),(R (R Z481 u2 2) u42 42)⟩,⟨Z1469,Z5505,Z1469,Z1469⟩,⟨(R u113 Z2531 113),(R Z6435 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),Z7098,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4741 u76 76) u100 100),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5752,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2755,Z6607,Z2755,Z2755⟩,⟨Z3542,(R Z7392 u110 110),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,Z7666,(R u1 Z104 1)⟩,⟨(R u86 Z1057 86),(R Z4964 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u104 Z2064 104),Z5999,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z3036 63),Z6792,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4080 u76 76),(R (R Z7844 u108 108) u110 110),(R u15 Z314 15)⟩,⟨Z1363,Z5144,Z1363,Z1363⟩,⟨Z2317,(R Z6156 u110 110),Z2317,Z2317⟩,⟨Z3208,Z6930,Z3208,Z3208⟩⟩,⟨⟨Z579,(R Z4516 u100 100),Z579,Z579⟩,⟨(R u26 Z1501 26),Z5644,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2593 u82 82),(R Z6475 u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3326,Z7127,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z741 15),Z4767,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1787,(R Z5783 u100 100),Z1787,Z1787⟩,⟨(R u63 Z2815 63),Z6663,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3604,Z7431,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3847,Z7694,(R u20 Z160 20)⟩,⟨(R Z1150 u24 24),(R Z5008 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 Z2115 106),Z6028,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3094,Z6826,Z3094,Z3094⟩⟩,⟨⟨Z364,(R Z4119 u76 76),Z364,Z364⟩,⟨Z1394,Z5182,Z1394,Z1394⟩,⟨(R (R Z2369 u38 38) u42 42),Z6264,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3237 63),Z6980,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4568 u100 100),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1536,Z5683,Z1536,Z1536⟩,⟨(R u113 Z2636 113),Z6524,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3397,Z7299,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z759 15),Z4851,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1827,Z5833,Z1827,Z1827⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6696 u110 110),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3644,(R Z7574 u110 110),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3881,(R Z7727 u110 110),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5042 u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2193,Z6071,Z2193,Z2193⟩,⟨(R Z3123 u108 108),Z6846,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4330 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u20 Z1411 20),Z5461,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R Z2475 u40 40),(R Z6332 u108 108),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3258 127),Z7053,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z682,Z4690,Z682,Z682⟩,⟨(R Z1628 u24 24),Z5727,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6563,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3462,Z7340,Z3462,Z3462⟩⟩,⟨⟨(R Z810 u76 76),Z4879,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1896 u38 38),Z5871,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2921 49),(R Z6727 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3686,Z7596,Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3706,Z7611,(R u1 Z9 1)⟩,⟨(R u20 Z922 20),Z4895,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u102 Z1905 102),Z5930,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2935,Z6733,Z2935,Z2935⟩⟩,⟨⟨(R u65 Z238 65),Z3886,Z7738,(R u65 Z238 65)⟩,⟨(R u26 Z1241 26),(R Z5047 u76 76),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2211,(R Z6087 u110 110),Z2211,Z2211⟩,⟨(R u63 Z3128 63),Z6854,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4358,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5469 u100 100),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u104 Z2500 104),Z6343,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3264,Z7062,Z3264,Z3264⟩⟩,⟨⟨Z692,Z4710,Z692,Z692⟩,⟨(R u88 Z1646 88),Z5739,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2719 49),Z6579,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3508,Z7345,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,Z7642,(R u65 Z32 65)⟩,⟨(R u20 (R u18 Z985 18) 20),(R Z4918 u76 76),(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨(R Z1998 u40 40),Z5982,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u106 Z2997 106),Z6777,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u102 Z288 102),Z4032,(R Z7793 u110 110),(R u102 Z288 102)⟩,⟨(R u26 (R u18 Z1297 18) 26),Z5101,(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2260,Z6131,Z2260,Z2260⟩,⟨Z3186,Z6883,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z518 15),(R Z4476 u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1480,Z5606,Z1480,Z1480⟩,⟨(R u113 Z2536 113),Z6443,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3296 127),Z7107,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4748 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R Z1735 u2 2) u38 38) u50 50),(R Z5766 u100 100),(R (R (R Z1735 u2 2) u38 38) u50 50),(R (R (R Z1735 u2 2) u38 38) u50 50)⟩,⟨(R u102 Z2787 102),(R Z6616 u110 110),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3572,Z7411,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R Z7680 u108 108),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4988 u76 76),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2083,(R Z6012 u108 108),Z2083,Z2083⟩,⟨(R u127 Z3051 127),(R Z6813 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4098 u76 76),Z7852,(R u79 Z328 79)⟩,⟨Z1371,(R Z5152 u100 100),Z1371,Z1371⟩,⟨Z2340,Z6164,Z2340,Z2340⟩,⟨Z3221,Z6960,Z3221,Z3221⟩⟩,⟨⟨Z587,Z4536,Z587,Z587⟩,⟨Z1510,(R Z5653 u100 100),Z1510,Z1510⟩,⟨(R u49 Z2598 49),Z6488,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3359,(R Z7158 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z747 79),Z4808,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,(R Z5788 u100 100),Z1809,Z1809⟩,⟨(R u127 Z2846 127),(R (R Z6675 u108 108) u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3617,Z7444,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3863,(R Z7707 u108 108),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 Z1158 88),(R (R Z5015 u76 76) u100 100),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2171 106),Z6043,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3101,Z6831,Z3101,Z3101⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4148,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u20 Z1399 20),Z5190,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6284,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),Z6992,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4582 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1549 u90 90),Z5704,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u20 Z2665 20),Z6539,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3434,Z7321,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z764 15),Z4857,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1838,Z5857,Z1838,Z1838⟩,⟨(R u88 Z2892 88),Z6706,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3656,Z7580,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,(R Z7626 u108 108),(R u65 Z20 65)⟩,⟨Z963,Z4900,Z963,Z963⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5956,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2947 113),Z6738,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z249,(R Z3974 u76 76),(R Z7760 u108 108),Z249⟩,⟨Z1274,(R Z5051 u76 76),Z1274,Z1274⟩,⟨(R Z2236 u108 108),Z6092,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3153 127),Z6861,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4422,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5484,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R u49 (R Z2524 u17 17) 49) u50 50),Z6408,(R (R u49 (R Z2524 u17 17) 49) u50 50),(R (R u49 (R Z2524 u17 17) 49) u50 50)⟩,⟨(R u63 Z3268 63),Z7069,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z697,Z4720,Z697,Z697⟩,⟨Z1655,Z5744,Z1655,Z1655⟩,⟨(R u113 Z2738 113),(R Z6588 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3521,Z7352,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,Z7651,(R u65 Z65 65)⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z4954 u76 76),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u104 Z2009 104),Z5987,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u106 Z3008 106),Z6782,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4050 u76 76),(R Z7809 u108 108),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u26 (R u18 Z1303 18) 26),Z5134,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R Z2264 u42 42),Z6139,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3195,(R Z6896 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z550 79),Z4500,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1493,(R Z5613 u100 100),Z1493,Z1493⟩,⟨(R u113 Z2540 113),Z6455,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,(R Z7114 u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z731 15),Z4756,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5776 u100 100),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u102 Z2796 102),Z6624,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3578,(R Z7418 u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R Z7684 u110 110),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z4992 u76 76) u100 100),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z2104 u42 42),Z6019,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3062 127),Z6818,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4106 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1382,(R Z5156 u100 100),Z1382,Z1382⟩,⟨(R Z2344 u110 110),Z6244,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3227 u110 110),Z6969,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z591,Z4542,Z591,Z591⟩,⟨(R u26 Z1519 26),Z5661,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2622 113),Z6503,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3376,Z7170,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z751 79),Z4812,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1814 u100 100),Z5826,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2852 127),(R Z6680 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3632,Z7465,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z194,Z3873,Z7711,Z194⟩,⟨Z1181,(R (R Z5019 u76 76) u100 100),Z1181,Z1181⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z6056,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨Z3112,Z6836,Z3112,Z3112⟩⟩,⟨⟨(R u104 Z392 104),Z4175,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1404,Z5440,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6292,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3251 127),Z7006,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4636,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5711 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2678,(R Z6551 u108 108),Z2678,Z2678⟩,⟨Z3451,(R Z7328 u110 110),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z768 15),(R Z4863 u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1844 u40 40),Z5862,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6713,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3663,Z7587,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,Z7632,(R u65 Z24 65)⟩,⟨(R Z967 u84 84),(R Z4906 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1960 102),Z5967,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2956 113),Z6747,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R (R Z272 u2 2) u22 22) u38 38),Z4002,Z7766,(R (R (R Z272 u2 2) u22 22) u38 38)⟩,⟨(R Z1285 u90 90),(R Z5055 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2241,Z6107,Z2241,Z2241⟩,⟨(R u127 Z3164 127),(R Z6875 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4454,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1464,Z5501,Z1464,Z1464⟩,⟨(R u113 Z2528 113),Z6420,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),Z7095,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z709,(R Z4738 u76 76),Z709,Z709⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5749,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),Z6596,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3536,Z7361,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3773,Z7659,(R u1 Z90 1)⟩,⟨(R u86 Z1051 86),(R Z4961 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5994,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u63 Z3025 63),(R Z6788 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4072 u76 76),(R Z7834 u108 108),(R u15 Z305 15)⟩,⟨(R u26 Z1311 26),Z5140,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2303,(R Z6151 u108 108),Z2303,Z2303⟩,⟨Z3200,Z6921,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z557 79),Z4510,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1497,Z5627,Z1497,Z1497⟩,⟨(R u113 Z2572 113),Z6472,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3322,(R Z7123 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z736 15),Z4764,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1782,(R Z5780 u100 100),Z1782,Z1782⟩,⟨(R u63 Z2808 63),(R Z6659 u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3593,Z7426,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3841,Z7688,(R u20 Z147 20)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5004 u76 76),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u106 Z2110 106),Z6024,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3086,Z6823,Z3086,Z3086⟩⟩,⟨⟨Z349,(R Z4114 u76 76),Z349,Z349⟩,⟨Z1390,Z5178,Z1390,Z1390⟩,⟨Z2352,Z6256,Z2352,Z2352⟩,⟨(R u63 Z3233 63),(R Z6977 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4552,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1530,(R Z5670 u100 100),Z1530,Z1530⟩,⟨(R u113 Z2633 113),(R Z6519 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3393,Z7295,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z755 79),Z4838,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1821,Z5830,Z1821,Z1821⟩,⟨Z2870,(R Z6688 u108 108),Z2870,Z2870⟩,⟨Z3639,Z7567,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3878,(R (R Z7723 u108 108) u110 110),(R u1 Z201 1)⟩,⟨(R u88 Z1216 88),(R Z5032 u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z6064,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R Z3120 u108 108),(R Z6843 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4318,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u26 (R u20 Z1408 20) 26),(R Z5454 u100 100),(R u26 (R u20 Z1408 20) 26),(R u26 (R u20 Z1408 20) 26)⟩,⟨Z2454,Z6316,Z2454,Z2454⟩,⟨(R u127 Z3255 127),Z7034,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z669,Z4680,Z669,Z669⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5715 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6558,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3456,Z7332,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z792 79),(R Z4867 u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1892 u38 38),Z5867,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6721,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3670,(R Z7592 u108 108),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3745,(R Z7638 u108 108),(R u65 Z28 65)⟩,⟨(R u20 (R u18 Z974 18) 20),(R (R Z4911 u76 76) u100 100),(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5972,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u26 Z2978 26),Z6768,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4010 u100 100),(R Z7788 u108 108),(R u102 Z282 102)⟩,⟨(R u26 Z1291 26),Z5094,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2250,Z6120,Z2250,Z2250⟩,⟨Z3177,(R Z6879 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u106 Z492 106),Z4464,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1470,Z5506,Z1470,Z1470⟩,⟨(R u113 Z2532 113),(R Z6436 u110 110),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),(R Z7102 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z720 u110 110),(R Z4743 u76 76),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5762 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u50 50),Z6608,(R (R (R Z2776 u22 22) u38 38) u50 50),(R (R (R Z2776 u22 22) u38 38) u50 50)⟩,⟨Z3559,(R Z7393 u110 110),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z113,Z3813,(R Z7673 u108 108),Z113⟩,⟨(R u86 Z1058 86),(R Z4965 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u104 Z2065 104),Z6000,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z3037 63),Z6806,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4082 u76 76) u100 100),(R (R Z7845 u108 108) u110 110),(R u15 Z315 15)⟩,⟨Z1364,Z5145,Z1364,Z1364⟩,⟨Z2318,Z6158,Z2318,Z2318⟩,⟨Z3210,Z6931,Z3210,Z3210⟩⟩,⟨⟨Z580,Z4522,Z580,Z580⟩,⟨Z1503,Z5648,Z1503,Z1503⟩,⟨Z2594,(R Z6476 u108 108),Z2594,Z2594⟩,⟨Z3327,Z7134,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z742 79),Z4800,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1788,(R Z5784 u100 100),Z1788,Z1788⟩,⟨(R u63 Z2824 63),Z6664,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3613,Z7433,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3854,Z7696,(R u20 Z161 20)⟩,⟨(R Z1151 u24 24),(R Z5009 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2116 106),Z6031,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3095,Z6827,Z3095,Z3095⟩⟩,⟨⟨(R Z374 u24 24),Z4130,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u26 Z1395 26),Z5184,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6272,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3238 63),Z6981,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4572 u100 100),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u86 Z1540 86),Z5694,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2645,Z6527,Z2645,Z2645⟩,⟨Z3399,(R Z7303 u110 110),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z760 15),Z4853,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1828,Z5834,Z1828,Z1828⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6700 u110 110),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3645,Z7575,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3882,(R Z7729 u110 110),(R u65 Z226 65)⟩,⟨(R u88 Z1228 88),(R Z5043 u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2197,Z6079,Z2197,Z2197⟩,⟨Z3124,Z6847,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z415 1),Z4338,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u20 Z1412 20),Z5463,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2476 u40 40),(R Z6335 u110 110),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3259 127),Z7055,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z688,Z4694,Z688,Z688⟩,⟨Z1629,Z5728,Z1629,Z1629⟩,⟨Z2700,Z6567,Z2700,Z2700⟩,⟨Z3463,Z7341,Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4889,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1897,Z5872,Z1897,Z1897⟩,⟨(R u49 Z2926 49),Z6728,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3688,(R Z7600 u108 108),Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R Z7618 u108 108),(R u1 Z12 1)⟩,⟨(R u20 Z923 20),Z4896,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R u102 Z1906 102),(R Z5934 u108 108),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2940 113),Z6735,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3895,Z7739,(R u65 Z239 65)⟩,⟨(R u26 Z1242 26),(R Z5048 u76 76),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2212,(R Z6088 u110 110),Z2212,Z2212⟩,⟨(R u63 Z3140 63),Z6855,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4362,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5470 u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6347,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u63 Z3265 63),Z7065,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z694,Z4714,Z694,Z694⟩,⟨(R u88 Z1647 88),Z5740,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2727 113),Z6580,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3510,(R Z7349 u110 110),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,Z7643,(R u65 Z34 65)⟩,⟨(R u20 (R u18 Z986 18) 20),(R Z4919 u76 76),(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨(R Z2001 u40 40),Z5983,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3002,Z6778,Z3002,Z3002⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4034,Z7794,(R u102 (R u86 Z289 86) 102)⟩,⟨(R u26 Z1298 26),Z5124,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2261,Z6132,Z2261,Z2261⟩,⟨Z3189,Z6885,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z519 15),Z4482,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1490,Z5607,Z1490,Z1490⟩,⟨(R u113 Z2537 113),Z6444,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3297 127),Z7108,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4749 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R Z1736 u2 2) u42 42) u50 50),(R Z5767 u100 100),(R (R (R Z1736 u2 2) u42 42) u50 50),(R (R (R Z1736 u2 2) u42 42) u50 50)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6618,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3574,Z7412,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3826,(R Z7681 u108 108),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4989 u76 76),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2095,(R Z6013 u110 110),Z2095,Z2095⟩,⟨(R u127 Z3056 127),Z6815,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4100 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1375,(R Z5153 u100 100),Z1375,Z1375⟩,⟨Z2341,Z6168,Z2341,Z2341⟩,⟨(R Z3224 u110 110),Z6961,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z588,Z4538,Z588,Z588⟩,⟨(R u26 Z1512 26),Z5655,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2606 49),Z6489,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3372,(R (R Z7163 u108 108) u110 110),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z748 79),Z4809,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1811,Z5823,Z1811,Z1811⟩,⟨(R u127 Z2847 127),(R (R Z6676 u108 108) u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3618,Z7450,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3864,(R Z7708 u110 110),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u88 Z1159 88),(R (R Z5016 u76 76) u100 100),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2172 106),Z6051,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3106,Z6833,Z3106,Z3106⟩⟩,⟨⟨(R u88 Z385 88),Z4158,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1400,Z5191,Z1400,Z1400⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6288,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),(R Z6996 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4586 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5706,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u20 Z2666 20),Z6540,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3436,Z7322,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z765 15),Z4858,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1840 u40 40),Z5858,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6707,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3658,(R Z7583 u108 108),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R Z7629 u110 110),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),Z4901,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5958,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2952 113),(R Z6744 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z268 u2 2) u22 22),Z3978,(R Z7761 u108 108),(R (R Z268 u2 2) u22 22)⟩,⟨Z1280,(R Z5052 u76 76),Z1280,Z1280⟩,⟨(R Z2237 u108 108),Z6095,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3154 127),(R Z6869 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4426,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5487,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u113 Z2525 113),Z6411,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),Z7070,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z702,Z4726,Z702,Z702⟩,⟨Z1659,Z5746,Z1659,Z1659⟩,⟨(R u113 Z2739 113),Z6590,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3522,Z7353,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R Z7655 u108 108),(R u65 Z66 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z4956 u76 76) u100 100),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u104 Z2010 104),Z5990,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z3013 u90 90),Z6783,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4062 u76 76),(R Z7811 u108 108),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u26 (R u18 Z1305 18) 26),Z5135,(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R Z2268 u42 42),Z6140,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3196,(R Z6897 u110 110),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z551 79),Z4502,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1494,(R Z5614 u100 100),Z1494,Z1494⟩,⟨(R u113 Z2568 113),Z6456,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3318,Z7115,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z732 15),Z4757,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1765,(R Z5777 u100 100),Z1765,Z1765⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6627,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3579,Z7420,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,Z7685,(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4999 u76 76),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R Z2105 u42 42),Z6020,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3063 127),Z6819,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4108 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1383,Z5166,Z1383,Z1383⟩,⟨(R Z2345 u110 110),Z6246,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3228 u110 110),Z6970,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z618,Z4544,Z618,Z618⟩,⟨(R Z1524 u22 22),Z5662,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2623 113),Z6504,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3378,Z7171,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z752 79),(R Z4828 u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1815 u100 100),Z5827,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2855,(R Z6683 u108 108),Z2855,Z2855⟩,⟨Z3633,Z7467,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3874,(R Z7718 u108 108),(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5020 u76 76) u100 100),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z6059,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨Z3115,Z6837,Z3115,Z3115⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4178,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u26 (R u20 Z1405 20) 26),Z5443,(R u26 (R u20 Z1405 20) 26),(R u26 (R u20 Z1405 20) 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6300,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),(R (R Z7027 u108 108) u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4644,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5712 u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2684,(R Z6552 u108 108),Z2684,Z2684⟩,⟨Z3452,Z7329,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z786 79),(R Z4864 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,Z5863,Z1871,Z1871⟩,⟨(R u104 Z2902 104),Z6715,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3665,Z7588,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,Z7633,(R u65 Z25 65)⟩,⟨Z969,(R Z4908 u76 76),Z969,Z969⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5968,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2958 113),Z6764,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R (R Z273 u2 2) u22 22) u38 38),Z4006,Z7767,(R (R (R Z273 u2 2) u22 22) u38 38)⟩,⟨(R Z1286 u90 90),(R Z5056 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2247,Z6108,Z2247,Z2247⟩,⟨(R u127 Z3165 127),(R Z6876 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z459,Z4456,Z459,Z459⟩,⟨Z1465,Z5503,Z1465,Z1465⟩,⟨(R u113 Z2529 113),Z6428,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3273 63),Z7096,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z714,(R Z4739 u76 76),Z714,Z714⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5750,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2750,Z6599,Z2750,Z2750⟩,⟨Z3539,(R Z7389 u108 108),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R Z7662 u108 108),(R u1 Z91 1)⟩,⟨(R u86 Z1052 86),(R Z4962 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5995,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z3030 63),Z6790,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4076 u76 76),(R Z7836 u108 108),(R u15 Z308 15)⟩,⟨Z1341,Z5142,Z1341,Z1341⟩,⟨Z2304,(R Z6152 u108 108),Z2304,Z2304⟩,⟨Z3201,(R Z6928 u110 110),Z3201,Z3201⟩⟩,⟨⟨Z567,(R Z4514 u100 100),Z567,Z567⟩,⟨Z1499,Z5628,Z1499,Z1499⟩,⟨(R u113 Z2573 113),(R Z6473 u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3324,(R Z7124 u110 110),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z737 15),Z4765,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1783,(R Z5781 u100 100),Z1783,Z1783⟩,⟨(R u63 Z2811 63),(R Z6660 u110 110),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3595,(R Z7429 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3842,(R Z7692 u108 108),(R u20 Z158 20)⟩,⟨Z1129,(R Z5006 u76 76),Z1129,Z1129⟩,⟨(R u106 Z2112 106),Z6026,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3091,(R Z6824 u108 108),Z3091,Z3091⟩⟩,⟨⟨Z353,(R Z4116 u76 76),Z353,Z353⟩,⟨Z1392,Z5179,Z1392,Z1392⟩,⟨Z2358,Z6260,Z2358,Z2358⟩,⟨(R u63 Z3234 63),(R Z6978 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4558 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1534 86),(R Z5671 u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2634 113),(R Z6520 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3394,Z7296,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z757 79),Z4844,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1822,Z5831,Z1822,Z1822⟩,⟨(R Z2881 u24 24),(R Z6692 u110 110),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3641,Z7568,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3879,(R Z7724 u108 108),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5033 u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2189,Z6067,Z2189,Z2189⟩,⟨(R Z3121 u108 108),(R Z6844 u110 110),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z406,Z4322,Z406,Z406⟩,⟨(R u26 (R u20 Z1409 20) 26),Z5458,(R u26 (R u20 Z1409 20) 26),(R u26 (R u20 Z1409 20) 26)⟩,⟨Z2466,Z6320,Z2466,Z2466⟩,⟨(R u127 Z3256 127),Z7035,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z671,Z4682,Z671,Z671⟩,⟨Z1606,(R Z5716 u100 100),Z1606,Z1606⟩,⟨(R (R Z2697 u84 84) u100 100),Z6559,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3458,Z7333,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z793 79),Z4877,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1893 u38 38),Z5869,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2912,Z6722,Z2912,Z2912⟩,⟨Z3680,(R Z7593 u110 110),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3746,(R Z7639 u110 110),(R u65 Z29 65)⟩,⟨(R u20 Z978 20),(R Z4915 u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1977,Z5978,Z1977,Z1977⟩,⟨(R (R Z2986 u42 42) u50 50),(R Z6774 u108 108),(R (R Z2986 u42 42) u50 50),(R (R Z2986 u42 42) u50 50)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4012 u100 100),(R Z7789 u108 108),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u26 (R u18 Z1293 18) 26),Z5096,(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2251,Z6123,Z2251,Z2251⟩,⟨Z3182,(R Z6880 u110 110),Z3182,Z3182⟩⟩,⟨⟨(R u106 Z503 106),Z4466,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1471,Z5507,Z1471,Z1471⟩,⟨(R u113 Z2533 113),Z6438,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3293 127),Z7104,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z721 u110 110),(R Z4745 u76 76),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5763 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2778 u22 22) u38 38) u50 50),(R Z6611 u108 108),(R (R (R Z2778 u22 22) u38 38) u50 50),(R (R (R Z2778 u22 22) u38 38) u50 50)⟩,⟨Z3563,Z7395,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3814,Z7675,(R u65 Z115 65)⟩,⟨Z1065,(R Z4980 u76 76),Z1065,Z1065⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6007,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u127 Z3045 127),Z6807,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4084 u76 76) u100 100),(R Z7846 u108 108),(R u15 Z317 15)⟩,⟨Z1366,Z5147,Z1366,Z1366⟩,⟨Z2319,Z6159,Z2319,Z2319⟩,⟨Z3214,Z6934,Z3214,Z3214⟩⟩,⟨⟨Z581,Z4524,Z581,Z581⟩,⟨Z1504,Z5650,Z1504,Z1504⟩,⟨(R u49 Z2595 49),(R Z6480 u110 110),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3345,Z7136,Z3345,Z3345⟩⟩,⟨⟨(R u79 Z743 79),Z4801,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1789,(R Z5785 u100 100),Z1789,Z1789⟩,⟨(R u63 Z2826 63),Z6667,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3614,Z7436,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3858,(R Z7700 u108 108),(R Z163 u2 2)⟩,⟨(R Z1153 u24 24),(R Z5010 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2121,Z6032,Z2121,Z2121⟩,⟨Z3096,Z6828,Z3096,Z3096⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4138,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u26 (R u20 Z1396 20) 26),Z5187,(R u26 (R u20 Z1396 20) 26),(R u26 (R u20 Z1396 20) 26)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6275 u108 108),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3241 63),(R Z6987 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4574 u100 100),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u86 Z1541 86),Z5697,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2647,Z6532,Z2647,Z2647⟩,⟨Z3415,Z7304,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z761 15),Z4854,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1832,Z5853,Z1832,Z1832⟩,⟨(R (R Z2885 u24 24) u40 40),Z6702,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3647,Z7576,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3883,Z7730,(R u65 Z227 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5044 u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2198,Z6080,Z2198,Z2198⟩,⟨(R u63 Z3125 63),(R Z6851 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4346,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1413,(R Z5465 u100 100),Z1413,Z1413⟩,⟨Z2477,(R Z6336 u110 110),Z2477,Z2477⟩,⟨(R u127 Z3260 127),Z7056,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z689,Z4698,Z689,Z689⟩,⟨(R Z1630 u24 24),Z5729,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2706 49),Z6568,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3464,Z7342,Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4890,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1899 102),Z5882,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2927 49),Z6729,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3697,Z7602,Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u17 17),Z3719,(R (R Z7623 u108 108) u110 110),(R (R (R u1 Z18 1) u2 2) u17 17)⟩,⟨Z960,Z4897,Z960,Z960⟩,⟨Z1911,Z5954,Z1911,Z1911⟩,⟨(R u113 Z2943 113),Z6736,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z244,Z3923,Z7740,Z244⟩,⟨(R Z1261 u17 17),(R Z5049 u76 76),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2214,Z6090,Z2214,Z2214⟩,⟨(R u127 Z3151 127),(R Z6858 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4364,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5471 u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2514 49),Z6348,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3266 63),Z7066,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z695,Z4716,Z695,Z695⟩,⟨(R u88 Z1649 88),Z5742,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2731 113),(R Z6583 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3514,Z7350,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R Z7647 u108 108),(R u65 Z62 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4920 u76 76),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R Z2002 u40 40),Z5984,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u106 Z3003 106),Z6780,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u86 Z290 86),Z4038,Z7795,(R u86 Z290 86)⟩,⟨(R u26 (R u18 Z1299 18) 26),Z5127,(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2262,Z6135,Z2262,Z2262⟩,⟨Z3191,Z6888,Z3191,Z3191⟩⟩,⟨⟨(R u15 Z525 15),Z4494,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1491,(R Z5609 u100 100),Z1491,Z1491⟩,⟨(R u113 Z2538 113),Z6446,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3300 127),Z7109,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4750 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R (R Z1737 u2 2) u38 38) u42 42) u50 50),(R Z5774 u100 100),(R (R (R (R Z1737 u2 2) u38 38) u42 42) u50 50),(R (R (R (R Z1737 u2 2) u38 38) u42 42) u50 50)⟩,⟨(R u86 Z2794 86),Z6620,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3575,Z7413,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3827,(R Z7682 u110 110),(R u65 Z127 65)⟩,⟨(R u86 Z1110 86),(R Z4990 u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2096,(R Z6016 u110 110),Z2096,Z2096⟩,⟨(R u127 Z3057 127),Z6816,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4102 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1376,(R Z5154 u100 100),Z1376,Z1376⟩,⟨(R Z2342 u110 110),Z6236,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3225,(R Z6966 u108 108),Z3225,Z3225⟩⟩,⟨⟨Z589,Z4539,Z589,Z589⟩,⟨(R u26 Z1513 26),Z5659,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2610 49),Z6492,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3373,(R Z7166 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z749 79),Z4810,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1812 u100 100),Z5824,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2849 127),(R Z6678 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3619,Z7458,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3866,Z7709,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u88 Z1161 88),(R (R Z5017 u76 76) u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2182 106),Z6052,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3108,(R Z6834 u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4166,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u20 Z1402 20),Z5437,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6290,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),Z6998,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4588 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5707,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u20 Z2667 20),Z6547,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3437,Z7324,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z766 15),(R Z4860 u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1841 u40 40),Z5859,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u104 Z2897 104),Z6708,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3660,(R Z7584 u110 110),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,Z7630,(R u65 Z22 65)⟩,⟨(R Z965 u84 84),Z4902,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5959,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2953 113),Z6745,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z269 u2 2) u38 38),Z3990,(R Z7762 u108 108),(R (R Z269 u2 2) u38 38)⟩,⟨(R Z1282 u90 90),(R Z5053 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2238 u108 108),Z6099,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3162 127),Z6871,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4432 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,Z5495,Z1447,Z1447⟩,⟨(R u113 Z2526 113),Z6412,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),Z7079,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z703,(R Z4733 u76 76),Z703,Z703⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5747,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),Z6592,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3524,Z7356,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R Z7656 u110 110),(R u65 Z70 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z4958 u76 76),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u104 Z2013 104),Z5991,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3018,Z6784,Z3018,Z3018⟩⟩,⟨⟨Z300,(R Z4064 u76 76),(R Z7812 u110 110),Z300⟩,⟨(R u26 (R u18 Z1306 18) 26),Z5137,(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2300,Z6147,Z2300,Z2300⟩,⟨Z3197,Z6919,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z555 79),Z4506,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1495,(R Z5615 u100 100),Z1495,Z1495⟩,⟨(R u113 Z2569 113),Z6460,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3320,Z7116,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z734 15),(R Z4758 u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1770,(R Z5778 u100 100),Z1770,Z1770⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6628,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3589,Z7422,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z139,Z3831,Z7686,Z139⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5001 u76 76),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2107 u42 42),Z6022,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3071,Z6820,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z344 79),(R Z4110 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1388,Z5167,Z1388,Z1388⟩,⟨Z2347,Z6248,Z2347,Z2347⟩,⟨(R Z3229 u110 110),Z6973,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u15 Z619 15),Z4548,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u86 Z1528 86),(R Z5668 u100 100),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2624 113),Z6512,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3380,Z7172,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z753 79),Z4833,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1817,Z5828,Z1817,Z1817⟩,⟨Z2859,(R Z6684 u108 108),Z2859,Z2859⟩,⟨Z3635,(R Z7480 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3875,Z7720,(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5030 u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6060,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R Z3118 u108 108),Z6838,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u88 Z396 88),Z4182,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u26 Z1406 26),(R Z5444 u100 100),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6311,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),(R Z7028 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4646,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5713 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2694 u100 100),(R Z6555 u110 110),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3454,Z7330,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z787 79),(R Z4865 u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1885,Z5864,Z1885,Z1885⟩,⟨(R u88 Z2903 88),Z6719,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3666,Z7589,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,Z7634,(R u65 Z26 65)⟩,⟨(R u20 (R u18 Z972 18) 20),(R Z4909 u76 76),(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5970,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2965,Z6766,Z2965,Z2965⟩⟩,⟨⟨(R u86 Z276 86),Z4007,Z7773,(R u86 Z276 86)⟩,⟨Z1287,Z5091,Z1287,Z1287⟩,⟨Z2248,Z6112,Z2248,Z2248⟩,⟨(R u127 Z3166 127),(R Z6877 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u26 Z471 26),Z4458,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1468,Z5504,Z1468,Z1468⟩,⟨(R u113 Z2530 113),(R Z6432 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3274 63),Z7097,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z718,(R Z4740 u76 76),Z718,Z718⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5751,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2753,Z6600,Z2753,Z2753⟩,⟨Z3540,(R Z7391 u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,(R Z7663 u110 110),(R u1 Z92 1)⟩,⟨(R u86 Z1053 86),(R Z4963 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5996,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u63 Z3031 63),Z6791,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4078 u76 76),(R (R Z7843 u108 108) u110 110),(R u15 Z309 15)⟩,⟨Z1362,Z5143,Z1362,Z1362⟩,⟨Z2316,(R Z6155 u110 110),Z2316,Z2316⟩,⟨Z3203,Z6929,Z3203,Z3203⟩⟩,⟨⟨Z569,(R Z4515 u100 100),Z569,Z569⟩,⟨Z1500,Z5643,Z1500,Z1500⟩,⟨(R u113 Z2575 113),(R Z6474 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3325,Z7125,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z739 15),Z4766,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1786,(R Z5782 u100 100),Z1786,Z1786⟩,⟨(R u63 Z2814 63),Z6662,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3596,(R Z7430 u110 110),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z159,Z3845,(R Z7693 u110 110),Z159⟩,⟨Z1142,(R Z5007 u76 76),Z1142,Z1142⟩,⟨(R u106 Z2113 106),Z6027,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3093,(R Z6825 u110 110),Z3093,Z3093⟩⟩,⟨⟨Z354,(R Z4118 u76 76),Z354,Z354⟩,⟨Z1393,Z5180,Z1393,Z1393⟩,⟨Z2364,Z6263,Z2364,Z2364⟩,⟨(R u63 Z3235 63),Z6979,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4566 u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u86 Z1535 86),Z5681,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2635 113),Z6521,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3395,Z7297,Z3395,Z3395⟩⟩,⟨⟨Z758,(R Z4849 u100 100),Z758,Z758⟩,⟨Z1826,Z5832,Z1826,Z1826⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6695 u110 110),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3642,(R Z7573 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3880,(R Z7726 u108 108),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5035 u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2191,Z6068,Z2191,Z2191⟩,⟨(R Z3122 u108 108),Z6845,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u1 Z408 1),Z4326,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u26 Z1410 26),Z5460,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2467,Z6328,Z2467,Z2467⟩,⟨(R u127 Z3257 127),Z7036,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z676,Z4686,Z676,Z676⟩,⟨(R Z1627 u24 24),Z5726,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6560,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3460,(R Z7338 u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z794 79),Z4878,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1894 u38 38),Z5870,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2920 49),(R Z6726 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3684,Z7594,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3756,Z7640,(R u65 Z30 65)⟩,⟨(R u20 Z980 20),(R Z4916 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1989,Z5979,Z1989,Z1989⟩,⟨Z2992,(R Z6775 u110 110),Z2992,Z2992⟩⟩,⟨⟨(R u86 Z285 86),Z4026,(R Z7790 u108 108),(R u86 Z285 86)⟩,⟨(R u26 Z1295 26),Z5098,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2252,Z6124,Z2252,Z2252⟩,⟨Z3183,Z6881,Z3183,Z3183⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4470,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1478,Z5508,Z1478,Z1478⟩,⟨(R u113 Z2534 113),Z6439,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3294 127),Z7105,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z722 u110 110),(R Z4746 u76 76),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1712,(R Z5764 u100 100),Z1712,Z1712⟩,⟨(R (R (R Z2779 u22 22) u38 38) u50 50),(R Z6612 u108 108),(R (R (R Z2779 u22 22) u38 38) u50 50),(R (R (R Z2779 u22 22) u38 38) u50 50)⟩,⟨Z3564,Z7396,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R (R Z7678 u108 108) u110 110),(R u65 Z116 65)⟩,⟨Z1075,(R (R Z4981 u76 76) u100 100),Z1075,Z1075⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6008,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u127 Z3049 127),Z6808,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4090 u76 76),(R Z7847 u108 108),(R u15 Z318 15)⟩,⟨Z1369,(R Z5149 u100 100),Z1369,Z1369⟩,⟨Z2338,Z6160,Z2338,Z2338⟩,⟨Z3216,Z6935,Z3216,Z3216⟩⟩,⟨⟨Z585,Z4530,Z585,Z585⟩,⟨(R u26 Z1506 26),Z5651,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2596 49),Z6482,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3353,Z7144,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z744 79),Z4802,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1791,(R Z5786 u100 100),Z1791,Z1791⟩,⟨(R u127 Z2834 127),Z6668,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3615,(R Z7440 u110 110),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3860,Z7702,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1154 u24 24),(R Z5011 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2135,Z6039,Z2135,Z2135⟩,⟨Z3097,Z6829,Z3097,Z3097⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4142,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u26 Z1397 26),Z5188,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6276 u108 108),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3244 63),Z6989,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4575 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1542,Z5698,Z1542,Z1542⟩,⟨(R u20 Z2654 20),Z6535,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3417,Z7306,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z762 15),Z4855,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1833,Z5855,Z1833,Z1833⟩,⟨Z2886,Z6703,Z2886,Z2886⟩,⟨Z3652,Z7577,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3884,Z7731,(R u65 Z232 65)⟩,⟨Z1235,(R Z5045 u76 76),Z1235,Z1235⟩,⟨Z2203,(R Z6083 u108 108),Z2203,Z2203⟩,⟨(R u63 Z3126 63),(R Z6852 u110 110),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4350,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u20 Z1414 20),(R Z5467 u100 100),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R Z2478 u40 40),Z6338,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3261 127),Z7057,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z690,Z4704,Z690,Z690⟩,⟨(R Z1631 u24 24),Z5730,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2707 49),Z6571,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3465,Z7343,Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4891,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1900 102),Z5890,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2929 49),Z6730,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3701,Z7604,Z3701,Z3701⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31477 ok31477)
