import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s37810 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8657969249) (lf 8707745989688981749780) (lf 57349)) (node (lf 12684861595) (lf 878301994572759086) (lf 12684861595) (lf 12684861595)) (node (lf 9224227824150619963546) (lf 7600896313666168111132) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443580645) (lf 11409285162) (lf 16443580645) (lf 16443580645))) (node (node (lf 13490004103) (lf 3506477) (lf 16375513124) (lf 13490004103)) (node (lf 30239724199943) (lf 113262784528460) (lf 30239724199943) (lf 30239724199943)) (node (lf 98531217821732469624815622) (lf 8855274923874838855732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389533805) (lf 14094426194) (lf 8389533805) (lf 8389533805))) (node (node (lf 10035172900632860393480) (lf 3539291) (lf 7453331383668640809016) (lf 10035172900632860393480)) (node (lf 131403384971407) (lf 7379508356586416799760) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092016033906830) (lf 9150666034429723279432) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867123) (lf 7231970428395444469768) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838921751) (lf 878304191582781456) (lf 129757942218856) (lf 5838921751)) (node (lf 1098979476296319124) (lf 7896017195049270280216) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16846119115) (lf 860290892316508172) (lf 16846119115) (lf 16846119115)) (node (lf 8255266875) (lf 7231952416195958210572) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1597579) (lf 3318163) (lf 1062940778772611108) (lf 1597579)) (node (lf 221199) (lf 878304193998700596) (lf 221199) (lf 221199)) (node (lf 4094074909) (lf 1116978477548535836) (lf 4094074909) (lf 4094074909)) (node (lf 16040911015) (lf 860290895269298232) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476770955) (lf 3506491) (lf 8707755006783841157158) (lf 11476770955)) (node (lf 15637733513) (lf 1135020366734786638) (lf 15637733513) (lf 15637733513)) (node (lf 57729259987013) (lf 8265105214304626065460) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960527) (lf 1099008064269221996) (lf 7449960527) (lf 7449960527))) (node (node (lf 1187977) (lf 3309929) (lf 8707773031077955321912) (lf 1187977)) (node (lf 92487031319405306755432466) (lf 8043681215233716191248) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131956429357200) (lf 1135030259721961548) (lf 131956429357200) (lf 131956429357200)) (node (lf 136905641205941) (lf 127552476479496) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 31337759285257) (lf 1080971122617221136) (lf 31337759285257) (lf 31337759285257)) (node (lf 135801968418967) (lf 9150422813661565763608) (lf 135801968418967) (lf 135801968418967)) (node (lf 778331) (lf 765693306889125908) (lf 778331) (lf 778331)) (node (lf 14020102025499227553852) (lf 8707745985290935238668) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 10000343173) (lf 3277077) (lf 11945787428) (lf 10000343173)) (node (lf 1564815) (lf 107214598144054) (lf 1564815) (lf 1564815)) (node (lf 175925887434784) (lf 9297969756748374245422) (lf 175925887434784) (lf 175925887434784)) (node (lf 16712016103) (lf 12617244732) (lf 16712016103) (lf 16712016103))) (node (node (lf 5167620109) (lf 3227975) (lf 7305793452179133595690) (lf 5167620109)) (node (lf 1053937981793255562) (lf 1135030262339436640) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 58829174317131) (lf 1008906378532192310) (lf 58829174317131) (lf 58829174317131)) (node (lf 13577380161132323242088) (lf 6567707497755597504520) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013756563) (lf 3408249) (lf 8707773033276978577468) (lf 12013756563)) (node (lf 31339638579221) (lf 9150548910053085855760) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728661) (lf 12818571300) (lf 1728661) (lf 1728661)) (node (lf 16577880247) (lf 828739301008506892) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269787) (lf 1008895936929988632) (lf 1269787) (lf 1269787)) (node (lf 66524279119897) (lf 9150512885654113337368) (lf 66524279119897) (lf 66524279119897)) (node (lf 942181) (lf 105015708942372) (lf 942181) (lf 942181)) (node (lf 139104664527037) (lf 846758097832935444) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11208417415) (lf 3178789) (lf 891820483057057828) (lf 11208417415)) (node (lf 10805780625) (lf 1008913531397734458) (lf 10805780625) (lf 10805780625)) (node (lf 11953940561512800755778) (lf 8265069182209072152622) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16846266603) (lf 1098986069003329604) (lf 16846266603) (lf 16846266603))) (node (node (lf 3154239495) (lf 3440975) (lf 8560136024794692288562) (lf 3154239495)) (node (lf 1351139265865924620) (lf 9297843639466133225488) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 59928551710733) (lf 8855446063959214129210) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679251) (lf 8707610875103090622472) (lf 7852679251) (lf 7852679251))) (node (node (lf 12147925139) (lf 3506559) (lf 9003056050843736145988) (lf 12147925139)) (node (lf 64325524299797) (lf 8264843990133075312664) (lf 64325524299797) (lf 64325524299797)) (node (lf 118211661586583) (lf 9127583752) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283577) (lf 6567806579146423091212) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8043618171440365453450) (lf 107212853313564) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 67623924949035) (lf 9297942725255005323292) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925283) (lf 134153237332004) (lf 1925283) (lf 1925283)) (node (lf 2105535) (lf 7231925398996240449556) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249050865) (lf 9002902902068126203924) (lf 77978150488493595035746308)) (node (lf 103914654638221) (lf 900827139535339566) (lf 103914654638221) (lf 103914654638221)) (node (lf 499771) (lf 9297996768450533867548) (lf 499771) (lf 499771)) (node (lf 16443547845) (lf 1098983323848310826) (lf 16443547845) (lf 16443547845))) (node (node (lf 10268844169) (lf 3506479) (lf 6936741474914936373286) (lf 10268844169)) (node (lf 10847144907794593103878) (lf 123158389325900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113812943986823) (lf 8265042163909842763828) (lf 113812943986823) (lf 113812943986823)) (node (lf 139104396091621) (lf 1098993770618060882) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1224996691971768328) (lf 3440993) (lf 9002857885863061717048) (lf 1224996691971768328)) (node (lf 16174669969) (lf 8855247882485865283600) (lf 16174669969) (lf 16174669969)) (node (lf 16175079631) (lf 1008919572671742028) (lf 16175079631) (lf 16175079631)) (node (lf 13724918087124272316468) (lf 8707709954294892953608) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14429659287) (lf 89619861962768) (lf 14429659287) (lf 14429659287)) (node (lf 31339772796967) (lf 9297969744653746339864) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843419) (lf 945860934504169484) (lf 1843419) (lf 1843419)) (node (lf 16980599003) (lf 8707691942095406694412) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1089541) (lf 3211529) (lf 846770192460890148) (lf 1089541)) (node (lf 1319067) (lf 927848737702264884) (lf 1319067) (lf 1319067)) (node (lf 103916399665309) (lf 8855446047466539712540) (lf 103916399665309) (lf 103916399665309)) (node (lf 9076870068535266164902) (lf 945860937456959544) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476885643) (lf 3440961) (lf 129753513033766) (lf 11476885643)) (node (lf 15637880969) (lf 1080981571400237142) (lf 15637880969) (lf 15637880969)) (node (lf 1477237857281687560) (lf 9150593965840568942644) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16175194319) (lf 6272523563778688778248) (lf 16175194319) (lf 16175194319))) (node (node (lf 1812111379) (lf 3408241) (lf 129754720993336) (lf 1812111379)) (node (lf 102816485367955) (lf 9298059812248247402512) (lf 102816485367955) (lf 102816485367955)) (node (lf 63228026183699) (lf 8265105228598277226574) (lf 63228026183699) (lf 63228026183699)) (node (lf 16443547829) (lf 666609713080860684) (lf 16443547829) (lf 16443547829))) (node (node (lf 84122774184073) (lf 702645107102547992) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925142) (lf 8265042148516679974936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827035) (lf 882786897200971796) (lf 1827035) (lf 1827035)) (node (lf 16980599029) (lf 8707754992490189996044) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 13221666949) (lf 3424537) (lf 846777889042399268) (lf 13221666949)) (node (lf 2214830097) (lf 1008906383028650038) (lf 2214830097) (lf 2214830097)) (node (lf 175930450837536) (lf 9150422825756193669166) (lf 175930450837536) (lf 175930450837536)) (node (lf 16712016101) (lf 1098981670956818492) (lf 16712016101) (lf 16712016101))) (node (node (lf 702640716170477700) (lf 3424585) (lf 8560181056392919564330) (lf 702640716170477700)) (node (lf 2885984269) (lf 1135039060579942512) (lf 2885984269) (lf 2885984269)) (node (lf 99739700883462732043010058) (lf 8855446061760190873654) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657395039200706664) (lf 9002677715489687502856) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1220629) (lf 3539321) (lf 134153036005436) (lf 1220629)) (node (lf 64325524299827) (lf 8855446040869469945872) (lf 64325524299827) (lf 64325524299827)) (node (lf 2007237) (lf 860264503768612872) (lf 2007237) (lf 2007237)) (node (lf 9150697582724241866934) (lf 909804095509135372) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3959644179) (lf 1134996726496591896) (lf 3959644179) (lf 3959644179)) (node (lf 136901614297269) (lf 8265123213309972791320) (lf 136901614297269) (lf 136901614297269)) (node (lf 106994141370981130044981282) (lf 107764957872164) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056891) (lf 9932406804) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1122313) (lf 3326245) (lf 1062957271447273508) (lf 1122313)) (node (lf 1335331) (lf 1135014320964337722) (lf 1335331) (lf 1335331)) (node (lf 11953940561512599404548) (lf 9150593962542034059310) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040943787) (lf 13288333382) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956871) (lf 3162451) (lf 8707746006181656166450) (lf 9731956871)) (node (lf 61026049810471) (lf 702640711807500304) (lf 61026049810471) (lf 61026049810471)) (node (lf 1495254455082893324) (lf 963880277192048712) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 8255332403) (lf 93467615510536) (lf 8255332403) (lf 8255332403))) (node (node (lf 99516071190661) (lf 109964249595939) (lf 8560199086184591867974) (lf 99516071190661)) (node (lf 101716973740181) (lf 6641611576436974796824) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568553951382) (lf 1062954524547579912) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445854497302812360888) (lf 7305676342096147333132) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537050976269) (lf 981874339434151964) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399648939) (lf 810733699934355484) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876069) (lf 11140849702) (lf 1876069) (lf 1876069)) (node (lf 2023663) (lf 8707664924895688933396) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1335429) (lf 17248952545) (lf 129752305074196) (lf 1335429)) (node (lf 10537312397) (lf 981891932828155950) (lf 10537312397) (lf 10537312397)) (node (lf 8389107771) (lf 8855337961075482624028) (lf 8389107771) (lf 8389107771)) (node (lf 7047274567) (lf 882810542271004722) (lf 7047274567) (lf 7047274567))) (node (node (lf 7379382255801213173892) (lf 3277107) (lf 101166210285606) (lf 7379382255801213173892)) (node (lf 15503646887) (lf 138549404860492) (lf 15503646887) (lf 15503646887)) (node (lf 127008023109831) (lf 963869282075770932) (lf 127008023109831) (lf 127008023109831)) (node (lf 138554573168874) (lf 15839256684) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 9731956873) (lf 3539297) (lf 8560172056890246201400) (lf 9731956873)) (node (lf 32439284441139) (lf 8264961079325340647440) (lf 32439284441139) (lf 32439284441139)) (node (lf 15101141137) (lf 1008923970718318668) (lf 15101141137) (lf 15101141137)) (node (lf 16712114419) (lf 7453376393276635529224) (lf 16712114419) (lf 16712114419))) (node (node (lf 14429642887) (lf 963877532305375248) (lf 14429642887) (lf 14429642887)) (node (lf 11437512781245968597014) (lf 7600878297068635340824) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1794205) (lf 14966423564) (lf 1794205) (lf 1794205)) (node (lf 16846250203) (lf 103363488743436) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 4630585349) (lf 3375377) (lf 11408850980) (lf 4630585349)) (node (lf 1826977) (lf 1008913530995081268) (lf 1826977) (lf 1826977)) (node (lf 103916332548252) (lf 9298239962830412316700) (lf 103916332548252) (lf 103916332548252)) (node (lf 66527500738633) (lf 1044940129259290680) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155085) (lf 3547567) (lf 6936804527508742930474) (lf 1155085)) (node (lf 7181033515) (lf 1080983770423492698) (lf 7181033515) (lf 7181033515)) (node (lf 15638012103) (lf 9298276004821570879540) (lf 15638012103) (lf 15638012103)) (node (lf 16040911055) (lf 7305541231908302716936) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570453523) (lf 3506545) (lf 7453367414664683094076) (lf 5570453523)) (node (lf 6863008549520194945170) (lf 1008885487811264528) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12470512453668770955282) (lf 8855446079352376918102) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147479) (lf 6789068428839538032652) (lf 8121147479) (lf 8121147479))) (node (node (lf 101715631349909) (lf 878304192119652376) (lf 101715631349909) (lf 101715631349909)) (node (lf 3825655861) (lf 927825091357147160) (lf 3825655861) (lf 3825655861)) (node (lf 193522637217886) (lf 14966489108) (lf 193522637217886) (lf 193522637217886)) (node (lf 16980598973) (lf 127552744914956) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 4764803079) (lf 3473693) (lf 1062950674377408548) (lf 4764803079)) (node (lf 270361) (lf 1135007172595253302) (lf 270361) (lf 270361)) (node (lf 614467) (lf 8265042160611307880494) (lf 614467) (lf 614467)) (node (lf 16175145161) (lf 945863680263340100) (lf 16175145161) (lf 16175145161))) (node (node (lf 85771571798148) (lf 3260747) (lf 9003074050948594499626) (lf 85771571798148)) (node (lf 7315218445) (lf 6641512492847125954576) (lf 7315218445) (lf 7315218445)) (node (lf 129206509461643) (lf 9298276005921082507318) (lf 129206509461643) (lf 129206509461643)) (node (lf 1974511) (lf 846751500763168776) (lf 1974511) (lf 1974511))) (node (node (lf 10182836929063844724740) (lf 3391869) (lf 108864805060676) (lf 10182836929063844724740)) (node (lf 33538930286629) (lf 9298239956233342550032) (lf 33538930286629) (lf 33538930286629)) (node (lf 134154513055892) (lf 860285394489851912) (lf 134154513055892) (lf 134154513055892)) (node (lf 70926621024313) (lf 1062926485121433612) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10537361547) (lf 878300893853155356) (lf 10537361547) (lf 10537361547)) (node (lf 12416622745) (lf 9298167903037351002136) (lf 12416622745) (lf 12416622745)) (node (lf 1876163) (lf 111057050353700) (lf 1876163) (lf 1876163)) (node (lf 1007727) (lf 6936723450620822208532) (lf 1007727) (lf 1007727)))) (node (node (node (lf 9739988966106397196292) (lf 3260711) (lf 1062958370958917668) (lf 9739988966106397196292)) (node (lf 417827) (lf 927851487487967304) (lf 417827) (lf 417827)) (node (lf 1026930679425286276) (lf 7379517383576880857140) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023324234301610) (lf 1098987173548294214) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745222791) (lf 3293523) (lf 111062620389426) (lf 11745222791)) (node (lf 1360147563759845390) (lf 9297861653864642740240) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 12322848423038629232654) (lf 1117002666804346952) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16846332147) (lf 97865662087176) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537312389) (lf 734172510832263184) (lf 129755660517446) (lf 10537312389)) (node (lf 134702322573461) (lf 783709903146827800) (lf 134702322573461) (lf 134702322573461)) (node (lf 67626072694811) (lf 666609717040283660) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153058410180968632) (lf 8707628891700623392780) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10478020867438799962124) (lf 1080953531236483100) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 138001394393259) (lf 9297969746852769595420) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047258149) (lf 860288695306485802) (lf 7047258149) (lf 7047258149)) (node (lf 9445859000902036996286) (lf 8560117993903508357140) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 765703198936973348) (lf 1335431)) (node (lf 270363) (lf 1080971124630487086) (lf 270363) (lf 270363)) (node (lf 8389107765) (lf 963856087936237596) (lf 8389107765) (lf 8389107765)) (node (lf 16577798375) (lf 14966734898) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033287691) (lf 3359031) (lf 8707709970787567370278) (lf 5033287691)) (node (lf 1368201) (lf 1008919577168183374) (lf 1368201) (lf 1368201)) (node (lf 8486430125394151096454) (lf 1116991671688069172) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211051) (lf 16376389748) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731940489) (lf 3309923) (lf 108863999754296) (lf 9731940489)) (node (lf 63225878437907) (lf 7379535378184181071888) (lf 63225878437907) (lf 63225878437907)) (node (lf 123159128375440) (lf 1117012562409111628) (lf 123159128375440) (lf 123159128375440)) (node (lf 139104933028069) (lf 8560199052099731406856) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13745439023113) (lf 1008913528579162128) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669491) (lf 9297978751853001097240) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980385949) (lf 1098955282677751820) (lf 16980385949) (lf 16980385949)) (node (lf 2072701) (lf 7305793435686459179020) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483200005) (lf 3490065) (lf 828760191729549348) (lf 2483200005)) (node (lf 1826971) (lf 1116991671687995444) (lf 1826971) (lf 1826971)) (node (lf 138551150149788) (lf 7379508373079091216430) (lf 138551150149788) (lf 138551150149788)) (node (lf 13282160193960349040712) (lf 882810542942093372) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1946296333) (lf 3293509) (lf 103365502009386) (lf 1946296333)) (node (lf 129204361715851) (lf 1080987063388209219) (lf 129204361715851) (lf 129204361715851)) (node (lf 15638012041) (lf 8265042165009354391606) (lf 15638012041) (lf 15638012041)) (node (lf 1974385) (lf 8707493781512778776584) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 3277173) (lf 9002893916859104002108) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 8265069165716397735952) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16309248211) (lf 9298240000213807661152) (lf 16309248211) (lf 16309248211)) (node (lf 16712130791) (lf 8707529812508821061644) (lf 16712130791) (lf 16712130791))) (node (node (lf 828750302635278484) (lf 927848735823216664) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8120639543) (lf 1080947480969445400) (lf 8120639543) (lf 8120639543)) (node (lf 2105569) (lf 105014500835364) (lf 2105569) (lf 2105569)) (node (lf 17249050861) (lf 9003074034455920082956) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 11208302727) (lf 3440927) (lf 12616957988) (lf 11208302727)) (node (lf 794657) (lf 927843788759089210) (lf 794657) (lf 794657)) (node (lf 1663171) (lf 1008901980485681198) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 1044942878508122180) (lf 7315742795) (lf 7315742795))) (node (node (lf 3154255887) (lf 3457357) (lf 9002839868166017318962) (lf 3154255887)) (node (lf 7315365901) (lf 8043465042451602014224) (lf 7315365901) (lf 7315365901)) (node (lf 1053962173196812426) (lf 1008908577555447866) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974509) (lf 1044909887320260616) (lf 1974509) (lf 1974509))) (node (node (lf 99516071190675) (lf 3506557) (lf 127556503011396) (lf 99516071190675)) (node (lf 64325255864357) (lf 6715317487938654404632) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856248672278) (lf 909832137216704520) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775554793) (lf 7231871351402665394188) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698111123) (lf 900827138327379996) (lf 14698111123) (lf 14698111123)) (node (lf 1116994424628740248) (lf 6641611578635998052380) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1892547) (lf 1826852) (lf 1892547) (lf 1892547)) (node (lf 14093889000144529899614) (lf 8707628896098669903892) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 9740205143287027277828) (lf 3326251) (lf 14093533220) (lf 9740205143287027277828)) (node (lf 3557072901) (lf 1080973874818842696) (lf 3557072901) (lf 3557072901)) (node (lf 56630687883271) (lf 9150404814656219037748) (lf 56630687883271) (lf 56630687883271)) (node (lf 68726792478797) (lf 1044946171204460618) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1187857) (lf 3490135) (lf 134152364916786) (lf 1187857)) (node (lf 11745419407) (lf 8043564121643404345360) (lf 11745419407) (lf 11745419407)) (node (lf 16040714443) (lf 9150566955237920948296) (lf 16040714443) (lf 16040714443)) (node (lf 16846315731) (lf 7305739390291907379208) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237015) (lf 810737552788455440) (lf 129755928952906) (lf 1237015)) (node (lf 134702859460757) (lf 9297942723055982067736) (lf 134702859460757) (lf 134702859460757)) (node (lf 12765696389844702937114) (lf 860280996711710732) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8389615675) (lf 7231925394598193938444) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186389) (lf 1134996726765027356) (lf 103914386186389) (lf 103914386186389)) (node (lf 138001260109979) (lf 9150404801462079504412) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852564549) (lf 882798991828877354) (lf 7852564549) (lf 7852564549)) (node (lf 1056893) (lf 8560136008302017871892) (lf 1056893) (lf 1056893)))))) (node (node (node (node (node (lf 155653) (lf 1056881) (lf 9002893894868871446548) (lf 155653)) (node (lf 88521223348365) (lf 837765199141748782) (lf 88521223348365) (lf 88521223348365)) (node (lf 9224227823600260169882) (lf 8264979100320919928860) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638241477) (lf 14966669354) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268778629) (lf 3359023) (lf 1062977062656868388) (lf 10268778629)) (node (lf 56628540203047) (lf 117660831105100) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768159698950) (lf 9150422829054728552500) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584194637) (lf 14093639762) (lf 7584194637) (lf 7584194637))) (node (node (lf 1224988445433233416) (lf 3318163) (lf 7748479288848530505784) (lf 1224988445433233416)) (node (lf 8781505959233624260750) (lf 810727102864588816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101190345) (lf 9298239987019668127816) (lf 15101190345) (lf 15101190345)) (node (lf 68727597867109) (lf 7305757404690416893960) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10268893331) (lf 900799095143424016) (lf 134156257230956) (lf 10268893331)) (node (lf 1098981675319574676) (lf 8264952076524132401176) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14698504347) (lf 882810539720867852) (lf 14698504347) (lf 14698504347)) (node (lf 8255135803) (lf 7305739392490930634764) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1335443) (lf 3326211) (lf 1098969576328445988) (lf 1335443)) (node (lf 188431) (lf 900827139937992756) (lf 188431) (lf 188431)) (node (lf 8389107765) (lf 1134992876326453276) (lf 8389107765) (lf 8389107765)) (node (lf 16577781959) (lf 882810542673657912) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624254603) (lf 3350935) (lf 115459861659686) (lf 13624254603)) (node (lf 1515657) (lf 1135020368882270286) (lf 1515657) (lf 1515657)) (node (lf 40136939708425) (lf 9150548929844295155764) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449731119) (lf 1099008059235991647) (lf 7449731119) (lf 7449731119))) (node (node (lf 1319057) (lf 3342697) (lf 115461069619256) (lf 1319057)) (node (lf 102816619602099) (lf 8265042144118633463824) (lf 102816619602099) (lf 102816619602099)) (node (lf 1728595) (lf 1117024657037197388) (lf 1728595) (lf 1728595)) (node (lf 16712114357) (lf 129751499767816) (lf 16712114357) (lf 16712114357))) (node (node (lf 31338296188937) (lf 1116982327450206224) (lf 31338296188937) (lf 31338296188937)) (node (lf 135801968320663) (lf 9297996766251510611992) (lf 135801968320663) (lf 135801968320663)) (node (lf 778327) (lf 860285395295158292) (lf 778327) (lf 778327)) (node (lf 14020088513050675347516) (lf 9002893890470824935436) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13221568645) (lf 3293461) (lf 1044932977064558628) (lf 13221568645)) (node (lf 1826959) (lf 927848737836482614) (lf 1826959) (lf 1826959)) (node (lf 175930450870328) (lf 7379517380278345973806) (lf 175930450870328) (lf 175930450870328)) (node (lf 15638257865) (lf 14966816828) (lf 15638257865) (lf 15638257865))) (node (node (lf 81000833945388945089052676) (lf 3260743) (lf 107763548586026) (lf 81000833945388945089052676)) (node (lf 1053944578863022218) (lf 1135030264486920288) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 58829979623499) (lf 1116992771199696950) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657386792662171752) (lf 7231790284410349322248) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161240211) (lf 3424633) (lf 9002920938456868274236) (lf 14161240211)) (node (lf 64325255864371) (lf 8265123208911926280208) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443400389) (lf 107764958093380) (lf 16443400389) (lf 16443400389)) (node (lf 16577781975) (lf 846753699786424332) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946378251) (lf 1008913529116033048) (lf 1946378251) (lf 1946378251)) (node (lf 8120639513) (lf 8265105198911463276568) (lf 8120639513) (lf 8120639513)) (node (lf 942183) (lf 101161445556260) (lf 942183) (lf 942183)) (node (lf 16980549821) (lf 882786895388770324) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 13355901063) (lf 3195173) (lf 909834881834975268) (lf 13355901063)) (node (lf 15100813465) (lf 1080966176089964602) (lf 15100813465) (lf 15100813465)) (node (lf 11953832472922519257092) (lf 9150512897748741242926) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906726091) (lf 909835989198389318) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301723143) (lf 3457359) (lf 9002857882564526833714) (lf 5301723143)) (node (lf 1351139265865875468) (lf 6420169578360718196752) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 59928551661581) (lf 9150593969139103825978) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679219) (lf 6936741458422261956616) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321931657349) (lf 107212584542232) (lf 9003074065242245660740) (lf 86321931657349)) (node (lf 64324987297813) (lf 8855139800492854706200) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 14966390792) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641238713) (lf 6789167508031340363788) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1286173) (lf 927831143905607708) (lf 1286173) (lf 1286173)) (node (lf 11585104750433446281258) (lf 6715425576528734748700) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1990851) (lf 134148203995172) (lf 1990851) (lf 1990851)) (node (lf 2056439) (lf 7305712375291212873748) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1106053) (lf 17249050849) (lf 111060607123476) (lf 1106053)) (node (lf 10805813389) (lf 95668450983982) (lf 10805813389) (lf 10805813389)) (node (lf 4094124061) (lf 900805692481929244) (lf 4094124061) (lf 4094124061)) (node (lf 1099008067021611204) (lf 1098971775352168490) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 110511187435657) (lf 3522863) (lf 8707628905994274553894) (lf 110511187435657)) (node (lf 10847144912192639614982) (lf 131952334995532) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127008023060679) (lf 8855337974269622157364) (lf 127008023060679) (lf 127008023060679)) (node (lf 1135039063399416036) (lf 15570821224) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731956877) (lf 3473761) (lf 7305793459875714990136) (lf 9731956877)) (node (lf 1974417) (lf 9150395787665754980368) (lf 1974417) (lf 1974417)) (node (lf 15101190289) (lf 1080977167783411788) (lf 15101190289) (lf 15101190289)) (node (lf 13724936101522781798452) (lf 7453367386077380771848) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12282159251) (lf 107212048007184) (lf 12282159251) (lf 12282159251)) (node (lf 30239992635415) (lf 6863008534118911098904) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980386011) (lf 945832893937762316) (lf 16980386011) (lf 16980386011)) (node (lf 16980598971) (lf 9002839847275296391180) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 872488965) (lf 3293449) (lf 882798990016725028) (lf 872488965)) (node (lf 1319063) (lf 963877534721294388) (lf 1319063) (lf 1319063)) (node (lf 139100906021045) (lf 9150593952646429409308) (lf 139100906021045) (lf 139100906021045)) (node (lf 1908841) (lf 12819300408) (lf 1908841) (lf 1908841))) (node (node (lf 13624369291) (lf 3473729) (lf 134151559610406) (lf 13624369291)) (node (lf 127555698213000) (lf 1135024766928781398) (lf 127555698213000) (lf 127555698213000)) (node (lf 13490512069) (lf 9298167918430513791028) (lf 13490512069) (lf 13490512069)) (node (lf 16175194287) (lf 6789032397843495747592) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422724115) (lf 3441009) (lf 134152767569976) (lf 3422724115)) (node (lf 133603213615283) (lf 927820693310636048) (lf 133603213615283) (lf 133603213615283)) (node (lf 12470512453668972421186) (lf 8265123242996786741326) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 9298276040563618513076) (lf 6124985642184786214924) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 101715094462613) (lf 878287699444989976) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 8855337958876459368472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827031) (lf 891817739512496148) (lf 1827031) (lf 1827031)) (node (lf 139105067245757) (lf 111060070252556) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 882786900221427845) (lf 3490073) (lf 882806686598234148) (lf 882786900221427845)) (node (lf 270365) (lf 1008913531129298998) (lf 270365) (lf 270365)) (node (lf 1597507) (lf 900815588086579246) (lf 1597507) (lf 1597507)) (node (lf 15638241481) (lf 891820491177246788) (lf 15638241481) (lf 15638241481))) (node (node (lf 79174300680324) (lf 3162443) (lf 8707755008982864412714) (lf 79174300680324)) (node (lf 7315218469) (lf 1135043456478969976) (lf 7315218469) (lf 7315218469)) (node (lf 99740291179273090748661770) (lf 9150593966940080570422) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192107241) (lf 765686706262540296) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 29139004497941) (lf 3187075) (lf 8707908141265799938108) (lf 29139004497941)) (node (lf 29140480991253) (lf 9150593946049359642640) (lf 29140480991253) (lf 29140480991253)) (node (lf 1613973) (lf 666607518017028104) (lf 1613973) (lf 1613973)) (node (lf 2039929) (lf 945832893064970252) (lf 2039929) (lf 2039929))) (node (node (lf 3959644171) (lf 1135014318682636312) (lf 3959644171) (lf 3959644171)) (node (lf 12416639129) (lf 8855419023669752184856) (lf 12416639129) (lf 12416639129)) (node (lf 1892581) (lf 107758515421220) (lf 1892581) (lf 1892581)) (node (lf 1056879) (lf 1044916484390027284) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13745036271623) (lf 3162407) (lf 1098986069003108388) (lf 13745036271623)) (node (lf 303139) (lf 109956263641123) (lf 303139) (lf 303139)) (node (lf 15369576645) (lf 9298167915131978907694) (lf 15369576645) (lf 15369576645)) (node (lf 16846250187) (lf 14966898758) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892722831) (lf 3195219) (lf 9002893911361545863218) (lf 13892722831)) (node (lf 1360112928808026126) (lf 7600761199080276983824) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1495254455082844172) (lf 981894675969966152) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 7718199347) (lf 8560054936911655288840) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268876933) (lf 123156241842243) (lf 9002920943954426413126) (lf 10268876933)) (node (lf 134702591025331) (lf 6715398552731947221016) (lf 134702591025331) (lf 134702591025331)) (node (lf 1108007568553853078) (lf 1098983321566609416) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315284664) (lf 7453250294686092181516) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85835946946058649289785356) (lf 981891931620196380) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 103916399648923) (lf 8264952078723155656732) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315726437) (lf 14966636582) (lf 7315726437) (lf 7315726437)) (node (lf 2023615) (lf 9002812830075578630164) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1597573) (lf 1157563659344281824) (lf 134150351650836) (lf 1597573)) (node (lf 12684861589) (lf 1008901984982138926) (lf 12684861589) (lf 12684861589)) (node (lf 68723570860061) (lf 9150485866255372320796) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 891817741525762098) (lf 7047274535) (lf 7047274535))) (node (node (lf 1138699) (lf 3309875) (lf 7231970444888118886438) (lf 1138699)) (node (lf 127005875364007) (lf 138551552344140) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023044231) (lf 981883680853688372) (lf 127008023044231) (lf 127008023044231)) (node (lf 138554371817700) (lf 15838576735) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1187983) (lf 3162467) (lf 8707746009480191049784) (lf 1187983)) (node (lf 63225610018867) (lf 8855256889685120040976) (lf 63225610018867) (lf 63225610018867)) (node (lf 16174882961) (lf 1117010363385823308) (lf 16174882961) (lf 16174882961)) (node (lf 136905641320629) (lf 108860778528776) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14429905047) (lf 981874338628845584) (lf 14429905047) (lf 14429905047)) (node (lf 11437512780695877238806) (lf 8264961083723387158552) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16980336797) (lf 1044940126306500620) (lf 16980336797) (lf 16980336797)) (node (lf 16846250171) (lf 8560136003903971360780) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409392645) (lf 3408145) (lf 1044928579017981988) (lf 1409392645)) (node (lf 1269911) (lf 1080962877555081268) (lf 1269911) (lf 1269911)) (node (lf 138551150198964) (lf 9298275991627431346204) (lf 138551150198964) (lf 138551150198964)) (node (lf 66528037642313) (lf 1062954527768805432) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1140957195) (lf 3178821) (lf 101166478721066) (lf 1140957195)) (node (lf 90068884532267569981440010) (lf 1135026963804553306) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13490512009) (lf 9150422830154240180278) (lf 13490512009) (lf 13490512009)) (node (lf 16040911023) (lf 7453115184498247565320) (lf 16040911023) (lf 16040911023))) (node (node (lf 82814444134824463330082835) (lf 3539313) (lf 107764756545596) (lf 82814444134824463330082835)) (node (lf 8929061901273753084066) (lf 1080943082922934288) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14698602707) (lf 9150666042126304673878) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 7231790286609372577804) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715094446217) (lf 900827138058944536) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339772813337) (lf 963853888912982040) (lf 31339772813337) (lf 31339772813337)) (node (lf 1585337444088922144) (lf 1044916484390510612) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 141304224719085) (lf 129751768203276) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4765048839) (lf 3490077) (lf 1098979471933243428) (lf 4765048839)) (node (lf 6509830169) (lf 1135014320695902262) (lf 6509830169) (lf 6509830169)) (node (lf 680003) (lf 9150485876150976970798) (lf 680003) (lf 680003)) (node (lf 16712016073) (lf 13154902084) (lf 16712016073) (lf 16712016073))) (node (node (lf 1171471) (lf 3293515) (lf 6936804531906789441586) (lf 1171471)) (node (lf 4093943821) (lf 6715299469142098378768) (lf 4093943821) (lf 4093943821)) (node (lf 1053962173398212802) (lf 900822185156345914) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175177961) (lf 882780298319003656) (lf 16175177961) (lf 16175177961))) (node (node (lf 10182836931262867980292) (lf 3416479) (lf 8707755023276515573828) (lf 10182836931262867980292)) (node (lf 33538930286613) (lf 9298275985030361579536) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 860290892048072712) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943288) (lf 1098955282677268492) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550643867) (lf 878301993364799516) (lf 12550643867) (lf 12550643867)) (node (lf 16711622837) (lf 9150666008041444212760) (lf 16711622837) (lf 16711622837)) (node (lf 1876131) (lf 115461539381284) (lf 1876131) (lf 1876131)) (node (lf 1007711) (lf 7231871355800711905300) (lf 1007711) (lf 1007711)))) (node (node (node (lf 9740205138888510980100) (lf 3309863) (lf 1098987168514752548) (lf 9740205138888510980100)) (node (lf 1368227) (lf 963880284506996808) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 819754093328646196) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 1098987168514957382) (lf 1941613) (lf 1941613))) (node (node (lf 13892706439) (lf 3342675) (lf 115460666966066) (lf 13892706439)) (node (lf 11745452199) (lf 6641611572038928285712) (lf 11745452199) (lf 11745452199)) (node (lf 12322920488879339945998) (lf 1135017065582264392) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662515) (lf 9002812823478508863496) (lf 16443662515) (lf 16443662515))) (node (node (lf 12147990677) (lf 878287698908119056) (lf 134153707094086) (lf 12147990677)) (node (lf 103916265447573) (lf 7600842268271616311320) (lf 103916265447573) (lf 103916265447573)) (node (lf 67626072629275) (lf 105012755988492) (lf 67626072629275) (lf 67626072629275)) (node (lf 2056315) (lf 9002776796880513089548) (lf 2056315) (lf 2056315))) (node (node (lf 10478020865789331144716) (lf 1080971123422527516) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 138001394393243) (lf 7379517370382741323804) (lf 138001394393243) (lf 138001394393243)) (node (lf 7852630117) (lf 860290894329774122) (lf 7852630117) (lf 7852630117)) (node (lf 8658067577) (lf 8707691946493453205524) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 801731996492808228) (lf 1597575)) (node (lf 270351) (lf 1135002774548742190) (lf 270351) (lf 270351)) (node (lf 499741) (lf 981870486714155036) (lf 499741) (lf 499741)) (node (lf 15638257863) (lf 1044940128856637490) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033517067) (lf 3424567) (lf 107763280150566) (lf 5033517067)) (node (lf 1908903) (lf 1008919579315667022) (lf 1908903) (lf 1908903)) (node (lf 8486466154191170060422) (lf 1135006070465986612) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211047) (lf 1062977068226936936) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715085) (lf 3342691) (lf 8560181064089500958776) (lf 10805715085)) (node (lf 92484965266054652776169490) (lf 8264979093723850162192) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 131955221397648) (lf 1135026961187029068) (lf 131955221397648) (lf 131955221397648)) (node (lf 16980582645) (lf 8707773004689676255240) (lf 16980582645) (lf 16980582645))) (node (node (lf 31337759301641) (lf 1080943082922598416) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802102669463) (lf 7379535382582227583000) (lf 135802102669463) (lf 135802102669463)) (node (lf 2072733) (lf 105013292859412) (lf 2072733) (lf 2072733)) (node (lf 68727329366077) (lf 7748515293456293724172) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630683653) (lf 3522833) (lf 846774590507466788) (lf 4630683653)) (node (lf 1237135) (lf 1135006073083625524) (lf 1237135) (lf 1237135)) (node (lf 1564859) (lf 810743595539005486) (lf 1564859) (lf 1564859)) (node (lf 13282196222757368004680) (lf 882808887433527356) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 42333143965709) (lf 3342661) (lf 8560136020396645777450) (lf 42333143965709)) (node (lf 129205167022219) (lf 1080987068958376032) (lf 129205167022219) (lf 129205167022219)) (node (lf 1044945627757707400) (lf 8855337975369133785142) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129856946281) (lf 9002641686692668473352) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161191059) (lf 3309941) (lf 108864268189756) (lf 14161191059)) (node (lf 1482805) (lf 9150512881256066826256) (lf 1482805) (lf 1482805)) (node (lf 8929206034056095482002) (lf 9298276029010826690656) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 747674506507878412) (lf 16712130775) (lf 16712130775))) (node (node (lf 828746454143238280) (lf 963859940656201752) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 66524279136281) (lf 1116976278525280280) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843361) (lf 105014769303588) (lf 1843361) (lf 1843361)) (node (lf 141304224653501) (lf 765693303332306964) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13355786375) (lf 3473695) (lf 1044938474622779428) (lf 13355786375)) (node (lf 10805813401) (lf 927848738104918074) (lf 10805813401) (lf 10805813401)) (node (lf 1728707) (lf 1080959575597350958) (lf 1728707) (lf 1728707)) (node (lf 7315742763) (lf 1044942872669577284) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301739535) (lf 3490125) (lf 7231970451485188653106) (lf 5301739535)) (node (lf 1351112876378849292) (lf 8264825971336519286800) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 8634058124478159274122) (lf 1116994970222952506) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974505) (lf 1062924286098178056) (lf 1974505) (lf 1974505))) (node (node (lf 10268876947) (lf 3539325) (lf 129755526299716) (lf 10268876947)) (node (lf 64325255864341) (lf 7379400274593406222360) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104422856248573974) (lf 945860934235734024) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775554745) (lf 91268860657676) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12550627467) (lf 85767007526940) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 7379481341585722294300) (lf 1531963) (lf 1531963)) (node (lf 1892515) (lf 127556167467044) (lf 1892515) (lf 1892515)) (node (lf 2105595) (lf 9002776801278559600660) (lf 2105595) (lf 2105595)))) (node (node (node (lf 84122371432583) (lf 3375405) (lf 1062964968028782628) (lf 84122371432583)) (node (lf 6778429477) (lf 1117002671837872200) (lf 6778429477) (lf 6778429477)) (node (lf 98531217821735768226848834) (lf 9297978767246163886132) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8389501035) (lf 1062960575552520266) (lf 8389501035) (lf 8389501035))) (node (node (lf 9346855575561) (lf 3359067) (lf 9003056040948131495986) (lf 9346855575561)) (node (lf 16040452239) (lf 8264925050528321617936) (lf 16040452239) (lf 16040452239)) (node (lf 13893197967) (lf 8855446071655795523656) (lf 13893197967) (lf 13893197967)) (node (lf 16846315699) (lf 101164197019656) (lf 16846315699) (lf 16846315699))) (node (node (lf 1677910035) (lf 878300893047848976) (lf 134153975529546) (lf 1677910035)) (node (lf 846777897163571348) (lf 6715425574329711493144) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14698569931) (lf 765688908842614796) (lf 14698569931) (lf 14698569931)) (node (lf 8255332443) (lf 97865930522636) (lf 8255332443) (lf 8255332443))) (node (node (lf 10537361557) (lf 1135014318951071772) (lf 10537361557) (lf 10537361557)) (node (lf 7010609527555859234970) (lf 9297978754052024352796) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852564517) (lf 891817740988891178) (lf 7852564517) (lf 7852564517)) (node (lf 8658034801) (lf 9002857866071852417044) (lf 8658034801) (lf 8658034801)))))) (node (node (node (node (node (lf 286725) (lf 1056865) (lf 7453376399873705295892) (lf 286725)) (node (lf 103914654638229) (lf 878304193596047406) (lf 103914654638229) (lf 103914654638229)) (node (lf 1548349) (lf 8855274910680699322396) (lf 1548349) (lf 1548349)) (node (lf 16443613413) (lf 1044940128319766570) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187370117) (lf 3408175) (lf 1099005860212703268) (lf 110511187370117)) (node (lf 10846928735012479320070) (lf 119859854393420) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 118211393167559) (lf 9297996781644673400884) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389501005) (lf 1044950575089516626) (lf 8389501005) (lf 8389501005))) (node (node (lf 1224996691971784716) (lf 3375457) (lf 103366441533496) (lf 1224996691971784716)) (node (lf 1433745) (lf 7896017190651223769104) (lf 1433745) (lf 1433745)) (node (lf 16174932169) (lf 9298276015816687157320) (lf 16174932169) (lf 16174932169)) (node (lf 68727597867061) (lf 103363220307976) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10268893319) (lf 900799095143686160) (lf 9003074085033454960744) (lf 10268893319)) (node (lf 1098981675520925844) (lf 8855247886883911794712) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 16846119067) (lf 891817738975625228) (lf 16846119067) (lf 16846119067)) (node (lf 16980599027) (lf 7453313345080875483148) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1597587) (lf 3350935) (lf 801734195516096548) (lf 1597587)) (node (lf 778255) (lf 98966985867316) (lf 778255) (lf 778255)) (node (lf 68723570810909) (lf 8265069172313467502620) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577781927) (lf 882806688410271800) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 3375425) (lf 8707809049979369701414) (lf 11476787339)) (node (lf 1908921) (lf 981902379597906006) (lf 1908921) (lf 1908921)) (node (lf 57729259986953) (lf 9150566944242804670516) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194347) (lf 5460866824533992112136) (lf 16175194347) (lf 16175194347))) (node (node (lf 1204243) (lf 3285391) (lf 8560235107285029503032) (lf 1204243)) (node (lf 100617462112403) (lf 8855337954478412857360) (lf 100617462112403) (lf 100617462112403)) (node (lf 63228026216531) (lf 1135039055815114828) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980549861) (lf 134149546344456) (lf 16980549861) (lf 16980549861))) (node (node (lf 10330428900450345598996) (lf 1134996725959720976) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 7010591510958326464662) (lf 900803493458673688) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778319) (lf 860290892853379092) (lf 778319) (lf 778319)) (node (lf 14020102025498824900668) (lf 108861046964236) (lf 14020102025498824900668) (lf 14020102025498824900668)))) (node (node (node (lf 10000375941) (lf 3326229) (lf 1062947375842476068) (lf 10000375941)) (node (lf 8191210140627507527822) (lf 963877534855512118) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1441222253529727008) (lf 9150404811357684154414) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 136905372803301) (lf 1044940129527726140) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 86321394720901) (lf 3293511) (lf 8560172049193664806954) (lf 86321394720901)) (node (lf 8633913991695749628042) (lf 1117024662070427760) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033081278475) (lf 9150512902146787754038) (lf 50033081278475) (lf 50033081278475)) (node (lf 1657395039200723052) (lf 81372987424776) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 14161436819) (lf 3449251) (lf 127555966140476) (lf 14161436819)) (node (lf 33538661834789) (lf 9150566924451595370512) (lf 33538661834789) (lf 33538661834789)) (node (lf 14161584277) (lf 127556167467103) (lf 14161584277) (lf 14161584277)) (node (lf 16577781943) (lf 882782497342259212) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959660571) (lf 1080971123154092056) (lf 3959660571) (lf 3959660571)) (node (lf 12416639157) (lf 8855401009271242670104) (lf 12416639157) (lf 12416639157)) (node (lf 876579) (lf 105015977410596) (lf 876579) (lf 876579)) (node (lf 16980484285) (lf 891794094777729044) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 13356032135) (lf 3260709) (lf 13153894436) (lf 13356032135)) (node (lf 15100813457) (lf 1080971125435793466) (lf 15100813457) (lf 15100813457)) (node (lf 97926681079912863791333380) (lf 8265123225404600696878) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906726059) (lf 945864786217418822) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301985295) (lf 3490127) (lf 7748515314347014651954) (lf 5301985295)) (node (lf 1433647) (lf 6641530507245635469328) (lf 1433647) (lf 1433647)) (node (lf 1495237412451287052) (lf 9298167921729048674362) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7986896979) (lf 7231889363602151653384) (lf 7986896979) (lf 7986896979))) (node (node (lf 99516339658901) (lf 89620667195420) (lf 7748542346939895201862) (lf 99516339658901)) (node (lf 93091568025198314593337364) (lf 9150287705672744402968) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951430) (lf 1044940126038065160) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956185273) (lf 6936741460621285212172) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 33537051025429) (lf 927848736091652124) (lf 33537051025429) (lf 33537051025429)) (node (lf 11585104750433446281242) (lf 6862999529118679597084) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1990819) (lf 860280998456541222) (lf 1990819) (lf 1990819)) (node (lf 2056431) (lf 97866467393556) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1138821) (lf 17249018097) (lf 8707773011286746021908) (lf 1138821)) (node (lf 12684894365) (lf 107214061273134) (lf 12684894365) (lf 12684894365)) (node (lf 8389107771) (lf 7600959364060951412764) (lf 8389107771) (lf 8389107771)) (node (lf 1892455) (lf 860288695843356722) (lf 1892455) (lf 1892455))) (node (node (lf 13490069641) (lf 3162419) (lf 8707664934791293583398) (lf 13490069641)) (node (lf 12282355879) (lf 131954482479180) (lf 12282355879) (lf 12282355879)) (node (lf 118210990497927) (lf 9150485879449511854132) (lf 118210990497927) (lf 118210990497927)) (node (lf 1135039063399416036) (lf 15570108511) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731956877) (lf 3490145) (lf 7453367412465659838520) (lf 9731956877)) (node (lf 16107552912) (lf 9297969740255699828752) (lf 16107552912) (lf 16107552912)) (node (lf 16174932113) (lf 1117005965339246668) (lf 16174932113) (lf 16174932113)) (node (lf 13724936103172250566708) (lf 107761266884616) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 14429642899) (lf 927831143100301328) (lf 14429642899) (lf 14429642899)) (node (lf 65424633258023) (lf 7379517368183718068248) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101288605) (lf 12818939916) (lf 15101288605) (lf 15101288605)) (node (lf 16846315739) (lf 7231970430594467725324) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1409359877) (lf 3326217) (lf 891806189405683748) (lf 1409359877)) (node (lf 1319055) (lf 981891933230809140) (lf 1319055) (lf 1319055)) (node (lf 139100906021021) (lf 9298167905236374257692) (lf 139100906021021) (lf 139100906021021)) (node (lf 66527500755017) (lf 12348809272) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13624500363) (lf 3506497) (lf 6936777505910978658346) (lf 13624500363)) (node (lf 1400875) (lf 1008926174237950042) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 9150666023434607001652) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943823) (lf 6936606350433440595976) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570207763) (lf 3457393) (lf 9003074058645175894072) (lf 5570207763)) (node (lf 102816619585683) (lf 963849490866470928) (lf 102816619585683) (lf 102816619585683)) (node (lf 12470404365078690807826) (lf 9150593980134220103758) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2023543) (lf 6272559594774731063308) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462601) (lf 878300893584719896) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653868811560468630) (lf 9150485864056349065240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827023) (lf 12819005460) (lf 1827023) (lf 1827023)) (node (lf 16980599021) (lf 9002920912068589207564) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1105927) (lf 3522841) (lf 891813885987192868) (lf 1105927)) (node (lf 6509830173) (lf 1080971125167358006) (lf 6509830173) (lf 6509830173)) (node (lf 565315) (lf 7600959373956556062766) (lf 565315) (lf 565315)) (node (lf 136905372803273) (lf 909834889686761540) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 85771571798154) (lf 3195211) (lf 129753781469226) (lf 85771571798154)) (node (lf 4093992973) (lf 1135043458626453624) (lf 4093992973) (lf 4093992973)) (node (lf 99740291233317385788735498) (lf 9298167919530025418806) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194349) (lf 801715503818375176) (lf 16175194349) (lf 16175194349))) (node (node (lf 83417800140907063963435012) (lf 3219847) (lf 9003074060844199149628) (lf 83417800140907063963435012)) (node (lf 64324987412517) (lf 9298167898639304491024) (lf 64324987412517) (lf 64324987412517)) (node (lf 2007189) (lf 105012487553032) (lf 2007189) (lf 2007189)) (node (lf 70926621122665) (lf 9395535884) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 6107389979) (lf 878297595318222876) (lf 6107389979) (lf 6107389979)) (node (lf 16711622839) (lf 8855446045267516456984) (lf 16711622839) (lf 16711622839)) (node (lf 1925349) (lf 108864469516324) (lf 1925349) (lf 1925349)) (node (lf 1056863) (lf 1062930883167944724) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13745036271621) (lf 3211559) (lf 13288128548) (lf 13745036271621)) (node (lf 319523) (lf 109956263641155) (lf 319523) (lf 319523)) (node (lf 13490495621) (lf 9298276001523035996206) (lf 13490495621) (lf 13490495621)) (node (lf 16846250155) (lf 1044943978019749958) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745222795) (lf 3227987) (lf 108863597101106) (lf 11745222795)) (node (lf 1360147563759878182) (lf 8264843985735028801552) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 1695823) (lf 1008916274136842312) (lf 1695823) (lf 1695823)) (node (lf 111830139851395719213236274) (lf 8707628889501600137224) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12147957909) (lf 138549404860483) (lf 115462009143366) (lf 12147957909)) (node (lf 103915996995733) (lf 6862972505321892069400) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798001593970114710) (lf 1098953083654496264) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121531563521933496) (lf 93467883945996) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10477894764999764770828) (lf 1008895937198424092) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 138001394393267) (lf 8855247889082935050268) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852597349) (lf 1062954526560845862) (lf 7852597349) (lf 7852597349)) (node (lf 1958111) (lf 6936804515414115024916) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 9003056024455457079316) (lf 1138823)) (node (lf 12684861581) (lf 1008913530592428078) (lf 12684861581) (lf 12684861581)) (node (lf 499765) (lf 9298059818845317169180) (lf 499765) (lf 499765)) (node (lf 6912794663) (lf 12819251250) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885787659) (lf 3326259) (lf 7305757421183091310630) (lf 2885787659)) (node (lf 8486322024707295297670) (lf 963883583041880142) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489772093634) (lf 1008905279020564532) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 138554573168868) (lf 15839518828) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 88520417976457) (lf 3195235) (lf 9002893914660080746552) (lf 88520417976457)) (node (lf 32439150206995) (lf 9150404794865009737744) (lf 32439150206995) (lf 32439150206995)) (node (lf 16175079569) (lf 1008926169741606988) (lf 16175079569) (lf 16175079569)) (node (lf 16980549875) (lf 8707754990291166740488) (lf 16980549875) (lf 16980549875))) (node (node (lf 7896026202252887867526) (lf 981891930814890000) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107957927) (lf 8855256894083166552088) (lf 101717107957927) (lf 101717107957927)) (node (lf 2072801) (lf 1062954524816015372) (lf 2072801) (lf 2072801)) (node (lf 16846119099) (lf 8707709956493916209164) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2483134469) (lf 3440913) (lf 1062942977795899428) (lf 2483134469)) (node (lf 1269903) (lf 1080971125033140276) (lf 1269903) (lf 1269903)) (node (lf 1135011022429913244) (lf 6715425586424339398702) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 108807751488355205487820872) (lf 1098983324787834936) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 42333143932939) (lf 3195205) (lf 8707691958588081111082) (lf 42333143932939)) (node (lf 102816082649227) (lf 1135026965952036954) (lf 102816082649227) (lf 102816082649227)) (node (lf 15638012101) (lf 900819986133090358) (lf 15638012101) (lf 15638012101)) (node (lf 16040714415) (lf 76974940848136) (lf 16040714415) (lf 16040714415))) (node (node (lf 10134659219) (lf 3424627) (lf 8560172059089269456956) (lf 10134659219)) (node (lf 8929043885775664726162) (lf 1116971880478769168) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 8855446081551400173658) (lf 16309215443) (lf 16309215443)) (node (lf 7986667575) (lf 7453151215494289850380) (lf 7986667575) (lf 7986667575))) (node (node (lf 6789122479188201341064) (lf 89620398833688) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524279136309) (lf 981868287690899480) (lf 66524279136309) (lf 66524279136309)) (node (lf 1585337444088922144) (lf 1062954525352886292) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249050869) (lf 134149814779916) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 9597689991) (lf 3522845) (lf 882808885621522468) (lf 9597689991)) (node (lf 270353) (lf 900827140340645946) (lf 270353) (lf 270353)) (node (lf 1614019) (lf 9298059828740921819182) (lf 1614019) (lf 1614019)) (node (lf 9150666052579048063176) (lf 13154115652) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1140973579) (lf 3342667) (lf 101167015591986) (lf 1140973579)) (node (lf 7315365925) (lf 7379382255796850196496) (lf 7315365925) (lf 7315365925)) (node (lf 981897982089117834) (lf 9150485882748046737466) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175177961) (lf 891787497707962376) (lf 16175177961) (lf 16175177961))) (node (node (lf 10182836931263069331460) (lf 3441021) (lf 111063828348996) (lf 10182836931263069331460)) (node (lf 64325524332597) (lf 6420169582758764707864) (lf 64325524332597) (lf 64325524332597)) (node (lf 65426781003847) (lf 882810539452432392) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259515448) (lf 6272640659568023879692) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698127515) (lf 837759151358033948) (lf 14698127515) (lf 14698127515)) (node (lf 136901614280857) (lf 9298239960631389061144) (lf 136901614280857) (lf 136901614280857)) (node (lf 1925351) (lf 1564708) (lf 1925351) (lf 1925351)) (node (lf 974959) (lf 6567806583544469602324) (lf 974959) (lf 974959)))) (node (node (node (lf 9740205143286557491204) (lf 3326247) (lf 13556596772) (lf 9740205143286557491204)) (node (lf 1400995) (lf 981894683016511560) (lf 1400995) (lf 1400995)) (node (lf 47834058006599) (lf 8264961099116549947444) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727060930667) (lf 13556768842) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13892968591) (lf 3359063) (lf 127555295051826) (lf 13892968591)) (node (lf 11745452175) (lf 7379481334988652527632) (lf 11745452175) (lf 11745452175)) (node (lf 12322920488879339913230) (lf 9150512912042392404040) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880275) (lf 6936804508817045258248) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147925125) (lf 783715955024183312) (lf 8707908146763358076998) (lf 12147925125)) (node (lf 134702859493557) (lf 8264925054926368129048) (lf 134702859493557) (lf 134702859493557)) (node (lf 12765570287405265141786) (lf 76972189581324) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 8389615723) (lf 6789203536828359393292) (lf 8389615723) (lf 8389615723))) (node (node (lf 10478020867438799912972) (lf 1116982328255512604) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 102816351084699) (lf 819740899189112860) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315693637) (lf 846770194809847850) (lf 7315693637) (lf 7315693637)) (node (lf 8658067569) (lf 9002839851673342902292) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 846767993437601828) (lf 1204363)) (node (lf 778273) (lf 1135014320159031342) (lf 778273) (lf 778273)) (node (lf 1024061) (lf 1008892084881031196) (lf 1024061) (lf 1024061)) (node (lf 15638257831) (lf 1062954527366152242) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 3359035) (lf 8707745999584586399782) (lf 9597722763)) (node (lf 12416508041) (lf 1080977171206242382) (lf 12416508041) (lf 12416508041)) (node (lf 8486466157489704943750) (lf 8265069185507607035956) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 1099005865245966440) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805715085) (lf 3178857) (lf 8707755016679445807160) (lf 10805715085)) (node (lf 92487031319406406334308386) (lf 900799095412162576) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131956429406352) (lf 1080987063388209228) (lf 131956429406352) (lf 131956429406352)) (node (lf 139104933028021) (lf 115457848393736) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 18143619751945) (lf 1080953530431176720) (lf 18143619751945) (lf 18143619751945)) (node (lf 100617327796375) (lf 8264979098121896673304) (lf 100617327796375) (lf 100617327796375)) (node (lf 138553499271324) (lf 81370236092436) (lf 138553499271324) (lf 138553499271324)) (node (lf 114852675792889672658419772) (lf 107761535320076) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4630814725) (lf 3522835) (lf 882803388063301668) (lf 4630814725)) (node (lf 1564823) (lf 1135014320561684532) (lf 1564823) (lf 1564823)) (node (lf 1564855) (lf 8264952088618760306734) (lf 1564855) (lf 1564855)) (node (lf 136905372803303) (lf 891817742196850748) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5167521805) (lf 3162439) (lf 8707709972986590625834) (lf 5167521805)) (node (lf 837765199679471754) (lf 1117015863829921888) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1663051) (lf 9150485880549023481910) (lf 1663051) (lf 1663051)) (node (lf 70926084186217) (lf 666607514057605128) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12013723795) (lf 3342709) (lf 8560181066288524214332) (lf 12013723795)) (node (lf 33538930286643) (lf 9298086833846011674640) (lf 33538930286643) (lf 33538930286643)) (node (lf 1728709) (lf 9298276037806919712880) (lf 1728709) (lf 1728709)) (node (lf 16712130743) (lf 765688905285795852) (lf 16712130743) (lf 16712130743))) (node (node (lf 828750302635278472) (lf 963877532842246168) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3825639449) (lf 1134990677303197720) (lf 3825639449) (lf 3825639449)) (node (lf 843877) (lf 93464864047140) (lf 843877) (lf 843877)) (node (lf 17249050813) (lf 801722100888141844) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 11208351879) (lf 3490079) (lf 1062952873400696868) (lf 11208351879)) (node (lf 10805813393) (lf 963877535123947578) (lf 10805813393) (lf 10805813393)) (node (lf 1613893) (lf 1116988373153185838) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 1062957277017636932) (lf 7181262891) (lf 7181262891))) (node (node (lf 3154239499) (lf 3359055) (lf 7453331380370105925682) (lf 3154239499)) (node (lf 1351139265865924644) (lf 8855121781696298680336) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 59928551710789) (lf 1135009369000869946) (lf 59928551710789) (lf 59928551710789)) (node (lf 2105585) (lf 1098953083654012936) (lf 2105585) (lf 2105585))) (node (node (lf 99516339626131) (lf 3359103) (lf 134153572876356) (lf 99516339626131)) (node (lf 33538661720085) (lf 702645109854011416) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038389123694614) (lf 945830694914506760) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775456441) (lf 8707610877302113878028) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698111115) (lf 89620667269148) (lf 14698111115) (lf 14698111115)) (node (lf 33539064487979) (lf 783712102170083356) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990891) (lf 127550328922148) (lf 1990891) (lf 1990891)) (node (lf 2105591) (lf 6789203541226405904404) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10268778631) (lf 3391789) (lf 15570108452) (lf 10268778631)) (node (lf 10773348927598900822020) (lf 1135017070347386952) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98530627489893313900199942) (lf 7379535397975390371892) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68727060930661) (lf 1098989372571549770) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 18143082815497) (lf 3391835) (lf 9003074055346641010738) (lf 18143082815497)) (node (lf 96218744414351) (lf 9297942718657935556624) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040714439) (lf 9150593976835685220424) (lf 16040714439) (lf 16040714439)) (node (lf 16309182643) (lf 8560117987306438590472) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691192343) (lf 878301992559493136) (lf 9003074068540780544074) (lf 3691192343)) (node (lf 1098981675520925874) (lf 7379508360984463310872) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16846119123) (lf 860285394758287372) (lf 16846119123) (lf 16846119123)) (node (lf 8255332411) (lf 9002812825677532119052) (lf 8255332411) (lf 8255332411))) (node (node (lf 103914386186381) (lf 810743601377476654) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227824150620029098) (lf 7379535384781250838556) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6778560549) (lf 945860936517435434) (lf 6778560549) (lf 6778560549)) (node (lf 8658034785) (lf 7453367392674450538516) (lf 8658034785) (lf 8658034785)))))) (node (node (node (node (node (lf 155655) (lf 17249050873) (lf 108861583835156) (lf 155655)) (node (lf 10805813397) (lf 900815593925050414) (lf 10805813397) (lf 10805813397)) (node (lf 4094124085) (lf 9150422815860589019164) (lf 4094124085) (lf 4094124085)) (node (lf 15906676933) (lf 1044928579018416170) (lf 15906676933) (lf 15906676933))) (node (node (lf 13490004101) (lf 3457327) (lf 1099008059235991588) (lf 13490004101)) (node (lf 10847144912193109418018) (lf 123156241842252) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 127007486189767) (lf 900818886621462580) (lf 127007486189767) (lf 127007486189767)) (node (lf 139104396091627) (lf 1062964968028889170) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1224996691971784712) (lf 3408225) (lf 8707709980683172020280) (lf 1224996691971784712)) (node (lf 1974447) (lf 8264952072126085890064) (lf 1974447) (lf 1974447)) (node (lf 13893181585) (lf 981897974504865868) (lf 13893181585) (lf 13893181585)) (node (lf 13724936103172250681396) (lf 8560136001704948105224) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 12282175639) (lf 900827137522073616) (lf 12282175639) (lf 12282175639)) (node (lf 1499191) (lf 9150395792063801491480) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 909832137485139980) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599019) (lf 101164465455116) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 7158066364012550996100) (lf 3178761) (lf 828755793682972708) (lf 7158066364012550996100)) (node (lf 10551960966120767406094) (lf 107214463926324) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 8389107741) (lf 8265105201110486532124) (lf 8389107741) (lf 8389107741)) (node (lf 15503777959) (lf 891817741928415288) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624270987) (lf 3408193) (lf 127554489745446) (lf 13624270987)) (node (lf 1908873) (lf 1008923977362178134) (lf 1908873) (lf 1908873)) (node (lf 57729259970569) (lf 8855446060660679245876) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194343) (lf 630578717038575624) (lf 16175194343) (lf 16175194343))) (node (node (lf 1543675923) (lf 3375473) (lf 127555697705016) (lf 1543675923)) (node (lf 133602945179827) (lf 9150485859658302554128) (lf 133602945179827) (lf 133602945179827)) (node (lf 50033618214931) (lf 1135043453861691468) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980549813) (lf 8707908112678497615880) (lf 16980549813) (lf 16980549813))) (node (node (lf 10330428900450345598984) (lf 1135014318145765392) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9076653869361651925158) (lf 7600959361861928157208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843423) (lf 882810540257738772) (lf 1843423) (lf 1843423)) (node (lf 139105067245805) (lf 8560181039900245147660) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13221601413) (lf 3375385) (lf 1098976173398310948) (lf 13221601413)) (node (lf 2214830105) (lf 981891933365026870) (lf 2214830105) (lf 2214830105)) (node (lf 175930450870304) (lf 9297978763947629002798) (lf 175930450870304) (lf 175930450870304)) (node (lf 136904835899593) (lf 1098983325056270396) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 702640716170477700) (lf 3342663) (lf 8707746001783609655338) (lf 702640716170477700)) (node (lf 4093992997) (lf 1135039058432458864) (lf 4093992997) (lf 4093992997)) (node (lf 99740291233317385855918146) (lf 8265105215404137693238) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1657395039200723048) (lf 8707529810309797806088) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 129754989428796) (lf 7748434236364146507923)) (node (lf 33538661834773) (lf 9298140877041540218896) (lf 33538661834773) (lf 33538661834773)) (node (lf 16443400341) (lf 134153237332063) (lf 16443400341) (lf 16443400341)) (node (lf 16577650871) (lf 891789696731217932) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107144219) (lf 1116999920173121560) (lf 6107144219) (lf 6107144219)) (node (lf 101717107974297) (lf 9298122867041077215256) (lf 101717107974297) (lf 101717107974297)) (node (lf 942147) (lf 103360468844580) (lf 942147) (lf 942147)) (node (lf 9445872513900345131196) (lf 945837291111481364) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 7305658333200028598407) (lf 3309861) (lf 1044942872669356068) (lf 7305658333200028598407)) (node (lf 1008894837687255184) (lf 1135009371618508858) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 11953940559313576148996) (lf 8855446057362144362542) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943819) (lf 13289119814) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956875) (lf 3539279) (lf 107764085456946) (lf 9731956875)) (node (lf 25841409253391) (lf 7379400270195359711248) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249124496039062568972) (lf 927851479636213832) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7986896947) (lf 7305676339897124077576) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537345173) (lf 107214597963811) (lf 111063962566726) (lf 10537345173)) (node (lf 103916265447603) (lf 9297861658262689251352) (lf 103916265447603) (lf 103916265447603)) (node (lf 999917328870719638) (lf 1044909887320743944) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410315284712) (lf 7231889365801174908940) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 33537319477269) (lf 963877533110681628) (lf 33537319477269) (lf 33537319477269)) (node (lf 11585104750433446215706) (lf 7379508363183486566428) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 8929278100447367282850) (lf 860290894061338662) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056383) (lf 8560090972305744085012) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1204357) (lf 17249018081) (lf 127553281785876) (lf 1204357)) (node (lf 103914386137229) (lf 927848737299611694) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094124061) (lf 8265042150715703230492) (lf 4094124061) (lf 4094124061)) (node (lf 7449944167) (lf 860290894866645042) (lf 7449944167) (lf 7449944167))) (node (node (lf 13490135177) (lf 3195187) (lf 6936804525309719674918) (lf 13490135177)) (node (lf 12282290311) (lf 136352529055820) (lf 12282290311) (lf 12282290311)) (node (lf 127007083520135) (lf 9298059832039456702516) (lf 127007083520135) (lf 127007083520135)) (node (lf 131957302051044) (lf 15571083368) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 9731956873) (lf 3514795) (lf 107764488110136) (lf 9731956873)) (node (lf 1466419) (lf 7379517363785671557136) (lf 1466419) (lf 1466419)) (node (lf 16175079625) (lf 1135020364117164108) (lf 16175079625) (lf 16175079625)) (node (lf 139104933028083) (lf 8707745983091911983112) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159239) (lf 927848735286345744) (lf 12282159239) (lf 12282159239)) (node (lf 11437512781245968695318) (lf 819738700165857304) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 2072795) (lf 9396019212) (lf 2072795) (lf 2072795)) (node (lf 16846315707) (lf 7453331359479384997900) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483101701) (lf 3326221) (lf 945849385739436068) (lf 2483101701)) (node (lf 1564833) (lf 1008905283517022260) (lf 1564833) (lf 1564833)) (node (lf 139100905971869) (lf 9150666010240467468316) (lf 139100905971869) (lf 139100905971869)) (node (lf 66528037642341) (lf 14966784056) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7453250302387237781643) (lf 3522881) (lf 9002812842170206535722) (lf 7453250302387237781643)) (node (lf 3959808043) (lf 1008926176385433690) (lf 3959808043) (lf 3959808043)) (node (lf 110514274869385) (lf 9298239976024551850036) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943791) (lf 7231754255613330292744) (lf 16040943791) (lf 16040943791))) (node (node (lf 3422740499) (lf 3482023) (lf 7305793462074738245692) (lf 3422740499)) (node (lf 133603213631667) (lf 981863889644388368) (lf 133603213631667) (lf 133603213631667)) (node (lf 12470512451469747699730) (lf 9298167932724164952142) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147507) (lf 6567707499954620760076) (lf 8121147507) (lf 8121147507))) (node (node (lf 88520954912905) (lf 878301993096364056) (lf 88520954912905) (lf 88520954912905)) (node (lf 1515577) (lf 9298059816646293913624) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 9932890132) (lf 1843297) (lf 1843297)) (node (lf 139105067180221) (lf 115458116829196) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2617319431) (lf 3391773) (lf 12348489764) (lf 2617319431)) (node (lf 2214797329) (lf 1116999922186387510) (lf 2214797329) (lf 2214797329)) (node (lf 581699) (lf 8043681231726390607918) (lf 581699) (lf 581699)) (node (lf 16712081641) (lf 945863686705791044) (lf 16712081641) (lf 16712081641))) (node (node (lf 85771370446980) (lf 3244363) (lf 8707908131370195288106) (lf 85771370446980)) (node (lf 7315365931) (lf 5756068777307456864272) (lf 7315365931) (lf 7315365931)) (node (lf 129207314800843) (lf 9150666024534118629430) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194345) (lf 828737101985251336) (lf 16175194345) (lf 16175194345))) (node (node (lf 10182836931263069331474) (lf 3375485) (lf 7453376426261984362564) (lf 10182836931263069331474)) (node (lf 64324987412501) (lf 9150666003643397701648) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443285653) (lf 860280996443275272) (lf 16443285653) (lf 16443285653)) (node (lf 66528306077753) (lf 1044912086343516172) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537361555) (lf 810737553593761820) (lf 10537361555) (lf 10537361555)) (node (lf 136901614297241) (lf 9150593950447406153752) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990885) (lf 111063492804644) (lf 1990885) (lf 1990885)) (node (lf 1007735) (lf 1098959680723779604) (lf 1007735) (lf 1007735)))) (node (node (node (lf 40133852274697) (lf 3227943) (lf 1044943972181000228) (lf 40133852274697)) (node (lf 352291) (lf 109964249628744) (lf 352291) (lf 352291)) (node (lf 15369543813) (lf 6863008549512073887796) (lf 15369543813) (lf 15369543813)) (node (lf 15772246187) (lf 1062958376529264710) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706443) (lf 3277139) (lf 9002902918560800620594) (lf 13892706443)) (node (lf 1360147563759878158) (lf 9150287701274697891856) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 12322920488879339946054) (lf 1080973869248512072) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577896691) (lf 7748434226463977652232) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339626117) (lf 878285499884830736) (lf 127556637229126) (lf 99516339626117)) (node (lf 134702859460787) (lf 7379481339386699038744) (lf 134702859460787) (lf 134702859460787)) (node (lf 1794139) (lf 860268902083624972) (lf 1794139) (lf 1794139)) (node (lf 1153058410315186360) (lf 8560054939110678544396) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10478020867438799962132) (lf 1008913529384468508) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 103916399583387) (lf 9150395794262824747036) (lf 103916399583387) (lf 103916399583387)) (node (lf 7047258181) (lf 860285396771553322) (lf 7047258181) (lf 7047258181)) (node (lf 1958079) (lf 101165002326036) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 9003074038853966594068) (lf 1204359)) (node (lf 6936696433977169445004) (lf 1080959579020197934) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4094074909) (lf 927827290380402716) (lf 4094074909) (lf 4094074909)) (node (lf 16040927463) (lf 11946156082) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033271307) (lf 3424565) (lf 103365233573926) (lf 5033271307)) (node (lf 1515687) (lf 981897981551394894) (lf 1515687) (lf 1515687)) (node (lf 7896134315035445444742) (lf 1080962874132234292) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1957999) (lf 16376127604) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 3260771) (lf 7453376419664914595896) (lf 9731940489)) (node (lf 32439284424723) (lf 9297978747454954586128) (lf 32439284424723) (lf 32439284424723)) (node (lf 131956429406408) (lf 1080983764853276748) (lf 131956429406408) (lf 131956429406408)) (node (lf 16443662517) (lf 111059801817096) (lf 16443662517) (lf 16443662517))) (node (node (lf 1253401) (lf 1008895936393117712) (lf 1253401) (lf 1253401)) (node (lf 101717107957911) (lf 9150404799263056248856) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843357) (lf 1098983321835044876) (lf 1843357) (lf 1843357)) (node (lf 9298289549712696230074) (lf 9002857861673805905932) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 4630618117) (lf 3457297) (lf 1098971775351734308) (lf 4630618117)) (node (lf 1564827) (lf 1116991671687872547) (lf 1564827) (lf 1564827)) (node (lf 138551150198940) (lf 6862999539014284247086) (lf 138551150198940) (lf 138551150198940)) (node (lf 13282196226605860044900) (lf 1098979471933562936) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1140957189) (lf 3260741) (lf 7231970447087142141994) (lf 1140957189)) (node (lf 129205167055019) (lf 1080987066810892384) (lf 129205167055019) (lf 129205167055019)) (node (lf 13490495625) (lf 7600959378354602573878) (lf 13490495625) (lf 13490495625)) (node (lf 8855513644349823500462) (lf 8559919828922833928200) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403094675) (lf 3178869) (lf 8707746011679214305340) (lf 10403094675)) (node (lf 8929061900174174208146) (lf 1134986279256686608) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14430134419) (lf 9150666047623862812768) (lf 14430134419) (lf 14430134419)) (node (lf 16712130803) (lf 81373255860236) (lf 16712130803) (lf 16712130803))) (node (node (lf 720660063086346376) (lf 107212584878104) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3825655833) (lf 1008889885857775640) (lf 3825655833) (lf 3825655833)) (node (lf 1585337444088922144) (lf 1098983322371915796) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 141304224719037) (lf 8707908114877520871436) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10134560903) (lf 3359007) (lf 909830483788398628) (lf 10134560903)) (node (lf 6509830161) (lf 102265520750650) (lf 6509830161) (lf 6509830161)) (node (lf 1630403) (lf 963865983540887598) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 14966882372) (lf 1925227) (lf 1925227))) (node (node (lf 1140973575) (lf 3391821) (lf 8707691962986127622194) (lf 1140973575)) (node (lf 7315169293) (lf 684626313297985552) (lf 7315169293) (lf 7315169293)) (node (lf 1053955576127045770) (lf 9298059835337991585850) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17248952557) (lf 9127100424) (lf 17248952557) (lf 17248952557))) (node (node (lf 86321931657363) (lf 3473789) (lf 115461874925636) (lf 86321931657363)) (node (lf 31339638464533) (lf 6641530511643681980440) (lf 31339638464533) (lf 31339638464533)) (node (lf 47834326425623) (lf 891817738707189768) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710259417144) (lf 6936723446222775697420) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12550627475) (lf 878304192388087836) (lf 12550627475) (lf 12550627475)) (node (lf 16711622809) (lf 9298275989428408090648) (lf 16711622809) (lf 16711622809)) (node (lf 1990887) (lf 778276) (lf 1990887) (lf 1990887)) (node (lf 909407) (lf 6789167512429386874900) (lf 909407) (lf 909407)))) (node (node (node (lf 9740205143287027277830) (lf 3244331) (lf 1062960569982205988) (lf 9740205143287027277830)) (node (lf 1466531) (lf 1008916280780783688) (lf 1466531) (lf 1466531)) (node (lf 56630687948871) (lf 8855256909476329340980) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129722712141) (lf 1044946177043005514) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7600842263877932630150) (lf 3424599) (lf 129754318340146) (lf 7600842263877932630150)) (node (lf 16040452267) (lf 783705505100316688) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 8855419050058031251528) (lf 13893198023) (lf 13893198023)) (node (lf 16577880243) (lf 7231952413996934955016) (lf 16577880243) (lf 16577880243))) (node (node (lf 6641530511650192507012) (lf 878297594512916496) (lf 127556905664586) (lf 6641530511650192507012)) (node (lf 134702591025301) (lf 9150368770466037219352) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765696389844703002650) (lf 860278797688422412) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8389615707) (lf 6936777489418304241676) (lf 8389615707) (lf 8389615707))) (node (node (lf 86322065875085) (lf 1116999920441557020) (lf 86322065875085) (lf 86322065875085)) (node (lf 138001260109995) (lf 8264961085922410414108) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315693605) (lf 882810541734133802) (lf 7315693605) (lf 7315693605)) (node (lf 8658067553) (lf 103364025614356) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1335435) (lf 3293443) (lf 11140382756) (lf 1335435)) (node (lf 221207) (lf 878301994975412276) (lf 221207) (lf 221207)) (node (lf 8389107741) (lf 1080949679992700956) (lf 8389107741) (lf 8389107741)) (node (lf 16040911047) (lf 1098983324385181746) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403029131) (lf 3391803) (lf 108862791794726) (lf 10403029131)) (node (lf 15637880999) (lf 1080977173353726030) (lf 15637880999) (lf 15637880999)) (node (lf 1646665) (lf 9150512901047276126260) (lf 1646665) (lf 1646665)) (node (lf 7584210991) (lf 1099005860212703327) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187981) (lf 3211625) (lf 111063023042616) (lf 1187981)) (node (lf 92487031301390908245950482) (lf 7600959357463881646096) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1080987069697294480) (lf 1117015860944044108) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16712114405) (lf 9002956938666584981512) (lf 16712114405) (lf 16712114405))) (node (node (lf 31338296188949) (lf 1080943082922860560) (lf 31338296188949) (lf 31338296188949)) (node (lf 135801968418983) (lf 8855274908481676066840) (lf 135801968418983) (lf 135801968418983)) (node (lf 794719) (lf 860280997248581652) (lf 794719) (lf 794719)) (node (lf 14020102025499227619388) (lf 8560172032700990390284) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 9463472261) (lf 3178773) (lf 891810587452260388) (lf 9463472261)) (node (lf 1826967) (lf 900827140072210486) (lf 1826967) (lf 1826967)) (node (lf 1564847) (lf 9150395804158429397038) (lf 1564847) (lf 1564847)) (node (lf 136904835915977) (lf 12819333180) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5167489029) (lf 3211591) (lf 9002857878166480322602) (lf 5167489029)) (node (lf 1053944579064422562) (lf 1117015865977405536) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 50033081294923) (lf 9298059833138968330294) (lf 50033081294923) (lf 50033081294923)) (node (lf 13577380161132323242088) (lf 6272559592575707807752) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161207443) (lf 3252619) (lf 111063291478076) (lf 14161207443)) (node (lf 31339638579237) (lf 8265105194513416765456) (lf 31339638579237) (lf 31339638579237)) (node (lf 2007251) (lf 105012756471820) (lf 2007251) (lf 2007251)) (node (lf 16577880279) (lf 801717702841630732) (lf 16577880279) (lf 16577880279))) (node (node (lf 828750302635262088) (lf 981891931351760920) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8120639541) (lf 8855364980474223640600) (lf 8120639541) (lf 8120639541)) (node (lf 876645) (lf 105015306240036) (lf 876645) (lf 876645)) (node (lf 16980549869) (lf 828743699055018004) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 13355835527) (lf 3522847) (lf 1098981670956531748) (lf 13355835527)) (node (lf 15100813469) (lf 1008908582051905594) (lf 15100813469) (lf 15100813469)) (node (lf 55530505183301) (lf 1135002771931103278) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040960235) (lf 1098986074036666436) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301723147) (lf 3408207) (lf 103366038880306) (lf 5301723147)) (node (lf 1351139264657915916) (lf 9150269686876188377104) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 42336231399437) (lf 9150566947541339553850) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990771) (lf 91268592222216) (lf 1990771) (lf 1990771))) (node (node (lf 10537312403) (lf 3383707) (lf 8707908145663846449220) (lf 10537312403)) (node (lf 64325524299813) (lf 7895909108658213191704) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804116164807) (lf 12818907144) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283625) (lf 9002758782482003574796) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698373275) (lf 85767007789084) (lf 14698373275) (lf 14698373275)) (node (lf 32439015923739) (lf 8264925057125391384604) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925315) (lf 129755190755364) (lf 1925315) (lf 1925315)) (node (lf 2105583) (lf 6936777493816350752788) (lf 2105583) (lf 2105583)))) (node (node (node (lf 110511187370119) (lf 3457325) (lf 15838576676) (lf 110511187370119)) (node (lf 1368103) (lf 113260637044812) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 8264979113515059462196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727060930637) (lf 1098989367538212938) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10035172900632860393480) (lf 3490139) (lf 7231970454783723536440) (lf 10035172900632860393480)) (node (lf 131403384971431) (lf 6715425569931664982032) (lf 131403384971431) (lf 131403384971431)) (node (lf 13893165199) (lf 9298167929425630068808) (lf 13893165199) (lf 13893165199)) (node (lf 2007157) (lf 8707691939896383438856) (lf 2007157) (lf 2007157))) (node (node (lf 5838675991) (lf 837759150552727568) (lf 127557442535506) (lf 5838675991)) (node (lf 9002857885867424759956) (lf 810731500911099928) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698569883) (lf 860288693293219852) (lf 14698569883) (lf 14698569883)) (node (lf 8255266907) (lf 6936804511016068513804) (lf 8255266907) (lf 8255266907))) (node (node (lf 10537361549) (lf 878300895061114926) (lf 10537361549) (lf 10537361549)) (node (lf 9224227824150620029082) (lf 837755297698627612) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906709733) (lf 12819185706) (lf 15906709733) (lf 15906709733)) (node (lf 1056889) (lf 107762072190996) (lf 1056889) (lf 1056889)))))))
set_option maxRecDepth 524288 in
private def p37810 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44a48279203058e4412901c6d923d31f1434a486b822e085406845c5908244a4303910f089a413c135813b0bd2171423088b3102e244c4778f870146028488f90b30cba1724309886a91df17a4465912b0276181c88785c508c222e44108867209e09ac911801d0ba6173c90190b304fa0b4c19d834d220a481c86a48419082413a230c44d08c121ae14c9090908347f409dc8cb225617a42e985d10b9a21ac827826b108204ec8878607008644a401391e91fde00e491482992122184c90b886110ca205c40e891311de114432c85c891df23bc88f52298dc21b8c891814521a923be47784d8a3d3232c895886b209e210409d854b221d21062e985d106c60d347f790d5008204e4013413ba452232c89585d10b9a48ac430881711d204ec01f80411f0e3fbc26f911f23d2136209dd22b10ce208445c8865103a2104914904f007a113443585e90ba617442e58027024a04ec7f7846702a2127c25081972232024424c811909ee48967c384df223d04ee0928867104222e4430881711d21134465912b0bd204e409d90d522461b8c29784670aa64892915d04f007a09ac2f4827ca43300fc90c5229a09e00f4226826b119644ac2f4922900823fbc1b191f111722084433827ca453413c01e826b10d6232c89585e90ba61744013922711722084433827d06c60d347f7813921a9489e2268468a44b17442e5849f0942126c88c5221832e054290dc25b037121ae435904f006a3e1c910921b2209488e303904f007a443a910c86b209e00f4887860705aa44a290fc0c703ee080c12252198232032a435c86b2432413a90dc05700aa002c7158e2f243548761048115018d486e08b80c7041207f4122521980b24244136805700aa005c00588cb225617a42e985cf1c5638bc13e833b06c60d7c1a68fef220a435419b83e907d642cc12282c9035e081409b8f86a42f09b4465912b0bd2174c2e68607209e44a413e82cb24270b541a69213216521ae827805b2232485c8878607225221ac8fd521790ce208445c844f0bd21284233486b8b9a174c02d91190c2201648488861102e21ac026826d05120b94160520d86be1e6c38548cb8c0a44a490688caa42b096c21848cb9196413c304910f007a09ac30291290bd2174c2e885cd1c5638bc16b82cb05aa3e1c859910505820b0c17a83e921aa09f419d834b1fde01141078137018e467c13081170379484e161910507d243522e2c49f0b89232e82786051195484626e84e3223e028c7c3520f89da13dc88c861100a211fa906c867104222e48278609221e00f422685e9241a447c26e8468a41b413c304910f007a113430091270bd217442e58467093e128425391191df613dc02d849891df23bc8f4520b85ae413a904c74703260ea2903c3e9066d17162e2911f240b02b405190b31f0e480e164904e8b8b171489385ff209e232e8fe91288b8b481490188b91042219c4598817119611342f485cb0126008400a800d1c5638bc25084a722323bec24c849b09da03bc26585c50cba1964859912901521814827912b024202440c4827d048a0d8c0d78feea40b38ac7178037007600c47c38fef1df647d604f91f4a4071134900c5e908d147fe465894b116547f616582d7216602847c351f9a09e181c89491f91f0e02848fdc2cb216547e630382d7225147de465894b10c147d600a800d013a046404891f3835e06a412251f18bf200ec23451ef825a054a8f6c747032615a28f5c24d044e16cc42b895f120947a62b7857b2246479e22986e1025a14c28f2c15323c721948f0c9251081477e3ac875f0fe147760238470a3b705fc39881a70eae4766425890f128d475e05080c6a3a311648e851d5a3a606c40bb51d3826a09140d58176a3a319bc05684d6a39f1e4c1fe51cd814246e617982c0826f05dc00e81350236031a09ac137026a09128d8c0f9237246c4017802d005203448e582111f99472e36c91c98b361a528e1c88d129624da002c613000a18ec8ddd1bb10d546e607c91b1238646e4017802d0052032c0508fbb042a0b3c7e051c78b5a1ad4280519584ee0dc48ca4875830e0f1c0da4825904a21d28e2c873118b240c46251c38052084406851c192be249a8dfc94b119546f640b88bc800b00140008613051146ee4a5891c91b324bc46c48cd917e23328dcc02901a146de0c48244a36b207447751b38c2211fa48fc81b123d46b630191ac9123207444848bf903622fa436c86d129a223a8d8c02f00563d328d7c94d10d946b622a84b508e1234e41088d2a357252c4354877927e21da8d4c6130c75469e08491a5921620de4978836a34706340c880268d2b1a542e68690a343063c0c58026a33f06140c18026a33b0364083519b913a257c4a7519986d204e419a5197817203fa5cbc3bf07620ef45cb519582721bcc19a512183a2075426c510da32a4484271910ca32b138426f9112a263138c898518f8942129c789518d872a0f6286cd0d9231e46328c9cf771e860d347cb518fa31e417c19f90e2a1b343641aa833d06a2411a8c8c7e10fb6074c1ff518f86860d6481d518da31a436686c834906be40e286cd053068a43628c6d04921a60d34884518b80ba018412251898796061c0dd4463889a118a752d1891d4a00ac0178f289d4b462475e80351d494626016803300723a9a8c3c2590889) (ReplayFast.packedGroup 6 0x46621d3c43d074d0eae21e83aa875b10f41d644038876100a1fec43b07f90fee21d83fa852b09cc14a42c384ea0b0a198c27706610cd613b83348a77116c29d449b88ae126a2b6c5ab0ad915ae2d5856a8ad316ac2b443a5887a0e921d4c43d07510ce613b8338866709dc199433784ee0cda162c2750589127622b849c8933115c24c449588ae125224bc457092d135e22c84d689b3116426c45658b5615922b3c5ab0acd161e2d48586a243116489052a588ae4a92950c3cf254149ee13a927aa3db16ac8f648bd84ee22f2904c43d241146b602391aca5671804395524d82560c7c92681529093251442452b182ce06da957c03b08cd4ab60969292a557175c39548f9921e23e244dc945113524ee23388b912754aa617a80a505811a26421893a8d0f1a1c34485e6a54f016403284baa54b0194313849ca54709dc3c58785067103c607880ed004d119e2268466a54310f439e8187075116ce2cf88050b6521564588854a53f0964947529d84c206d294dc78b07f948a605c922903d94a6615b83fc8b6f167c2db46a58d4e1a942f35297887a061c1d252959212250e4a28942a527113401d815124be119a948c45b08aa1542603c41b0812301a947c59f100a16cc9038446a51b116433785e6a51701148eb43ff88760ffa944c229046606d243cc8a310f1189619c8027056a076c20046218c4a18843f8431f84e20c7a943c25b03694a163c583fea37320248dc52838c22014431d928180ea2486490882b920620aa8e0c2610379220e8e08882a4ff036417844018876100293ec43b0f16100293dc66f015a0b0a93cc5990a4149de3f987050f3d49d62f7863aa4e71acc35785e6a4e312ec27e849ca4df2c7405c8c0aa4db49b48ac84a522a149b625384a322dd49ae7c381a11e6d2e5e25385ef08cd2dee5cb8b7b076e0f0c63c4b7b972e2e1c1dc8b7aa4d31f8c3ed876ea4cf06242b45265806e11a2931c229046606da234c5f508d122e648188b8a4c308a411981bc9087240c421525f917621164518844a4bb17542eb8796a4b71a7c06c82eea4b31fd43bb867f0f421b1492bc95112a624a292ac7f704b2494e20e8446a4a31a7c34086c4a49f1fe422245b58b3e20042da524d911a20fa925c0d1100e1fc2924c75d0eca1fc28e1c6e302561c2c8e18320911b252c44652478d021a0c69041bf837e17ec2fb9162837f41a42f9906a837706ec11581bea48b051429d52438b8a22d2920c03108c948fe22b805f01ea127291ec0a309a948ee0ea81d109a948e6452923792be220a91ac59f0b6a07b4919c907109f254c4275231831206f2917c6c7245b470446e40d18f0e1e142f340cd819a0034068522b8146135a914c221020948960e38578a4471a7c363521781461362909c5ff2423198c347520f8b3e096490285b5240f22b4486c90f1219481612c8448a403011409a8026a3fb1e0c0e683e4a3f310ec3c991b98d4a1fc24a6c5a908761e543f848ef809211c2465c63f0ecd22f637e8145066920a61a7812b02a520862f8827c903b185402984808d2301cc2e3c8630b8b2534414413b8b8e04ec8938603221e17fc894920b1f0e219c41088b9103a44142e2813b224e219c41088b90d21207643388211172219440e89390276449c301910f089a413c01e85e908d204ec89386012256180c88785ff2252413c2f485d10b9a1374908911f09b248342bd86e12245171626e911f042a484409d91270bfe44a49058f870b8a3bec420c03f1037046406446918c06443c226904f007a48022e2c13b224e180c887844d209e00f42e885cd0b8a128c42045c78276449c301910f209e00f41358601225617fc89485e90ba6173413e82cb23fa484a09dc62b02760aac82785c70c0e1a448944817823e032a348c5d30b9a0b2c8fe91b92165171e09d8efb209e09ac47788cb225617a42e985cf0d22171c13e833b06c60d7c1a68fef220a435409c8337066a0fa40c990b305923e1c022820f02ee06f413080d08b8f04ec77d910f094e23bc2e3911f08a217a440d469182763bec88784a70c56232c30588ef0b8e447c22885e90ba2172c40b80650936127427e85050d22206e43388211172119a348c13b1df6413c13588ef119644ac2f485d30b9e17347158e2f04fa0cec1b1835f069a1a447f7910521aa1ebc3dd8139066a0e7c3f8481782763bec88784a711de171c88f84510bd2446402891f9102e22f407c80731052206c45a8466a3f322cc23348bd82763bec88c80510c5612ec88784a71196182c47785c7223e114445e91b309da1b6428d47718f161fc23b6c7710fba1db2477c02f209d171e90285d10b9a171c2278841a23213dc26b45c7a40a04ec77d88cb225617a42e885cd0b8e443c303904f2252135c16b8f87008e2104135827d05aa0d8c0679105041e3fba420c861102e22f490784f7094a44622e3d20502763bec25385c51166205c45e85d10b9a483c26b45c58bd2119a09dc13b0b8a47e488745c5919644ac2e286e1224604ec00e85d10b9e210488f80a30af63e1c29d80370aa6232c89586e1224615ec2e385c30bd217442e684d309da13dc88c84a108ce11ec435d1bd1165210609d88411f0e0284859800d209e0b1c435910490831174465862b09be23bc30545c5827621048948607221e171490390b3014202b491252079082)) (q (ReplayFast.packedGroup 6 0x48729a8c1c5081607c2979c41f25e54d3e9618104a69b2c2c5f7824919524d2e20d928ea6931e54200534781b204129a2c59519614c5620f9314a6871de41f34c8d8cca0afa5c3cb87061632328dbc5ab236d4cd63fc9340991b323499a5341888e4cee3d093279232229a98cc255017a4c1a646c5972631058e0b18157004d31e615783e6970f4c6499d8599195a200c63c8b0b19324c6499d825f080a32c433f93270d8a24c449988e5115e4b9c221821b04a20ebc5c380892462328c288850b191a4b4464f5327995a31e458592e58d3e0c1461f4c79993232b498c8405147228dc972842d1906200c12a8683017a4b9c9939307115a229445388ab187e034c11080d701aa036c41c889d10fa246c64f810905c20b8c36286c30d6a46c415688210fa20c0c43083e5051a205418b8c78a5cb3264656840519621fd433f825525ce229c97288aaa67f01bc083533d82ce06ea99dcca92673101494f52c7a58e1b1299acca9080a2c2c999c257251d4c6698c8cad06162c2c1838c3f01b22fbc125843901724cd46548405261204143e5883111ba32649998509193d4c665f7840526322c2c1828c3f19321a0c99bc69f26054c665f78249080a200c64c80bb260e088498c533597de0934202928ea607200c981533389e612fc2c58ca4a663069c4248834a65f0884983532d84fa4cae43488baa34f01bc8d35329a34a16da993c0d9055e041492d9325a46e20c2991c23b03694c863c184bf0af14c7e222931da596069a98dc0e509e94c6697488ad10a6092c64c80bb03e14c5e340921ca62b092c94753138f2a161a4a8c24d017249144a8890b044220dc082531188ea4c3e39a81810ab54c360c383a8a5b71a7496d530b81b613d425286c6a6130364983c44725c60412982c0db02014c0e9749301a59a1b1242ac85512b54bfe0e6878307cd4bf67b682d721994af60f892bd02094bee116823b036d4be60c383aaa5ef0b0420152f5a5c6111a979c7f9088d4bc695e80fea5df1a7427952ed8c4e126a964c7770af148ce451895892a3093491949018ef2254434f82af124e48dc44e92c905dd213691b82ee8d93213448046c38d921f2c36152eb849a16da974c24b25cd4b9648c891b25c94b9e4018446a5cb1e843e886c4a5c720e445652e190fe22aa96fc805088d48ce922923303e14b760e381f0a5b7036c27952d9a58e1b1a96bc91b0d8d4b560f892330b6d4b4e34186c4a5a31a7423a84f4a59f1f2422352cd915e24ca965c84b115912a623a84a8a59308841f352c78b6e4b164868930a587237441852c18d460bc295fc109257b20dc42852bba36a22da95cc7770aed4ade11d81bca56346940835299888a4a0e456890d0b6d499645c885aa4a3009c0ad81b8a483095c05e91a7a34e16da91ac05500ae0912914c81f10b548968d39244a43f089c3ec521d820a1b1441dc83b1265483612d92b0a3d71ddc49251cd81b6041a8e1c7f70b6d46e60a286fd066d46ce48c87a48c4b09dc3124137808a04da8cbc24924512e5e022921e92c3167c8f5495f894a4a0a4aec2712385254e126923492a31fd4928494b8bf648324a2c249232d24fe21f92989273138c932493580622e5a497c787237111a62268468925b113492049258b424892487c44f236520861358820920700fc90e4829807620a2465c739119523fe13a91cc863709c418d42b384de0aca266c451099922c612a919c88f7113c23d4481889e1202145c26d05150a1e1368286851309b4144428584da0a12265c451099509f6135827c864309c4190431d84e20c72232c44d08c914be229852e88fb113c23e447f889e11fa241c44f090514ae229852a8a5b114c29645758b4215d22bcc5a10af113ce2d284f290af22c442b4133916204ca457c8b1115d222e458888a909b22c4426483b916220ea113c90f044d214e487885291b7243c46d48e5921e2392451c90f11fd20e648788389097243c425400991460022434c8a310d120be451882e905b228c41648959146225240fc903103d23c648188f0923724bc49648e3925e238a443c92f110d21fe497887e8ddb25143764897928a225a47bc94511ed23264a288c89233254c4a848fd92a623f246bc95311ad227e4a9889e90fb254c43e491592be2452411c95f104523ee4af88fa91eb257c47a48dd92be237244ec95f113922664af8898922f249449c48cf927e233a42fc94b10bd20564a5881491d3252c47447d992c21f6248ac95d0fb11bb649a86ec8b93245c2e44913922a172242fc9130b91217648d85c890b724642e4422790ba089a42cc85b044d215e42f8226907b2164113482390ae089a099c83d026500264118008903f207c00448199032002240ac815001115de2d085768ab3168c2ac455d8b4615722adc5a30ab513c62d284f089df169427744f58b4a13d2264c4510991131e22884c68a63114c29845b18b3e16c2954c27525514ad612c85b2a53710ec94d52678b56499a946c27525194a1621d9284a48b095c2da5205900a481291dc459247548f622c923ca4571bf4922521788b2485a8f8c44d23e1477622c922a903b113c40e48ef88aa23ba8e7c45523b9466621d91ce860710fc18145018b5a140215ec27505790b0613a82c0857f09d415f447188aa11c226dc45909b5135622c84d489a7116426945a984ee) (q (ReplayFast.packedGroup 6 0x152470a8dd504d60d2c09580b5104209f42fd8e9c816b21844338815108602d40a94d73887610fc1628d931ade36146be8d491ae6361c252834b00a2135c41084ed10c246f44874d879b2635bc6c28d7d1b0e35246b98d79089e09c41a5812b00a2026c4109471903e219aa37c43d087e51b63138065052951ae7158e970e9e3a2aa34c64d0ecd519e2ea80150529485e3319216a8cb0244a31c0150191518621f86d928bf047c186545d86764cb4913544190d209f2a0ecc8303dd37b636d85169bcf13dc8e8447b8c2211ea6f2c57b242d36e602d849a9aef36e421d9441283a379c6f282cb059237b46bb945b8f8a085421b54598daa1a52a2bc21508761f0c21b544b83c6512aa2ac121012150766dc9443287e5072a29c43b087a51460a286fd0671513e331868aa89b010c238544b8f3210daa20cdb905aa0b1ca205449887e511e36d830ca88b249c3635443887610fca1854419bda3794a1fc43b087e3232a1ec20f086150ee21d8215086150e63798332a86f19bc162543597ca10345f85433887610caa18c0a10579478e0a891e3104150be3a583d8a85b12943088051090150ae01c81512853478c13e52758942184493a5427807a4fa2a12c61b0935508e37581310a5d508663883b716f9507e384891710c950766f682d71aed506e3718708a8331f0421954178d3e1b12a0ac419249d504e3bc8914a8232264452540f90064c1e12a9306a6bf1bec9af540d8ef21e82a05c0bb049207c2a04c609239d501e315938709754d8e07293628b9346d42e45405831206daa01c02f0bf60d64a00c0750b8e09f29ffc04f006201d49218462a7fb05fc3fe8253034a212448485b6a7f7201c38d876aa7f3203c3b553f781ce03a401353f5a5c611220e1c0b5038607c29f9c1c50ef20f929f8c74507594fbe4028a3887231cd40c08390a7db05fc3988558a7d70c3c37f8382a7d317f423353e7a342009c19283a8a7cb1a743625201814209d490052d5849a071c96a53e3877605f49f0c73307214f7e9d68516a48f491c69c86851a394f7634087a4a7b7064c2b653d984a6069a9ebc7310ea9050e0e78216827f050c09f8244a7ab45e47d984df22b54f4e3418bd4a7a314cc2b253cf82e6085a9e6c1d30852085a9e5c25108321fe41de8444a6831fe43bb9340a79310ec0e98244a78f074c20053c580de4d129e1c28d06054b7e12c88a525bd4e460c09390a5ff102415792fea783195415553bf86764e5486c53bd87ce111c44f88a6a77702849dcc6650581328e2168ca290ff096496f487b855e1024170887b10fe48dc45582ef0f96111a9dbc1d325094ed61d88b14a76748dc4528448a76308d495484009617245458551c3a3864ebe8d28104a75b126c2804b879002095c5c353ab82b605ac01353a9a652041a9d3c03f018d4e962998568a57f4afc0f553a3809e0a2a9d0c06f034d4e7e33682c2a73b09348e1539b8eee1e829c0d38103dd4e660208090a72f062c1d248e391c6242a9cac13906614e4e0c9856a98c7036c06c8c62a7231cd41c75251a4a206f40dd816b233d494603e8083233e49429c7c01702ed4e363fa82490d024e2e05c921ca713215c473538780d2041a9c2d2c3020d337e3bc877719bd4e0e42a81f0a703214c450537f808a031a9bec91f12254dee29991eca6f307241f2482f905e22ea9b9c91f11694c7698e8448a6c310ec9b0536b8836327a9a7c849269722a422453498c46126a972c84f03e14b4e0c381b8996323dc4844cada69e13ca654c8fd120d32964518578993f111c64cc1f11907214c4564c3f81b604125f7d32b08cd2e1e34e80db243928de51b8cad0a2a32a41848259146e32b428a8ca926962fbc61f8a37195a145465488050b6e4a3c482923711ba28dc656850d193e32645c380e526ca4d7465282ad0b260754658840d2692320a656ca37195a4b942858c9f19321a74401936b26e6237449392d2a6d728dc656880325ca142c64f869d19321a0c3628933115e4b9c20d841d26d62fba9b9c24b17de086c6568a3725ca142c64f869d193213cc25f858d19494d0e0e29342a5cb32a412c8c99195a32a44008a370b6e242c48d868325ca1b129abc1cf03a2009a9a1c41326854d160be81a691bf23f446f4a37946e165c9a24b0b924e1b1251bd345161632a451b8c99017a4d5c12b8b8701b204144188837246e242c2db87cb0fee0bbc65882ad055e320c651c1d324f928e612b85b6946f2c2c6548cad26e6326428e85210d6a03d424f84ed0d0602f44008257147228dc92292411212241c48588f711ae20dc48d84e909d6041436286c3097a00c42f7822301aa1f5434c869b0a0211cc2428ca30aba119c45991bf10be1494266537784b6059c9318216a6eb47fc2335373995a2c2c9b78c3ea6e311cc27a536f9002095c922935b8d3e0364482890b246e20dc48d925b26b604129b6c7f9083a4c629b5c59919614da646e84f2a6cf1cfc3f85365897e4d8e35184f2a6c31e3c1ff935f8dee1fc29aec6a305dd4d6e16886c4a6b318ec9aac91f10c544868908500a69b1e4c200534596162fbc64c934d268a142464f935526af0c1c61f5355849202ec06d8105106e22ac41888dd0d4613cc25f8ca525e6162c6585345a69a4d1464c8cad0cfe1e645858bef01762e1c0668695084e3e529a9c0d90d3e) (ReplayFast.packedGroup 6 0xcec6b48679068a0cfc35d8d53286600f4a3786e69aa700f4a3787c10dcf391471e8e210942119ca1b829d1aa51aee01e946f1ce23a7471a861109420a746b580510dce119a33cd4991c3e10eca1f8def058e506470744818d7619e419d94991ab212046ed834d1c35120619d949928de35a46e68ddf1b7e1b8c2404d69867652641a68359052e38326accdc9069a384233cc6bb28de19e47258e591b92184414c8d55094a00bc13e8863123e18ec6a8c74f052e388a6a0d3550c6d19e635d946f0cf21b8c6d58d411b9a39bc6a884a7291e39ec731886709ba22e44964d51a8de39bca488df11ab2196c9f68dfa9a8336ac6a08ddf007a32b46b4829d1c6609f43a78d4d90c6247c93a4d419b561b8c5f78481853235346a0861104e211342408dcf27da36ec32d948b10b519e622686bb28de19e47368ddb1d36386c01e94531d0a1b8413e886710ca22e448b846708d224e44a584a309ba364c7228d651cee00fc08c80a3042a032233cc44d28de35446e68e131cde09ac01e94531cca1b8413e886110ce219445c8917126a11a4385860d0cf2217a6a8c4a11aa236146ef86e9807a1ba26c2d45309421844226843b087a10fc5f78dd30dc2361414a85d50bae0ce400e8139058a366c6dd803b04de196c93284669b0b1284226843b087a10fc0268015002e016419c8d4d0bba24d416288b31b7609bc7334bef807a1284374cbef04f91aeea37843b087a1ba49be949523c60cec6a88d85002e016419c86f31cbe39c46b58de11d4200c435d827c9b0b478c19d8d51292e10ec21e843f052a175c19c8139024a0ceca398de11b360dac9498dc103423612a39c03d17de20826a8d46f1c22384c6df8e1d007a354441051e3887610fca4c8dbf1c3a51cc2ea82cb23c5354635d82991aa151ce21d843d087e0a5400a82cb28e5526621d843d087e0ccc19885d7002e0a52a1cc43b087a397ca1c8e10a92f10ec21e8e5f1b92397470882d50de60ccc1b78e38a92b51bca49d4931c961294a1e5493a8de12842539484a6fb10ec21e8ddb1d3a3a6c70d86f306660dbc16a8e448dd31ba472c8dab9bb63a6c14c8d6528de39b4251803d1b5639dc26e892d117621a414b827d067e38c2702c0a1058936ae9f68e048dd31ba49be8daaa87b0a646aa537da6fa0a646b4537da9224df46acc2991ab14df69f6829926f937c601e844d0c1a09c421d885d10d2208419f82cb287a49ec6f8829d1a9d524625e943c8c1b51bc21e843f0c1a184414a80591aad50f63f3843b0fde10f421f943d0baa19c414a80150579521614c8d56a87b10ec21f82cb057e0a646a74dab8dd2361614c8d4c8dd351bc21d86e9290a392c6e68e6f007a129ca478e6309ba119445d886910420cec1a5834505ae36ac71e943d1b09523ea3793ed059637eaa42d4851b9235046ef8481291e373a240c0310c221294028844f04e2137432c8465116622ec45a91bd10be20b4240548f8c22113c13893ed1b76196ca45885b0dd614fc6e9548d8baa0a52a45c031094a521e45c84668d7700c42528867117224b427184dd0d7552167298cada86e1294656892ca86f00bc30884a500a210fc45d88b5105a247c039863901f21ae41864cad805e18442528051089e24d445988bb116a46f4416891f121e01d403986390c76093c06d80bd0ff61a0c34e921c8d771844252805110c2219c43191bd1056247c487807500e618e412780db0d7632b29f6c43b087e23e633780ad05891ba621d843f1cbe39c46f08ea1007a129c028861105963824373892d09c613746cb8e7d014650da373c43d117622d44168869123e01d4410863b032e0cec1e0874b07b238d2240c91f121e120437586e90dce01d431c863b0d3a4fb43fd88f90fb139ee017834d1041399e308844f1cf502d66bb946f016a17a430186090c0e10fc21e85cb052a016421d85cd002a0b142e7801706725214026948b290e399aa45cddb1d3638161658e04a90f10ec21f82c51bfe3754252802f290e52261658ea0a90f09bc308844f290e38541a6882110c239ee8de885f121e197432d84ed09ae39eaa43c6e31c2952166b48d4d26fb0b2c6a74d73a6fa18ea6afd3550c71248e0058470816b02d46bb82991abd02d605a8d770fc210f43f580691ae612d4491854b1b5a0a5c3b78e2b03422e3c1dc8bbaa9072eec1db8cc29ae701a4a37843b087a10fc47791cf08e2002c006800f00520a542ea85d70c3a0b1419c8d731d16399c6ea8dad1bfe3854227805104d617c404a834b0256520640a947b90c209f274bc5d509ad248e11e822f036e51ec47740b59aee0a64a408d5f016a11c414c84b50a9651eca4185491b5a014424f8e8b1d2e1844a4285ed124618ec14b946aa90b00b421e882d10d201d40d08e2b07b20cec4108dd4a90710ec3f0843d0fd61d2c3b387230e220ccc6d6849f005a3a2c70a8dd50c220d2c9acc5f126b22082a40cd7728ff51bc733547d805e2082a3dd46f047a10ec117843d032e06dc2a7816d272a399c6af849f00a23a2c74b8e151baa0d34017882128f3171c03a54778b4a0394113547587722b4aa39c2bd1bdd478e15f8dee9b0f04ac1a591e2816b51bc21d843d087e002c006800f005201240218047052a17542eb861d067235cc733843b087e0b1405a8d9b0592367a05acd5f089e10ec21e833900a2)))) (q (q (ReplayFast.packedGroup 6 0xf421d843d1d3a1bcc40d83391c6235ac007801704fa219c42188b902a2119c0cb81a1093e02446b24d5b801e00740654125807a514c152812506c609f443388431172119c24f80cd03c647bc0aa8e29032e06846ad8e0d807e0244702c0150195049601e81251ad609f4433884302a6078c0664dfd807e51926e0c00f1b2700740644d6b887610f419d835706661bcc71a4d579172489a6aac215019901c636f8071023e35ba038c0591aaa03e42bc803d058a0d5c13e886710ca210c415891700e2364c6e08059007a03e41ab827d10ce20ac03888431ad504960928d569ad70d5c01e811728a610ec21e8d5b1ad604b437981531c1a0ce26e0d453022e356c09686e11b4f05441e187089b27016401e80f906ae09f4433882b00e2364c1538d489aab15e401e86df058a514c08f8d3f1b1235bc6bf80991036365a6a8c5a30a5d350e30d86c881330d8c04c460d8bfe183240dc43b087a1bcc1b583328af31b7c1629453061e39646a18d831c9e369c01c881b289235546a8809984fa1b84096845300b209b4430886710ca23a442189170a5e14c48f781510e121c2c398817f0eee071c12387f30eae476c4a3804f1146089c40a80990af1354607c80391b06354402c4d5581f20c3c40d803900b250e472f836b1c46354613e8867105601c408b8d5480e3013c0d0807090370cec1b194388dbf0b1421d843d1b824e542ee836d0dbe360c71c881b058e37da6a7d44112791b7e6c6843d08764e541b68dc10bba1b7c40d8dff058e0a9c722494b87720f0c5b5481b887610fc70246df887a10ec9ca8369067637042e785d7232a00f413e886711721f843f584670ed6127c02c827f05561b2636d86548cef013c03a42c580b209b421d843d0c26252c226803d058a46546e093950dbe0cec1b4882110c2219c432886310be22e448b891f0cee365c2b78d7e8cef18aca30946b00b2184c31b92270e1219dc750456f8e9e1c22162cdad129600f422680590c26514c13682c5104221844338865108622e448b856f23e224d474088e9025a1b848f7815110be14bc29887090e16091c0bf84c30eee24943a786c9034d15be01e882110ce22e4421844d28a610ec21e856f1b12365c09686f3126a119c0a883391a92127c0cb800f002e51522b7c03d1042219c45c88430ade510c2269453087610f46fe8e09025a1bcc0a989350672078c6a7800f003a206a2b7c03d1042219c421856f1aa204940a98e0d83c6373a2b7c86710860164309843b087a04b40a981e30ade0ce46e7c00f003a196e08f80c88adf1b7c379856e858b10ec21e843f06760d8c1ae8331066600742ee86f3058a382472382cb08661f14750456f889a0164136886111d2217c298865b0cba15bc75092171cf9252e187843b087a252c19d939528720d8c6d3494ba8a6393c2298d8300b2184c136843b087a10fc4a58331272a0ccc092801d1b4e1b7c2ee8039058a20846fb886111d2217c298865b0cba15bc72e92171c99252e6c1894b104200e46d3944306da373a4a5cd83087e219c43288631086245c48f8e0d1aaa51844a586b91c25252e72e94531c9e0164309843b087a18e431b849f1296397c1b886f31b4e0ce401c8017025a00fc08b92210121384e08b830c9c1b360c7068e11a8c23972706c0590c2601a4431891f10ca245c6c18e110c6e1ae408f8e0c9c2318ac02c827f1296397c1b582aa9297514c727874f0dc2388c1b3894b1c71383621f830c9bf701cc49086389be3360c1648df69bb7184431c4d7784fa4cac23240599aee0a6c02c4dcd8bba0b126abc12d1aa310ec21e945306721bcc74446bb86b209f233cc03108ce490c039460d8da61952240c8b308cd0a760b681b4816b10ec21e843f057e519c15e4059816a016414e85f10bde372214ece590bfa376a02cc0b51aee120435d8dd500b2396401e946f1cda09f443388b905323594251846680b335dc05a8dd509021aec33c8d51089a00f413e8867117224d424086bb1baa00f413e8863123e51bc21e843f0c1a355c02c829d052a172c2ea8dcd0d721a3a6e6c6370c721d3c2508e269aaf00f413e8867117251bc6ab84a108cd35466bb80b51aa2373413e4d519aee51bc05a8e4b0c22218c48f8d510c6e18e43a784a51c460a746aa4d5190c6247c6bb946f016a392c308843d087e1ae46a8863b094a355402c82951ba7172c2ea868e9aa335446bb46799aee02d4a3794931aee02d46ea867909021aec37480b51cbe18143938d7728de02d472586111ba6218c48f86390d721a526e9c43d087e09f40178d550d260164a464dcf9bee0b1c71c4dcd805e50f26e0c43b087a36ee09c83389b5705fc9eb91d9034935a635c863897df198c8ee46799baa120435d867928fe35a45f78e8a9a9b00f46a6827c9b0b014403a4d698fc21fac72c8e5f1ad2355414e8e230ed232b63a78a368dcf00e40d094008cf3120435d8d851b5619e46568e8a8cf301a437f86790d7651bc73684a7287e37eca378dbb0dce38f26ddc43b07ba12ec63e4daba8de36ec6d594849b770a646b24dab97de3616a378e4b1cb250f46b4c611087a00bc252805104fa219c431882b123e01d431d81970e962dec1ec8e229ab3177439546bb88760ceca4c86bb1b9238446ac83451cbe506471c4d53832e50ba35dc6bb1ba91b9e3e094328d77) (q (ReplayFast.packedGroup 6 0x1ab42f3536b849a20149b554978d021fd4362549581b61a7427a54938d72147aa48c0ab0b061362a47c0a1058552364038766994b1e2c191842b07fe08cc1d249598eee4e6c9a0895904323292a45c7230ed952261ea81b8a90b071ca40c24d03e151fe1259350a8f70ee41db8bcea8e71ff49eb546f8dc60c7aa35c4a1255d519e474852ea8cb0dac19a5461825a50aaa2dc6f30e55479601c91e504f94a2e107928aa8af0fa415e544b86ae09f2a24c7fd25a951062a18766a87b047c9454d5f9abe09f2a1dc7c10d1950e6107937e9c6300e471854378e3610e2a19c08f0379206e135881b10be000ca3d542fa356209aa14c0a10581231e41688c6a803013ca0054198c0e473a9f6c0a1102d4f6e2508e56a44b095c9125389866a100a9bec3bd26e706949658444a6ab047c8eb532f82621bac40d52ed86161a5296cc6130c223c6296bc01d02ed4a56186829706054a4e09c8176a4cb4dcc2334ebf9d7e22d2915c4a7125948862e18708a42f1f148f8c373087147be33282c2a3c7048428c51dd84b2201422492072569248e2d585ad1246125a294c8150a52217a8edd38909e53c662d585ad1bd64a947354ee982720cda763d2c50d893b0617982949d7f247c31a4ea18de604e41b883369d3b1efc2ce447f80a6185423f4e9b8b6e4a543ab4e8b89be489a744c33b08713a1625b944c9d0315343e34e7d8de60cda73bc7cb0b6d39c63918b889cdf1b643464e6d87d210ca733d429029939961f484308d130544344870a9cc7127c9494e5f81ca4d7272cc24d25b1394e10880cc9c9f200c34e82551c9b38f42244e4b90024914723d2c50d8d391640184429c7b4b5c4554e39a64e1e7a71ac6b90d1938ce22d922a9c630d8c13e4e2987760542713c05b092d388e05d82490fea107c64fd32f193d3886398817f0ffe0f0c22488a9109223dc4a181a70ab612943ab4e1f8f2a077c2004e1da52a16da70dc06525d9384e21592849c1320343b7477190121dc26dbc3cb075521769b9863880533824164885d05a600a4021800d1dd20b0c1f48f0490bb21746db85fb1c260d8c01486e108de010c00682d705923bc477482c307b60c8444689370e161e643498f229c2b014c1444e1380860124762485d8092010c42e402980860124014885d825a3b12014c043009200a475e82d71d8e0b243328ebe805300a46db44798db21a52014ce1d1c1217ec1b180431c2a386c70986570dc211b4014845311e624f442e852f0e121d2c70f861108f209f42ea8861102a025c78d860d1e31387e236800b0baa154c24d80431e2538760148e090bf60d8ca204e1b84d609bc76d86651d95385602182d71dad384e70480430cc619bc16b8e0f85923bb2704c0431dad37be6f7834d069e3af26f7cec106c63b326dbc0431e4936b630d84989b4b177416148f187d249ea449c8f11125365e1f482c29afb1f146be41e986c207a48f74d7d8cca1a4a6b7c6650d1d35ae36c868e9acb19bc26c4d498c26013c1444d4787d20cda69fc42d066d132e04b8659099531fe30884a500a211fa637c4a522e130de30993a2903346bc40c44cb89c2132a436c3950669215e27184648af31d1c9ed42a98b9a172c27b849903cb005426b4153806a00bc75740719baa01c4729886d03ca38540a98345069636920a9ce3f007a17f413e88671086218470a8dad0256054c446853f1d021bac205832083cb0e0c6b28d3f03ca31bc70741e7836e0aa40dc41e58bfa00f402c843b087e35ac6db8e471a8e04ac13e88671086054c0f181e703ca15e41c5840b186e107c6a48c8501ba165442b8c7f122216ca6b5cdad0dc617f401e8059087a04ac6b5827d10c2219c432888d1086245c18f81510e120e240cb874b07b238826b5c12b0dc617f401e8d6b04f934fe69f8d809ad721844338865111a210c48b83211052104c385486d9baa01c44368def1c1235f46b78d6b1b2d38266f78381287537bea2b8d8c9b6b17f46d3c03d04f921b66ea8e530bfa00f4038886d1afa35bc095834b1ad6365ca148da69ad71b8c1a5812b1ad521b66ea807128c221b26d1c7ff088a367e4a487549a8b10eca2d486da88621b46cf82cb1b6921b66a28d652886368c43694891c1121b6095886c9b4737bc1658e1c9acb35946d183631c3d35161ba8d449b4f0dd421d843d02a605440f18197086a1c6c1ec486d8dc635aa2dec88d10c10496092886104fa17042de831f10da0a1a092d1ab111a04926b5c0390bf635ac13e4d95a5e6362641188a49aff092c64f4d79823e03326b5c43b10ce2194421891702a6512c3854d65869a0d2c6db4d498bfa00f4226826d050252026a2c43b042a1f0c21a4d3f858e0b546bc943f1b2931be16394431bdd2526457894890370c8444a885c8dbf1ffc3aa8949115e11222bcc43b087a31bc2058be2858b209445d4125850e170c18f409989621952038cdd500e217f47294071a8a610ec21e82c50dbe15e401e8071024a36246b7812d0132365c379881b067235fc6b5800f002e09f443388431172054423381970342127c0488d48813315e436f82c500e204946b794531b1204b469f803d06c61b8413e809910ce219442189171b4d0496a298dad024a3a147098363025a351401e827d0132219c42188b902a2054c23381970342078c24f8dfd1ac9384ea298e85025a) (ReplayFast.packedGroup 6 0x56fe0548244ab7b188414a55bb811e569a709c3231c2656e611983a8ab6f002c00a80ceaaff55fc2a855b5894e3ad296ec0c125b956ce00a849890ab1ddc0e3885492c3071c4b055b18cd20afa412c825127956be3408683193556b613b83acab57239445655a988ea16dc471931a8033006424c55a782da0f440dd55a58112061c1e591c0ab47092c20b8444aa670efca9953f38bae177435b52778296105c1238445115222b4424885327e521560f7885524ed56861de8a36a7bb0ff49ee83feab3f076c160552188ee48a241ed52110795666acc83ac9b3f0f0c9e587051b3d567629a8568ab370f4c39193f8ab3308cc2015597808a05daacac1d308520c8c1ff559384e609dc1d355238cd250a29f9d52303494e069f98413038a4e02ac8c6170ca9526632f868e8d631ac4a4c558f86560ffaa66d141299a44daac6c0130042033aac5cfff200e128c7625589877a4dce1289372ab0b0f14ac25587876254caac2c28d2b094dce0a5841726e5561619383a6ab0715a42b281910931560622d84570ac955fe13b845b0dfa179aabec6530edd55ee0ff80ceaaf32394968557786c24202abac34f208141be83784a320cd55ce13f8390aae314d42b251698a6a47b2788cf1122d2129c8a7556f87ae3822a3fc0c128fd55b607b8244aad70934ab552d581824b52ab5c5b3120e03044279484aad3029416048df91be4d929a8c0c1109e4d42ab3c777038e1e7c42a81ee87c71de41f1529987864a62ab2c919273553c61e994f0aac70fa415f55618ffa16daaafc01d002e03daaaec3232411556e0c983acaab340247e284a51bdd40560c08558a013405480495592109542e028942d118f231c0394def9bde542a35fc6330d7d55661a783632085555e40e8e14aaab106c899555387860edc6675551878a0e12aa7c3231c25553611983acaa9705f4a575351849a4d42aa4c41529c1551e23a87310ab5250648c8940aa8b20042d85009a02a3f2a7e2d0091f89550e31994d0a4db088c27a518fa4da463aaa0d24f264e4e6a830c4a7094a4182a9fc03d244d54f602894df1bb50ca61c08329086d54ee09a8194aa731fbc3f687e9075a0fd412255378e660eec3ab54d1900253442db553588d61ca430551b3890a1ada839c7f920e544368d988a69f0b44347c48f8109ba3e12a99c41729c154c630a8482aa5f137423451d9834e47643aa552d83260eaaa95c017012154a67db8fa109423ea28bacf2722be128c8ba410184ae16dc8d281009c2b185470a55018282540247ec8fd114d4e0e0e393832735549e7919525a2b6128c8b84def9bde3b241a58ef283eb0fa41c041f383e608640fa5523843e07baa90c89b295d547e5d283c319e154761f48436aa3732ec1db8baaaa33085421c4d4786de351a98fd0831db6129c834507384a24c7a81fc34f1f753f168398fc5069e40faa7cc09f29f1545e0218090a0ef41a47a884df20ed5456340868319e5544e0ef8402aa23013ca6a550f8c263524a86d1bb0c71542e6f78edca7c71ffc12893e2aa130944a83c44512921d5aa82d4e1194d540e05e84bf1f55463e790918f1e1954061f58336a9ff1fcc3828754a9fb1ccc0be921ea9f71ff4a31c2530b6d41360059462a097412c8268ecea9f307f4063492d89ba24b26c9c0451b25207643988c5103953de04f81fd019d45f6006917ca9eb3b742519072a9e73b5c83284a320d950460288678a7c74f8ca088444a09b128c82654f18fbe1fa439086490ed11afe3fd86bea9df00b4769529984a24a62a76c2591d3553ae23a855aa9d3069410f81eaa9cf04e419a54e5826a05daa71c4a5094e454aa70d2b5240e461a94cc8052531537e4908072a9bb1d3c8c154db8b2e14726c9c20f1b2605daa6cc13f0a75535e14683aa9b6f0a346db54d5806201cc921892ca9a7074c1ff46bf8e661afc3ab89431255534648594cf92361afa831c8b924553e3e7c784dd1f193d267a4906309c23d127a4c4e309ba3d22a66c4df1f29532e05080caa2fb00540485163a2c645f426f8fb8a99304f419a54c788024f1c0ed80cea98b00c425394c3809e3524a178072a983016c24c54bf8dc604ac190485d90ba11929eec0a90581073e0e7814692b31fe44ac532f88a64cba8d3c24f234d15be2f6856e9b0f00e46c34d4d8bde3532373c3570dcd4f163fa93dc9203093c9e2441188222402984c255261125761a7895ca94f185ca53544b8072512aa1dc60528753a2e01b8e8aa8d717bca35477188761dc20f4c03303d14d960729364a643073499054bd84aa4d1aa5dc42712a152d62fe94b4a943063ca5054b988364ba26dbc1871b6d054e01e8152a7e7104c9f952f384964bcaa5bc263246124fe3c9893e9273113449c4935889a24d28c3c805230d52d601e8464a96710cc21c81d3080548ae2f7922aa7271d1c9c954b18c2e18643f854af8e660e3aa56c5b711c613d2a55c5d90ba21952a54c063092d529e32f85ff0bcd529630f8498a947017c12254a1851e0eaaa4fd49f1fca0d147e4549f86ba0d1c82051e584ba03a412250fb82564792877c61305114026877834d06964022877cfe306c643ba80ad01521f60d8c7f35015869a0d2c80a549da6be0cda4dec251034926ee4dd89bd0bcd526e125825504a22b3a985c69d01b622b4455883911ca246c9858106a933))) (q (ReplayFast.packedGroup 6 0x561633996008e7f1cfcace46cb8d965742ab8c7412b09552e1dd954aaa5b1cfcab8531b8d464c6a9dbc7472a5914a621693b688a7114c29451db8b4a476a938d62124e159de3938384a94b13f4a52567585ae409ab39c4d3015d42f67b290bcacdf15fc0f04f679ece0b5c168902a9ecf3d9c1658f449ecb59bc7b256718cce134a867d083219e3edab37c2d9059e0b5479e4f65acbe3d0c1658f64acbf0b5cb2f566d81520fd40a081e0acd7185c35b5661890a4e4ab2ec1a7259611026bbc5fd007a35da82bd0571e8524ee2fc803b12761c32aa2d6612cb93b1e4008ec72a89331e0be817f198d5966b2c95e8acd30c8c94d56678be212940288690accb05b40dd5663a0a23e2416490b4acbf0b4416c90289d53597c7545661a5fa40c41688f4cacbf0b4416b8ecaacbb43347d982c920fd596e30f84fd0d6d3adeb2c92e69d633ac42508eb69c4309447105659a59a589ab2bcf9120b20b2485c5057a0aa137c82b56558c0e5262914c0532451594e2fc9084aca317d42f79082ac9f17c42fb85fd22bd3bbe37086e31ddd5936371870aac97245cb24c6e10e15591e20d8ce09d533aa41658ea6ac8b0ee45c850cf8592433a707ceb91c1e3b6ab21c04f0d214bf616592fcac8317dc2f5907c85ff0bfcae0563f9f9206848274691805e1a4413e563d9ffe0684887563ba0d2431c1639136ac73467c0de5637858e451a850c051009e4282761c0391d8558a62fb827cac0317d40df52899e12452c82e9137006248ac99588209c7b0f0c5db429d8fbe1fa414e83d32c5d33864018e3d25d132ee68083b919752ff620d840917f90a7614e80892b4d30be0b69288853b0c2c182829d0b2a166c3f287df0e4e1f1c202842b185d2d665ac960098cf2004b144c2f8b1e1fa461788ab1236229444e8697253e319cb1386831a2a336497f8c5898cf34d467092ff18cd58d67c982d720b542f67ca90bd05924172602c41b081230125acc3c316b158a634192c6ac4b102494f5623855e397a723c5b50c66391aa3dc6330d8d32ce3f4861f2b06577a617d61f185e1ffc22349c7a8f632cc1e18b92935f26bc4e355e990061122aa1c3b907862e3a4d7c3c3135d542620d8440a9e35514962d2c50d85332666483b717993e9e2518fa6a50709cc1554ab982e60e1240dc801258d0a762cd8ab9023e0484091962306160c1432f868f29e217fc155881b2bd20a7240dc65f0d1e573c28386730d2e1fa4b0f96290ffe206c70982bf2a124a0c3ff8449088e0f0c20d9542aa131ffca8486c5126622bc22484470786106c5b055099a3a30a45e68c6719c203041e182af1ec5206e339865f0d1e573c28396292c3e1a5cb12881a9573588c1858305075e0f4c1e283d11037587c32f867306761a5c34785e92c521ffc22488a9115a229c455889b1286243443e891b0d8a16dc3ff8d1d199230a45e68c6715720304399841b05c24f8caa582b105c654243aa82af0c261b8c40d5629ac3e1a5c3f49629185d300e20d8409180558ce38e8768ac63184c9ac562f8e3a1daab16c8030d8258ae96692e6ac4b0f0c1dc9624ab3f4a6cacf9284985f587c61783af2c56384c603887f25ce34dab15d6011966106c43f5629915a22ac486891b0b6634dcb13c8030d8930be2208449100630baaa1cb5b16c2550c5b15625971a2e4caa18b94ac470c2c182865f0d1e142cae74c2f883630bab10c45708aa12eab0fc25904a2092c5b0561d828a1542b00cbf9076e2d929d2d3a50b3932cea3d8cca97432e841db8cb2938f58044e355a397ae0edc668510d88324434ad151b38c3e46ca70ec7fd1c3a51cab0dc4a31f395866119823b015e467a990c66709f2134a8bdcfb509c245ea919c7f9081a4c84919940cac2f014c1455101a1fe441c26e9100a7af036c06c8c6090ab109442a494992924f5ab0ac65f0d15584e1df95a2ac233fb4869834b20913a6e3fe87311d352b7eb0883bd077e2b7ab08ca3707862b4261ac3bf077230d2b07c3b118894ed69da83bf07722bfa9dad3b5146d57a60c395e8ac1b059494355b9864656e41ff553180a654c2a3ac03f01212c5658a83c328e92c5656f83b7162953b63ff94eca9d3091c0a594e8aa0f092c20b9506ac17122403356099f4a12947d856078942376a5acc3b916b12e2e1dc8b8a935f0ee44d7538186224e02b02cfc9006a3cdab01d119224e12848875601876e293aaffc803088957f601e80391ffd57ee3ff8444a27f3e4489f84df226557e62068bfcabef187c24e55f589be4002822cfcd069e4112af9c6f3066957c61a68fe8aa0f1ffca8355ef81d2019aaf6c017093957ae1dc8b94aa131ffca8455e980c256f2af3c051009e427aaf2d4a127cd578e8a29133094e3c12af0c6032b21577e30f8494ab9f172cae74dab8ffe09446d54ba997520f0c67e55dd878633d2203c407082e106460455db8ffe5732aecc613213d4dce0bf9372abaf0f0c1df8b7caaff1bccabf55d5877e32f2ae9c7ff10063402938d2710c3e12eaae8c5ff2b211fb63f787e50fda1f7ca5895912b9f173435b55cd8ff234ea641c24b082e568c64181ea990357345f6840b1901573620b8407180956f63f787e50fda1f7cade55cb93b2105c51155c9813e027412255c7808e031aae2c00b001a03da936c73108ea49b42ad55c3886e0deaae0c6690581) (q (ReplayFast.packedGroup 6 0x1ba20f6c18901c71cec2b440df897e071c49280c10aea1f443bd877f09ca07b4274852709e613bc2fa803b01be038ca904ca9838e32a2471c0db25a2238c922556184ae5582ba3c6e306865bfaaadc7472ab55c26b84906aae8b1e4c20157438c4e0a5c9048294ae8313dca54573f802a0034a2a4921924218eab9ec5192e770c2c28b5739815a19bc1605737814e13ec26a56ad8bae173c32a45818b0259e2154c2a909ee11c4005800d1d2e1262b43c4f70931510e16b9040a86b46f463f4fdf869a0d7c1b18fde9fd73fac1a5835d21c53fae7fd83451fd550ce1318187079650ca9ddc73d2d594d1605c8104a5eb095420d80b925e93a4639896869c7f092405d93528d7f0eec35f4dff876e59626eac1c5082607c2654c24d0b6a32a42bb4d8d876e4d12203c407286935166ea8d4528863a44a1f82c91bfd35166ea94431d2236349dd8d451c7d4eeea218e91087e4eec1638dfea8875cdc6ff94431b1a0b5c6ea5737859637529b3c5ab26cd5cd69af8338ae67173c3455731818235fab97c1930e8e0a341d6572d8ac61272b95c3eb06715ca634196268213554c5e941038206086c08454778ff622a44558943123651dc3ab5727845e08f40db572584660ffab91c7f9038e35fab90c0db281d5c7e12a938581b64e14a4a571d84460412b8dc6812705563e3c7958e85c7030434282e2ae3319cc3e346798bde129c33c5717a58a4912adfc2bd014a56fab8ac71d0ed9392e39e876e936f1a7c72549b5936e26d40135713ae2656845dd5713877e0f0c5bf534f84a24d3ab46c1312d195c4632086490bcd54eea9d8244ae1f17842e98692905f3d441638f70818720bc061570d8bb6174c32a570b85b23d0266ec41d08123372b84d06f21d60d2c80156538bde594a4acc4bf12b15c1e34186851a795a662ef85d10d15431e2e5849a9ecf101492c4e5d8baa173432a4e1184ea5a621b2c3bf08321c141b24df78c9e20341e6876e9be31cf41d44325864a0e926e4c08f037520667b390c720d20b247d0428990320a226c1cdc91be2360ca218df7059638426f8cdc901620b5c6f8943f1cb95c160928861000e46ac1425703887610f41b48330ae03094412a8adaadff184c1c4863b123a46ac446828b000e0c7a914c26d24514cb61538e8e88d34cb42344d4f8bf6353cb2456fd841e047c9bf56fb8bfe1b5434656b38ff21a04b5993008a631b8429846c18f3a1f4436056f9a48a481caf456f78e761592b7ac71f0e22179a0eec61b092907660ee81d8adb700fcb6d56f3814e135ab78c18904b606da4adc95b0f395bbe0ef879507fd256e4ad88af088d07660ec8026a6774cec22256ed846a161a989c1df26251e363c687910bcd4aee2fc92baadd721a4b71465d806e13248ff8464813716942d0809b0cba1332b74c80d2d555b9e40796aaa3ef47dc26656e181465b82b72c0a301955b8e1b1947c899316942d084c8adc308449bf56df8a823a0a95dc46725765b7637085a10b4614aab6dc0a3004d045604f95c923e60454a3a56d9a36a5b4a263c5a50b421964263447b8b4a168c23d44c9812e1322b6bc03b08c65b5695d96d38b42168c096852cada346f4a1656cf80a211f2b66c60708e15a36375831e80f701ec8e0483d81ca5a32093c129024e04ac41e56cb8e1e1c64358518b887a1cf43f84d65815a359276cc0651db118f6322863d0bcd4316008801f019543068c58294a0df5b2c1b1834d1fc13b9686090c5094a3b92830cf9d1f4a12847d84ed59daa41848374ed98c4e126276aced91da6128476a539f87e24e7ab65cfc3069e40f2b64d35f06655b1e37c86f50fe15b16123824915ad466e8cd83e6a6871fcc3bc934323361e7a377c6f10dde1fc24a4c2550ffe252422456c38492109c05c81f0ad831e2c20156bf84aa494a9c5c24927155af60ae816f01e14b0612a8409088d38be07292c09c5738bc7158244ad7722b44868a38ad7317fc32a56b78e721cdc2f35223900622c441d9222ad6b112411188a910924e82480c255076e4d3c48056b38fa21e72b58c665291d5abe40686870e6e1c3c3b453f584aa4fd2b56c3cf25f15aae39d8766a7eb4fd408356a98e7a36da9d0c24f27414b2e96595e88c8f18fc32380d0a8ef1f543634571878648122acc6a30b4222a445688a511ee51dc48a85710ab15a9e794834f1e7d40fe81f9024ad4b1c3ca4640798e7615aa03bc079000201dab51c429278d5a8624a95df2d3f188c3f8569d81ca5a3ab4dd4b10ca95a661398302ad2f49ec181569580be125ab49c255088d5a4612a88032616111a441c69f05e2220ca3d568f8d3e1b1444182f0a8f71feca3d568d8d464d8ca3082f0a4db1a743fd86330d8e24ac49888f724d95a2e9fa8104ad13061c0da4e678072399a9e0c2730bb6174c9e0526d91ca49b2b43c6330ead00662ed8018ad0b105420e8c8ead071a7475b52f5a5ea0422b40c69d260159fea5481b6acfb172c2ea868ca707092421380b9270559ee20c87f91c724f2ab3cc66b09a5595638d87689c8f1fec72356518e365232907c7ff241d4ef620482af10061a7cb2882ef043608849de5651910a48dc44f88a507ce0864973546191ca2222980c8032602110a0aac5fd28c1053e0aa8003029d39664008e58ac03088427950e5825a04ac87255d18d9a5952acec5fd2ca1) (ReplayFast.packedGroup 6 0xa6c15285f712be3c3476f9795296a355c439495f8bee008422a802f0946443c84d94b523562184b1482d728960d447ce8fff2dfa44ca2acc45508ae049c8c786db29e65e448b882d72f1e3e921d9c45508ae454422c9167024e463c36d85d10bbe13743479526824f0ecc19d812709de1562487c8392979156609384590ab241d426f978f1e9915665468a6e8aaf0c8c1d383a50fc65c922aac4591e2e137479186d92f2114c612887ff2639049e22a8f0d08ae4544028845b22ae39541d9833b151a155488783c507a60f44152829720ca28fc53d89b322b2426c017817d0e661ffc12896671042112443088a9237a46ac47488491286243ca168d49137a1d5406d8559024e14c22aac45520ca0ebc5468557076e0f0c51f855514f5155e1d784551e1a115c8a88051151a26cca0181bb22ba05941bc955513b115562e885df08aa1cf4a818df714fa1a3453c868122b50ece546845508ae288c1d991511e1a41940178a5504f6155488783bd077e257c78e91588aab115422b915108b6455c2bc8a730aae15541e683cb14f626cc3ff841504a2367c899937d14fa0524805c7c30aa13c7622a82a505365e4c8874a5588aa288c2f18025066a439c1a6834b22ba13162a68ffe87672a3451185e3004a0ecc2628a3f066a0ec452a905923ba29dc762c5951b57165c21c4a55a08224b61a4949f102b153484044c5951a115c1d9906d098a5e545118815077a5e4c1df829b2f1241f240ac45b08aa205437f8551125a477482c8a771293084c2ca8438902b2054496ca2308324774ae58a7d0b3229da40ad081209e288c2f185d120b236ac3e194e10e5629dc2cb83cf13b2052c4d943b3951a1314bca8a23076624b440a833f069a0d141a585fd0042177c00984571b56441488c912b1fde01444a48a79287644a434182d729aa3e1c07c820f018d252622b845b0af229cc1858987129229ec4b4c73d1bed24b65469795098a0ecc511892d060e0c2c5048987082a29544568969121a1f2c3518a710a1216c453b4a558616261c12a8441077a5e4c1df89b305360e7cab78a7a92d3036445688a5107248dc17782c9297924b65469795098a0ecc5118a79125a5dac182828d14e210544c397932e421a7416b9300925b00842ef82c12f1e5e44aa248159446205422b90ed004a004c4968d85032e25a40bb43b38bfa288c2f1802508ae28fc19a8a5521da014440a8149125a01cc6c2824f076605f40d290d5108e0a9444c846721ea4e44b6888b292d3084c10890df05a63dea496c45921e217f42e885df105a22ec4968d6b21ed205622b90ed00a2116c879845921e217f44b480210896004c7f2949f025a1b9c23388b3102a538404b8a771ef6165c0674a558bc6009419a8a2308b20cfc1a6834506962954ba9900b1fee53843e18a7714fa165c3fc8a6f13b213748864a55947e288c1888a5506960d141a6833f0a9a4524a70821314ee27642ca824b14fa1fe4ab344c5951a288c2f180251dae131419a8ef1069a0d2c76244c59dae5e5c77d85fd2f2a2a3451184c51de20d341a58daa898b2a3422b845b0af229cc22c8f171e3a3c4c4b485e3004a112c1ca83371dbe0f6c0298a550a4e119c45991bd102a131423f5797951a288c1ab83591d8b3b142a68f24af2b00c401e8ed6af270ef41d883bf136628fc9dd8a7a9b570ebc22b845b0af20f341e58a7314f636ac4d956478bea24b2b17ca0d2ed62a02b0bc7e30fb61daaa81c8072c5d52d630a9616951b5e3c22b845509761b6cbc895450042177c160862b093e0c1401085df2f1e5e44aa282c108b6116416193132ed60b94179845508ae1474546964722b642a48b8907f27aa385416294b4951b116454f8a8d1562540c4d056478d061a045408a930d3a1664b2389e0af231744bbf578f8042004c40b578d8ed25e2e3f187c6af1317bc4af578794a615e455557858d3e319abc1c0210bbe5e061608ca2aeff177c34753af84ae4ebc2db577d82ca085abbdc69f10355dde0c497769fd74c4c2ce48df897e237c8f54fdf9fbe3faabbcc25710355dde22b845b0acd295622c845b14aa4c4c53a571b8fea5c6abbac45708b605f40bf9773949615e45534ac5aee62afc4008ac4aee71fec3fe8abaaee31a7440d4dd581763752bb7c32306f958863299620aedb06242b355818e765602bb5c6b508ae116407a8500aed3115c22c86a90a01481e40293ef240e4b02bb3c7e50a01471e07a91c69be30c8c6f85765860e0b02a44c35f2081193632696e8a5a70f3c96950778cfe206a0fac1f507093d267a49076a22b0624a445003a0d644541ab9002aec75d8c1af8feaaec75d8c7e783491f795d8e1a38361208d5d863dc87ad0fe15d7e390876caebb1424a60575b877e5382bacc6230e8e36e2a06c40d281959564039654ae13188c39d8db8a0df41bcb8457578cbe19843f8575582fa0eec9ec556dab9255b2ba9d0131f920d347f2575186b20d448a4574f88362bc2ba4c73d27f535662e68d58924b24941db9748ae9b0634071564f8fd21f7c3b7559dac9e567483485eb20cd1c6638787190bcd5d2e83e874f21015376a6e9180ae930ec45c255218a6e15428b4c18d0ad1249663b83bd1729217616082bd0cda0ffa3bfc6230e7612723bdcfcb068e410a374c457091645a42f345758bde184c42e44ef8bfa))))) (q (q (q (ReplayFast.packedGroup 6 0x228e22b845b0e621cccbb947d98eee168433f916d122a1f6449388a315365daca0b8a149147239445184bf2c024b22381c27f1c5d172638185110b2e1722381c4c30e06428c19d85d10bbe455c24f868d25221a042cb89f2a523115483f922789de456a552c5a30b422a92788c45508ae116478850a3a146143c07c9157803629ce0098091024d1c0e261859713f5130e0bd80210026078c2618ac3152629cc4d38515019e1c0a539ca930042004c07c80c90e06143c2e4470388aa116453944c382f6130c3818a8892cf036c06c91568e07130c0f1812700d2172428887f90dcb4bd44c545c9824e006c2e880210bbe004c04885150d1a5b442b6c3050581130e0f185d10bbe115422c86932b1a0eca10fc1e308b2116ca3f92270b3905eeb82931528e605ec26189aa82f751cc0bd84c313ed05ee0bd8849121253ea0bdd70528e6115c22d817b0af20f0c10f84c382e64a4210fc9e702fe5c8c9ec417b935e094c3fb859f0896115c22d85b7121224144a1972311f65d540d389d312ce05e410f817f02f616445228a41148e15b43bb92c925721cb448a84c30dca1d543ab860f0a5e1c0c2e446e58dca1c043aa572380d2049ab82c9cb159a5bfe12987fd0b6e24444578570adfb48641d95473ad322b343fe89cb04a61bfc2db890912860f0c3fe845708b61d54a3987332f0d5b46093802110825512b4cc41d253d58be32782aa9cb318ac72c562181b64c1aae5c8050ff22b0aaaac41f2e45535612d821729a308cc0dc545d8a9a1db2a16c08f2c41507628b852127ab03ac280537d8ca61db298ec3d71b914bc63fc93f4a4eb11d498d5265955e489e9898a60a2ff200c363516d8d3a1a7c8abca9b2ed628528a1c0db01b258ba851c5150b2e25ca84fc69d29a1403e26f9142a00f0b041fd4f6d93c2166c5494f13921a4baa737c3af23b938d6a0e96929c53106cafd41ef8496071c0f74d9f8eee1fe43cf4d7f817235fa496c92d05a60b1c7b6492d9e9a0b34818488f93de4bd44cc463588aa116c4f08a851526154412581c725e60524a0e427b84e21d2c18785e30ba200842ef827b0c6a1cac349888f042a10a41619544911f1744187827b0c6a178c138874b0e561534496837a8c6b049c01085df0f7e14a416192192a8909ee22a863520ca116483a888f20fe13742fa845b20f204c4496904f1b3e09c42a68fc904f6489c45988bb111a2114714968c911f17442ef8a7a8c6b367c49685d10bbe18d473782710042177c22a958d2a8a0b0417282f31c6a0b5c894915b111e42a271acf871f3a3d6c447c3b9111d18d6138874b1b3e1c9c31a4da784721fc231ac5e30ba2115422c86349b3f09c43a5830f0bc6174419d872b0f7e1f0c2a6958d293e293e7c89147102b0b5c82c46358e561efcac683b3144d09c649682708aab0b5c7c3427188aa1554887904f04e2115c6cf960309dd09ee22a803b0072419213cc597146109c62aa830f0bc6174422a8457067609c413c834504f60d2c1a688150c6a15343e18fff1fde401c3958763201e128493292748c6b0cec09380250026295431a9012925b0a8c0934815a29216f62a68ff684e30c3c138892d20b109c622d90790dd61554827833b04e2049c01280130b7a42041a78fc90c6b06cc10981768b7b115c836845920ea115483285e30ba2177c225854d0f863f24395876320fa3c4c2f7861128d622cc45a885f123e196431a8e3520fd1556527855506820cfc40a8fc88aab15540938da7213e0a642de509f9b4e15540938457054e427c430891d1b6a41b493a907ca13f115c22d91ab111a52d4b46916c9b4f049c1c48299213e0a9c853488f8bfa00f4b828da68b7b116c80f90a30bfa5a342de8da68aab049c22a888f07121552447c45508b6455c22b9151024e5a3444791af296a1552886c73d074d293e5278343024e115422b845b22fe45448ab91590542426c1c4910d2d1945fe52783430dc6049c2fc917f0e1224dc49e888d10d25a341c48da7203e0a8483e517f824e115c22d916d20f245fc01e82a104fa428c430838922cf46aca5a4a4f8686293c0938299213f115422b901f2136353484f4a4f8dfe0ebc315876d0bda0d0c371830f024e006c009827f07125bfc527849f252e5152886c88f235e52d2745d1bf11663a2a878c1d307f53eae89d84a122893c76541847515013c4e83684a120f93b7e0f9824925e137de00488d50999367e15381269aaf0d7c1ae9012951b0ecc53dc7bf0d2529ceb4c83b3a7aa0ecc8aa84e11f39295686a834d2255257e1e78334876713741d9455989be3ec22aac299213511a609081268767138c7d541278bc6009422a8457024e463c152829b29e615641c384691e2644648a8909f076600bc2fe838921da517419a446988aa115c093918f08d229cca9344698ab20e1c22a8457024e463c54686db29e609ac14d82a52956178c012844b08b2116c2fb8469005e128c8aa9157221e426c32c83890c2a439c19a833b2c52218442f86e10e464572234c45508ae049c8c794f30bee15641c3829b054a178c0128f0d1df63b7cbca855507123bc419a833b08d1156622a8457024e463ca79829b054a156452a8a7b2a4e257c2aa8f0c94f7115422b8127231e29ce2e886db2efd295622b8455024e463c36d8a552f22549a52ac55908aa115c093918f29e6) (ReplayFast.packedGroup 6 0x53a423c69f108e41dc51348478d3e033c6f883230466443413f92b5253e2414202923707f60ab417647fd9402287c06c80e512fa290c286814f0a16293434b829d1482572c52592c70cfe294a3fbc73d07551a2622a8459076514c639983b90ea9149e3c5959489e3071c20d9730843308648cd44c3946a1a74514421f8816111a0e6c2512bd1037ebb59782819f037c0678595157e20142d88911115e096422380df019e106c2cd89f681bf087cbbb87f7039a037c06784c31322483c1df8a2b0b3613c2261c4c301be1fdc0e6821f2eee09841e580892d12059c0b689e72a6628aa261c0df043e5ddc52287f70986073222fca3f00de25f210fc45708b6087c2bc87f7039a26bc8ee444b8036004ca2a8126843f049c10f80df15060c262e880210bbe115422c868f2df9087e3fb81cd01be049c2ef85d90ba2178c4dd82530036004ca7d890b106e515403485130a0a264454a8a83017a4c120e6c0df019e115c22d88a3154e15e4bbb8a4b13860eec10f81cd158a2aec2cd89ef0612212c4a387570c6629dc046812686135ddc4e1824708ae116c2bc8a4b02fa112a0e6c2510a1a2a6c1dd817d0b1e2abc2d0845f061228540728823038e07344f7978314c1117e452859b1c5227ba10fd7771386115c22d857914960eec0be858f155e2664127821f108e112eb9181a6843f26644b385a11132208c47194af039a0c3c2948a6081bf033c10f80df0b2a049c03487ff0b36223a06fc45f01be033c2c7859b09e225045138a2d08962742278c7fd14722444457872702da481c90283b910fe0ebc202841b06fe275c19189d288bf087c067858f132a166c4b9844b13151116252855a843f037c04580cf0b2a087c53b821f019e163c06f8595155e11140cb879908aa115c22c845b09e228c4393816d053a053c54d8a8908ea12fc8b2916b200a453c29285270076117c34444f1877e1cc44f78aaf2a0e18ac3198abb0a1a022454d84751e2212fc544421f81be033c298821f09e225042cd89d092831ff42d88911115e09641df844889e31ff42d88911115e163c2789613145913c63fe85b12a6625044ff976b145213c425f8a26928309643fe86350b9228a42868e471469087e29887fd0116163c5118a750b36276410f8a6e8117022c09344f1920a237448488f709e114c622a845b0e4e05b42a844f1aa8e11d411184f08897106cab5414f88ae11649ea40df819e163c012801b0042004c22b8459029e111429889ad137e26ac4db88dd11f61fdc4e1824d1282241c42788d714fa0a744da80df27aa26e206fc9630896037a53ec9ab12de02e42c789bf1356106ca2449b7819e24144a08595138525063fe92ea91c727bc4cc81c712ce208a298d723078605fc29848c981b603644f2976b13991fde2ca80ce888b166c067414f829e033c012801b0042004c2cd85950b1e26ac4e189b5137e1ff410fc42125a9053e0bf83c10e62033c3ff825126e6053c9a583c11092250c0d283610ea9053e12887ff07821114456890d0b36165495a89ee819f053c0678a3d159a087c4e583c10ffe49dc128841513f61114456890d0b2e4ad456147d99f763f541a68fda8e5f24b4b2b421f829e033c56685e30ba21cac51e845508b60efc0938551043e10540b3843922091a4e22c845b122a504c3bb92648c6b1a7c3518a350a1a28a213dc5091469033e20e80ce843f115422d81b30aa105ee14a82aa819f1fe40a785e30ba21cac067802508b2116c0bd93130b220cdc21a827b21b20ebc22188ad10a64a7c544821f13dd09ee94f8a3082f7053c94f8abf14622abc45183bf0e0a367c4a094fe819f174400980210bbe115422c85970b121a4c06783b3144e27842128634829f174401085df08aa004c22c845b02f605b40a785510b12165c37f8693019e0ecc5498a8f150a27843f98777084e38e4979414f84f65a640a745198fee5aecb5f44a9909e5b0a0a7c27b04b214640bd95bb14fa5ddc5558acd07a209ec0b68197067612a456494ab0c66053c3ec89a7136e238c70e44a982f614644fd825b159a5ddc555873104f61ff4add8a7d02da1cbca7685b70fb20ee4484890b134e294c464883710ea01a425488b11c3b2a8cbb58a1c8e5f14644fd817b2eee2aac566827b0e5e1bfc70e817b04b609ec56687fd02da1f641dc89a714a628e443a890b00d220dc458830714391cbe28c827b159a05ec0b685d10042177c22a801308b23db434991dd0fb21d3c4d380cb22c602f47d684dd1f45146613d85190836538228cc27b159a1ff40bd95bb07a205b43ec89a71472244445783b914a652e4564872f0a3201a4bb4822d2d111f665668261011221d41dc8a528e5f4bd44d345c98d4656a2261c3b9241d053e12c845b224a3fc4096814f29da3a6c41f872f28cd09ee0bd816d08aa116c56184c313de049c2a88427011209ec4f780210026266406380b91f220dbc7bd44c3957e2b0c2c88aaf11461fcc54484c30fb22aea261c591155e2a2456191570d0a143454d84bf246645042148a6082f705ec26185c913de428c2c88aaea14705ec2e48ac3157e1fcc4e190a315760f0c54482512522101422288a70d0a5592948ca8922ae143454d84bf22832a2456185d10bbe11643498685083a45028abc99912ce2a249b68ac2a14705ec2e48abf11462b0c3f987d91511)) (q (ReplayFast.packedGroup 6 0x270a045c6b904b24a3c44c84150836022c18288030b6224444578259251e101406788070042177c160814f19461e2c47089d10d3e1c74b8c881a829f096400d8279019e116c4d88a05144207b414e8a5d029e172452d408b8042177c04589812f0225ca045d76b003609e4067845b12de263c4cc89a103da5aa42da899112fa32c4988401b8036004c31a89610116009413c8021136a141c4dc8513138a1a7428889c304b2319a4b0c63504f226cc4a3c089024d18d61d78947024e01a431a8a7712c213b406785d10042177c22a801308b2146c53780cb0c9e0ecc53d876c92c3049c5388509061229ba31ac98704aa20142db8635121629c441b976b116228224a3c0cf285a033c3298279075e033c3b680250036174401085df08aa004c22c89b501962a32471c0cf004a006c0108013024e50b42878309136909e613c812691c352e44e648a3901a193c3b4489988124a3a13cc299054e09e41d780cf0bc600941de88a3221a226419b48a38bc6009419c80cf0e96115422b827121ce410487a8d4d21d922660678859854e522a3fec69f0ff9211e40396328c6b036c9d444c39d52383a22fc4a721910bfe15782ea84f720341864279875e116422d9313076e0ef431a8279148e287c13d897d05fe28042618a4b100a211c22f8a39109746944584847819e15ce329948a898709e41d783b70c6a116c22c9313148e0ef450f827b05fe130c287830c898709ec00d819714e50bfebb58a4305fe0c1c52642ff92fa033c401869d05fe292c51c890b12361b1c315948a85ff25f434e88030b4209440679581148a05fcb91971f020e11d44188a3f11ba208c42c84f30e5a15cc48a427b876e09e41de8a1f0c6a0c14500827b0616293213dc27b1486094406782ff149656042888a45147e05fc96888e111ee212cacd42ff90061a8c96385b5120a244491b88af1cbe0b3c973427b8a1a053c2858a4d0d2e0a745208a4b14a619fc76342798c6a0ef4128845b08b24c4c22b857904f20bfc4bd8a2d145605fc261850d029e09ec2858a350d2e289c518896120ee274406f8a3c898725ec1828a2908b611649898a2d04a227fc2618a31100a16dc513890511ba4d92261c45708b615e4515817f08b24c4c516897b154a094447180cf101e169c2ef85d90f16462c28a86b685ff033c1d786350e7a566c0678323221a0a346f882330e7a384c22d845926260bfc55a8aaf09864c544f542ff819e1cf47098323221a0a346f8823302f2116c22c931308ae15e4552825105fe2b0c261888f13dd130e01085df11310bfe067873d1c26572c2d880cf064644341468df10466244445780210bbe0b041fd840510fd09e60678635077a09440cb83af05fe09e442384ed01f2033c39e845708b615e400d801314560c1c51a84c31006228c49886c70c56251c0348091020e216441b8a31121628e24a3c28d0555228e067890d11ca49149688a3110b2288a13cc2ff0c6a0ef41d78279019e0c8c886827f0e7a384c45195cb128e28e448292371c5e146450e4947819e1cf470995cb0646443413f8a15158638bc91b88a52d7d228e06788878e7a566a42cc80f2af909e606789ff04f2200c4b48a3484f3033c128845b08b24c4c22b8579154a1a8c515817f114628b442c81c713a2221c72f8889121a09e2443c2ad1946221a13cca3904f1221e51e85970a3228c242cc6a308b611649898a2d04a2208c42c8905114a221c51c969305de28c420282ad24fa238e51e888f0b2e2742451c1c1046621643fb88870ffb09fc17842ff8c6a0ef41d787fd08b6116498984570af22a9412882ff13fe28ac514817f04f6238c0e08823120a20c445148e384f6033c4a3823b0fee09fc4b188e3115909ee402880304f628c24b1d69312c6238c4444963880a0bac156927d083a28f24a3c45708b25da42808a350d2e1f944018947111222b41779693055a10142004947aed228d440188e3921a20e4451c5b1116228c4037850314450bfe067802108ae11646f88323046608ec88688a305fe1402451c0cf064637c411981790e7a384c22d84592626115c2bc8aa504a200842ef8a971546223c4f288998852401a447c1c71b291ff6067976b111d18d61de8251076e0ebc06786352ed61ff406d8a43111f211c51447fd876e09441de86350ffa0c144be484b819e1cb439d94eb14891ff61db8251077a18d41d780cf0ffa211e191828d22191ff61db8251077a18d4182897a8c6b0ebc06787fd0e7a212c4238e1313fe25ec31a80e51452143406f850b146a27445188e592ca9212e06980cf0042177c22b845901b2036c4ff8a0f1be20c8c45148478ffa034c1d7884b108e5da4185897701ca263a423c7fd01a60ebc06780210bbe115c22c8847111e25dc4bd8df106462264451c2330a021f9497b488f819e1ff439e888f11322854acd89fe9133033c39e80e51536566c514488f819e1cf422d84592626053c28586970fca2a245578a3115763d9cadc484b819e008450e8a3d134e03946f88323154608cc447910c908f1ff41d780cf0042212c4238a35143237c419180e50466443454f888f829e0bfe3f282ff0805212e067873d01a6115c22c897712f64a7c0728405131e5d9cadc48478ffa088422d845926260ebc4238a11256a241447d92c9141a4ad4485891b097e19fc50796270d2e) (q (ReplayFast.packedGroup 6 0x20e44728529085e4734a4a8a5f145e013caab847706291a5e1f085150032101434b840914bd0f8600c830507c101e60c4807890371c6c3b643e184b24a3c40d801907c209642028697113225fa1f0c2590b6a242c40080192df24a3c1d784050d2e0f8448d883704e61a748e686c700d2212e31582aa90370064183884b10364a7a425d3390d2d0f8627a884a871b0f841c5838d243d24c6b608430925b1fe4b5f492781b64fd2471c69d2cb1009612a880300490c5618a828891c31024464c41b13a9231612a95e89097102452c481b8812298a34bc27704ea0fec1fe82350fca384228ac0190a2a0c1c34b47a584760c0a372c2552d051a5e18285e10ba64314347859509ea1b9427a82750d061e9405e8f711ea20b1c34b972115411a5e9b6825501a63adc34b8e108f4b26344d2869d083a4c0c92c89710b1a264a3d1c40d2d251b964ce8a9d158e036c9b6451580320c1400c8515060e13d428d45159312165c28a89dd0dca165454846e5803213d453f869d01b64e3228ac50f151513d607a86b51c21006600c84f528bd006627a830d0f4a284c5058a170d0617842e9868f04ea004428585110242006450384712a4a383a27ac6e509ea1b64505851512ea02f43d185d3003e178413a80110a1e1b6c2848a0708e2006426b88191e9254a426e82cb1ed514563d2851514251e96372929e8f471b94862851509e91d5636c830c8dcb102420e84151406286c34489fc8d4305cc1bd46938ca60aaa345c9110b6d0c260ef83088d1309dc13a842b253513d694f8a1289831abc18144658ffe4fd218ec7a50f921e8a0e4c47511ba23d427a87d529d5069642593ee83471ccc0be88491136250c0d2954b0eaa05249f5419b8dc6128c30a85f900621134027826d06860e24a5a887310e246bc462882b11722244489847f1b0a01cc232946f063a1a8426080db0346066c0e491da8c8f004c38d87e30c8e523231ec3ff07f618d633694288bc7096434e82708bbf386c2ecd75925f1174630985f10c7517263f487df0ecd16c639c86288a4b477464445138ff238e422144698832308a22bc0130f1e1e4c31e44559dde3bcc3758f1e88971854914430984ee09d43ca840284f3526c220427190063932093c5ff0d15033e0678f01094a44d2067c4a309423c1a012d30b2bd1006e2fc84668027049c00d8013019e1d2c22a8457054e0a8c13c4021a09e47ec894401b8042006c35c8127061211a403488030dc9008600d86b90ba2177c010868d0a261a04225833b0026033c3a585e3004a09c4894895f21ed144e010801b0d72049c1848a928043006c00980210a262734bb589e5082a1a74980868313c1144e00d80130b32552420a916d26021a0c54440218036004c01085df05ca1a7c16088032a92105498084430ce6229444e96d10b26328c2cc8aaf25fe2982225c44b0a26270c00995488a27112c00d80131006552420a825122da5dd475b95890d021a0c7b6444b80361ae400980cf2b02112c288812700d20c2428188e315022a0c4c5817f049e4cc48e6445b84ae4d4a22cc4a52215006e00d8013019e1d2c2f1802508aa116422d95810b620ce419a931306760f4c2899123209e443c32785fd007a09f45548ab110ca1c8c29289170e1244aa2d8c0cf0e9609c4093801305464352289c013019e1d2c22a845706760f4c13cd04f221e44646a6912684372034a34401b819e0f3400d414f9df2128477e408b8946129c88d401b8036022c4e2845708b615e4554817f024e01a400980cf0e9609c486a873d0bc6009412881a71092053c4548a65066e1024a81924f1591053e00d808b138a115c22d8579155205fc09380690026033c3a5827121aa1cf41918a3527f610548398ac8811725a4067401b819e25a4093801b011e29e200dc127019e4eec1e78457002611541509602802709e4067845b0116006cae5814f0026086c20e929f13862aec0f6916d0d022a9ca4b85a3124e24a434989190f9e1e8210dc279128e272a0a7c30b0027053c00d808b0042004c10d8ac3134e0964903928f14d2101420d841513f628f40e9825b02ca032c10b421b8036107410d929f1331086e045801b2b965afc456890d27de455a0a7c01b011609e44e196991395006e00d80210bbe0c1c36c978f01bf0b04aa2401b81be006c24f814f0a35037e06795810116006c13c85e30ba2177c2ec850b128e26e44dd89cb083a0c2c4e2869d0d02525c75b8931043655e2045c5950a26022c00d8279019e116c2d889c5157626840f6830504b220145548a19251e172420d8409153e27cc06f8a648b63144c18582790042004c4b7899901960964947840508361054204897312f626040e9825b2ef9144e00d849f00421154009845901f2144c0938069019616c41d986d90a4116c612a8a8922864ac49f7451381f2022c00d802108aa004c22b81270b32031c28980b9054e4182289c0cf08aa115c4f989e10c9e02f4830408b8042004c401808b01f209542898599018e18d42d888ad1072049c034810725ea23222d8c0f90042004c06388030bbe5a4c2d882e5058224b231ac0cf2b02006c40184ed0c6a24c49f286730d12049c0348f1d2e3d18d606d825510725c8c08345138d72144a2d8c8e12ed6106c4f24513803603e424f851f029f5dac186408b8b2a022c4cc8279128e) (ReplayFast.packedGroup 6 0x278e00c80d9085a008c20289ef13ce278a4f7c023080a00641578e5f246e4b7a216c8df0046101421689eba53e265a216c023003227ac4f48ac1153210b452f82af1cbe22142c9889f25fe2ab24f5c023080a00644f48a990ff24c24b4988a5114e48dc48c8e5f13d6297c1848aad05a24e6a4f5c2af003127a699c802293cf20144e948df8b2a165c4f38023086e0c2446f49e78b2e008c2028437061227a44f784bf152227744f389ea93df006406c8aa126da29fa4f5c7f9270527a600c80d90046101455989e90ff2274a46fc019131225c44c689a511be264a4f3c023080a006453f8989152224b43fc88a5261248dc1688e5e93cb1a04b1649e1882225fa4ecc973036d275e03194a293ab1fd438283bf0f3a4c9c72249d381724c1a25fc0db04aa02f498c84bf020a1f2c9b4883093a3417c1a7903a8903114c24049cf81e6009a4e6c41b253d272e3fc8685083a5502286c0a3008e032c30386630a1a1a3a000c001000e05424e4c03d28f236d24e2c3f30869270e1268c66937f1fa43ef8768903b2074a5a49bb8c3e5a7a241c4831373471470a471985360c0a009c0130e3126de0099710936b004cb7a49b380265b6a3c6c0130f19076600981d89363004c9ab49af80265aba4d6c0132d6d26ae00996bc934f004cb6549a1802658e24ccc0132c31265600995e48d63004c35849918026529a4c7c01327ed262e00993e682c7004c0b1498780264eaa4c0c013240125f6009927292f7004c928468780261a1a352c0130d491896009862492ef004c92540d1802603424bac013234125ce009919e92df004c8d140278026009a2f3c0130bcd25b6b538f528df31be42be853a92d7004c8ef866d2de9259e13b8273079244324b2c2d12041258e16582d71ea9258679d82d12031257e84582c91eb9251e128965c922b00dc23148e1846e369a207c5cf081d232612a84488f471fe43d148998d3e45fa40fc4052ec5019603297428f031fec748465d89be19723aac2592df11aee2f886ba8e57188cb9646a182825caa34bc5fd2ca5196e2f8944a80f7061403d451584b25c02192c18b064913d639b96a488ef10acb3442a989560aa222dc1392e0503c600982e5003203c2207c5d72afd0fee33992fc87c30ef493b438b894a542a18bc0f32c150c56327956e85cf0edc9f142b1a1d2510c7bc406d8ba617846b5402380da166c01142838c5609c2140c80108b501b60368595004509a643f923905e10866482924480db01b413b827500464a6c00c801f04e6004415789d514be086413482c905960a04063897f217a3d5c06c82e90db2298c400938a85030c2c13b827500464a6c4ea801904ee09d4011929b266e298a134c21900320abc00f80110cb609dc13a8023253627547a180c114ad086613b827500464a6c00c82af1191037600c82e5061901b613b827500464a6c0368a5f11c24a7a036c06d0432047c13a840f0bc2174c185868f217901b610c89ed08120a0413a801900da27c413990890d3e25941518ee310fe4ef402788a50f021df4134923701ba0bba140c275205209dc856802321620cfc4e7872706f909a613a902904ee42b4139908904d20a9415190bb1dc6184c2f8802f10b6244c40f91af062e4e8a036c27704ea008c94d801911c221fc45292371cbe01b210cc011003e031c13b827500464a6c00c82e511c21d5485e4023804609d4b8790bd023e43120e5c30b151502ce3bc87f9281a086499a406d8a1a278a011c41d04ee09d401184090836299c87889f88047072c1d78023078a0f441e98a5113922b2c12887ff2bf6068c45440238032179413b85d304ea28ec0118a67055e42b48148311069a294485f80b70e55008e51d81cb075e01b44d282770ba6178413a83fb03a607044fc824b088222b44298023215a40a4185834b0d1a07ac05890bc8047072c1d7801904ee09d41fd81d313f2092c22088a5115a0c2455985a1016629440e083fd0ee601b44d2802307ae2b2c3ff8733122a1a7c1858ac6804727e41258a3b0032008c1398011139205dc0be814b044e0b9c7e841cb803209dc13a81cb055e299c18483fb0166074c55981c114a227e42d0824b050228ec1d88315115a1102140c2770032072c15782b106fa1c8c13b837d06f6299c2a3833b0166294400c826904e62b2c1dc854f21a64124847910321fe0a0c2fe932e839709dc1398275211242b4858838914a202dc94b8acb07862722036c01904ee03641f08a6708120abc0368a51016e2b2c3ff92c1114a48dc44e82ef0fa20f9c0e289f903960f1435041cb803209d41f08a6708120abc0368a51016e40a413b90ad0bca174c3958a3b069a42fa036c01904ea0f845338409055e37d48148277215a09cc844825501b225b4134838905020e2c1888317088242c451d88ad05460a941e882271dc642ec4e481cb00da51c4a3e43e184aa006406c80f904ee007c139827500220c241fd80b303a62acc0e08a51018e27e42d0841b01723d5c7bb8389071636242204315803209dc13982750762434c84790b107160b9c11340b784ee09cc1e6910c816709dc139827507fa0fec3f1954c803300641838019060a14541f08ab71006006427a8a990d3a1a5c4b5827704d209cc13a899704aa5c8475b96912d2602dc05c80b305ae0b44340965f115a27b480c90251582)))) (q (q (ReplayFast.packedGroup 6 0x2976a8a8cef0d0a340a52dc3d7037526561e2899494b304744c04a578e761dba529c1db048915ae259856a93af58fc76b42318462275a4ddc231137525ae118896a94a308c4b644a4d84625392525c2312ad929261189756948f08c4bb04a45846254ea521c2312b7d29061189734822b08c408a4a3f8462527251ec2312d3528ee11895c8946b08c4b6346ef84621bba519c2312d4128c611890c0945f08c48c54a2d846247ca515c23123c928a611894b08ee308c43b84a2784624d7a512c231279126061188980827f08c409f4a2384624d82510c2312469287e1188b96925f08c449746218462188250ec231249125de1188976943708c48ef4a17846247e2505c23123e9280611891d493eb08c48e94135846204d209bc231026d1fc611887f0848b08c4122497984625b1ca6c4971935a1daa2d6d0410712407a2d5c23103ee539214fc23113ae126211cc2310cd225aa118c239093e0a7c22e85ad0b5608c47138e6b27b64cb2491c6f31a8d169e08c8e5284730a7c11c84ef1bb10a7e72b82310b4e16b425b91e28463358c14f82311bb200bc1d782391d32248c2fd84ef04fa395c433854b108627d46d8800128050a7e49185491bb208e42778e56846308c44bc89231ac637642d385ad053e25c45008e8f0db61472500c5fd0472169c2d692d928fa218c48f8d690a3925c611c85a70b5a395c4b884b51d1e1474a3e85f10d72218c48f8dda853f25e46b18dd9047203e414f8e5712e212d4b338e8e853f25e407c89231ac6376411c85ab0b5a11742fe96431bd64a9414f84ba92f3248c6b18dd912f2280474749798472169c2d692d912f251f42f8869110c603e448f94930c71248e6b185ab0b5a127c5058e8f094a129c7358e57092a172c4914a0b893e2802502c02f26b128062d385ad1bd9090e0179400847328746ec8a171b6208e40cb8d630a96395c1218f191cd6267424f84a714023a3a4cec02f14364fa2121c54b1cae358c0178a0514164fa211cc99d1c32285c6d881390486084c6ec82390676565c6c882d7242e3a5250ec2a30471285e50b8e9906c6376250bca171bb1286e9218676942f285c12187c3133a0cec70c8d91059239b47014a1784860854508c7c31d11090e121854d1c8637641ae8db084873a641218e428cef00bc33b424386be376211fc01d058508e65088231848608fc11882391c5526764ce8db1142e376250cc00b271d285e2a6834d1d3128561d88ad2942701040479292942328446ec83571b6128462a68e9906b23762507c4a709dd283609683632855282e9218d849413459c4304a078e461daa4fec5fd067e27f24fac243047e08c411c89f4940b358c2518e56940701040bb4a018b5616b40ee49ff8c86179a4fed53f265636d24fcd5f9182927d67158d63034236c24f9cdb50bfa4caca9f49f181b61a7498b49eb80724d62134c6a304d127861db8cc0934b0c1c5ee499d869637624c4c11f1ab525fe2ee85cf0d1d25e602780511e3125c673584ab1cad25160058e04913f036c9ae487b8e6a4052419d04506c657c2344cfb905924342216c7210e26179a184c20923ad03ce07780f3130d07c619c833506ce387a097c1df0f2a387c1ff9739117a4c4a06ec89f0046101400c80dd025e26944bc8689085e25fc4b8824b038a07c445088ad259e31e20f8c853113e04bc4bc802301ba269421789710d1225fc0e2824b080a07c4097889f12f203744d28023085e25c40608988825f227c216812f0612200c4028a330a1228ba184c01901b2008c2029319144904be00c80d900461014184842f025e20cc98c89dc9067008c21788030ffe27c44fa83d30c9e5c520f5c2af01b2222445689ea825f0c243448255085a04bc41981eb115920ce011840510fe4b9c52f850914c507ae05c890f003104be05c889f00460c24217801f0022031c12a801901b2101413b8275055e071443d8f3d1ec235ec4ce85f710a620e411381eb128a04bc0cc942a8613095406e842d00320b9401189e114ce0c24214830d156627e40e380b9003203640118405106625140348c9900461014139969308821ffc1d7962f159520ce55989f90172008c2028833109e52142848ac093c3037400c80d9055e27844188837246e22ac4f5c2ef0f964b024f0c019268e02f4548499d80320abc0118405111222844c9c2ef0fa231e206ec42d132603742848023080a00643fc9309253e27ca4c9c023080a00644c489eb133a1a7c92c8993061227824f5c42d0046101428489ea93f702e48e149f78c9e1db24f9c0bd150d27a67a08f8b069a3dd24d1c3631fb9265e39d876a92830b4484345b7923e30dc1c385b68a271ddc289489f81ba10b444f850913d2265c4a089a293d3008c21680dd113e101494f801901b2008c2028509157a2a1c3ff9318913f03742168023080a006405b8509113e27a45248a8704aa0ec405e844125c64d1a4f7c24901724af24f1c24910a926361248dd491bf214c0f745b78c76354c03a442d931a16dc21688df0046101494f89e293cf20dc455887e93c70064011840514be27b405c830904924d1c5568833038e4b924c6c8df113f27a44cb45b793c610b446f8023080a00644b8898d132e09340e282af1cbe2224442890d113e31e43e485b693c710b446f801913c62a644f682af049202e472f9325268d) (q (ReplayFast.packedGroup 6 0x285a8cfc5fd2a214336b1b90cca33710e421b83670f29406680c82cf203942d685a82c7220d462e84582c7213145fe60490bca2eb25cc0138135037145b633682be9813106c604509580a2013c84a516ba3ba3252225c44f08952a568a38a9520fd3aae7558ecf05ae3bfa7c4c2d31f11459e16a82d71efd44c67b88a2e9f1f44c47c751658c1211c28b1c2d720f940ce7a782d12065455e15e8e291485453e2e68470a28738a416085cd08e2002c0078194a263138489850ffa20e3dfc27190fe9f174a7c64a4f779eee10f47b883ef1f153dde21e82bf148619b47bb51419dae44f616b8eb4a26b3c8c8c0907f2cce45c27b1d6631ec60b44b3a4f639e820b2c7b14555a2521554827512f857e0af42e69004a24b4a7c67651239ee2440c21d89bb22060fbc14f511b9daa37b4758c2d71d61444e678870519e5101e20d84068df31be42a8510b8c321d22604c409083a3022881c2bf057a1754ad950f190121f1a86ac41d0812335a869d1bb296932f665e8bad07722e32868c73b0329432e1968432997b0edc1e18cbca19357745d350c5a3ba33b2860d543290542fe1e88380a1770fa419985dd291d42b600e82bca147157c3f8508f8ce2179a83bc0a9058541ce29b8566a0df14e42ce50458bfe1a3a816d501048940a62fc85fd2b0a421a51ec6010f5628f2812c4030f1e3baa80ac0a30a0140367e2906f1bde50447e2906f094637ba5fcc3bf07622fe2621c3b918853e963778a350aa11eee75a961b1f491ebe2ff96b92cfa1eec3d78a3ca00f0adc21b415583420552802c00d08e13fc619184369fbb028c3384fdb8fd21f7c3b54f1d8f1e1e4c4db47898f1210da50bc43b0fe2285c78e4fd582c2009a449c89328453f462b387489f5b444c77f84a3223938467088a429f5326b43b34fa78cc626627ccca490d193dc63368f709f2704f454d47958f2a544a1d4c3a9145d38a600a8e289f1709147bbc39b0fe13dd6118849c9ee30fc415f4f6d8b1e13627b5cfb10e9e3ed27b4c231093528c63108a309dcb1ec47724f679d221fc21d4c7e307da0ea21e4c3c9085a1da279ad05320720d3c7df4eb19e6a3ac42538fa69c8b41447228ff29ec33c8c8ad84a723013d5639e83c9108d3d1e4038a2e9e87246418e4f3d878e4c3279acf991f3e12947574f1f87a229e278ec78f0bcd3c669b387430bcd2bfe1dc8b1095275d4c549957521012b4656883b715fd3c4624586289e0f50bc03a4f03ac123ad277ec4a51f493be628292a49ddf0ad40134eeb8f26179a721c2c30baa390a6c8cd911e453b9e9358eb49dcb1ef43f84ec7abea4032754cf331e72137479a4e9b8d0a4f4a74cc9bb09313a5621884390f762a6cb604e918e8a1d042f34e8f85ca006421f82b507de25cc1224e6b858639662ee83389caf19ac3f84e4d8a921db22b7c9170add39161a590d69c8717743a44e398eb61d843f84e31a0fa4194250906c9c573b5c83e84a720c938a600e81949c3f13bc7ce4e1d8f8a10e2582cad1160a4ff45834e1987de10c2708c3ef0489383e3d787bb0fe132e67c98cb91f192aae555824494f308b411d8a79036936266c48f049c0b3aac7c084a31f052a1e0318a869c07029407b4df5a20a45143a791489be3096c10b4c45988a0edc5bb4deda2ea538c78784a11e29117e7728ded08be3b9a6f6c4a109463baa6a3c0c1017a2b9a067c0cf1a8e44ba6f5cfb12b6a3e726ecc74f0bda5d1a6eac72b097536c63a48a469b4f36143f188469b2b47441d94d91834240426c4c1a11fed2fbe13f8059144e0e7c52485e6813f027cabd450d8a1a2fba6c2c71d1af7201c3e34d69883a106c60a4d63841607fc1224d53883a5d3a4c0c0a113024dfa6a6c41b1821287e02394ca9303028450f820300c226026a3d13d094e3c0a662d10906c63fb265cc4a71d5932c6303944c994726b44bb4c998a02147263cc6070d1d2e5e02786131bf52c3e1ad905e95a72dbc1e18c52959b28ec0654acb8aae2ff2327c64f101a49a44b4862105292b264d88244958f04e40134ac58236042c1224ac395863d442f58f4e958717c42fb8fb6958339f4199818b154d2afe3919436847308e44da4abd92e6486a55dcb0f07722c9a55bc3b9146d2ad621c951d07012ace00b853a95630d5c1ad9080955f04ac556c38902492aae09e81948213554caf5810895530edc6624aa78fee0eac30c8654954b17ec7184aa3877232e2370c6e1283d2a863f587e10ed52a7e39d958292e326d44b84a9d86c6452254dca2706692a365468a9b1f520b248654a9b85960b5c7b44a998cd6136a22bc43b08ae1fc254bc2d5152b0b4c7d94a93aea60d8c548c34b21f12a3e1a5835721a92a367a3907105a240b2545c1db03ae009a544c76b0e6e0cd2543c56326912a1678284a32275058e02281a9035e28ec0b180c903ee2882541c0ab09b128ae51595b6950308b49914a7f887a061c1224a7d879e5d2253dc25d144929e60ac816901e127467ef89d11f8129de0b6872307091e460e49444899f133c3c896ed0a0129d61f491b882c7037451d804502c60322539c263031206e2538c0f1060521b617997388dfb018402e8244828b051437e886c94df17b48d44a69a7e2062c29d48298bf24aba00dc82924be006a533c1f7048929960208a4c94c702a41224a618e46193c52fc3d30ed9) (ReplayFast.packedGroup 6 0x40bc7a582d120f50ae615c8302a7671ad48e380f52d2d4eae51485e6a7534edc24a94a90c460eaa9d2d3b90e5d4e8e6b794990605418e6a494c510e602f4831539bae720eca9c7c2d71f394e3635a9372a71704ac18d532f874e2a1c1d250cda65e42e686682d5059642e2997d32f20fd31be8c08c6f1e454e2676b84a520d93bf677e8eb4a6e703d41815369a69a179a9b3c5510abe4e9277ccef90975461615b9184974710742048ba2a6c31fc44dd8748a6bf005400b966f04614d0e9a184baa06f3a441d349419ea6250481b5027859e0b54813535d823e287a9abcbb90d022ef29a9c68117ad42d6334866d14353e2685a90508e1b1c347bf8f8920a14d2e1078d7882372eac3408bae8217042c08d8134a6930fd40f05167823e3552386cf7f22ce5c2a383c70d0b821c1a916d3e5245a52527eac1751fa946e650b91b8826f042c09b53438a0e12727f7ca8f1fdd4cee050933185ee5702997d031059e4162962c683258a16d2996c8ab12364c9a995c6db1c114c9e34086c2828305042005325aea241641aa9080998b33148245323a09e44141af912aa20f04f419b4f7f9efe412416b9106a62f15ec2a850f3abd211243ff8d369d8f04ac09690f2800b0014b1847d98fb23b1c1a58363215d40f63b086ef2079458e1698fb6a2973ec48b19180952f58d48a54a958832105c60a4815952a205454b530d8ffe4ecc72f4d5f8be2184c6af518581e2130240ac2d9102943ae83c86eb20813d962fd9184859b3d94166446988d22fa420f8c9aa07b1e5c71c49d193a20d7c1a290ea93a341ac1a4903c903f207c4e84469882e11a2985cff920b54c1635a95f6a5bf1ca42f3498181820b823f0c233130108061068201048915fe2bf855084131fac3f0876683fb08240fe8244a557172c9555235866e4fcc51f413d827a48d2967c30b259e1a5281fc74301a1392e4078e4a9ffb1cf43b34ec7a07e40da754d2df13691e9e7548ec709c2138c7fe468d8c0a29243d3868ca5ff199c26952fdabe61bcc8e2c141027a4714199457f8afe14ea41dd1cd10764f923b4c8070ed1395e9f986ee8ccf199c72b52f787865682975c7a925714b9609c961ca0df41bc2a852df8cda19a471c47b38d2a201c3d98766a5b314f42b352bd807a4af296ac7d126693a5e27b8e9729813d9e21e8f66a5a30a74b0a52cf853a291a964c7fb1c7d37361fa8dcd06714b1e9ac9158a58310b47ed4ff1870a3fc41c05073806e41ca95ec03500723cca95cc7e30fb61d9a958c5170a024abe6b296ef11f11ece30287b325232924347528f8bba5cca870c5510b1214ea7fccff906ba0d147f34ff9a1c20d2c7fc4559a2ee15648ac4ebfac0a00cc7a64a598bde3afc23349818456085a05ac0b5130104360868a5893a7106c4e9488f8496223a7c9c50f2eb937fe1288dfe822b027408a4ee3894a3b8a5f2c41517c91e3e11e8f92803700ec00d45318ffe14c238cc6b50e310b8e21382e2881f1774207432b8f1e0caa267c6ad099d38d63799464996312dc658472b80c61caa046c0870102023406e80268c4309fc3104df788a237da144c2491c6909b61368288911f16844474dff8d3e37fa206c41d2d65045600a8114816710340594d7f883635fa93bc4132685262eac9898aa4e70d3485549eb8c2627aa7fac35d06be3fd278dc30b01ba3c6a935c0a5015228b2932c5510b2214ea350c3810d420e121f0c7ff07c145ee8bd9182a4bf0e941d582771d21494629e8586a49f0ef45d6524b9a0a0f0c5d7524987625752661d24919862adc6394cc3877e330cac38c20a493347c1df8c94a4870f0c1dc8b989727490c5c183b11725490e1db83bd18e92e36a1083b1077a2e324f0c9e1176d2a866518013154107660ec8244a46b0504122432b86560ff2919c01d03b64e22914c7f92675487ea4f8ff720b20d2c86f521ba28a416478296672275485e7a684e120e9423e3f987050ea5335e4b785688817102c66b4f1b8d4a423a759cf1b1d66137475c4f1b89c6137c78d5207905601da900cbe7083e323a78ccf190fe1478e215878b23c547ee1c0842b067147e605584d494f710e453d8432a3eb2014a3151f3849611228f2c3232b3d478e39390f08d0f13d438d96510fc61ce434390f094ef0f5453b48478f1643c20b7c8471b4d05760ae816f004d46963ff844282b305a40ac8026926324c421c49b186da0e924d7c9b12349211e4d78739108d188602c8620a3bf26ec7b44915a20a413c1698f86818700dc061891497e3105420e8bf0950750fc5414df38812106c5ff4be58812106c5f24dc58802075c54d83fc9b0310f44ba8027048a05041d64a839b8a36041648df283b3076454151db82fa251a555c6a1155547562a882010afe16728e9c439086e3cf61918f3ca0e700ec794418d831a41ca788c5e70e871d0c7884457935a115a8e2c43b0489470e2a281b69ddb3bb476d51a380c6062424e518ba3164082844c6132a1a30da80cd01905960b548444b978be22e5a776d1a31dd942c685890490596441a4afc95f204104fe09a813f0aa146a621b84390646100a85ed1631f613dbe16582d71edd3b8e2f890bc9d973b8c76582cf1da13b8e16582d51dc542f6017953c905f0dbca2d42cda17a20bc16682d320692a5e7a68a971f2146965458436a3470b1c78451a18abe))) (q (ReplayFast.packedGroup 6 0x35bc511927d0fba08cca6b830ca593498c25d94051ee94aa61869189851a0aac2ff93a285f70bec04792fb03764624303830d052e4e8a8c4c2fb011e06ecb9391890d2a16544bf87b90f5a0a948c6c4bb0a3a13f424293609c7f18ac034827f05550bee71f82fa9f830aac7c0c28d0619288e6b794991ba625fc06e833717de288c11a8fc09c7f181c347866329321a542ca830d0a3a03d464c4301900613c217dc6950b2a0bec8e480cd093e0c045bd83d927fa38fc7a0c0c11ddf02f45724e3f9f0213bc7a04301887a0bec8e482670d2a163c3dc8301061a5cbc28e86b501ea25e42a84301887a099c4bf86951c7e46346b786650bfe3bbc1cb839906013bbe06e82ab0102021c18692a9027a3bbc883518da8f20c3271fc673051a38fc96442fba392207c587918d05f60f62829c43d20a50bee34a8595161e207c1cc8397087a25fc34a826705f61994180c301148d414e3c583f527620912180c43d060254e48834301860255a217dcb0f103e0e6421e80cd12fe1a545239053220e0bec1865053961e207c1cb80dd24fa0cb40ed808d0096009c18b851c9ff70f2cb444ff5a3ba11245c18b07115222b405e884910725c744de4fcf851a4eda7e0d3a3061929be3a78a6e96d32da451b4cc5a86a22ca587ccc506ab3fec1aa8b0f1f810d561aa83531f9d33166628ff520a60d847df4085810a01fc01347eb8fba1faaa89c08f2679544628e950d89621402a85c081051e063c18b4e3fae2638fc56f4ffb86ae0d441ac8ffaaa0f0a6c9538294aa071fa453854fb85364eda9e4d3c903794fc625b93f09c7f28dca7d87fb29fe38fc5b4c3c316d153fe1e18b56a9f70f0c5c24d57827a0cc254eca9d1aae55dc7e451b3a3661592980c7d12601353e6a78faea9db0a8cb934fd183a202ba120c6610956326411a823b0482100452494511fa12a767fb8a9d20b13fae7f584349933326429052c9a3ba4b22a58c0dd095652c428e4c99895632627d5cfab2265458610281f91441419e007952a8d2f458434b906b0bda419a136c09704d947661cc83ed0fe11cce399817d23b153ae21d83309f8f3ef4a118fc6938b10d421d89c4936703746e089b2a1db3bc487384a321d9271612289c50fe12c165828a36a9cb029402f80f6a9c722bc4625469846651a282dd04320b60d2484252c9946e30f45f58ca7192a4b2458354d9870e0f62534c5d71c6629a275ec03100763af29fecc9716061d5464a410bab2e042c9fe54c59c3647b4a3642c5858a30da86ec235045a085a82bc4ff097527e6a5784ba91c30e5c1cc83f911c20912205c9f9083e102a807d0572326436c26f900f069a4372a58c9cf0a013c5e2538f16939f03bc4e754af9492596c3f854ab8d62146aa53c13d1481528e20b8c0aa8ff4774653947f1879527e6778c0b266e312a927d491249d527634f9300a9271fac2b4500fa01e3e5a66dccdb1842104c6935489815e25ba86dd05521b60d3489c54858df64f1a63acc75187a2e0c6ff8ca687f309141fc9106875b25d41d65483a8ee07328b0c6970bf617c48b0503f8fca40fa966d2cd2bd13c663ee8f18a8ff1a7cb2c5479a71a147278cc7e30fd23c62a39c5a9066a060c0db4ecd9dba0d2476652cda59a1b0aa38c551117a207a87cd47121f20d24a4450f9a1f20d148405471a292437c1a690588fd71f8c3f487eb1e3147168e28334a8df3d3483284df20e9076633184fb03b14a1e0b3928687fb0c8c79e87e307f9292e10581ff149508fe33683f7047e2902a34c78d0b0d2a8e5518cfca8cf471c2c78d64a8cb51946444cb799ea0ee465b5465877e33f2a2fd1dd28a918e602786130c71516e5f983b918252fc620d8bf0a8ab2cc405c8c1ca893107420d8c2c93f7095c4fd544586160332665cccb146e0ee463a5443960e50de1df8b4aa85f03649b6542d84c65a22068c0d10f8d50a61188245014a009a665c3b1077e332a9bfccb5077233c29b4c43706da1e52924d24926d1298e0528a62a6d34da451b4a7994f20c0a9b4c3b918e1288e5119368a4df28ec9bf4d47827228fa5b3c7952e724c4a50acd4724dd116620d8b6683cb2854568414f892a125c2ea81e481171164045814ea8430c2c9f749b99df626e4887541f97762dc45ae87ff01b2274aa0bc7ff2611493e27d8244a40347746904eed975e0edc65f495b8ff2256a5b3c41d16cd3b2e7658eeca233575c9278a36a02b027480a49b98946446223fc9b908fd2a5654a9200a2232c9c1e18ad49def02e45ac4459a222116477b540d8db60aaa464c8c925c652f2858d40d077a42c2a09c0bd01824a7c5765411a53e38f671e8d1ea81b28dc1e18b82a1630efc5e7502784922b6a7c4cf89204e42c2a01c0bd2979500610893fca5032ec498d8b70a3f747ec1c24639a50218e29fecdc12b2d4d9e2a8856126cd45a619c945122d1032651d80c89b770df46dd8384950b2a1489953f78f2a16720d2c06f03494fc62a581baa7df165c06653ebae6e47e426a801514894fa69468a2324f54f9e3df8694a7c7047c72953db861635529d4ced927514f662ca8694a7a704f419a5271a4e24f4a992c6b50a394c8e9929322a7a74d8425d53c9a34612ea4b5ca870a0108f613a896a845f08bc11e81bca56f08b495b4f698c363da266accd52c4a33f283dc5cb08e140be1b68e649e97) (q (ReplayFast.packedGroup 6 0x1ba21f0c0710b36143c13386d10db620242c785510a0a006c1f0820909ea0c1c5b343e187b210f41838c9080e31414287801b02e2037436d86dd0da20f842ce807129da1f9a038c0710c9a086c4658737054628d2038c55107b210f415182971f4a01c430586a72ab61d1c8dc43e18da21b7436d850f07c253b404784bb07ae15442c88539079615f21f0c01b0b2210e406685510a664c5c36e86db0a0a143c0b8826707c23ff410488cb117a0a8cb778a69097532467d28b6792f2557c29d4a69a6be12724a6c94d07325bba3f3c08f04b65bc497d82fb027e175c93243e1876611a494f8c95183a347c1f08bb68d4b0b2c85b4587819a0ecca2f8df31f21006e36d83c5003501c625d85910aa23be49328a692bd9006e36e83d302e2161c0388173041a3554214850f0b3647541b385910aa2078c282833b093e037436882a309761a94a9087e71b0613bc6df8d9b003637823f3c561009650a4aa246a58d4a1f9c92e8f748b0f1b7403881730b2205c406e86d10b0d28d625d95ed24c9161e2a882a32a6a12ec1c194511c66122c8d04071878a05c42c391e31012033403883730f8e1e1c18389d1857e0b32038c3d30a1e05c42c391e30aa25144404833b075e127c1c187b10da20a8c25d86a50abe3b946c1807109de517c2718dde8d4b351451a458782e203742c38373086e0f14287860b20de1a9421d86dd07a641bc151857d0975161e1e289d1060e0da406685050a1e05c42ce854116ce0b348e882bd22da02a42c349d18a1e1b7436883d30aa20a8c25d838328a63e942be496d9032119c27788b71e96592c4a047439e1e3c2c2708eae8d4f1a9c3a14537803a14dc66b4461819a082c5664171854605c221fc96d1e562a947af417188f21efc23c82a509760a5c9ff86d9075e0c344e8874b079a201c2e484f511965aac91f83031bce05c49b0843f0f8a43e221fd361097611cc24f8461087e325c5818c9118e6231445488f7261d10fe24f87c5087e44ca230c69721b611829b0d2e5153505c60668d5b299605c493250db89de51ba4e8c6d9276211e2384c9d121b511862308d77116e22d448b891f0e124214a0d90428e1318ec2e186130e12408a885c7f1286a4d8488592a700cd383e6e9897f29321d247075435a21649c29ffc4790e4e11e436c83d3276148a620e9228a7fb107499a4a9ba9d62a6a582cb0523ba32ac9eb936d19294fde2878694a77f477458353b18f8a090251aca3526c1468e25d81b7137613f48d153738426150450c91ed093915f69b3857d0aa14b5e9fb84349de33c94778834d1dad4b467da8f7b069a3d32694c59f0b461694694407f80fe2762954c6210529189e0a382290371059631384ba819306c402281ab02ca03222bec59d0afa4d8289fcf052266425c89f93fea4d744fc8c6d4e11929380ea7f8a3692cf49ac4c342fd85fa380a31fc9ad0ede18fc4b84645a31a159a22bc64508ad0f264b383c8945728ac4a24aa987862aa22d5c2370b5527c63fa89f0a09b4efc58749b3a09a26ca6e6c0a91b99494e18592d09d2f12cc74b5251901e295a8f2c7f924a50ae607682b88e3303d438c4ac784ee2b1a0e5c1cb01b92b063798ac08f231a743c841a38776068a3c6c78d24a1115e4068456947b1edc51e43c98e7a0f226eac1911ba92fbe13b8bee8b5708a42d549d5883227528edc42b23c91a1e01186869e230edc8ed416f804605ba42fc6990d36217a29ac5351e211e9658794e721b10c9e1938e91075625f43d2518d846608eca445189851a29c2829c2971feb4e341864fc1801a4b5a70fd3310fe1057e0b8815f004d050619a814106650beeb9392c884830becadd824094a7294c0134c8d9f9e0c3221fd46f05a610fa532c0c1017a2bb2120c6950482484c53285950a3929962588489a38e0c32120c6950b2a090221fce1f28dd090612082fb087e012463c95d102c2198ca58443f8a3a090417d843f010212cc2444a4d8cca567c646448981ba29947ea443f949a3f0428e824105f612ec82b8485091225fc13380dd061a10fc5228ff5271a02a47ea4ff581ba0a5c6dd81db1fa9293628e824105f60374a8583c5149a0df402084b3027229940134fc1848205cc17d4a65861a0a648e386b5015a4dca526c3c51f810c5e2b1824484834f64526831705f60f141c186070d1e198c6b794991ba625fc34a87b90481293628e82fb07060c5c1e28dd30d2a25fc18682a505460a5c21f938d0d6a12ec24287490f72288e11f87f0862f0e1417dc6950b2a293451183cb05f6023c8e4830d054a0a5c21f81ab12fe1a5406e816b02b603c450093a30c0e29943ef851d14e20c5c8294a23944629340478a3705f647244bf869501ba3fd4a739261256e4a145f28df51322484ca884ff5949a023c95b92a894cb1eb48c64a4d8d2a165451182fb239228dc0a4961f0ffe29341d78ff527f929368e480cd149a2dec48a4a4d887a472413382fb019a0c3439782f514ca4622511c6950b2a29348e482fb1446023c18682a5052e4ec43038049293235bc0ad8a70a76310fc17d81ab0362037428e9057062e4e3412290538152261a526c6950b2a0bec8e48a2305460bec2a591c905f6288c14b82a5061a0f6421e82670d2a147482b938d149a199400691ef21f20e5c8294a2392fe1a5486c8ee90272539c5098fc10bfe) (ReplayFast.packedGroup 6 0x44c0d5830504c205b440a85e5886210ec708415b82b60c2c8f4872e82b715f4ad283d7060a056c8f882cc82b70b34033857d02b605ac0d5816d0862232c0b6843101125b040b5826101f219e42f287e68cf310c43c5843b01f21ef49388559809a19e20ecd6510fba1f8c740406d903211bc2618a8d198a24d2033c57d02d6056c1eb82a5052e0c14ad28979035605b40448261032e0c2c03681130046019c013851703b25ce405485010fde27d20ecc5170046205434a897f0b524a6c2ac8d4503b101b62be816b02da056c21888cb087625e40d583af0112098418282970226384403389f50f2a076c4c385e100da136454cc3b3231e4312534c41b17d5267670d8303271a577a4bcc57d1c3605b40448197061656941eb8305054a25e428b84f7102a1a544bf85a9149a4a6c2acc99d1be6301c6408bfd0c6615624ced5e3227d25e6130857d03560c14089816d061610c421d8e1123d25512392cf8f299915f61e8857c8bc7178c6864715836e061c20794728afb25e413081b7030e498cb938089060a0a94534857d0a0e144496485d50bae0afca39812f250a16722beca6904c206dc1528297060a0f5c4bc81870306498c97d9727280a02240cb830b0afa16545f895e314ba4bb4358d05d226e3c244ce90988afb15f42ce8813025e355c8b695b1153115f628b973900460ebc2be8e350e2a1c943d487b50d622a668ef92b08afb154437c947124d622f42be4a698e5e25e61e88261036e10140c3926325f65c9ca028089075e0c2c07c843908621654805878b117a24c418282a52e721f0c8f487bd0b1e1a5c4bc91a323be40341d9918c935f019c4d747e7846e08d42188e1103ae076c33c804d004d19e640c846f0cf2130a346c7e30fb61a320bdc43d14fe04f43f34089824202249f8808914d223bc03d91c10b96180c0c3830502f529a604481ba946b11bc26184a5151919562eb85cf0caa05ea500cf69139f386c155498f883a106c619445587d23964ab140898112047c22a816704c20c2c4c7972725f6498c9bb813d14fe166c1b3947306624a3c1f49544931f11540b3854926ee165c2cd898f096a12ac18591e9139d27668508690939f0ebc18580f9152644d41e895af1299263e22a816726ee166c2cb854904c24bec1858517280a161c4c0c26124c65014b938a9307ae0a94aa2830b10260ebc13080f907a20c144a68f712b5e477c89a45f392ba420c2f9908492bb17c42f685eb210d25368ee8ca6919710ec13b83eb131e28023f3c0a9269111562a584548def18cca3b45878c0e1a3ca4c8dd32d9a198c00593ac86570cac2f34455823e11540118261024206dc185858708d611b435388148dd30b647a7458784c204840db92fb08aa0614a02858710291a9e3478d6f1f4d161e18586070d2a1a3ca4c8dd30b2a198c9ef457d87fe2f9222ac3d108a911be867846f206514e6342898088df3dbc867445b8d3e270a22ac45b08da11ac24f826102424bec9318a7f280a5c9c1d78549032e0c2c07c931d054a0c1421c84310f32165470783db08de09d4732973913b202847528a9308aa3c8403b85c510c6136c84290831f96410c2f9895c89b709f4b148f6488ab3a9429e916b08aa485c83f44559042136c433920708a9136e2f8882110ce2194415891700ee1c2c7798d871d9111be22d812125f60984185972724c629fc21c8305126251cc37b8ee50a0e4fca22dc261024206dc0c2818325f6498c53f94052e4e0ebc2a480f908b60a9418284390f32165426d85cb0b9e174c237849b27a62764498973901423a9429e8a9322d644d48bd921705ae353a26dc43904c2165497d9263280a5c9c18591cf08e2003428b843908621e2c3de91df2a8a5ce4998850088b70c2c3038d6f29323a5210dc245027a3732103c69f19c1051e11d8147139d01c612390268037006c038820710121b6c10d86d108b5086e03885390366056c0b581b10356059c2878171040e20242c7801b01ba141425d86d107ae0f2c183860b0afa10c421d878b1376150410d949309b619c41f79428843710c421d80cd02e20ebc10d83b322d6517c968457d819a43c43c5916d059914e6103859b0a71116e22d8d4726c20e643b8453982e2006c368850f0546194425d820710121414183807104ce15f4218843b0f161dc44dd853926e60f622bed0f10f1645b4866420780e215f422d820700361b74368843323b24d822bec20700e2006c28785050a82084c96b91d11fd5136eb9b91f9236d086e24e801500be136c54c85dd2215081e038801b0a1e081c0b3815b0436116c36e86d11a8e2a6c4a6859c843701c410381670a1e006c0b883af0b3a5bbc2038e53043649ec8bf421ba4d6403ca2f9192840f01c400d820725ca194410d880d0b923ff454d421b88b650040b883d907321b743688d470fe20fdc16642078a0a01c400d8651054612ec2be821b04121dfc29c8207143115f600d830700e21504282850f02920ebc1ec91ed21f22c1229cc77f143207ec11843e185963dca038c17101ba154403888090db61b441f094ed0a720a8c14b84bb0c1640fc85145398da201c440486db07c253b47d2859b0b1e1544282850f07ae14ec00e84d5002e53b44048171075e0a8c1e592710f161ec42c343e18db601c400d817101ba0f8432683d9087a1d1c9c9892f0c16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cba0f8c3c5085e0e0c2e28113024604f4951811f060a1a5c14e83d30ab201cc185897f1ba61c5428387b9259e232c6ea821b03e2179238ac3c506160e0c14e80670a2e1cbc9dc973904364f5471485610aa11a5e2178073023e0c2c3038d6f0e5d171697680728ab30c2c9ec8072885f01cc044c30b23d101ce08f881500e6048c08f830502260a5c1d785c50112127c217874b07a60f342ac8807104d156620287eb2a8a460483f9011230642a448a883313d510be03980890956141c2e28123023e0c14089829700ce0c2c07c89650d2e0f6438a87b1085e24844dd955b0ab2127234bc113060a047c09180730b8a022425589650f321a5c24f8ea506160cec1e2829d0e2a3b9421786f512d925961858813104f10bcaa247eb861627d2217c4ab0a0e0c2c7b88e111376018c39593430fe2158433491b2811317140398123023e0c14089842f07a60f3404488070fd65cea044c405075e0c2caa28915152602243ecd5af16f910be2e280730246047c18281130fb20c2c217973b09fa551438a8f76885f019c1ec842f08560a74aa2912f149a455a3ecc5c500e6048c08f830502260c2c40987d90fd713f4aa28f711c222a1c3f847d98616204c89195448b8b01cc091811f060a142c28895450b72448a292c7e114861f84512422f872e08bc122407380e601ea21fc7eb0a7a159203dc11f102901ce08f8123060a044c14b807b078a0f34039843f15260e5c7089544887f0c2c21f850718021c54490443f875e03e42928a351c220e5c55b4073870e047c7528123022603e42858a7b18023f146f790092ab20144039895d104e17148d58863186e10fc4b287d9201a142c288812302260c2c2dc8b6692cb0b244b24c0181f22ada5b3cf772b82573c8024a7b86160e5c490880b14f524861cb813d246a0cbc816407b880a047c7528123060a044c1d78067061603e45b383d90e9601ec4908915180254145be868323192df6033830b23ba31d2490ca35151a11bc49084c280f7019c1ec874b1d4a0c2c07c85110a16203c03d8c011866446c6438c3916fa322c63886831bfd30ce03383d9101e0c2c285807b0a224ae43b3873b18661654a594c33a2863842600cfc51bde4024aac89218c220144039895d12412d9e08f8305052e03e419d8367156f44d455b90bd27120b5c77e4b059a12397c62c4ab79d4a44d4aa296412e722adc16b901f208242047e4906d20ea1b8c09580970cb2112a55bcf5b1d6a590c7a64ab3ae0e349c3408d229543019c1858e9b00ce0c2c9ab4a4da6ce29342a84a998e765232526c6f51dc928066968e5f18d1266620d8409180104fe2a8813f0b22358c4b7853a8bcb154425d85e5133127d6a7092469343184430a90a693332acc24e49818c260a2a3a4c30b0a0e12ec6e9849c8deb157c31186f50e9125e652e949e9263537c31d491587d2355a465c97f1ba636c23f3c7cf0ea51f1e3058fa88337452489d8f0521be4414899819b212d1e4640587c68ef726ec24d47439d661d0a38ac7bd10251be607287908d63528c64346a79a0a0ee465f4655906643f4843834b202d06fe81481be840f57bc10344d7a53e33ea1fad29f19fd0d7e7ac8dd91ef10d1616c8ed0815702ac26b432b89862064253846e85f70dbc8124261a53e303a054c0a9027a0fd4735422f81520fd46d2910681134a7c653407b827a1ac2033c121023e019c0b3807b054a06ea03dc06702ce165c2cd972726ee0224130830b2b4e296c409822f0a0e01ea117c08900ce059c906859b25da09840dd95a70e2a0c1452d9377075e06142cb94050616145c4c084ed2556356424d822f00da02b454c422f858201b2103d5ad1b01043e0878ed082d70fd46ab4165a3320caa087cecd068a0d7c77940e987620efc66740e7956e31da03dc1b70306501425d82fb13761be43d592aa80cf047c0338207004601ec11d80e701d2261c087929c80f70484033826124c229fc3bd8067037605ac13081bd040e008c03d808906160c14117850702ca17fc353422f837a06ec0b587e7045e48c49308a010ca91f9e01186050d4d195601181bb02d605b432a876d0c921a9a32ac6550fcd1fbe18593d88fcf245439792490cca2934b7d918e8ef7081c40a473fae720b3232ac65529cd1ac69e993f31535081e0908067040e1654b328438840f569c1034647898620642518a8c840f10e43e282068b530d6c65642078c8e05ac2188439060a16a4202806701120984185811314fe1ac4283873f04ea47444d082bb02ca18ac32586430d6e2a841d98207198653820b2d3c902ca0aaa39fca7f086210ec1228439126209dc9e989990bba163c26946b1886210ec1228185236e29fc21c84051402145c3588abf1fb6201c2c7878f0a02359449846b18f164f0432a89a124665ce428095bd055618ac1d9929f040d191e03381ba8b53048403392608b073fe43bd930a80cf0484033457d8b0647e22b6d5e30e4a4492033c57d00ce1654044816d032e0c2c14b82a525da47c42888bf12bc629743584207983a34741038c5880cf15f40d580670ada5694182873f0b52191c18586950cf32934397464782da38722f2c55f295d15b62be81ab060a20540b6826102261794aa24067854a019a0adc6471af5019e03385070112056c25d830b0cf2374c332849d002a15b233cc15b0afa) (ReplayFast.packedGroup 6 0x1ee93e81d703b610ec6e293b7024208ccaf78023004e11b42cd857f00f629320cdc80b1bbe0c2c4bf87c50046264490993d50c56166c2ca867300ce0c1432982a52c3e26645348a83087a066a541c06716f641345be419b854a04840918113096a441c0cd4a698f8a048407c849f06760e142a58a6920b1202e3e2859b0b2a0484283811f055601b4033961f0ce60c2c4058a829333300c602909f1331377e6e684b11bab04841554dcd8242294a6dfc73b28825bda470ca2711c136c66d882d705aa3d5a6d8d09905a63d726d2c66318f1328e122840119461fc26cdcb0f146d364e545927c9b070db41d34d819a5a0ad419187e90fca56626bbc5e712fa0ae2639c7e90fc61f74005800f18e5355e7148a6287331f741cc8a9a9a9f251452580cc9a8f3c642b2422d845a08ec0dc4007800e01ac7334d2d803a003415a8a708b8f019470d415586ae055203bc65b0342171c03b409180b612bc048450d8db235e434a8047283214346ad95d10b3252c2667cccf1efa34b48b390e29a5b047c82382d5058e43f485786d91a59333e82382d721fa0b4c6674d2dad620334294869499c300fca6547698e7a1da266bc20f00f6364a044c0891aa9333e90190e28b57286402a800b0b56080c510409d807e53e4a1c809d145a45f25bbc4f709752da65b483bf077a2dda068c023100e190432480d0839f1454082415782ae073a664c51508912ade38789b692d71f74bc547b58f6a1ea437793aa8a2f169434e851685f30be4155460d8c662ada2e9c6d31ba61832130c23b12d507662e982610db2181c0b881d88ba71b649ec86d90ba609842904cc59b72273a661c0410371291e12480b9257d174e36c86950bfe181436c82610eda4ec2130c6d90c0e17fc2e5812119860c14155827f00b2098428384bb2a0e1a54ae78a472549098623c85950ba611e414e85ff0242330c155827f00b20c148e586d904c23314a368a471c3509862ff83050c0a1db40338261197a04ea130c6050bfe1db403385cd0ce6476c5fe8260948f1d1c52342618276135c130933715a533162ff8607231d330e090860514a7351403645d3824217fc30285d30413019c104806c8ba71b6434a87ad23d2019c8e586070c0a17fc2e985cf0b9a172c3b68121023e044c09183050556294c50c82950a8247b43a494c51985294e155827f00b21db4587804b146e37d45f293dd238a04f41ce828f14a5082621e820907b1330e09d918f223132b6090806c99470e84a534c9184ae4672645d3b3061932065f88df491c323848e2401b8616006a63bc6d3208931ce51790d098e3165cb9e4c338a8a194632884ba8f0f0ff42ab82ad04fe0baa1e4cf1d07911e163c28787136e3d52600c2510e620f0c36f4b67a7524e4a55bc3c3290529ee127806f0ffe0f0cb5a93f48393036c8e681c9106129a627791390bf6081a526d3a5102929162588dac86670cc4199801d1b492896ac983a70de6179a4fad39f1c3d27ae7968f3905963ca24ddd2bd20e526861de8946913358ac44c497984b209445db496d976e0ef464a496580ce0c2c664494d876e0ef463947a18ff21e82490d10f1aee413a419d425139d209e2ff8ca32d711f6630d84b12d0d1d963f8839914a11d7608f8520869f0d3ca5f473f80aa03da2f2cfa521c117264d095d922dd07ee09b81fb0c0a1b646b790530a3915b606692790d29145e06d94fc872b304457386e5181907ee36c81d923d20f4c12041d9a7b214820afd5e31bd60b4c71541378db24f6209acd491e1904be02496cc818711b40254093855a0b3203dc067026d01b6036807b0616472203dc07b07a617940338a191f8201b418580c301260f3434a897f100e539cb5583050226048c9dc8135148a4a6c1ca40c38c921d743b2929081270224036c2a500da166c2f2807b07a60f34036811f04ba0c1409781d90b2e0ebc0fd8517093e12ec1188093082a0c2c3ec894c8127008c0f183af061603e416697390e4a27d40af8f95226e024c06145178a2e5a146f582d905a64c7a28bc73f0ad907662a585e4825f01b410985e480db179403d83d3079a209c036806702160764011815b1f8216741828517025e4e5228bd6ef057a45fa0ecc30b03b22fc42a595e314ba451a036c5e500f60f4c1e6882700ce042c50c830b087210c4403878b2d56163c2a585c9291a1ce49a185170ef613b49ea8d6500d9209e033810b14320c2c132850b0a225b9c1828595092e10e45f8854b0b12033c9f5872512f119e612c8251170501ee03d830b0d2a166c2f2867900f6019c1828827023e3f049d24827861647a403d439b85820af433694d280f701ec2f282130bca044c091867900ce0f64182811f1f8247c4aa28e112b820e6c77246798616209c34a85e506d20dcc08f83050cf1209e2f2837300f5202e60289992ee2300a3f5c067181e2d846158e21184d1c56011880b01a11a5e19d89f28bcb0a9403945c58c0611c22acc41514d110be34f8eb687f3431c23843958b1e0782103c20720a9086e20d8c0e840f424cb218f0083e3018c0ca407380e607c434b821b085e0e541cb839902260c1408f8123048a012c185869512fe441c1fc81db040e1ee4a57442f843607c4039830b0226048c4bf91c4843707c4217855900e619cc1d780670616207c0898305023e048ca3f961f0a4a)) (q (ReplayFast.packedGroup 6 0x3514100468d9a8a1a320fecd4503f91ece6a287b28ccf35143334ecd9a8a4bfa72bcd451cad2aae6a28aaa9d9335148ba4eb39a8a3b9251ecd4514793abe6a28fa48f5f35143d74e999a8a3a62518cd45146138e66a28e388c9f351432746fd9a8a1bf2515cd4514552b166a28ac4853f351414f42319a8a08c2528cd4514a129266a28a48948335145204a3f9a8a28fa51dcd4514751bbe6a286ee946735145194a2d9a8a28b2514cd451451289e6a28a2694433514510492f9a8a24ba50ecd45143925de6a289769437351450d47f19a8a1fc2122cd4504893a8617a95c49d37071c9b54e9587722fca740c33f06ae3f9c7f084a11fc539ae1ac901294fb2bd405c8bda94ef093c99f48a380ce0c321e7d3bb25420f3c53b88a31d4239ac15081ba94ef228c950832f14ee4eec1e7806701ba1c7c735861d14fa179c334934d05424982735d3bb079e1cf40338e091f0129f66a2861d1dd6286a53bc3cf0e7a29dc0d693fb23a529de53b8a7d0865399e0d6843294ef29dc950836f11471cf49dd83cf00ce228c7c04e1d8a1638726c6c2511b19396635792c084a74504791424784a6091c60e4e53abfe461c68e43e3855a0f8a5c7cb7f07622e3a719c76f0c9225c270fcd4514c645d2564cd4504b62b224bdc26312f532b6403871b1a8a1cec656876a9c3b0f345b3414f89ee053a708c38d0199004e6a285ff0ebe1d643208a4900263e62707d46d23da4a9217dc2fb086d37f63df94589bdf07645214ab9823e15b434a86530f7e0902390c72315711c4e011873d0aae5dbcadc82910e421c4c77543f787ee45b25adca1500ce2d6c0608ba498f7105420d8be6809301249494bfb97f631ec82f82d7229931ee16982d9210d2fee7a98fb905aa3e5a4cecd4513390cf61a8833d06a63ef25f1cbe3082e107c63d4be397c610645fd47a18eee229c48c86810f41379e5da8bb916ba2b5cb8d8bbc8f931f243ce4de5849e4b2c9d04de1ae96413a6efc07d01062a2a355c6ab264937163a790129b4b4d3c4de4aa9955259145e04d938bee090a6bbc07d0106009a6b5cb7b00ce4ed2498c04f006217bc30984a712610536095814c9a7f28a43b74cfd900647ca352c6a52c753386b9e801b0a3904fe10580a30af63794b9b85dd027d3216371924c9487198c6b54525a1ba1492352ca4305aa1a92521d02b059e41520adc71b02b5243e341969c868b3a9c1a28eda8fcf5ce4521916d2b6209843f847858f0a3d1a0f5c0bd121e07aa3e4c7c90fcd2fbe477838496fb0c2c02c8694965b45dc2708fb120fa2b0616a91672289299eba691ed0669282e3688520803f007c6bb419b846a066a0ebc66903ad01663df80588b5735142d547db8bde581a29cc4270a7114de0078536847f1f6c11f41639a8a058a086cd45021904566a281149377351450543998fd20e62286c11f0a190246021809082af060c0ab42fd82323382130c7e904c1093622e89ba80e30934038405d80ba0bf21efc38d29950ae635782b8871b0c2c46540c7808a031c1018d4514cd042e6a2810a864f0f7c1c6427784ee0c9a544c33b28e12a0e90290f294d318045604a4da6d210e24ffc275285110ee21d8dc493f33514937423f8fca08fa080c0b10201267653182c093330f5c3b649738c9627fa465c1d91add22ee32f86b6916b15a42b38623093120b63ff880519f9073e12b9329039d202e40187f91a491e3e934964f0ce11df61c081f528a11d8e1e283808e931a544bf8d5b1a7e0332385c0cb019a405463846218146037401f89b30c4225cc6b14665807e5b92322c33f199d124624896f68c4351d46fe805500ae358a2dbcb3515ae38845964457990e0ef45d2443da4122fbc9db43d59c364e34b4a899c86074a941d3418f831e0e9213dc8b3117622d48d5882d0b6d08e63be831926f108de653830b160d079e51b83b918f5021612d806701ba37c40a1808524c506e620a841d081232120d6c25b02ce08dc0f3816714b608e411b8167047606e412d92d303a6019c0d682a12c2e3f6c1ea8403060609ec3c743d58106059c0dc81ad2c2e0f547ed82370476096c03380dd12e63a3c15d845706190f560d6806729aa33849e342398372059c21483d5070906e611b816704b6019c06e8763037606e49e6803f29963c74b5141b9846e059c12d876303724b4c11d92fd046e074c03380dd0c82180421d8239204908de0b383d70376020c12d816707ae06e4969876d24d208ec11b843d1c121ce403380dd12e615fe15d89b4887b059c1eb81bb0106059c12d83d7037206ec969876d24d208ec11b843d29aa019c747830c887b019c670423783a65a8c11b437f80ce4adc052873e862f46545444237a5fa100a0ebc2f72cd5066e11982371c2101ee18b87f080db17e4385405980b20a6c036405980b21ee403687ad03350166255806d04fe01643dc830b0c0e52646b7807b0242369429e854b08da206c3e287ad0c42008c2cd80f903ae232c1478bef1b260dfc40f8be52435075e08f864483370c1413f80590c42048418589f9254e1d243a3950680f701b413f8059195901b6090830b00f61994a1f904500da0aaa03dcddf0f8a008c090819b24fa08cc0eb81db2bde009c23684bb1bbe04843e2819b24fa08ccaf781db046a0c2c4bf80230f721eb42ff899127460a9403d8fd50709) (q (ReplayFast.packedGroup 6 0x51ec033892b176e250ca9b46618b3e197618594548923038c0608d8e81c718140978d8f000e1f5c2d285a30b3e30746138c2513da138c32e8aed0616019c2838c2916c2303c29f937b17ee1afc615871f2dee038c24884f728d119766c7859f0c0a02f460e4605800e19743df8605025e363c2d0859f0b22345426f8661289e39d2330c59f0b42363c18580bd168519762c885e08c3b1b743f845e1825e363c2d0859f1a2a138c7494013a87617840098e5c84e7187413986d32d72198c55b8126825f04bc72a45a78b4e230cb6c8e828caf153400345338dd604c46a8412f8a92001a014c4a110d651aa003c12f0cae00a4003853d1b15001e09786570a6635c400385a123ce23cc4348aa51ae9195e014853d005246b432b8e8d0a66001c6d78e832dba23cc43496e31bad195e74185330052001c6b084b702323a1470685e9032e36bc5068dd68b4f16942d196ce8a67152c01441e9923e1f6a014c0291ca904fe08f96e0823b358c6bc402983d2001c09f8d61006200a46d78533023a4aec4148e83116615ec8de923d1ebe13dc734411d893e128c2538e69098e3a32014cd61006200a47498657093e128c2538e691d1a186c23e8e752dc213dc08e85a68caf001c95d96de8c4300c401d8d4a8b4f15f414f44c789ee1f642be973d0b7608c209fc1e9023204fc24f8e0d02c6131c299c0291d2636bc73a803b08f9131e08c89b30c42165c27d973c827f00a474981e90232037401f80070b4e36bc01d92bb08fa3a0c73a813f136511f626391ff2a5d07a66c7812f825e07a223dc5a50b4654c20f4c0291d2504be16b8dd6805317f40148d8e80a316942d0859f08f500a60148051025e07a223dc5110a0e34ac2998d2883d3198c0ec868e825f16942cf830b0a0a143c68480bd1671014636c800700a239542fc8029093e197434a87c50cc10146303802900a2290c73a4051896a12ac24f8e690c0e3a142d285a3025e11ec23e80511acd04be46088cf01360e2c700402983b21c1c0f480290bfa001c5c08541025e3944b6e88ed119e026c32b8df8825f001c2fe8707025e363a5c0cda9025e35c236bc6d70f721a52366c6cd29311c1e6f78e7483d337bc2fe8d8f03d2480c330ce4105a637420f4c0070bfa37bc01481e90bda363c26492031c760b4c6e546578db235ba0f4cd8f1cea04bc04b8e5b0da617fc2d285a128b231dca4c87990cae198472e84cd0e9628744688e25122e0d6c383412f8bf21322014c0070bfa00a46f7812f0292181c2d195d11d0a5b3400781e91bba1b4c63b94591cba25fc3308a1d100e5d244cb81bb13ae370c8fd835b170107a61b18aa50db2219448b8861237e181c63c86951ade1e64383874b1cba39e404d8e06825f07a40978d7083d3181c4778db31b3a1b4c6b782c91b4100a60978daf0bfa37bcb6686071d0a14f46c78607000e16840148e8323ce07a447996eb1ba107a62d091e711e623b44228869119e07a4b71809b1b8e35f46de402980523572264c4df1d161322435c86b08f5233640789968bfb047c36c80b10ce635e4112c695043b1f5c2d0821d044a1f342cf85990b2634d490e8b4287bf128423d40079eaa3a8c00383df1b3215b636c856c87bf378c1648e0b1eaa3a8c1c5c6d91195001e7aa8ea3000e37bc73f40079eaa3a8c7ac8e61000e3a7c25c84b10bfe1b4c6b68e731ebe23044678d6f0136382a003c38b1b32127c0038d6d09660bf47398e0b08f6233404d4007871636646f18f551d46001c70582c701123922003cde31eb239842fe838b1b32127c7aa8ea3071a38441ef817103c6011471b901306ae1b9c00380769eb30e2c6cc8f550a1a3a8a1c5cde3093e3d5475185a3006a3d647308cb1095612d46b68e731d3e11ec1c588c1119e02f42644f598bfa197242bc03710ad3d567aa8de290af17d442b4f559eb23d527afc5a50b460144251847c898f13742634f5985aa459c7244f5585ae36627a7c03f02325b927a5d29f248d3d1ead78c970d0a32ba79dd4f520d515b608f856c9a83011410893548d771d3c6a086ba9e733ca424a8a3303a6497203fc00b002a01fa79ac2552d1502166f881d10109390e72189f49e5b339c6798b1d01b61fe420e93069e570cfc5478fe49593019c06e808300fa2b22794c231092d15ae0c4856b24613c8645796929e334cb449649a7934e1fc2661c18904b62b2466192309b5b08c46d64c7f883a3ada463cc7f00a2231a785cdb11e751d961f487649def0374186897d2529351677b8b14904327ac16882d71f75136e41084da9523404479b82d71f91268e79a89a31522404a4d1c34d13450f960e283e49a7f351469f47e79a8a1f9a09fcd45027d328e6a28ca280f7351403d4d579a8a355a310cd450c4102766a2809c9e0335148b04cd79a8a335a6a7cd451a9d298e6a28a628f6b35143da4d479a8a351a4facd4513e914966a2852480e7351403948279a8a209a3b2cd450ec91dee6a2877a845f351411748e19a8a23822f2cd450bc903266a280c882d735140b540a99a8a02a248acd4512293aa66a28ea89dfb35148ec44619a8a11824b3cd4512cd288e6a28a229df33514a534ef39a8a493a525cd451495358e6a28d62959b351456649ff9a8a27fa11fcd45047d3bae6a2903c9dcb3514883423d9a8a08f2768cd45216904f66a2813c8403) (ReplayFast.packedGroup 6 0xebc46288ad11ca20e413182550312305c06d949508c2393c012847300d2302ca0391c32ed901e660f807908ca228a03cc3d7183a15ac48888af00ce2ba403c8473091e305c4ee873b10065a4c6f985ab100e1e2c4d389968b5709548f28c228ad7019c57492451839123e12a880301b61a74a56446580f211cc39d806715d2307c1318465182e146ca4a856b11ce0ebca714465901e098c0f6873b03121ad407a854125a644542ca853d0a7e2fa44e28a8888c3095406d8927239a11943e58831184223749b880788127024c72f439b845253420ebc473238d06563ef87e9140d004e009850b0329004e1cd830b03ae004c08f8617060a22ec166439b8536047c18586ad09f24114152839a80270a9414d8013023e5cf427c839a80271f7c3f481210616004c3658a530ed50e6e35686170fbe0c2c1cd95e10b8a180c008897087371ad435686170fbe1fa4033839b1c660ecc40a95450aaa4304ab183a6873709d4aa24195860a5cf42cb811f0616185c35b866911760b3418582a50fda2afc7ed4051a7b60c1c36d830b032a251432782ab06161b6436d819512d2382439c80510eda03743328460832b0a8c2d5839b07ae25a418386db091e203418584bb1b7e25146ad81951a9d16ae1cd94212e790e6e1e989690db20c1c247880d06161aa480a80cd1ab62a6c1cd90cc8b4f5ba493245a383fa3704133824514760fcc3c481e088c31e3c4da420b8ffe3cd207bc30b019a0c1c1858d550956141423086d10dba169c185894501ee05c42d1820b03fe01ec31a90cc8b470c2c4a2849d0baa5d942d145a78142118425585a3861605c42b0cd552199118628284b30616503495285a3001a0c1c707856108c1168e18580cd0a0a12ac259940d254a12c4953830b060e383c07b85611ac5123e1858d55061603342c886db101a123c18589450b421d9c39186d10fe2033463884ff0d0e169c2d186d9041607fc47085ab1dd60c1c31e45ab8cda43322d3c48f0db6386c39d82971c11123e36d880d0a0a123c952829714ad123e247880d0da212ac287850509661b6418580dd281a3384754875b0e361c8c38f8a1708664332247d445101a141418580dd0b961754245848f0c7e0c2c1eb8d5b061625a418381f11495169636887f08b473824b84940c8b431f8c39d877a8b3f3ae475382d51d5915e68a782c080ab0154280453398a2232459140c7a2fa04bc9cc8055018d058e0b188a4835f06bc70f452da3da45a2295c36714e9148e0178ec289fb0e042148a4089f745f401f947529f2240c51044c989f61cfa25cc3571cd50e8e1d182448947098c53f4491896a0aaa113c227147e0074188813c89131c347c4847d81424e9a23dca49208a1eca209c71924f6471a1f2c0d914ed0ca608f832887bf40648c543298f7e019c1b5871b07b20ca40918113045d0ca63e182cc864f2d941df8b5686230bd415e42fd959258320e7c0d9039d0a8627e849484f7166408f84890a3909ce172801912f9089e17b95b08007000c193422580062c2a10ec003044d058e001882282ab1edc3d587f0828b013c309827a825f015c9cc411987a6369a071c3290871027667f8b23181e1fe404dc9d3044235fa028c30b0142251490c8ec12819001e30086ef0bcd000e09780510db609cc749800300a2001c04c854d0a7e36bc04d803b09ee11f473a409b80060144258861b153e0772001c0031cd10146028809b000e04bc0b18e2d1bae3a0c0aa854d1b5d0146097809b1d1a375c0288e830542195c6d74051800e014449a8a0f11660cec1a591ab1c2e22f40a28387186e37a204dc09b0546358204dce2d1ac204bc74685ef0006038c7348dd70966046404d88d510d236d4a2583511b5e0274720409b81c6000c73482251cea026c10e42a1adaa24d2112c0a31d2d058e29f80068133180430d809880530cec27740038052000c0038e8300a3151c6d7402982c601440148e8c843b0bf4700416382c63952028c00700a2087436a86010d9a374c3468a1b2d7108761508e9280a30a8474982250542038c05886d528b2014410e80cc844b0a84001822485430a9c0b18e550bea0a8400180070cae188423388b3237a3d7c29f8d5c8543058c72a84a31ac10896071811f01623a1c6bc86d9044909ce2fe80e282c7001c00185431d05000e07180070a46000c304854f239e36bc742849f0b4e3582001ce55000622cc8de8272800716842d182a12da614cc296852b00061704233849f0946038c0038daf1ac2385c08c804513760dc40b185ab158d0a8647588bf04e73d7c23d83df1ac237a41508e8c81c7001c6c7812f0cae0c440718e6907ca36bcb69802911d646d474688bf116e3d7c23d89391ac237a474984b904e50f96003853f1d05038e003853f1d06001c071831109ee16042dc85bb0afa08c474c850f27ce127c32b812f1b1e36bc74984e32dad0c466c7812f006e001c73a847d09923a4c2f78dfd1d19038e18880e30c0a3a7400343118bc2038e3028d8f0b4a167c2488d0901c6141ca2a40e38b3e12442d18d1101c618146c780070dfe1f5c3e987cd19da15e429f931323da3364660858f1a42104c3cf894f12ae227448d83e5062232543918d1f28f6197468e45798b3e124467685a51a12168c68886051b1e1f5c3e6857b09ee15e466096f71a3e198468e85210c66)))) (q (q (ReplayFast.packedGroup 6 0xa3c0c7415992963112098c1c5055e264a04bc681004a092c21393350fa24c0a03cd239125900960ac802523ba3072012c025183205bc5ae806715d2095404b850f181601e4034817b02622fd20bdc079004a05bc5ae80970a1e302c36d81590796177c09d8e852c0501e603c87ff02b2009460c873102de2d740338ae904aa11244548943012e143c605875711ee098c0bd84a5261e156c5fa8179079606f20bdc16f16ba025c0ac806715d209540bd8bf507963bea0bdc0251832143c60581318302072204bc15900f21ffc0b78b5d00ce2ba412a84491152250c0128c19183e1e04605943317ea009460c815900f21ffc0b78b5d00ce2ba412a84491152226c9c883911286307c3c08c0b1156246c45688e511ee1cc436f8757261e21ec37185ed0262140c60b828301b64b6c9f28f350cb2025c015844a82df01e40128c191c42302c2c485950a1e306c6118c1f0eee16aa0acc3af00f227743ff83b907860efc5fa8b5d17d2019c0c38ae902de30742e28263181605ec60f830717ba091c79e83230fc64a5c13f828f04d248dc4529693080a0ff41ff8a631bbe0564a1642699c5e142460b424780ce2ba4605817b183e0c1c5ee80d902de307412a80790ffe2ffc6f98447114a48dc44e824704fe0bfa123c187074a0c3c8fe846482f705bc60e826300ce2ba40c38025183201e49368c17048e2f74146938d01ea0e942c4817a848f18cc12a80d91106226413f84050aae37ca0b7c06715d205bc60f929f248a10146f989050aae0ff491b828d055a496c5ee416f80f2019c57487ff060e2f7406c8a39253e24142028df3246e1e1a012c079004a0f0c2308b5c804b01e4012920f1839009603c816f181600945ae8247061629ec574424780f200945ae83c30ffe0944224816f18161bdc60f416f80f205bc60e82692dfe2d720d3cf0b20420b6480e416f8b2a15ac611407980f239bc0d38b5d02de307c03c838f17ea0edc0e688ad121a16bc12385b4871f30840d38b5d00f2477494f83bd080a37cc3898be8862b3c7493441a798420f3c03c816f00ce16bc2908bf5034e05bc60f807900ce1d54574416f80f239bc36d8079253e1014610841d082a308c0b78be8834f56ec1d88be880f3308460e81a70db60c2c574850f1816142460b807916ba01bc06d8595184601e45ae87f927ea0ebc30b41c986162ba428481c9182d0a0e5748c1f1006249c60b41a79842307403c8b5d183e0c542888c0b034e0ebc1e983cd039a2fd445488f70506306498885e0850701e45ae82510a16305c34e82710c565b9c37f859517d2123c61141a78a22203c0d38c19132e494428586410a7e2a7a0d3c5111816307c03c8b5d050618ac1f1817f04a20edc39a81cd1152212447b8445034d0a0e141830f00f22d7460f82510c7a2fd41db82710d3e0e3a31ec511181601e45ae817f100644341468bdd0df217862858c16850701e45ae8283076e2fd41de888717d10a0e60f85e10a22302c03c8b5d039a22b4472828317ea387460c83050a162f7493a8c16871f0c145ee428380f22d740e688a9113609440be9391071e30643ea828324a1178603c8b5d04a20ebc1e983cd039a2fa45fa88a902fa226c9c8838f18321f3c3ea82710c565b9c37f967b0bc10c5660e85951842307431e83d3183e2ba418a8c0b08d218fc3728503182d18fe60f8681184518f66108c1f15d20c54605865300f22d7440789db13be295c7258c1917ea0edc0e688a911ee226c9c8881b18461a54893887b261e44a430886eb0cfa19d46b943158b2a01e45ae806f062a0f4c1e684691e222fd218acc2300f22d74401863d17ba0c544808bf4862b1cf4a6b831502f22fa41de8de48c7b01e45ae806f1006036491193f50c56185e1db83e39c962fd218ac3cd051a4434187832317fe37cc3d19691114a305c44e83e3271901e60338ae9101e0f5c03c82551832185c2878509062a1b6c6058c170fc626645198549231e0c1c0348bdd239a188696192748c2f307c0338ae904aa165461186058d0217f62e0841d0fa23ada2f0c595184517161dc943317e9170634093fc8b5709441e18681245115ae2b5850f183d15ae2818c1704d22d7434e868104a231fa2a3c7f50a8e250c3e4875312ae1f54a6745478fea24ac4aa86c0891f525c2119257278911962c48c1a88c30ebc03c8c21004a0ee41df8c1d17ea2fa43a38f3d1be64a7a03cc73b265601e2134c08f04d230840f680790c9a151c232426980ce2ba40c48025183a11841d783b9077e2fd45f493b70e8e535cb308f3d04fe2f7460b8df301b209a2230c7ff0e96019c5748255089222b4472848f08e612142308c17292a307a247c7ff00ce2ba412a8449115a24340128c1d091e491460f448faeda30cc232c50f183a39bc0dd446198421ffc0338ae904aa112445688e508e6121460b931b134900963ff806715d209540c48263004a14242878c17181611942248461115a01a447281b70a961b6c8c7830708e64c6c5ee4465875e0ee45b38bf4804b00945398465077e05b45f44465804a52dc0348a73183e1ffc0338ae9118a118445488ab182e250c48d8503181651ec31987d50ea616540b68c230e0a2fa2012cc1f0ffe019c57483af118a22a44558943123600942818c0b28f618cc3ea87530b2a308c38283d117d100960338ae9183e) (q (ReplayFast.packedGroup 6 0x87629f91ec83c314442878c8d0b2e153429f818d0966123428880dd0b2a16e40f087e9043a08d41128a8b1af2030a112c4051df2089210ec18d03c2158c3f487e30b7212cc2468503148a14442ca8245043a0be4aaf421d880a0874520822586f6101a10ec24508023a844ff41e18b7210140c684b32462140c28880dd0956122c2ca85891d9a15a429b821d0466089437887930bce1ca46bc81e0844b1fc41ff84010de657cc33492de843b101c38b852d06f507b629f81ec83c314fc8f6854d0b2e112c0f08b7b1f09059660481db02ca24fc545885c831b14fc28880dd04561ca46a385650fd21f8c2dc96f7091e08ec11993932a5a06342878595043a20bc19c847b1945087629f851104561ca42a685490b2e5bdc24785950b120d846bc8189004a5b1406e8d47067615943f487e30e5a05e437f850f0a06112c2a9849f09b219c41568463092243948328039064208741128f9a864343a416b8f78843b009437583e7284623cc422889502a20c841ed84e51a4e343459a8cdb19be036c10e44e5838a49dc6928d1b1a1e2cdc3fd87830a2d118e1268463116623a4014907928464102112c0b916662cd45978b3716561fec34087770d3a089226cc33b0a06154c24f91d109aa13bc1268463116623a47e38463116623a476390eb0a5e41e226ad0651f3a0b2486143618b12140c225836123a248f4aa244919e663f0c16b900086c314442a48597089603341d9422b8a7e15242cb96f7091e062428893930b2a1624281822b1ab2134c1b08b7b089603341518f8486c316542cb848f0312144437f850f0b12140c1b0448f8a7e159a23dc2b70619119638b897288b7098ca02443b8dfe16542c485030a22143c2cb8361804a5b146f383611936325c649971b16050d860a5842106c2346c6878b37038e10ea1b0c361038e559c3fa8b331a1610ee06d89ee86c3345c5978d07017227c2115c53f0a9254b4b7b92b3097507860f083af2e26194c92841e18b2a11a401286ff0b120704115814b03c108ae64d85131925078621c8ff683832ef42898bb483232dec1ec8240802317542e686c8801f1b6c0c8822b101e12d430182a508e2004432089710bba070414d800e838312d430184710022004ca55400f854a12d4301944d08e200440c8822b101e19044b885dd11de06ec2cb8361001a1524b0b876b145e31cc007851b0b2a1624132830502261354122867103361a845878bf11e8e451a007c1910456203c25a860308e2002c152876b0b42513447781bb18e6585c517801112e217742cb800f001a1174315850b293616542dd8589091e140412284bd251a07040f086a1271a10ec54d84050922268c232847b08b51246a4d8a9308b62b4423dc47b281602ec42888d909c9123e115850b01ea511a115c4b50a420c1425a973d0a42004c0c886410c0611c4005822b09364f54b9c8361235a5512115c191096a1484320973d01d6019c15283610c0611c400888ef235a1cec656848f0a9214f4b7b856923da0aa4119822b0f1a16743f0840509222a4c48a8f4b1ec6130425c835b210d12467a3929f18e9123e25a8603054a0d848d6853d0e462fbc477838108e2003c8f684552a89064615284b50c0611c400686c91cba5ab4ac886190c3612440c88521283a048c08984d927a2019c2c8854908e2002c477838117de2aac7598ff0832314f4247850b096a0a9430186c90226048c24886192d5a06442388011001a25ec2a48bef11de0e040058aab0b2e16547f8455b8ffe1fe469e44c1904227ac7e682c91fb112665e98d0100de2d3a248c4b50c061b2430d95911cba0d84238800d235a12442ca84b50c0611c400691ad06c23974ac886c90c36124424c848e88cb1194586449988e2003418282c11b560b32248c521283a0c1426c97390b22163c21c82cc891f511c30184b508e20034290851b0d92186c72e91c70b12136223dcbd917da095444c446596122c0c579867f2939116e64b889918750d86152845b096a180c238801106c2264436994590ba64fec4d686630b2a507222dc4b50c0611c400883611322002c30d94250d921cec4bb945887db0d8c25c912a86c31b4c4bf43358662521419a41fd8fe20fb451f413d870a0e0c09e8397067103be1b08fcc819753dc5158ac50932032c06680ef03f9109e52982aa83f705645ac810908b6271a0b8c15902125dec4e3414786b219120a0cb7d08964f9c21381d911961b5c23d873d26fa1a3c33186cd0d2a1eb44bf91e90a3a03740b881fb1932152c29e8141046a11b40a34461961e0e146408a36889716549fb4445861a0a6c260443da54a157c70744278d2a4f9c9d841c983922e821fecdc123ae29c21f3c8932d1908760e2821d11420f9a0c8c5690aca064452243e392c6257a1c7c13b1d090906120838f1e6109061f18ff30db20f8c7f983fd0113022408f856d27ce1db412043fd87c63fcc04486d315710f8e1c78f31023e35547f682d51f7d0e3e7df82d7071e3fca1dbc0a30723011c40b438f85920e2c7eb430987424712181c3e913450bfe1f4948f014242ec2ee8311066e5404772800f03162b1418442bb9cce10e2141c439142a35a40668f90806f00dc018803d1d4d076e6048bf103b6563c2f382bb269909a69db82910879091e904849d0c460c0a0e4c3c3171505ee25b849082df) (ReplayFast.packedGroup 6 0x24425282ad08dd0b061858ad70a122ec406d80510a1e2e940c9825507a62dfc0e5806904d22ef4a0a88ad114a239491b86d9060e024494082ad08e6191a134c30b15ae09542cc8025082e09e445688392689072e06d8255239a4bc441b8bbd1156166422084170049054e284850f174a1b6c0a941938a1e1b6c2848ba5075e054e9288bb3060e2ec423a8b712502054c473806911161c0ca06415386162b5c28488b10c422ec2079c5091761032e20d80b905c1024656b8b71113e2ec2021c04301220c2c0758073004238f494f8405102a287c866404380860c2c0658047019a1b44a89870a81974fc418380732a8a5ce404880430d72072c36881532e79024636d86b903960c2c075850927de024428785970b2a16244bd800d0a961524238839b045a118455a85cd2ce50246039954501961b6c075850f2a3e4304b898091060e010c185912f0852557401285b7017203cc2e68e851e0503ce160917d1e05032e039855481230c1c07580730e1a0b34b8990c10122143c8974091aede0c8c2a7837a80870c2c1838043012251b407580730da21b742558ed91c3653142e3850909fe064c3a385430a8a1fc4010971306460e1489785a32a89024614c81bb09561514a6240438db60c1c18580f3055601cc021809100b612bc238816d07f2172c2e68609070a42fc0c480cb2ac65512079c2690db61ae40e5830b01d60aac021809100b612bc23883f90b964edca6080f3198600941c789cd199509a6a068043095e41ec7c9420989863d8c0d084c081d7003c72640738db24f640e085490c0e11c400588ef001e32c436c85210412529407586d7060a01cc213826928d903aeb9e86d90a4203ac2c34209ae7a1b6429080eb00ce003c104876d004243049c985868413003c65886070412494c90893d48ad30284ae343458b3e0d1416b82d31e11158e00e80a114e1157e06c94bd260e20c43e5884c8a6f13dcb9e857d0b0216ec2dc82311d3114be97b8bd7077e2e22296c35706a23fda28bc35b06b23f32289c0d904aa200cb498899114a18ac91b87fd0555143613f884a89cb4bdc5c283bf17a5137e94b87411dd103a661a960f146d039e07480e689b3111c973855a892325345c7448f877a2d92246d29f115a237c68a42938b96175414990368917051ca79447b86863cfa231c73d0c9225da0a9c0f30a0100de0d581b1048900ae01b81531da600ac7a2444b85462162097c1a9025d10eeb0280391d7d10d65f88439060100ce95e8f4500663f0a098d237113a04c2203c72317190f9e77f82d522ce3bd21c5c7f124d208f43b54361873e0aaa08cc71d01a2046219bd6ad25650c868e8866f1de50c0625b944d0c12152c15382a3070a37d43b68d9a85ff593c2d842c58dc22a9213dcff72c220d5c1a0903a844b1fa437a8500842f2a5c10b91632105085e16a86e883f301f4764405580b601520f6c81507161cba079c0f30459077e16289348323016436c85950a4105c600e8d2d066d04ee3298768813f2f7c1808c6480b300843e280590f7e04ec3b687b90f5a3f6c517876b0e6e0c2c51481710046209c1c683851b761cbc0ba809f269905c6315806706162494339859529e22e4a09dc59502e2198c18580591cba1ee4524865f0baa00842cd813b0e8e3314a0e417183b20c2c347413b860a019cb0f830b0ce605c2051cc9d11c6329a044ceef004900860108efb0532008477d8121014602242aa40a387161b640a08ff50a3500860fc80210ada0226894811f03da413a010c191004207e410b911f0146022489386530c861b6c09d927b2e724cc418291d11aca033428181df0b26355440993e8842f0224893829b21220644894849f03f2413c10b910f09ba467c490802105aa03e419d910525160bfc7f742178112003c89341918112449c0fc86d52426064406684b104f61a520fcd04f1f0e1554164838b2165022604491291c7e424409d81f9209e085c11291cf023e443c01082d510da028417982bd220a447ca1c83e909ba09045478920844b02242aa421783f2022409d84a7221e473c2aa41f98112413c0c8912905ae3e1c0f6c2d51aaa44120e0c6d902810226044904f0716143485982c91f0d0226315904f0276443c253838b14861b64859911f0112248416482c706763e1c882811f1af21a543a4820f0f82268a044c6d909be02247c34191823e3e1c1858141241644a20c6c1f9040a09120b2d23b04be163491e821680f716542c4850308960634246848b095601ec288880f0b2e1c8c38f87110e7607b406e853f044a179c2b48a4514ce08cc21d92511d525d1421a8407019a1c9203dc53f00f607040b2818d0956112c259851123da1534a028ff703220dd412090c11aaa1e9a03dc18d0b12140c03d41c1831a162428181c100f759e48fc96712e6e16e403d41c183820be628893ee843b08741ec422b8b2e00920e0c18d09660524a0281650956112c37f85950b120ecc21d8321045607041ba9058838305244eb81c084570524190818d0966501421d84ab093e08ac17c4321831a12cca02821d21810be619d892084570634259940508760cec0b284ab093e0dd42779132844b16048fc96712e6e01ea0f0c03d1d7900ee01d803929dd05960f08405031a12cc28880dd091612342ca8597019a2fc4394871706d60ddc2f380c302c9))) (q (ReplayFast.packedGroup 6 0x4481b8dfd0c420a9c04c823d29e6549c4dc958b21da17dc6a2812b28560334773423d8c42001c65e863e831710ac2148007054e1b6c04c829b0a220374a2380cd009608d40c582b708c908d61198235135d07963e18437000e1b6c04c81e5288e104ca6d41e58db6001c2888a3d0b2e10da0c5c6010c860bea062cf050692416430f9096800f1b6c00380c50ca6511c38c851a800f37f43108723018a001c3268cd72a89031632087590ebe0a9413a8ed11c65001e0038641054e194c6fe82a5023e004c11e8208800f188400380c50c560c1438d82592d32062c20a8e70818b001c32985af0a3e511c32087590ebe0a9438c86b50715001e3298621000e03145e689c1080a19041538759054a180431581e5060a004c5ba8a1b0ee60c549de8b9c83cb2f3440189c115b6144cb498b751156187448d932717a1062e5ea889916f103162cb8abe800f0314391864f0bba001c07c842d0c82194c3ac86210c0218ac328818b1e322e220c5c64f0c021d643298641000e03e42ee86510b2e0a6c3228ed1085a062c310862b04aa0ec40f28be311321a745b587191721194601194ab12ed193e01182a50c821d643af8e3283cb200c1d886c7173224cc20c8f20800f062c15280230c820a6c32987590ebe188430087230c9e2894003801303c9193e391818b0536194c6fe86211da219140f2864d823e0b32322ced1054a1804553910d04664d34534442d8316190414d86530c421c8c3ac82a50c022494553910d144a08cc5348ed12699062e15286411bfa1d643af818a818b19046fe87590ebe0a94062818b9f121c3499d838a818b190414d86530eb20a9430080c5154e4434512823303163b449a687231cf903163108bcd0c56191438d8bd11726031478c8ada818b1904011842d1da2188438d8bd11bfa0c145ba8411059a2e740628f1d298d19163108bcd0c5619141828b932c3e2dd438e869f08b227945e846458c422f343ac82a50c562b6c78c93fb17a118fe15280208c7b047c7c2462381ea5432310c2a5054e15340dd461fa12a364c4e491368c3b1c3c13989768c374334a1888148c33033440a46178d3a48bc977403b80763f0a1f3cecf07ce3aaa303c42b108d06461e9878b085606446c245e18c925d7a042c1670109177e38e8119027606422b1c6d90ac5174e7d88f4d1abe3d6a2b1c1410ba5042e10885630215174e9ec85d30a41176e8ee8c508ba74f9c6e645c59f565304af145b797ca1e2c5f844ad8c0612b46a145b1a766147a068c16729a902b640380d12f19029605280ad0a0102768ee809c8b5708d4890447d8a42282c30e4117822e11f22d1d6ff19fd168655a83848b3f06c41334587902a523c86643fb8fce55121f0c94105ae0f821b0d06727323c0450143499b1244120c6c18d143107261e18d00813f0c2c2ca858707f6101404f81c903b34a7c69b41c980ce0c2c1e1929f1799027e1e4858707f6165403383490b3607642c781c9060a2b4c2c98683013e53c431583608b27315c0488e2118b90fee02c896a83b31a7c033859b0b2a587c0ec8ba918ce547a0ecc3c908560b942cd85950b0e0d240ec858f03f61d043a282e506161f8c3ee836102420044364829b057e180c192853b0aa20db40b7877b2a4e53cc3ae83fa86c304844e7918f0a960d841c041d98b2a0d2418587e90f5e04844e781d9148650721e4c5950616019c272830507922da22c3c0670e4e0c145b4830b09ca16541e4c59b2e26587cbc290b0869316543a3859b060a07ea0e4c0672c3e0c2c4e3810916f62d6486085b50856241c9a881c883f7019c18581fb218101b637183490f3601b2148c4290aae0c8caca829123221e4c1e44463854a53ea1ddc3bb0e650d6e32084628397166c012830b0112165464a858f1d36324a044c0891e82072a160c9a305820d641ad4581a6a62f4a2b6d18f0a6e0eca251d261256e128a2b5d2f311fa47aa2b1c067036206ac4fc455b92ba18e22aac1671be21f8486e8ac924c50406069810121b9153e87b8f231cf641fa03fc06701ba01fa26fc0f70ca10eae26f83aa8a8b4a7c68f41e783ce0ec41df8cd08a47537401043838a920e0a28cd4a1131513262cd944486bf3e8c1af8f9e895f051c52a413b879a04ea088c11109910bf61e882fc89531ce469f415b8046056a126c00d0ac500ce12680328527176c149447b9006156a150c61f05410c46052831084531f0c417403d807a148a0cdc229033505ae11a816a815308d405444758c021ed2238c33b0f49032603380c882d708a40b540a9845202a220bc27512cd0fe619183a486070c0c58741fd95360e7c0fe435b86860d6c7de42c1a026333c1a089a284d327a40a3847b1ea508ae05c8b330d022cda0e5c0b91605064e05e80c115dd054e96a8eb681e727ec9ce82210952241a04bc0130a3502460a98bbd083a03cc0a98bbd01222ee42cb809682a716545db80911772200c2cd802529723c4c45640f3a53e2eda048c0f30db6054c1858ad70122166c183941e81232ef40488bb70616146456b4153875e522c4b4849081e702445db9205115a24340488bb7100a0c2c51c8ad6812303cc1858ad701b602445dd87ff13a608aa048c30b15ae14245d880db00a2143c5d281930db609540a983d305822dfc03981cb04d20c1c5de9415115a229447292372502) (q (ReplayFast.packedGroup 6 0x1db475294c5009a21b489793d5262607d43f486ad2b8216742b2899d1aae078c0108a9122f60e741c38ab10b52321487a404d946a2a3426188c708dd008e0908305004602ac0a7804d053e0aac9c9928300c20a542e585d5087d018603092d8809b1fbc0558207009a047c28881210ad9053e10380ab009a047c288812103221fbc8c7814f0765064605581910242047c14f804d1e0609c4103802300ce15242a58597062603045ac43138b2a165c7f8843908c10a7e28880ab0046142c76c8dd4840f02ac02680230a22142c090829f101e03ac103429f80ce09c4048804d060a142c1e1829f0662106c20e80250b32349a14fc27100ce142c01190c10a222d9a138c0230041099662d8d0b1a46094498640ab80461444285806704e20a7c9d480ab21820082055c51104e200442858265053e36b40558c77001e0afe08f83b2853f1444138801118ee003c026811f0a16048414f83b323a2191a14fc51104e2004463b800f009a008c08f8121053e412c70282d71f590a7e2888271000e004463b800f009a008c182811f0a16048403397132182118c1988647080a5dbc15f4271901e003c0268023023e14442858121039a001cb0b88cd14660876a9394f305ae1eea103d25103b7463c9348a328323008c726404d8a22008c182804d1896142c67386a301ca076c1858cef00ce29742cc80252972106c452813119a60084a8f819108ad076e1858cef1006019c04882511bfe5a3cb2c8eb7196a09fca8f8457080a155c2ef8cdc809b1fbc02641cd8616016434a404d8046047c285821d040e0c14033851104e22dbc2858ba701ca013418595d31756008c09081cd097a20f42868616839b1444033804d04e22eb41df821d060a047c28581211e921d0c0e6824303b509c610e811f0766144402682710242142c08f80110046019c8e884d30b160084104864d223205cc5264271809a008c288850b02420c2c13880210d060722138c06701f20aac76c802122320cec89a421d809a008c18285110a160484185800f055609fc0ed802103921a0c2a58d9083b7019c1858ba717562dbcae9890e809b008c075811f0a160484026874323a2130a026c11f0a1601340ed8f48839b06fc003959c809b07344078023060a1444033830b01f208745c6951b06761a0c13892692b3a37542548691009a0a52138c33b101e008c288850b01f2001c216829b2c2e06fc51989d8843b392c39e800727f10736011811f0a160734103cf8523a23d8a0e6c02301d5012e98d881d1c5d008e288812114a60a942b18305023e0994285830b004616e42a48e57039a463c519814f092a3ca43d485d50b0a3ce43cb83f32bc6105402541cd8242294c288850b023e0c1401185490dfe158c0f281cc83b74744aa241cd875e019c185809119d229ac5368c4b19ce33bc12881cd18021a7c0729659115222b467882710bd6226c47283cd07a613cc98d8cb5190e19643089391062635ca011c465023e08740908a5306ea0cec28882a50ac615242ca80230ace14dc2cb804b8616081a011c2650242047c529821d06ea008c1bb85110a92012c28582970b2a0c2c19d82a50ac608cc3f0896f0b121ca40ed85d509a6081e0af8d6914ba1c9494441dbab3a008c18580f9053e076c8c7820714ba13bc82e4465824214fc529421d88ca04845298067043911960908a53023e1444285880f0eb611943f8853f19665bda232c2a525d60f4c2b1859708722fc452743e392be0f8c4b0442d8e462332209c7c32a310cc6033809106160f0c2c98d131a4634341288803088e56ac93a422fae260082102c139205e0fa41028311045e0cc2205c7c31cd90e2e8d288a9128614c21a9c37302150d26185841b18610c9e84e94b522a508de11b842f1879025e36784f9012d0bee09185bb0a4109b6228826c84eb0b5c7228357067e3fa211ac5f1244228120c5c06701ba03d470f938c81772aec05d945a8283050429040c585ee288a04cd0410686420203dce03064e0f042474007818a12d46fe849f00f60a9c00386db01320a6c1528021031608d4832907f0bea15344eb8fc906a64ab429f9078846b001c36d829b01320a9c062849f1bfa12d4152802100f6062c11e95e7005e08d4433882b00ea068426280c5093e0a9c6fe84b5054a008436d80070536026403d818b06a213ba11ecf2305aa3b5a11ac351005e36d4b14915a83173c14af39147226617d482c86e70b79037e34f847e818b15242a682a5000e1b6c6fe86012b22004403d8023054e026414d8475066e0cec0c58aa70aae037c062840b0b2e1d743f040df800e1b6c03d80991bfa0a9c06f418b800e1b6c03d82a5004237f431082a7013232f406fca8529e60b54a93407b800e1b6c300829b0c420a94114807b01be5c340089037080a008494f89c681bf037c25a8dfd00f61b6c0c5851d023e07966ca95448317001c30082290c7e01ec20286210db6026414d82a50a0e037494f89c7074e0e9481b87e904761404337844481bf1884003840500f6504431f407b8a9a037c03d8601000e1b6c06f80992e1a004429f8d4680f716ec03d40df8a92037c3e18daa81bf0cec00386010452188415386db01320a6c1528dfd03ca10a4215818b2e1a004481b823d060a048c08f8113009608d41228e2901bd08f60038601054a1b6cb86829b0452) (ReplayFast.packedGroup 6 0x3734025c04d0e361bfc02c802300ce0c2c0558073093e141c051809112f22a0c45688a511ca48dc8ee8c951a3e342420a8c0107160c140258c58814702ac37f80a323ba0c2c055804d00b2008c0338bcd1a6e300469881910041028e05580730a0e008c08f80a30d065a04a4e830518c1028e08f80ab00e6141c02c802300ce0c2c34184150cf2028a08fd1dd0157013402c83c880e7008437f83af00b2019c1ec80ab009a0ca40a780670046587c8ee80590ab20c2c54188ad10a622a442487eb00e604846008ca1023e3442090ca371a3e047e06094e88157013419480232e7a01dc12e8529023e0c1405587dd07f502ae026811f0a5201dcaa2861b2b620552026c0ab009a016409083bd193602ac02680590046019cb4c896c824301340338090815701340118067061602ac4bc91dd1a42477468e924702a502ae20a80aa81f32fc40e981b88157013402c8023231a107464d404d80b20c2c0268f470046019c33c80ab195632bc182977b188102ae026805906163d1c18280590046019c33c80f9083a4a7c11b404d8156013401040ab8046019c09083bd082a02aa090c3bd08461a14011806706164a7c5e6812124b23adc5e485912c3d0486033869f060a2dd2089c49f0a6e463a026c1130e9601dc026812101f2047c5298007060a0a5c9cd83e3103211bc49884c282330ad44fa4113875e0164011830b0226491caa48f468227048452986ff075e0c2c089841d08f6110c7a188a68227477402c8023061634e46558415293a0c14635410d93aa106498040778ac6073200bc0170b1e14ec805405980ee081c011830b00b204346a684d6821b01640868077040e008c08c821b181e076418285db0d3e5ca48624059821a044c10380670046587c02c830523ba008c03381f50d3e008c1858a832cb21bdc3418d1e80b301641c6802306160464182973903f6347208cd1dd021b044c10380230616048c0868119180a4a7a091c3050246046408982070386019c011961f180607d434f802300ce3adc3418e3c83eb31a43068b748387048c08c8113040e019c011961f038658940fa41c38d3e391c603929e824704640898077040e019c0118ba917fa4a7a08cc1c30856047c0f6411380b209c41e9838d0386046420282e30c560a74089812283f7013415f4123840e019c011961f253e048c4b2868313c107d65b683c318910436033830b1a6e0f0c5e64059821a01640e1412380464a7c4b2962b0d85044e05b878480ef2df403b810d823e551203bc0770ca6081c011806702460ebc18281130a0e2df4103804d000e3654adb9431021a07d2091c30500ee0ab4329862b0a0e081c091850723a22df40e1804d02421c9c529863c8247008c033830b004a0244132834908364a642f140778a0e2df4103804d0046019c185811f060a0f0414b82e300ee0ab48e8839d0a0e01345be82070046019c6ca8113804a273471e407787820a5c17183050246044c08f81c3040e008c03383f303f60a3c23b82950046081c17181fb0a0e2df424f81c3053a013409080f9059a130c23780771e9215f41d18eb280ef0b3419d80772cce1304546836d048d0fce1e0829700410f060e181210e4e109a1cec63d004a024413291dd06932c1491c94b885c75c540e142959be650420e1c20700ce008cb0f833b06160a541a483c11a7230a48f288ad114e236c43e81c3093e0e7468e41c380460cec10380672c3e0a541a4944907820c2c69c8c292e7a47944569341114e21f446d885300460c2c2768d1d01820b8c99a81c309d213ac6da877523ed0f0601182070692512414a80672c3e008c75b842f0fa20c142e08c6a8693273410380670046587c14a83490bfa0c14bbd8be08693081c1a4439d818213ac27782e2852b081c14a839d06935a641a4929e873b1a0c14a820706634a7c14fc41b00490a56011830b248d09c61e98020840f0c14103812104e20dd45294271840e158c12e812114a60ddc08f85250c99081e185859b0d2a09c42cd8aa104e2081c010859b0e420c2c1e18ab2840f09c4202859b040d09c61388021024205cc6c842718b36047c12e8295053e09c214ac59b023e097414a829f8852074c9e7429580ce2e8c94f42718046019c1858bcd17a22e74182841116e908be9578724840f008c1858f4a80b3158c02c41d9926622bc974419180ce37341ec8329029f0a5caad4013802626fa055d29f17a1027e1c081f5215a1152039d4e117862f3c3988da2809b003c2a48073009a37346f0404d809a2df42a4800f024201cc055809f05ae047c7d8409f8a920484039814f013e3c920a7c04d0956152403980f9029e599c8b9809f8e9e027a0a7c121001e01345be854900e602ac033833b1b9a008425783c109722a842cd80488157294c2914073809a15240078b7d095601cc04fcdcd004101ce0118121061603e41d7876d023e01cc40a809f080a151204fc8150d0610140ec4073a30641fc1ac913480c3052c012404d809a04842a48a52809b01340078121023e0c14155802300ce0c2c03980eb2a8a08bc897802103da0fa4a8f84050856171c7a58c6e809b0134010859b001e048408f83050556008c2a4854b00b21db45489545013e07ec436912f229645ec70985a8809b003c0908123023e0c1415580232e7a13b4033830b01f21a542a4854b0a7a))))) (q (q (q (ReplayFast.packedGroup 6 0x4fbc36c959d004214248be9765057a17542e694c120c238c46a2812102360fa40a383a5011204bc1c0411b80420c2c28793ef20c235140908229023604bc1d2412185a63eaa08dc30b20c235141c380350a121b641148e8104fa365443082d713e646ac1934115820e1b6c185850f27de20443b7876d2e12165c8308e3105a62afc7d541078db60c1c078830b0a1e0084284881101ba03444b4876f0eda49a425487370b2e041c041826306fe01f40758e1f003a06a42bf833910360c2cae18282820f101c06840f186164fbc076c6d92a8903ae041826303f1031e0638167025e04549d3405586de39b2018c01316490066125821e801b01541538055002202ec14682e500ce0ebc00680eb1752006401880f101da1fa46c1401981760a341d780550022003407582e500ce2ea400c83230aae05bc7ea80ec81e30b9403383af01760154008800d01d62ea414682c300624f0c076823b136103ae14681871b6e3c7c1fc87e905864f0a006c0bb051a0ebc02a83051f9e0b9406880151b020034a1285b080ab02ec14683af05560ebc05d805501d60a3419282e500ce00640788d77175203b42ab82c3023503c6172800d020d03ae1468325060a0aac097804129ae0fe407887e927860b0c83b8a2d22f9015605d83af051a0c941828fcf05ca019c00c85d50b9a1abc15c8055055601a46bb812f008236e40638ba9074a0fe4538836d06e24ecc8f7871517f6432410b924b0e9e03ac593405581760a341d782ab01760a3415c83af064a0b9403380191aee2ea42ca805482370ebc05d82e50032048408d80ed00aa1c9caa8411b851a0c9418282ab27320104a8194a080630ebc05d82e5001a00647e7828d00220a9c00382c306fa0e141ea82770bd217fc30182cd006201143f1899480ab02ec14683af01da155c172800d003204841828fcf01a2492c02a813b175a2b545d58b9b0236095478c87790e9e256a02ac0d10392492c1d780bb0aae04ec3408ff70342049c86486b5271a4ecc16191ef24f6175478480550935049e372911082472b545d58ba702361b92076c2e500320ebc05d80ed0646165c09140ed851a0e9c1d287630fd208ec39487270b2e4f0c8039036801b0ebc05d801900ce04040909571060a3f3c146801522fa00343f487e5260a09cca6b85e904660aac17b86cb000e180c01885950b2e46a2018c0bb070e0ebc1ef86a50f223b2c018813b212a0a14a438872801b16ec05d828d075e0c14090917d1b0200341929189057203b4ab88a6302aa02ec1d783a7024e298c8be82ab000e04f475985971fe1049e8be83af06da0aac0688595024e161a0aac3a11d220aac300838106fa05cc091c595086d04861468325030e36dc13187e9024200345319188824336dc3f4828d030e0fe41928d77024229e2080c0bb051a0ebc88c8db7252e1fa43a0817112f65192033c01900ce048c0808c7b253d040609180bb0b5e446414683af252e061c080832d19aa4a7c20483bf18f9048e05d83af051a16bc091859b02765a641fa414f8852155a09dc4050aae4352091c0bb051a0ebc94f84051595048616180110555041e06883050a4104069438ac901da35da033c5af105a02ec1d78ad3253e019c57a8187080a041c0b39287159201a4080410788362f6a068c0bb075e048409180d1029e0c1c62983bf18720c1c12b818706164ad494f890b027620dc03481070206034c17e8a7c829f034408f830718a10346091811f105a02ec090818706160ebc06c825513a6053c0348083233a20dc48588ab088e10140aa825b159a03420aad2b5181d053e091811f105a03641d781210176061c4e992871826303c1df8be7253e04ee0c39287185e35a4aa78bfc8247047c18580bb16462c9c1df8b01253e589420e841b16322ca42938ae6823f02ec090818706160ebc2cb8509060e048c08f8b2715ce2c7c3ff83bf0496106c07286a31602111c452923702620bc458c827f07f1047e2cb819716b6165c36c86db0a1204ec12a80d927520c2c35c8387020a20c491b814f05de0ab40668a8d21a6047a09dc0d90f961a8c09d414f81b20bc471787cb0277274c606412395ea314c5ed8c4d14fa1ffc20d96208243547c1838ad306164444090882d175202f40e741218616444412a951f01760c1c56983870a12432435180d90db61b6418586b9017a4d1c418923711ba49fc177931b00a6185414582ad2356247408fd3ef1586376c23740bb823e02ec2cd945a817732f40338abb0246047c2c58cbd03c6019c9bf80bb024233e455d841b013612fcae98509196d048e416809a823f32f40338abb04aa4924353811f0246516c97988ad107204ec06c93872b4d04ee6218c52823f047c091c5972d322a8a08fc307197632f40338abb023e304c711937e823f32f40338abb023e04861dc8121083610745f9859b0d4d04863ff80671576095422388ad1072040c0349249075e599208fc0b91d2903ae12a892d25c6473205bc0d901b63132055c37d0702057421b40a3864a432c9cb406580ca4a9203bc27b067a09041ae8347207101ce2fd82c480c30fb4120405987ae03aa026c75b0ec24c843338eea80970e5c97e4023a3ba02440308c94802701cc025804d00ee01640118067075e166c05580a3253e2e4c09d80b70ed2004c1ad40a3880a16dc6bd40738042) (q (ReplayFast.packedGroup 6 0x45482482ab1dea17c4017827f01c22bd46298c390ffe3cd4a9197390c6a0c2c06980b7016a1424280807708fa0e7ca3640e185d60bb406c80e10c1e37ea0a6d1a50882095459340358db200d41664127ad0a166c63d4035813a1b6c0938c7b228a053482c85f1006a1b6c8a285f1015e1ae415182971d5a3d5c0a8c02f0279053604e8c7b015e034436c8f7e824f027405780d10db2166cb428f7f20b21b6cb429145055a17c40938035806a0b5c36d86d9228a02bc35c82a3052e3c2484c813d8c7242240cb94d8824f1b6c8a285f10d720a8c14b8ead1eae00bc5cb855f2a1d02760a68799015e034418586b9027a1424093809c827b053405780d10ff2107422188ad11ca1e64185973d060e054405b936d0279054658e8b1f15ea4d942c48b20829b02bc068830b029a1424183815102aa28540abc157163a2c9c57387ff09e2162c590415784aa02dc79a81050ffe20dc60988ab2a1105560a68151060e02bc1858d691652341460a8c550172505a0a8c3070a1202bc068830b0b322ca46828cf3016e1ffc05e8f34829b053418380af105a03441858151181e2c8c05c853282a302bc06891dc829b166c05780d10db6341467f814d240a0f440b3825b1152006443a81b511360aac65f817904fe4f820a6cd050b462eba098cb1d0d0a2ca2057c13b061604c405783af07a60f5c28a81510b3631ec0a6415186161454b42830b029b11048ee88ad10722c8ca018cec82771654530813a827b0c2c35c8cf31e5a049c50a40af93ee1534057413b8616165c14140af8db61c8c057896914b62e340104131860e0c2c0988c550b362f6c57a8c4b0276313420d84bf0b1e313a09dc307026231542cd8bdb0a122734628413186160c1c57a8255125a10744568839189602f494f8c3f18a2142462641278062107418583070b2e049c94f8b23285e3142093c41d22490496135826f05b904860039250806300c4079c0130a4100c60188cf70b2e30442ca8cef1a06092caaa856b083e13849a040318b1200c42c78d02806300c467d859101e6304208dc0070555041e16a82d31f4103c6281816481d7037409780ea813f027c0478018813f008404f808306160c1c078971315be42c45b480bd100a073a078c09f020e12dc282805112d2124436c81e481d305fc20a89a0813f006404780190a0a00842cd809f0532020c07490c1029e3374a0840e980321b6425b81e50db20c2c01f94cb0ac1027e36d948a80730c2cb9e826108f9006609380f10032046c010810701060c2c034807d060e04ec20b809f19964ed40748c910dba20dc090890b0582558451b40198db6006408d810729162afc2cd8e6680330c1c09382ad02760084041830b00d2006466593b501d2095c06c8c91106220dc91b890b1cee0bba00cc11b06f2006436c813d20fd006608d81150db2006401c8379152100e600c813b022a1b640928039098104960b6810680331b6c36c812505ae00648c04039860e027a00cc2990db2049416b82c90072052409d833b00421ae42f8801923061d3c35d80730c2642943be908a8033008432d8863123e219c4218861111a46ac2f882990db2049416b833b0236101408381970d720dbc09886130c6e1d4400c90f682631b6416b81971b0e4232092c11505323d6c36c86db022a2b0c01080390236101408386b9024a184c35d813106de3ed2098c1970676512c43091ab111a219c4218863123e1ae430986370ea200647bd41258db604547d84019807204ac0a68389024a260418d80e10262229400c413d82360dbc19d81150532008408381970db22a4421d8f4d208216b40958151107e478444688b72d1a24e483c854320c904ee14c81070106061c97c85d90fd204ec1fc8127062249ec280973c82770a6408392f90fba4a5c08d8121024f1b6408a954482430fa490a83e9044d046e08a86d91029045608a86d927b6433208ac03f0616475c050810702ce0c2c06e8abc820f0c2c08380c70db255141858107018e04bc0788307053245f404186d900d20af4010881506c20fe408d410781e20c2c18382990db645f404186d90d7201a408384fb022a0084068811b276e0484ace80332a8a5d942ea8db91c62418413e82d710c645c48c081e922b50486034830b01060c1c07881070042046c27d829922fa1b64a8b818f28ae551208dc40502b22c544e389e71921045618586d920ce041c27d80212a8a2a4455883570682248c820410783da0c2c70640f18db602ba075c041035d02be0578e850c121db2057c0af010620341858a0b2e7a0374704876d24d212a439e970928ba08b428080eb035a096c77c853f02ae26d42688d7681d703ac2bd9269101a12a43b6830b01ba03ac26789b481d7206c2ce40af80a203b436c8051060e25a49cd80910042522c4a640838106152c0418e850616143c0579517001e18242e7876d0b2e16ec2ca8a2106261a8421a40af8616020c9f783070b2e3a1430485cd0a1203742c4859512f6152c2698435073608b47f8809f015d020e2cb81070db60c1c078830b0a1e4fbc010850901ba1b6408a81970106098c1bf807d01d6387c00e81a90312061ca5490611c62046c16982d71f56248c090812704ea27ca093d15f21d2361c80041218db2365208dc4b90112027e04f8384822b045408386db060e0a64078830b0a1e) (ReplayFast.packedGroup 6 0xe42cb80f2807302dc0b392fb0b2e013410a8201060e033cb9c8f710071033e0a0954480b3166c219404d82ce033c02887e1241a059c06780511be21b6c0ea90dd04b6050c0d6880d00b2166c2cb86d11d5e5cf42d3875b009a14fc71c92670a0249746dc40cf87a2059c12d80cf0aaa13240ff823101f2060c0c4849b0b96175c95591cf24c903e606785550b2e5cf427f8d62819f165cb9e86a902ce033c07c8df10b561734742926281f3033c2cb973d0d5240541c840cf8b2e5cf435486b90db6034c06790152432463a067c6db02ce096c6f8814303a211dc067859b01f1096636e85a4807b092c12c803c873f0e7c51844bf8d3a09c204cc021095e026225ac13702810cf655884b91f910bfe17f833c895318cca784427811228dc181cf6b1f0d050636c814084bb064c01280b90451058667880bd040d038e0b080e283e70c2c122414d84ce59b412240dd8d66037204fc2db0db2027c0fa814b02f207cc0a6822d0d0a0c0c40687f9279622a444d86db079a5aac10f8cc704ba4e441878da502921952181c179045a1a1416d84230db209ec382914d0866459c1ec80cd07d212a20a6c1f302961b6416d8427029a3d8c21c843304260c0a0a6c2db0db207cc213809f03ea053410a81d8884f2c3c7c48d410e1907ce25f814b813e07d416d859b03b2052c0f9409f813e166c16d809f082a07641258441115a214c1e7c58f045a4b740ac41f385b610540ec824b088222b442981f3091e08b204fc2db02f2108c04f843905761fe4221827b114e1c1425a409f897e0b6c0bc8423084e09ec40683cf043e1fe422188a911360f5c4cb809f04ba55cca064427897e0b6c0bc84230e0a1fcc88484431152250c1e58531043d027e36c809f084d12fe16d817908461fe422188a712321bfc16d8179084608b4342831c896b24646cf84b488af115c1e783b1043d12d62c88158895307d413d82971802556c12e43c7878e00d224ccdc504811246183946c83c31b6435c84c308de156c1f14127824e05e412c81e50ffe0784345412783ca165c0d087ff02ca13c409341e183d207840f28405115e57ec8c3824b02f2165c0d041e187720792093c58902b900f612a81d88077078401e803a8027004c09340dd81ba3962247c01314c903ae00980ea8203037408040ab81ba02aa091c0130245050600981408913004c30c447d8026167a23bc0dd1aed11d6009951688cb004c9f7429181ba0a42231c013288511860098afe88af004ca1b41938026064a115c0130455115606e87c6888b004c2b4431581ba0c5221fc0132abd0226009808887fb004c1fe443580261112217c013288d10b60098498884f004c24440c78026031a20bc01309f504be009812e8823004c6a2440980263bda203c01329c90fee009949a87e7004c35543ed81ba25ca1f0c0131f010e56009839487bf004c9cc43ad81ba0eb21e4c01319150f060098cc8877f004c94a43a78026414a038c01300e10e8600993be873b037429a439b81ba40da02ec01300b90e360098c9886ff03747ea4371802628521b0c01328a90d76009941286b703747b3434d81ba3a421a4c0dd12e10d1e0098d5284f3004c13c434181ba26da19ec0dd13690cb60098514865303744d6432781ba26aa191c01315bd0c6e0098b148627004cae2431181ba261a186c01324f10c2e06e897484cf004c133430580262b7217ec01313090bc6009898285db004c58642e380262c0216dc013160d009e06e802685a7004c58d42c981ba179a162c01315f10afe0098ae2857b004c57e429d80262bda14ac01315f50a3e0098b3c851b004c59d428b80262ce2141c01315c109ee0098b4a84ef004c594427580262c72138c013163d09960098b2284bb004c59f424780262d0211ec013169108de0098b2a845b004c598422980262cd2113c0131611087e0098b10840f004c59341fb80262c0a0fcc01315c907d60098ada83d3004c58b41e580262d4a0edc013159d07660098aec83a7004c57341cf80262c4a0e6c01316a10726009899e8387004c4cd41af80262baa0d0c01315e10646009851a831f004c28e417980262d320b2c013166d05760098b4682b3004c5a1415780262b620aac0131689037600980dc82a32fc4782407386c601ca0a6c33b0296335c120413d82fa223a098c1210a1e1424041880f0db61db42a481db0059048609088cc824f125c539851e822b1a0406940ff80260c32070c01321c21472069c02d00610346896834d21ad03364a083e10d1102de151809e816b1b6c057c6d918de3c0c16b93892295027636c823c806b061c04f9286805b0c1c01a8597015e0344185802d23ba2c8a016c0af01a2176c18580af01a200b4202814d115a20e4a5e80bd218900d604e802d015e03441858a15006a20b48ee8532806b10e41858a15015e03442848156805b02740938035013a02bc06886db0db21ae48a280b51f120a8c08582971d963fdc1ef802d027a17c42f5905c816b0c2c05780d1029a229c43e86db228a00d4058809d055a02d417082db0bd602dc066859b026102de156830b015e03440a688a5246e22b441c86db228a02c435c8255016e036407f815105d502de05880af01a2034c05b85090bb5034e0578c530ffe034479a40b5806a0ab418580af01a2053445292370db64514058809d0d72))) (q (ReplayFast.packedGroup 6 0xcb41d7802d03c60c1c09d87f90782477445488a703ea0a54424889b10fa107404f833b07a60f1413d821f2a9618c40d1817d085226f416990fb055e0b7200dc439101210c43c5805d011e006c011940d24c2372420181390da207f202ec50f04ce0c1c202805d014e033a00dc4390f86006c21c808f00461f0c0cb8d790a963a9424f86db052e0782011c6db0362008c25d40cfae2606f202ec50f04ce0174053c6d1087210c43b887370e721f0c3c585050dba0c1c36d881b0036008c0538403073210fc47040a78a0a15f423584d280bb143c13384390f861b4421887710f1635e428286dd060e1b6c02e80cf084e05dc18b857d08060e7c513940d014e0c2412241778a9605ec16083eb073d033e36e850f08721f0c2188d79093e101436886db0d72006c14b82a307b2152c7528efd02ed01766bc850523a210e418b802390120c1c7b886d11af2143c24f84050db61ae425b80230e36206c52f8297019e152c7528a9302ee3e2a011c4b710120c1c7b882590da2066c6bc850f0a0a127c20286db0d72008c39395bb0a96099c752805d281a0ebc0678177037b009413c89cd036722b441c818a804712dc2028e650046152c6e482970f8635e4752850f093e1b6c35c81771526072a0bbca9306ba174a011c809060e3dc412c86d1033635e42878505080a1b64133805d281a0ebc1ec81b3070e0c4c21f8177037a008c54841bd9af2143c24f813b0db61b6435c825306ba2b0c8448f5a80bb017437e83a3255106ce7bb83d8836312ac25985050a1e06cc1838f710336101c12c843d0e565034122826703620f5c1e586f5201506ce21b843907e20fa41f783070966143c282840700ca0964a06872b07a2099c12241ab9d76460c16b8edc80f3348411680791609054621c815081070a8c0414019854600620d4cf63019a16a4260418d8032503202cd02f07d20db402c418b845a31641b094bc827f0a7472f8236827704ec36d86d920fa2b048a540318062098c22d967e82771b6c36c918082631aa436d80430db237b476a813102ce2a0428082cb2e72117a098cd791d61047e25d918f01a50326208831b281e042205dc19101065cf204bc363048101061c78041086a3bfa020c67307cd00c605d80310082025c2a585630765025e064810a808302ec0d5811f0082152c09882630276044c04b8a1c8277044c00880f88263098c33580f8823f165405d811f0b2e47c208fc54b017600c40b6810b0356098c2cb811f0b2a2a5208fc5630e4a0c8416640f9a9223bccb798244806305b42c48595006204ec08f859701760ebc0a48131004a092c4058469089222b4429813f01f2345c42a8d24827f07bc68c40f98c66202c12584491156246c454894328f64b343ea908f1a36071c07c8c828263165c0c58024806302ec09d811f029200c42cb83af0262009467e88a9112e321c67881c5038e334c675858b19e60d9418784392ddd04ee1eb80ba8263009401882750d62200c144411f82da02ec2a58509035601042cb802d023e04c42a088b509261b6c2ca846923e21712098c0410176152c016811f021614242b18495092e07742ea80152eca0caa08fc2a5231d02ee08f81310175047e05d8041296e098c0de85090a9652a409d811f0db6463a05dc16d008252dc0a482630b2e06f493084a3030a02ec0128595027e003ca12818d101e07540d481b3196a33cc13a82492702334c003961708720ffa0d9c9b921da001c0a383431e7506a6a1284b503510636a1284b52d5a53240c681a9992e321cad79526831b0cdc315818d006232d46798cf1222610941da8a5d0a8d0636a12848b137104fe2ca85970176009402084a302da52dca2e81490a9616e42c4854d027e062e0fd8c9719365c6c649413f827e463c71584af05424d8209fccf304ea33c44f18cea8177098c02080bb037a06140c8854d06224fe43b6873704c213441a040bb8a9616541318041037a05b425a84a3296e02ec09f974127c60eca09fc4b51372549c073867f03cd02ee020816d096a128c2cb80bb152a04fc21c90fe827f04fc8b39100827726e40164041836601f40418191035201041318299031603fa031c2ad2a89017e164832f0735005e27980ad00e6005c2cd84310e36201c031802d00bd018e282805f8eda158c07f83a7056e115200bc71b0eda0a8c039871b09e604eca4680ad09761dfc02f8063031a005a09dd73d0276064200bc0ad0e36523427a8a990976005c3bf44f38e36297a039c59500e6142c27d84ff012202b48b384f3054602f46f5407389f613fc04880ad22ce1c6c3a5854b0a7a02f47d78f371f6a01cc7a6450b893e1b6c07945078fa232a227fc3d709e71c6c3b686db09e513ee27d84f3893e13ca27dc4fb0db61324037859b0e361db415185951d6a13f605e836089f74ce405644f985b6131e401809a82b7040c1ae8360815b056c38d80ad0ac635ec3c584f309920c1c8b684c689e7165407940ad8e3612d405644f18306189a26bc03f10824d547ee44d38db23c6a267c5f92c910a461e68290898f158c16644b18962131a262c6b50c45044636c8606814f029c088449b8db2211a0adc1c102b510d62b18020862f12d41d9422b89fa0e120ffc41f0f41075609c831683a31b6c21a41898bda1aea0a1c14123c503e6060822a819f0d9c3b2404d893e) (q (ReplayFast.packedGroup 6 0x542bc4017802e132401886db003600b46f580b90b36009200dc3070046005c00d843d281a0ebc264802b08e600c424f850f006a0ab48ee93d718b200e4684403582761b6435c88190aea0f8a00dc4c9060e1b4436c801a802f132418386d10db2005c00dc259125e1dc43d889d0802f1ae436d86dd0da20c1c0118031006a034c255850f09921b6421e872b281a0ebc0208017241a0f441e5801b17ca294411782cc802f02f400b808b1e6a082c4028ce303d631a2045c0db01b2318c9eb96ff16e5010635c80d30a1e1b642cd81430036122201ac49f0b2a5cf2018c023060e1b4436e86d9006a024c28780831af25514b9c808b0082027476c9103281a1dc43c58a331d321cec3a3800b00620ecc1ec91650221027604980830a1e00b401a8d790169010636c80930106143c01680351af255141568023060e0a7411b80e5008200e2045c035012635e4287802d0106008c36d86d9013a503476c808b0086446a045c0930a1e008c041809d281a3b6436d802d006a35e4781809d011600d41a386d91af255141568023060e04ec35c80bf018206bc15f81a101ca397c3428039110a41fc308891903120c72045c0930a1e008c041940d1db20c1c36c86db005a00d46bc95452e7204ec1f3808b094a010c88e8f8309c2445a04ec035068e0ebc04e8443234a09e43fc83d703c9027636c8093010600d46bc9545055a008c18388ad114a229c472923710fa033c09f8439078a0f4c0938539035e397c15f4093806a024c011830705160a540ec80e5013a397c15680b302f24bcc45688e502620ebc151809f019e0f441e2919b03ea087c09e81588263024c011828b060e0a5401a81d9016605e497988ad11ca4d8c25e809d1c5e09fc36c940d003212dc6bc83b3045902ce049802305160c1c14a8035013a38bc13f8e5f055a588c16986d909920b34215809f00360ebc0c6409d83b2106c01e8889246e214c45292f3079e05e201ac59b016e0c1c04e8035115a2394098814b0166059415e93650b1a05720a5c131016e027401a88ad11ca033c452923701260c1c14a96231c5e0b4c13f8429281a0ebc04f40b3826202dc04e8035115a239406788a5246e0c1c36c80b30d0a25649ed9545055a397c2c682c48167008c183829d027e4c6c15680b28263024c0118130819f0274011813b0db21ae478280cf02ee4c6c147814b046d05de04e83070db20af414e814b8d0a451a01ac093006a165c0bc4035816e024c36886dd0ff2479422183af0b2e0cb40b39287006a115c0c1846105b608ac391827a8263165c14540cf9dc6416204ec09300460c1c09d86d9083a05e414782bd0a1e039401680cf0072129404e40cf859e0b1c83f409380460c1c95a8905122248dc457925510fe4814202841b075e024c05b940d04fe166c1478e2f0579024e36c81a1035e0afc2648092816704ec36c850f010600b4252954522ce3b2a01cc6a300724c6a020c473016900e6a3082ee804700e40118505005a14241838041016604c40a58c6b185a02f406c80cf00a234ec53d820b17a20ebc1dc80351999033e0988255004602cc284814b007202f41838c6b268e20d442481eb19ca141400c8041185a00b436886dd0db2033c69d81ad17a201bc6c68345098644c466640cf8262008c0598509029600e418380cf18d5052e09880b3008200e4282802d0a120c1c26480730b362f7c61580cf81b21ffc0679318826302cc02080230a1205e42cd81d8816702cc01191dd253e4ad448888af019e13240288d7903ca10542b883b905da0a0c1e381e8819f10140f640b3900a00e40118505005a0c1c05e91a723ba4a7c9d7840501b201740f640a7820e3d1202ec3af099201446bc8c6d16f20ee401a8c46808327340f18d7900720104060805d0a0a00646bc802d0db637aa02ec5050a12008c0bc83070db2551440a8f4d225e0fa42158f7b02960cfc16d404183c635e40118509060e1b6427e80412892017463540418a12078c27e8d790a0a00b418386d900e601043ff8c6908360176031855e808314240f18041080a300c2ac87270935010628481e309fa092c64f4039804614140168509060e04ec01c8025008200f40c5822d18b2348441b80b9083601cc45593091a3e1d442204041866200e618385050a1200b4011805d008200e401a940d28da04c202ec09100ba4a7c20d80250b3605940d28c5e80bb08b4690807314f6347a011c505005a142418380230ff20174196809123ca22b4486883928c608b41f28c5880bb008c3fc85090a0a0c1c02e8043075e00e401e802508924c540d9405d804601043cc8505005a1b6c28480a700720f446bc802517e210e498a805c814f008c02087990a0a00b436d8509060e50340988e1b09221d1c01a91d31af2009498a841f00bb0d8465c40418a0a0062011c6d90082008c9ae91672199008e34286d900463eca020c505005a04ec02084a70d0a1b648ad4023817a008a020c6850a0a006436c8f2280471424b4c841d0d0a141400c83070da21b7436c805d1e0a459c2618eb9055a5ce40cd8f71091e02cc3a182590046083410982d300820984a068a31279a0ea4231405d8db21b6c09d8505005a0064342907f0a125a6420e8307094e31bc8ad91470a6e15242a5916722f64044aa28fb306c644bc1ae842905b5008e28485050072) (ReplayFast.packedGroup 6 0x13a42f781cd097a075c2ae40738d0601c405e807100e652ec4a88421001101ce2d7805d005a01c41408b551352127c27682571002491496292412ef24ebc48489070faa1a6c34c822301aa035c8d888f711ae13ac27485ef097a07348e38473090a15745af4071822e02240ed807302ae071c04880bf03ea01c440085b5120e213c46b80c10d06072c9628953290213ac2f7812d0842398c02e40bf8b2a0a0c08b808900e6055c0ed81ff25e501ce2c480730b1e0a0a04ec59700b902262cb80730b360a0a039d69903e90146028859508f201cc028859517e210e40bd80891af23e52039c59700a301cc05f80cb00a25bfc51b80ad2d320272028c0cb019e032c06c80bf00e6014405e89cd0222075451b80ad035a06e494f41d584b6059c3a595611216244441b88af020648140348ffb01cd032e06580bf039f050424440cb8b3656bc0e780cb19363e2c2cd829e839f01cc0658009017e0bb40568a3709520b8c1d089cd075e0c8ca8981f88397141c4e140099002095c92297792e2e02f49208909120a241c488935b0faa1f4434e869b0d324ebc44e88fb10fa235c110822301aa035c8d884e909d6114425385ef026607342bb84cd1bee235446981cb10b60c6411c80090dd907362409375099904ce135826f05bd00262f784a708a2073443481cb28fa0b7c13783dd0012073c26688d1237e245c45984cf105204ca0e7c57708a624dc26741cd91aa24f426684cf0aed072e43c8869056651f416f40cbad3201ca05fc405253e01ce0398cab017e166c27c8bea80e7032c1d7807317060b6c12a80bf10063c6420e868123ca18ac75b88a70fa224643ce86ff0e9e266451b40cb804202fc16d8297039a03fc12a88c52cb2229c34e887d193a4e3415680cb17d6072c170841d0b3632aa0e5c1cb05b5073605f8683192901ce0cb807317260082039c02100e607340cb90b100d205943494073817e0b6c1278c8914f628dc03986051955073605f82db049e065c01090b1039a20dc45592e7080a02b44968caa839b0b6c08181cb817a32520e4cd49009e3c1a025c23b009506a692195a28067071483e84b70eda00cc010833b058207041aa855114ea459c0d44033896607147e481c5210212dc0e28de10eda28dc1c291670066070424f907f20da4194308893b0d0229620e2c021038a127c25b84b903921d3c277915c839312e40e441c5804212e40e0849f096e07140e4c4ef22b10716afe84b926b258c426d85c3053221942b790aa838706348868130837b3d8c1ab84c083671c6407f41b1854a4cf20d7c3c30311045608a81a181a609dc0d08cff0b2e131c60a41a585ca03fa0d1d64d104a43ba0d0d1dd03462ebc0d085af1dda0ef464783f51ad20a4486a41a38342068c0d690d5253d068e13b81a300d2034c91280b91829068e737827704ae034c2da890b106e241c427933d037630540a49196834309dc6829561122222bc902827701a64dbc03340df8b5e0172064c69d01bd002e00580c88027002c00940e180160382091c00b0245066e00582fa8323002c2c0418f801613620c6c00b09c9039e00580e68317002c23d418980162aca0bec00b085905ee0058f4682f3002c20441778016394a0b2c00b07c10576005839482b7002c1e4415980160efa0a5c00b0eb9050e00583a6827f002cb56413d80160e32084c00b021104ee0058aa68263002c49241278016491a08fc00b061903fe00580fe822f002c182411180162fb2082c00b173d03de0058bbe81e7002c5e940ed80162f32072c00b047903660058226819f002c5c240bf8016329a05bc00b178902d60058b948167002c5b140af8016073a04fc00b039902760058cae8127002c699408b80162f2a041c00b039101e600581c280cb002c0c8405d801603ca028c00b192d010e0058d1c8083002c5ea4039801634e201ac00b1a7900c60058d65074e59c41df402d8016063a011c30b0749006e3bc82b2803312e428b9086802f1114866400b8db6002c00b850f010600b40579421002f00c401183070036006405884c900a235e400b80b7281a09fc01a841d007231ac63696ff00b900e6a5e8831106e48dc4858e2f256a34ba01ad29f27ae576c9834019803203b200dc0190062008c18386d9075e005caa24019803602dc08b8019096e01a4156803100460c1c36c88151b2a101401a929f02b5006e00c801b26ba137a00bd1dd27ae005a01ac831106e48dc48592b51609006e156800b0062095401183070db61b6435c811f102a101494f93d7006a110422383af0ffe5034021827f017a006a01ad3d7115a229441c9237020a02f4582401b855a0954082936d106220dc91b890b05d616cc500881b18d50066011973c802f02c426480510416573479a400b8db2002c86691672a89002e011800b060e101c00b863504b22a1c08e401780460c1c00586dd0db2205489185bb2e79002e00b800b0062008c183813b093e143c07b84ab00560064b9c840700365034020872b007200d410081b080730ebc15680388083005c18380230032006ca0683af2e720ab407b84ab0056143c24f800b006204ec12c8f71006a00e68ee8078806b1b6435c80bd1e921c9478584151abd006e21e806507ee096200cc0f701d9005e25980188017132436c80172a8a12ac01183070dba440c3c58e990016)))) (q (q (ReplayFast.packedGroup 6 0xd421b80a703660192053c119056e0ca204ac4b522b64e3c8324093896a43dc16b8f7a81133dec5578f5a80fb39945494077817a0aaa029c4b500a500d625a80351029014e08380a705b241a201ac09d1af1005e25a90cc801710ac028400580be0012004c0bd0235001600480530016001401a82a5009a0f4421c84b52bc6005c40a405786fa43640284035801602f415580070016014c0dd809d02da014421c932280131014029800b01fe02f420a805107a200242cd8c07194a00d40b6819b036900d63c583d10466060c0c292852b1e18940b496768013105420e898f006a07942cb8d3b031200246934053800a015c02f805300ee01bc20e81e480ef10745eb4053896a014c002805702fa017c03e914680e312d4af183911029015e02b859500e1015e005805680e3014c00584b502960d1202bc4b503123c8a029c06500e201dc00580ff05ca13b402b855300a601742ca818880a712d405e8f151dc2014c30a848280af03fc05e938d00ee4ecc1568071080a017404980730b2a091c128808900ad024e07f80bd271a01dc9d982ad00e2101412a809500e6024c0bf80e9128e01441d78109029e10ac02b409584aa01c4202800b25ce22b441c810301620252044c42901d20142038c005019203fc05e8005080a01dc0be8089271a1ad415680f50a0201c4128929f04f616546b2858d00ad02260448071051a0944973869d115a3adc486807d23ea165413d408980de5a445e0407780ee022405a817d055a0ebc2028005018e03260378072818f01c41288441115a229c486887d23ea09ec2ca807d03ca0b84114825d139616340aa40b58016459c04ac4b504a5022607f80bd019d01f6340819100de079203bd16701fe002c05e82ab00220054256862b000a01dc0104015817a4edc1ea8833002a365c0b7407788e612d4084831b00ee01bc1279385155213dc3a190c080ef0c6c08484051e324ccc044400b80ee101404e807d07f6002c156805f00af09740c482e125c2063a005c07700fa105c04e8405054e0a8c07f8005096a02f49c6846f1ec65cf42ca8439086e025454684a1103211d402b83f900160c6c06d8aa880fb02746bc84b52a8a01f415180ff05ea03ac04e8077016a03fc15187c3087210dc1b782b508ee14fc27840b5813a01dc151805f1569025623993a9021206a418d80b5155101de15180ff007f07b404a80c700ee0244379803f017a21046e795b707fa5cfc3f487e525f2189204ac5970295017e2ca805c80370c0400cc4b520b23e3416b9136800b017406f8019054e03fc17280cb00ba16540d0811501a6101402f8121000a389c06691670fea12d405e846f1ec60f8c54686131c2a032443791ab0d8a21dc48e89290ba229bc31d89191ea240d43ce85bf012a006a066c00500ba0064156840500d216540d08115019a034405c859702b9034606982710d3a4c0c2cb81d2819b034c170888110fa20e44948103097e525a002c05d080a017c00c82a701fe0b940658595022a12d405e86b501ea4e3423280cd0e6e1ce4b848501251a165c2f4843906e20cec7db8f51000a3d72066c80f0edd017e07f805d0b2a045406980bd040e09540c786e5114e33d443e80d727190066065805d0b2a068406980d90c5603b400c8f19040d00660038595022a12d4071805108720aec00c805f019a0342071c0f3101e0484202800701fe165425a80bd0b2e569c07181950bca16848d6938d0412048a079c6490c82203c00380ff0b2a02f42cb80e302ea0d248c2843681db017406fc595022a12d48a3805d0b2a10740d040d9817a0aac065c05d0b2a045425a80bd054a032c1518f271dc23b6c2f880ff05ca001419d859702a1032e065820700ba16540d0811501a6095420e818f0dca229c67a887d0286035e156816105c1032e02e83d30b2a01a407f82e52d0a36ac065405f896a045482886410c9202f4b428b8d20ba443409d84331cda08ec0e8805e819b014425a820f1cda3d8c1ac80cc81a3051c06840198032414404b912c819f4e3403240cb896a02f405691451e0a045482e90990ba246ec6a440bd819604dc06780bc81ab0dfc02840a7814e3e32065c0cb019f0bcc07f40cb828202f6aa29167017901de1bd807700a102f625a80ff05e6433205bc3810582014205ac7f50d0248b2059c0f50059026e259862881232c3c045c38500a101ce020809080c70dcc6c1404180c6022c020859b00c601cc07689cd0165022e03180732d3203b2039c07100c61654020868500e603cc3f9859701664e0c2c4808a80e7018c2ca80410d0a01c405e80ff04aa479420e9341115222b4453808b1136214c41c887d187e0b8407b82ad0d6a03d49c68159278609fc09080b5016e060439a8393061e1e54082898d0b2e02ca031c683019635e403880bd100601cc2ca847908b25a4c453887d00c60b82039c80300e2032c039809b16c1032e039859b0b2e1a0c19685fd17a103062818aa881132f5c2ca8bce80e701c405e80ff0b5e00b4341807301be12148e384bd00e2491403889071216235c41b891b09ce040c361845d00d218ac25d407380e60224b4c859b178d022603880df011223d410c408980e2127c04440bf9e9e0edc5bb40898d062e1c12b8801248a4b1492093af2ef2241c11180d501ae46c43ea869b0d3221f446b813309d6) (q (ReplayFast.packedGroup 6 0xe1425a833b02e613bc0418014803303fc17280010102158c00c8059000a127c02d86f3232a38d4a64803507b21d843ad80c5217100d600d8197241a373c01a821680b701442b1881502162a7202cc0010102158c14b838701fe016400282f901fe02041cb82970002158c1c380590166047202cc01b002a085c1a281df1b61015684d813522b1006600d800101fe02041e28563067600642778005002a1a9425d82f505ee08fc05480550a0635e412f82450b721cac3f8405581fe001400d84bb0102158c1b5860b078a0da414b80ff25ca1544207833904e6014c15b82c9073a121c0704053828600b200cc49f00090056029801880030054000836d040a12d41a99544802b00040408059002a000438c821306da10e42ca802c802b10bc040400180021f0c1b7951900020dbc02a8297002a12d4152959d003600ec01f849f00b6509c23784c3028a0f8a02dc001002a135202ac01b001200068b3800106ce158caa28e6d0a56402a000c001007e127c02a84ee800312d404b803f093e006c01d81bf04fa219c421882b012658f433b807500020a6c02d400180023f4a02dc01b2c7a06fc01d809704fa219c415849f00ea219448b884322b2000402d40978972025c801409380363c32040c01b00ed016e80984990469006e151801b00a2008402d852d27c600fc010801b00a2016c296835106b215340e08f9705ae460a02dc01b00b6014401f80210102084c50940818a9a051a02dc03f0042006c02884b906ae0cfc0e0841300a206f4205809c8037024c0b680930a96024c9f1805b01fe112c15180210382020424f8299054e024c19d837f02e654d427782b9013e014c00d405b81260f7c097805b05320a8c07f80bb0132471c0cd80f8815f4e6caa2409f86da0de41af839b0821024e151803f096e00fc047803f00e60a9c0e081c50dfe008424f833b053212cc27780928133056c15b938c81274564ace80692bfa3ffc8a8915b2136024c13e8d5f033e1af41dd8a08812757f42e492c6811345642e8909a81070244a1e90cc80f3078c6bc89cd001602e40a081271f6500e60348039100a4bd201cc069001602e40818837115652e4496803880e3002c0c592f4801700fc05c807100de1014005806905460a9c0198149148e088476f400b80de01c401f800b005a02f415587bd01fe078c9c6807907a210ac1e283d304ce4ecc2428d571c8501e63de87b1017a0aac07f86b5271a3acc07a814103c610c470c8d2d056e3db409e860b08aa0d6c11283d9006e1542005c07900de03fc038803f017202f4152802d271a1314478927b04d2002a03cc1e31af101c63e1806f83c6073a033d5bb00a10196a45805080c34c8c028405f869a0eb202ac33d0041013678b9154807f001407f401d89720182009c1af00e50046118849c801b0a4c0119571003d001601f80050e96003417284b5017a017c0089545229618cc00e80210e9e013400a801303864a5c0734013800a12d4aa2914b003a008405e874f009a0054020833b06f22a4421d812b002641fc55690a88027010425a8a91025610ec00280bd0556452c010874f009a18b431995450e96015480f85ad1e9a0a1c439887111a6224418f938b21d60f6c2a1927b1c6241d4997805b09960424276801280ab02f416b8088809b12d46f0918305ae0c0a00ec005096a452c3199545080a0a8c00e805100aa39b47328595009a02d202ac051096a452c12984a7012a15242a58a928083024c820401d896a0a8c12983af0c5a18cc3188405017a0f141b383d1018e01cc058806f0e9a01e4057808300ce110c94c91ab235e22a40728861113616542a7954b013e1b8c33d8912802b1f0c02a401180be12d4aa28071003a05cc0b6800d00be0a94153803f000a1d2c09f801100ca003c01084b504a6025404c8015063610440378f4d1ef601044fe4099896a0872038c03f000a1d2c09f8011003a019400382a501320142032c36d0191007601f80050e960044003813f054e0a9405b83e911e20b0c00e8339002a471c032405fa2ce00fe02f82a3007d017e065800d00e2578c25a805f1ec10336084859b01431a040d44071801a032c03894090a92057a038c4b5102a033415180cb001a12d4067807101424332067c0cd0546032c00684b501a23d8405e935d019d034606682a30196003416a8e2b002f4d7400b40cd800a032c6fa84b50a460b546f040cb896a20541528017000e350404840c985ee02f41f481710585031e1ba811a816b01cc53d975b01c902c625a81ab00de0e2c057409d896a3fa47de82d71e5d019e6a482e680bf0b54715400d800a1d2c006805f083a06842ca811f23ba086a02fc06700be0682033c06701a600143a5800d013a2314453887d024a12d4058844d089e11448ad9171055245e204ec067000a1d2c00680d305fa0bc404e82650b2a0684058c41d234a22ac48d88a712321fec25a86c50d860434206862b0c5e014437f87010a46451c42f82a306ce21842a7409d800a1d2c00691dc80cf017c08a400d85ca019c0068100806b12d405e83451d4a07246d881a6800b001401a80ff00ba1654407809d087210dc1e980b10bc2029a058c0bd0162001402e8595006a027421c83d3055610dc40780ff096a178406e83150ede551426b8328816301742cb805d000a1924407859501fe) (ReplayFast.packedGroup 6 0xdbc0048019003755c414980230e52007a00cc0a10211005e25b8010802b0c6c03c8b588023001403b4009800241fa002c03f0546001400880170012084400a80190b2e12ec0169057090a358c00d83cd131207c200dc33b07b20e5c90f40198022085400440158012011c9f680110b2e014a004c001000a002400a801700220ebc0168b771e920064001859b0832480200cc0011e920cb41d784050b36477469080430d02054a00ac5970021002600c854b00024164002854900120b6400a40198022084c2a48017052e11b42358011000a0cec07f859700a60bd417b8019079a0074549401987b200b4255813d014a19bc478805e802f004424f800506760ebc0cb81670b2e096c0db859b0306061c14b801722ce03fc17280190a92012c01d858300364774093401b80023b6c0e4902080330cec544881f26ba0cd200bc0050676004412d8167036e060c97d859b00fe02142c880c3004e096c07f803108663a3c7e84015800203bc8434011802a001419d810b002a001419d8019002e006c2ca80ad08fa009400883d90b1e0e5c014802d20ae0532008c005067604e41cc84bb079651cc45e85d724ce00a40b58011006d009600080170056567400c8015052e127c002833b0a9a000c384810f20b6119c45b8145122e408480d806d2045006e002833b003200045f890588033000400c8595007a101400a8149075e005c2c7802d16ee3d24012848d02ed005e2a580148023415c00840159af2000400a907f1e9a0b6482c4015802e0054002833b0c16006400d80ff08621e2c3de802905ee0adc053835b07b100a62ca80528037006400a800506764bec931843100fa182cb60840f02f100667448004802b00040028015082a416200ac015002f28440024015800a2a74002833b0872165407f84ab005a519c0a1400980023d32002c2a300020144002836906e60ddc2f980ff052e0b9483e907f1dae410482c9081203e1e6c02781a2800b03fc14b8009000a00041728ed720fa407c6a48873117241fc00a8001093e0b9483e901f1a9221cc45c83f3005a093405f839120ea591c83240158002127c76b907f1af2459c07890752c8e41949ae90cc80130004028829701fe002480f907f1e9a001400080ff05ca3b5c83e8d4910e622e424f885720ca12ac836847f09da00b2004c0ff000a00042ca8ea5001203fc17283d3052e0ebc24f901f20fa41fc76b8fc91e9a184ca6180fd01f601ac0cc850305a240c48e8907504da00d4094816280130f440394003a0b2000600d8055001e0004786803f093e00a2000c4b50002001c02a4001802a4f8c0008019002e01240174001800600240008057005e0054291876d26963ecc1098192802f002400d80192a4e005c19d9226805300a400b402f8032002400b833b13e6456a004c059003200bc00b833b2c5221848d580150006000400d80bd00120b5c02b934b004202bc0208f5b05ca013202cc01900aa0a6c07f82e5002e0cec4f9802f002e0cecb1488612356000c000802121360134873405580060202026c04f07120a12024c4b1076500662a580158006006c0008009016d000e00b833b002a000c030856300360a947b084ee802b158c030801b00063c3c017801706760a9414b959d22be427400c827c8007000c1528015002e0cec030801b0092138c6f584ee8093012400ac01500074f8c00140158006005c1b980148007018400b833b00060a9402484ef09ba006c089804d1659012634b80168007018400182d52265000e8b3801b227a000c16b82a5002e0cec5078fb08007000c00ac0610029000e2b182a52296006c89e8297054a005c19d801b00c200ecb148867117221848d58049002e0dd403a8297054a0cec00d8061007658a4431891f10c222348d585f70ac600041d9811309de022484d82b100b2457402a874d186e090cb21834f05ca067407d83db11f2000c8614049803648ac02440758ac62a42030c54b002e0184000838280c3459c2b1806100ea006c791407580c20b5c00d8eb480b30a5c02c401990c246ac00c4061801e158c030918100c2005c1ba833b001e158c1b9801b1d4a136c43091ab052e00648544061802e0dd419d800f0ac60dcc00d8ea509b621848d5829701fe0b5c172914b1a923d6a02cc0191eb5000e1748002803306946a44017802e014400c854d00b1016e40d92692965006600b801900a1016600084ae803300047958020802f005c00c810b00a2000490f4019a2ce005e00b854d003101260d280548033158c028800115220d2c0204017802e042c028800122ce3f7a00bc0510ac60a9400b829701fe0b94000801b1de20254968914b0082418c93940178a960144549800180021524000800f0036016c02c82ab02ca02440008019002e014400d904d08e2177437d88ff278e1004930804880b3016c00c80170216016202dd167003300042a480190002005c2a58059953a014200cc019002e03fc02c83970ac6551473282f5040101662b19545003b0fa419940198002005c028854b0039005e00c8001002e0004007801900b2158c14b80ff05ca0dac19d801b06d23a9426d88612356006c10b83451a9236c202cc0010a92000400c854b012100d60c584488033000400783670101000601a80010032001c1528060806b00641528019000e000407f8005093e))) (q (ReplayFast.packedGroup 4 0x5e034803f0042015c00b859500520c6c084801903521fd4039824f1076030200bc057007e0704010849f053201a40d2832d0052271c18d8109004a200400d883b08fe12cc00b4029807e07041538299005600cc0468039005200f400f834d0135015e153806480ab0ef41d88b9880a315cc028405380c60142027c33b075501360558050809714640284049867614ba023c33b0319010e19d807a80830cec0b880fe807b09cc07f401f803e03fa01dcfcf01fd00e615c80fe806f3fc402840018002275a01ac33b026100ce19280508063014419380fe805f0cec6b5402d86760c8a015c0ff2ae20142014d53500a1009e15b80fe80470db4028401d82ea014200dc0012041005e00090708023000482e400d800a004407f8299001a005c40d9519003639b4aa2401b903610cc3b6805b056e12cc17f4017801a00440478005004201a41918017129201c4109807a802f00440478005004200341918b7b053203fc03480331d8a01c403d859b0866028c04682b508265512006c0050ae600440438299011e03fc0028021093e005c00e801b06da0de43058023001a009200dc01d010e0084019836f0012006c012c31b007203345ac401d8002008424f8595003a0db41bc8de10312008e0009083230641046ec9020803b165404380210066) (q (ReplayFast.packedGroup 3 0x12d4007803f001a00840238011009216542cd806f0085003e00084b50eda206cb27803f001a003c010803500aa004634084230021003e0b2910d0fee046c3798041010e0c2a000c001000f158c002c2a500090006010803f000207042ca801b00260022000c0210282006c01f8017017a009432580070c86003c2cd8001002a00ac00c801f12d600740254019804600ac0b7801f01a900060008072801f0024321864b003200ac007801f01162054041820303ee011401881f2801f190c325800f007600ac01983ed003e00a402980230fc605bc1d2804d0466009c2014029a4ca00da012c0bd002e0aaa00dc051007d) (ReplayFast.packedGroup 2 0x70002165c2ca84151d12000a000c141000e00040028009054e0a6c0d881bb256e017432586530042002c0c3925f009e009c0e8400b805e01e45fc4009828200fc0028001011e01da003c00100ce00fa000c0070002003401f8653004212d4016804700121a0402485950b36002c021400d8002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37810 : (runProg 6 (evenMask 217) (s37810,get4 s37810 0) p37810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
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
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h32 h44 h82 h84 h86 h88 h96 h102 h104 h106 h108 h110
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s37810 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3272 63),Z7135,(R u1 Z3 1)⟩,⟨(R u110 Z707 110),Z4320,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1497,Z5130,Z1497,Z1497⟩,⟨(R u113 Z2569 113),(R (R Z6331 u44 44) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3533,(R (R (R Z7286 u44 44) u82 82) u108 108),(R u84 Z177 84)⟩,⟨Z934,(R Z4592 u102 102),Z934,Z934⟩,⟨Z1789,Z5529,Z1789,Z1789⟩,⟨(R u22 Z2768 22),(R (R Z6654 u44 44) u108 108),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R Z375 u40 40),Z3741,Z7635,(R Z375 u40 40)⟩,⟨Z1171,Z4816,Z1171,Z1171⟩,⟨Z2029,Z5786,Z2029,Z2029⟩,⟨Z2966,Z6829,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z531 15),Z4004,(R (R Z7846 u44 44) u108 108),(R u15 Z531 15)⟩,⟨(R Z1338 u82 82),Z4973,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u110 Z2329 110),Z6058,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3139 63),Z6972,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3326,(R Z7186 u82 82),(R u65 Z30 65)⟩,⟨(R u15 Z732 15),Z4376,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u22 Z1517 22),(R Z5163 u102 102),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2633 113),Z6450,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3595,Z7368,(R u65 Z226 65)⟩,⟨(R u84 Z1006 84),Z4646,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1821,Z5573,Z1821,Z1821⟩,⟨(R u63 Z2820 63),Z6710,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3799,Z7665,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1260,Z4863,Z1260,Z1260⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5813 u102 102),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z3006,(R (R Z6875 u44 44) u108 108),Z3006,Z3006⟩⟩,⟨⟨Z579,Z4040,Z579,Z579⟩,⟨Z1383,Z5000,Z1383,Z1383⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6111,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3201 u46 46),Z6999,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3417,(R (R (R Z7222 u44 44) u82 82) u108 108),(R u65 Z63 65)⟩,⟨(R u79 Z754 79),(R Z4436 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),Z5430,(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨(R u84 Z2682 84),(R (R Z6515 u44 44) u108 108),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u22 Z267 22),Z3645,Z7444,(R u22 Z267 22)⟩,⟨(R Z1072 u86 86),Z4718,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1874,(R Z5621 u102 102),Z1874,Z1874⟩,⟨(R Z2881 u24 24),Z6735,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z449 65),Z3859,Z7710,(R u65 Z449 65)⟩,⟨Z1291,Z4892,Z1291,Z1291⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z5887 u82 82),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u127 Z3057 127),(R Z6905 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z618,Z4106,Z618,Z618⟩,⟨Z1410,Z5034,Z1410,Z1410⟩,⟨(R u49 Z2511 49),(R Z6186 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3221,(R Z7042 u82 82),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3488,(R Z7248 u82 82),(R u65 Z128 65)⟩,⟨(R u79 Z789 79),Z4500,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1733 u42 42),Z5484,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2731 113),Z6567,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3683,Z7585,(R u15 Z317 15)⟩,⟨(R (R u22 Z1100 22) u24 24),Z4750,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z1934,Z5702,Z1934,Z1934⟩,⟨(R u49 Z2920 49),Z6777,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u106 Z495 106),Z3885,Z7767,(R u106 Z495 106)⟩,⟨Z1307,Z4917,Z1307,Z1307⟩,⟨Z2230,(R (R Z6011 u44 44) u108 108),Z2230,Z2230⟩,⟨Z3110,Z6933,Z3110,Z3110⟩⟩,⟨⟨Z669,(R Z4156 u102 102),Z669,Z669⟩,⟨Z1465,Z5101,Z1465,Z1465⟩,⟨(R u113 Z2536 113),(R Z6230 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3252 127),Z7097,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3292 127),Z7144,(R u1 Z18 1)⟩,⟨Z711,Z4332,Z711,Z711⟩,⟨(R u32 (R u22 Z1502 22) 32),Z5137,(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,⟨(R u113 Z2575 113),Z6346,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3542,Z7296,(R u84 Z184 84)⟩,⟨(R Z940 u20 20),(R Z4608 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1798,Z5547,Z1798,Z1798⟩,⟨Z2790,Z6670,Z2790,Z2790⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3760,Z7642,(R (R Z379 u24 24) u40 40)⟩,⟨(R u88 Z1218 88),Z4823,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u104 Z2064 104),(R Z5792 u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2989 u42 42),Z6837,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4014 u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1343,Z4978,Z1343,Z1343⟩,⟨(R u110 (R u106 Z2375 106) 110),Z6078,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u127 Z3153 127),Z6980,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨Z35,Z3352,(R Z7191 u82 82),Z35⟩,⟨(R u79 Z742 79),Z4392,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1532,Z5187,Z1532,Z1532⟩,⟨Z2645,Z6470,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z237 65),Z3616,(R (R Z7390 u44 44) u108 108),(R u65 Z237 65)⟩,⟨(R u84 Z1016 84),Z4684,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5582,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z2840 127),Z6716,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3827,(R (R Z7680 u44 44) u108 108),(R u1 Z411 1)⟩,⟨Z1267,Z4867,Z1267,Z1267⟩,⟨Z2102,Z5824,Z2102,Z2102⟩,⟨(R u106 Z3011 106),(R Z6884 u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z593,Z4049,Z593,Z593⟩,⟨Z1390,Z5017,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6131,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u110 Z3209 110),Z7007,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3434,(R Z7227 u82 82),(R u65 Z70 65)⟩,⟨(R u15 Z760 15),Z4454,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z5452,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R u84 Z2688 84),Z6531,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R Z295 u102 102),Z3654,Z7458,(R Z295 u102 102)⟩,⟨(R u22 Z1082 22),Z4728,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1893,Z5647,Z1893,Z1893⟩,⟨(R (R Z2885 u24 24) u40 40),Z6747,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z459,Z3864,(R (R Z7726 u44 44) u108 108),Z459⟩,⟨Z1295,Z4898,Z1295,Z1295⟩,⟨(R u110 (R u106 Z2179 106) 110),Z5954,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨Z3068,(R Z6909 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z630 15),Z4118,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1424,Z5047,Z1424,Z1424⟩,⟨(R u49 Z2524 49),(R Z6194 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3232 63),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z141,Z3496,(R Z7255 u82 82),Z141⟩,⟨Z811,Z4512,Z811,Z811⟩,⟨(R Z1737 u42 42),Z5504,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2739 113),(R (R Z6583 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3697,Z7595,(R u79 Z331 79)⟩,⟨Z1142,(R Z4759 u102 102),Z1142,Z1142⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5755 u102 102),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u49 Z2930 49),(R (R Z6788 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z499,Z3934,Z7773,Z499⟩,⟨Z1317,Z4952,Z1317,Z1317⟩,⟨(R Z2238 u108 108),Z6022,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3119,Z6937,Z3119,Z3119⟩⟩,⟨⟨Z688,Z4170,Z688,Z688⟩,⟨Z1478,(R Z5106 u102 102),Z1478,Z1478⟩,⟨Z2541,(R (R Z6275 u44 44) u108 108),Z2541,Z2541⟩,⟨(R u127 Z3257 127),Z7105,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3298 127),(R (R Z7165 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u110 Z715 110),Z4352,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u22 Z1509 22),Z5154,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2597 49),Z6410,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z189,Z3559,(R (R Z7338 u44 44) u108 108),Z189⟩,⟨(R u84 Z952 84),(R Z4618 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1808,(R Z5553 u102 102),Z1808,Z1808⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z6682 u44 44) u108 108),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u104 Z386 104),Z3764,Z7649,(R u104 Z386 104)⟩,⟨Z1236,Z4834,Z1236,Z1236⟩,⟨(R u104 Z2074 104),(R Z5803 u102 102),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u106 Z2994 106),Z6848,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z556 79),Z4028,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1366 u31 31),Z4983,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u110 (R u106 Z2381 106) 110),(R (R Z6084 u44 44) u108 108),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u127 Z3164 127),(R (R Z6987 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3392,(R (R (R Z7197 u44 44) u82 82) u108 108),(R u1 Z39 1)⟩,⟨(R u79 Z746 79),Z4408,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1547 u86 86) u96 96),Z5191,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨Z2661,Z6482,Z2661,Z2661⟩⟩,⟨⟨Z247,Z3620,Z7423,Z247⟩,⟨(R u22 Z1027 22),Z4700,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u104 Z1850 104),Z5586,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2849 127),Z6722,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3831,Z7689,(R u1 Z426 1)⟩,⟨Z1282,(R Z4872 u102 102),Z1282,Z1282⟩,⟨(R Z2108 u42 42),Z5857,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3024 63),Z6889,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z603,Z4076,Z603,Z603⟩,⟨(R u32 Z1395 32),(R Z5021 u102 102),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R Z6152 u44 44) u108 108),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u110 Z3213 110),(R (R Z7028 u44 44) u108 108),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3455,(R Z7236 u82 82),(R u1 Z92 1)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4466,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5469,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u84 Z2692 84),Z6547,(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3666,Z7488,(R (R Z299 u86 86) u102 102)⟩,⟨(R u22 Z1086 22),Z4737,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1913,Z5652,Z1913,Z1913⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6753 u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z483 u42 42),Z3874,(R (R Z7736 u44 44) u108 108),(R Z483 u42 42)⟩,⟨Z1299,Z4902,Z1299,Z1299⟩,⟨(R (R u106 Z2186 106) u108 108),Z5978,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3089,(R Z6915 u82 82),Z3089,Z3089⟩⟩,⟨⟨(R u79 Z646 79),Z4136,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u84 Z1434 84),Z5053,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u113 Z2528 113),(R Z6203 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3238 63),Z7057,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3503,(R Z7263 u82 82),(R Z162 u20 20)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4560,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1761 u102 102),Z5511,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2750,Z6598,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z343 79),Z3704,(R (R Z7607 u44 44) u108 108),(R u79 Z343 79)⟩,⟨(R (R Z1154 u24 24) u31 31),Z4767,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R Z1999 u40 40),(R Z5759 u102 102),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2943 113),(R (R Z6813 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u106 Z503 106),Z3978,(R (R Z7789 u44 44) u108 108),(R u106 Z503 106)⟩,⟨Z1324,(R Z4957 u102 102),Z1324,Z1324⟩,⟨Z2314,Z6031,Z2314,Z2314⟩,⟨(R Z3123 u108 108),Z6944,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z695 u46 46),Z4178,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1482,Z5114,Z1482,Z1482⟩,⟨(R u49 Z2545 49),Z6302,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3263 127),Z7115,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R Z7173 u82 82),(R u65 Z26 65)⟩,⟨(R u15 Z726 15),Z4360,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u32 Z1513 32),(R Z5159 u102 102),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u113 Z2622 113),(R (R Z6432 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3572,Z7351,(R u1 Z207 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4634,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1814,(R Z5557 u102 102),Z1814,Z1814⟩,⟨(R u63 Z2808 63),(R (R Z6688 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u104 Z392 104),Z3773,(R (R Z7655 u44 44) u108 108),(R u104 Z392 104)⟩,⟨Z1254,Z4839,Z1254,Z1254⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5809 u102 102),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3002,Z6860,Z3002,Z3002⟩⟩,⟨⟨Z567,Z4036,Z567,Z567⟩,⟨Z1371,Z4990,Z1371,Z1371⟩,⟨(R u110 Z2390 110),Z6099,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3177,Z6992,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3397,(R Z7215 u82 82),(R u1 Z43 1)⟩,⟨(R u79 Z750 79),Z4415,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5421,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R Z2670 u20 20),Z6494,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u22 Z261 22),Z3639,(R (R Z7439 u44 44) u108 108),(R u22 Z261 22)⟩,⟨Z1065,Z4711,Z1065,Z1065⟩,⟨(R u104 Z1863 104),Z5613,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2859,Z6729,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z440 65),Z3847,Z7696,(R u65 Z440 65)⟩,⟨Z1287,Z4879,Z1287,Z1287⟩,⟨(R u106 Z2115 106),Z5870,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3049 127),Z6899,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4092,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u32 Z1401 32),(R Z5026 u102 102),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u110 (R u104 Z2494 104) 110),(R Z6170 u82 82),(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,⟨(R u110 Z3217 110),Z7036,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3463,(R (R (R Z7243 u44 44) u82 82) u108 108),(R u65 Z117 65)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4482,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5477 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2706 49),Z6558,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3675,Z7577,(R u15 Z308 15)⟩,⟨(R u22 Z1096 22),Z4746,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z1922 u102 102),(R Z5676 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6761 u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z488,Z3878,(R (R Z7760 u44 44) u108 108),Z488⟩,⟨Z1303,Z4908,Z1303,Z1303⟩,⟨(R Z2212 u44 44),Z5998,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3099,Z6922,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z657 79),Z4152,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1443 u96 96),Z5088,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2532 113),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7080,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3525,(R (R (R Z7278 u44 44) u82 82) u108 108),(R Z167 u20 20)⟩,⟨(R u22 Z881 22),Z4580,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨Z1785,Z5519,Z1785,Z1785⟩,⟨Z2761,Z6619,Z2761,Z2761⟩⟩,⟨⟨Z353,Z3722,(R (R Z7626 u44 44) u108 108),Z353⟩,⟨(R u88 Z1161 88),Z4808,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2006 104),Z5781,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2955 113),Z6820,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z512,Z3994,(R (R Z7810 u44 44) u108 108),Z512⟩,⟨Z1333,Z4965,Z1333,Z1333⟩,⟨(R Z2319 u46 46),Z6042,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3128 63),Z6961,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z703,Z4186,Z703,Z703⟩,⟨Z1492,Z5125,Z1492,Z1492⟩,⟨(R u49 Z2549 49),Z6311,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7125,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 (R u32 Z3273 32) 63),Z7136,(R u1 Z5 1)⟩,⟨Z708,Z4322,Z708,Z708⟩,⟨Z1499,Z5134,Z1499,Z1499⟩,⟨(R u113 Z2570 113),(R (R Z6332 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3536,(R Z7290 u82 82),(R u84 Z181 84)⟩,⟨Z935,(R Z4600 u102 102),Z935,Z935⟩,⟨Z1791,Z5530,Z1791,Z1791⟩,⟨(R u22 Z2769 22),(R (R Z6655 u44 44) u108 108),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3756,Z7637,(R (R Z376 u24 24) u40 40)⟩,⟨Z1181,(R Z4817 u102 102),Z1181,Z1181⟩,⟨(R u104 Z2061 104),Z5787,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2976,Z6830,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z539 79),Z4009,(R (R Z7848 u44 44) u108 108),(R u79 Z539 79)⟩,⟨(R Z1339 u82 82),Z4975,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u110 Z2330 110),Z6062,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3140 63),Z6973,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3327,(R Z7187 u82 82),(R u65 Z31 65)⟩,⟨(R u15 Z735 15),Z4384,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u22 Z1518 22),(R Z5164 u102 102),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2634 113),Z6454,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3613,(R (R Z7383 u44 44) u108 108),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4648,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1822,Z5575,Z1822,Z1822⟩,⟨(R u63 Z2826 63),Z6711,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3800,(R (R Z7673 u44 44) u108 108),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1262,Z4864,Z1262,Z1262⟩,⟨Z2083,(R Z5814 u102 102),Z2083,Z2083⟩,⟨(R u106 Z3007 106),(R (R Z6876 u44 44) u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z582,Z4042,Z582,Z582⟩,⟨Z1387,Z5001,Z1387,Z1387⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6118,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3202 u46 46),Z7000,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3418,(R Z7224 u82 82),(R u65 Z65 65)⟩,⟨(R u79 Z755 79),Z4440,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),Z5433,(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨(R u84 Z2683 84),(R (R Z6516 u44 44) u108 108),(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨Z269,Z3647,(R (R Z7448 u44 44) u108 108),Z269⟩,⟨(R Z1074 u86 86),Z4720,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1879,(R Z5623 u102 102),Z1879,Z1879⟩,⟨(R (R Z2882 u24 24) u40 40),Z6738,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z450 65),Z3860,Z7711,(R u65 Z450 65)⟩,⟨Z1292,Z4894,Z1292,Z1292⟩,⟨(R u106 Z2170 106),Z5915,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3061 127),(R Z6906 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4108,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u32 Z1413 32),Z5043,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u49 Z2515 49),(R Z6187 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u110 Z3222 110),(R Z7043 u82 82),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3489,(R Z7249 u82 82),(R u65 Z129 65)⟩,⟨(R u79 Z791 79),Z4502,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1734 u42 42),Z5486,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2732 113),Z6570,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3684,Z7587,(R u15 Z318 15)⟩,⟨(R (R u22 Z1102 22) u24 24),Z4753,(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z1943,Z5703,Z1943,Z1943⟩,⟨(R u49 Z2921 49),Z6782,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z496,Z3898,Z7768,Z496⟩,⟨Z1308,Z4918,Z1308,Z1308⟩,⟨Z2235,(R (R Z6012 u44 44) u108 108),Z2235,Z2235⟩,⟨Z3112,Z6934,Z3112,Z3112⟩⟩,⟨⟨Z671,Z4158,Z671,Z671⟩,⟨(R Z1469 u31 31),Z5102,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u113 Z2537 113),(R Z6231 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3253 127),Z7098,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3293 127),(R (R Z7147 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u110 Z712 110),(R Z4334 u102 102),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u32 Z1503 32),(R Z5148 u102 102),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2593 u82 82),Z6347,(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨Z185,Z3543,Z7305,Z185⟩,⟨(R Z941 u20 20),(R Z4610 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1799,Z5548,Z1799,Z1799⟩,⟨(R Z2800 u102 102),(R (R Z6678 u44 44) u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u88 Z382 88),Z3761,Z7643,(R u88 Z382 88)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4824,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u104 Z2065 104),(R Z5793 u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2990 u42 42),Z6840,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4016 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1355,Z4979,Z1355,Z1355⟩,⟨(R u110 Z2377 110),Z6079,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3154 127),Z6981,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3357,(R Z7192 u82 82),(R u1 Z36 1)⟩,⟨(R u79 Z743 79),Z4400,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1533,Z5188,Z1533,Z1533⟩,⟨Z2647,(R (R Z6474 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z238 65),Z3617,(R (R Z7391 u44 44) u108 108),(R u65 Z238 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4692,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u104 Z1845 104),Z5583,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2841 127),Z6719,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3828,(R (R Z7681 u44 44) u108 108),(R u1 Z414 1)⟩,⟨Z1268,(R Z4868 u102 102),Z1268,Z1268⟩,⟨(R Z2104 u42 42),Z5828,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3013,Z6885,Z3013,Z3013⟩⟩,⟨⟨Z594,Z4052,Z594,Z594⟩,⟨Z1392,Z5018,Z1392,Z1392⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6134,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3210,(R (R Z7011 u44 44) u108 108),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3437,(R Z7228 u82 82),(R Z87 u82 82)⟩,⟨(R u32 (R u15 Z761 15) 32),Z4456,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1659,(R Z5464 u102 102),Z1659,Z1659⟩,⟨(R u84 Z2689 84),Z6534,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3661,Z7459,(R (R Z296 u86 86) u102 102)⟩,⟨(R u22 Z1083 22),Z4730,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1894,Z5648,Z1894,Z1894⟩,⟨Z2886,(R Z6749 u82 82),Z2886,Z2886⟩⟩,⟨⟨Z471,Z3866,Z7730,Z471⟩,⟨Z1296,Z4899,Z1296,Z1296⟩,⟨(R u110 (R u106 Z2180 106) 110),Z5959,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨Z3071,(R Z6911 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z632 15),Z4120,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u84 Z1428 84),Z5048,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2525 113),(R Z6195 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3234 63),(R Z7050 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z146,Z3498,(R Z7256 u82 82),Z146⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4553 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u106 Z1752 106),Z5505,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2743 113),(R (R Z6584 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3699,Z7596,(R u79 Z335 79)⟩,⟨(R (R Z1150 u24 24) u31 31),Z4760,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5756 u102 102),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u49 Z2932 49),Z6790,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u106 Z500 106),Z3959,Z7775,(R u106 Z500 106)⟩,⟨Z1318,Z4953,Z1318,Z1318⟩,⟨(R Z2240 u108 108),Z6026,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3120 u108 108),Z6938,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z692,Z4172,Z692,Z692⟩,⟨Z1479,Z5111,Z1479,Z1479⟩,⟨(R u49 Z2542 49),(R (R Z6276 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3259 127),Z7106,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3316 u96 96),(R (R Z7166 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u110 Z716 110),Z4354,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1510,Z5155,Z1510,Z1510⟩,⟨(R u49 Z2598 49),Z6414,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z194,Z3560,Z7343,Z194⟩,⟨Z961,(R Z4620 u102 102),Z961,Z961⟩,⟨Z1811,(R Z5554 u102 102),Z1811,Z1811⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6683 u44 44) u108 108),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3765,Z7650,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1239,Z4835,Z1239,Z1239⟩,⟨(R u104 Z2075 104),(R Z5805 u102 102),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2995,(R (R Z6851 u44 44) u108 108),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z557 79),Z4030,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1367 u31 31),Z4987,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u110 Z2384 110),Z6090,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3165 127),Z6989,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3393,(R Z7199 u82 82),(R u1 Z40 1)⟩,⟨(R u79 Z747 79),Z4410,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5192,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2664,Z6486,Z2664,Z2664⟩⟩,⟨⟨(R u22 Z250 22),Z3632,(R (R Z7429 u44 44) u108 108),(R u22 Z250 22)⟩,⟨Z1049,Z4706,Z1049,Z1049⟩,⟨(R u104 Z1851 104),Z5596,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2850 127),Z6723,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z429,Z3832,(R (R Z7692 u44 44) u108 108),Z429⟩,⟨Z1283,(R Z4873 u102 102),Z1283,Z1283⟩,⟨(R u106 Z2110 106),Z5860,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3025 63),Z6891,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z605,Z4084,Z605,Z605⟩,⟨Z1397,(R Z5023 u102 102),Z1397,Z1397⟩,⟨(R (R Z2477 u44 44) u46 46),Z6159,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3214,(R (R Z7029 u44 44) u108 108),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3456,(R Z7237 u82 82),(R u1 Z104 1)⟩,⟨(R u15 Z765 15),Z4468,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5471,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u84 Z2693 84),(R (R Z6550 u44 44) u108 108),(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨Z300,Z3668,Z7567,Z300⟩,⟨(R u22 Z1093 22),Z4738,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z1918 u102 102),(R Z5663 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u104 Z2897 104),(R Z6754 u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z484 u42 42),Z3875,Z7739,(R Z484 u42 42)⟩,⟨Z1300,Z4903,Z1300,Z1300⟩,⟨Z2189,Z5986,Z2189,Z2189⟩,⟨Z3093,(R Z6916 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z647 79),Z4140,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u84 Z1435 84),Z5054,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u113 Z2529 113),(R Z6210 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3239 63),Z7058,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3505,(R Z7264 u82 82),(R Z164 u20 20)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4568,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1765,(R Z5512 u102 102),Z1765,Z1765⟩,⟨Z2753,Z6599,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z344 79),Z3706,(R (R Z7618 u44 44) u108 108),(R u79 Z344 79)⟩,⟨(R u88 Z1156 88),Z4799,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2001 u40 40),(R Z5760 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2947 113),Z6817,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u106 Z504 106),Z3980,(R (R Z7790 u44 44) u108 108),(R u106 Z504 106)⟩,⟨Z1326,Z4958,Z1326,Z1326⟩,⟨Z2315,(R Z6034 u82 82),Z2315,Z2315⟩,⟨Z3124,Z6945,Z3124,Z3124⟩⟩,⟨⟨(R Z696 u46 46),Z4180,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1483,Z5117,Z1483,Z1483⟩,⟨(R u49 Z2546 49),Z6306,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3265 63),Z7116,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,(R Z7175 u82 82),(R u65 Z27 65)⟩,⟨(R u15 Z728 15),Z4366,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u32 (R u22 Z1514 22) 32),(R Z5160 u102 102),(R u32 (R u22 Z1514 22) 32),(R u32 (R u22 Z1514 22) 32)⟩,⟨(R u113 Z2623 113),Z6438,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3575,(R (R Z7357 u44 44) u108 108),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4636,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1815,(R Z5558 u102 102),Z1815,Z1815⟩,⟨(R u63 Z2811 63),Z6702,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u88 Z393 88),Z3774,Z7657,(R u88 Z393 88)⟩,⟨Z1256,Z4845,Z1256,Z1256⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5810 u102 102),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u106 Z3003 106),Z6861,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z573,Z4037,Z573,Z573⟩,⟨Z1377,Z4992,Z1377,Z1377⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z6102 u82 82),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨Z3195,Z6995,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3399,(R Z7216 u82 82),(R u1 Z44 1)⟩,⟨(R u79 Z751 79),Z4418,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5422 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2671 u20 20),Z6495,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨Z262,Z3641,Z7441,Z262⟩,⟨Z1069,Z4712,Z1069,Z1069⟩,⟨(R Z1868 u108 108),Z5614,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2860,Z6730,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z441 65),Z3848,(R (R Z7700 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1288,Z4881,Z1288,Z1288⟩,⟨Z2135,Z5871,Z2135,Z2135⟩,⟨(R u127 Z3050 127),(R Z6901 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z615 u108 108),Z4098,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1404,(R Z5027 u102 102),Z1404,Z1404⟩,⟨(R u110 (R u104 Z2495 104) 110),(R Z6174 u82 82),(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,⟨Z3218,(R Z7038 u82 82),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3464,(R Z7245 u82 82),(R u65 Z118 65)⟩,⟨(R u79 Z785 79),Z4484,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5478 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2707 49),Z6559,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3677,Z7578,(R u15 Z309 15)⟩,⟨(R (R u22 Z1097 22) u24 24),Z4747,(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨Z1923,(R Z5678 u102 102),Z1923,Z1923⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6762 u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u106 Z489 106),Z3879,(R (R Z7761 u44 44) u108 108),(R u106 Z489 106)⟩,⟨Z1304,Z4911,Z1304,Z1304⟩,⟨(R Z2214 u44 44),Z6006,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3101,(R (R Z6927 u44 44) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z658 79),(R Z4153 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1447,Z5092,Z1447,Z1447⟩,⟨(R u113 Z2533 113),(R Z6222 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3248 127),Z7081,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z172,Z3527,(R Z7281 u82 82),Z172⟩,⟨(R u22 Z882 22),Z4584,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1786,Z5520,Z1786,Z1786⟩,⟨(R u22 Z2762 22),Z6622,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨Z354,Z3733,Z7631,Z354⟩,⟨(R u88 Z1165 88),Z4809,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u104 Z2007 104),Z5783,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2956 113),(R (R Z6824 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z513 15),Z3996,(R (R Z7811 u44 44) u108 108),(R u15 Z513 15)⟩,⟨(R Z1335 u82 82),Z4966,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u110 Z2326 110),Z6043,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3136 63),(R (R Z6966 u44 44) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u110 Z704 110),Z4188,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1494,Z5126,Z1494,Z1494⟩,⟨(R u49 Z2550 49),Z6314,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3269 63),Z7127,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 (R u32 Z3274 32) 63),Z7137,(R u1 Z6 1)⟩,⟨Z709,Z4324,Z709,Z709⟩,⟨Z1500,Z5135,Z1500,Z1500⟩,⟨(R u113 Z2572 113),Z6338,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z182,Z3538,(R Z7291 u82 82),Z182⟩,⟨(R Z938 u20 20),(R Z4604 u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1796,Z5531,Z1796,Z1796⟩,⟨(R u22 Z2773 22),Z6662,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3758,(R (R Z7638 u44 44) u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4820,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u104 Z2062 104),Z5788,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2978,(R (R Z6834 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z543 79),Z4011,Z7852,(R u79 Z543 79)⟩,⟨(R Z1340 u82 82),Z4976,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u110 Z2331 110),Z6066,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u127 Z3151 127),Z6974,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3328,(R Z7189 u82 82),(R u65 Z32 65)⟩,⟨(R u15 Z739 15),(R Z4386 u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1519,Z5168,Z1519,Z1519⟩,⟨(R u113 Z2635 113),Z6455,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3614,Z7386,(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4676,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1828,Z5579,Z1828,Z1828⟩,⟨(R u127 Z2834 127),Z6713,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z406,Z3823,Z7675,Z406⟩,⟨Z1264,Z4865,Z1264,Z1264⟩,⟨Z2095,(R Z5815 u102 102),Z2095,Z2095⟩,⟨(R u106 Z3008 106),(R (R Z6877 u44 44) u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z588 u44 44),Z4046,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1388,(R Z5012 u102 102),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6126,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3203 u46 46),(R (R Z7004 u44 44) u108 108),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3420,(R Z7225 u82 82),(R u65 Z66 65)⟩,⟨(R u79 Z757 79),Z4448,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5441,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2684,Z6522,Z2684,Z2684⟩⟩,⟨⟨Z284,Z3649,Z7450,Z284⟩,⟨Z1075,Z4724,Z1075,Z1075⟩,⟨Z1886,Z5630,Z1886,Z1886⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6743 u44 44) u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z452 65),Z3861,(R (R Z7724 u44 44) u108 108),(R u65 Z452 65)⟩,⟨Z1293,Z4896,Z1293,Z1293⟩,⟨(R u106 Z2171 106),Z5943,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3062 127),(R Z6907 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4112,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u84 Z1422 84),Z5044,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u49 Z2520 49),(R Z6190 u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u110 Z3223 110),(R Z7044 u82 82),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3493,(R (R (R Z7252 u44 44) u82 82) u108 108),(R u65 Z130 65)⟩,⟨(R u79 Z793 79),Z4504,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1735,Z5499,Z1735,Z1735⟩,⟨(R u113 Z2733 113),Z6578,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3686,Z7591,(R u15 Z320 15)⟩,⟨Z1129,Z4754,Z1129,Z1129⟩,⟨(R (R Z1946 u40 40) u46 46),Z5704,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u49 Z2926 49),Z6783,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z497,Z3903,Z7770,Z497⟩,⟨Z1311,Z4919,Z1311,Z1311⟩,⟨(R Z2236 u108 108),Z6018,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3115,Z6935,Z3115,Z3115⟩⟩,⟨⟨Z677,Z4160,Z677,Z677⟩,⟨(R Z1470 u31 31),Z5103,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2538 113),Z6234,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3254 127),(R (R Z7102 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3295 127),Z7150,(R u65 Z20 65)⟩,⟨(R u110 Z713 110),(R Z4336 u102 102),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u32 Z1504 32),Z5149,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2594,Z6402,Z2594,Z2594⟩⟩,⟨⟨(R u84 Z186 84),Z3553,Z7330,(R u84 Z186 84)⟩,⟨(R u84 Z948 84),(R Z4612 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1800,Z5549,Z1800,Z1800⟩,⟨(R Z2801 u86 86),(R (R Z6679 u44 44) u108 108),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u104 Z383 104),Z3762,Z7644,(R u104 Z383 104)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4825,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u104 Z2066 104),(R Z5794 u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2991 u42 42),(R (R Z6843 u44 44) u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z551 79),Z4018,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1356,Z4981,Z1356,Z1356⟩,⟨(R u110 Z2378 110),(R (R Z6082 u44 44) u108 108),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3162 127),Z6982,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3359,(R Z7193 u82 82),(R u1 Z37 1)⟩,⟨(R u79 Z744 79),Z4404,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1536,Z5189,Z1536,Z1536⟩,⟨Z2655,(R (R Z6475 u44 44) u108 108),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z239 65),Z3618,Z7412,(R u65 Z239 65)⟩,⟨Z1023,Z4694,Z1023,Z1023⟩,⟨Z1847,Z5584,Z1847,Z1847⟩,⟨(R u127 Z2846 127),Z6720,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3829,Z7687,(R u1 Z415 1)⟩,⟨Z1273,(R Z4870 u102 102),Z1273,Z1273⟩,⟨(R Z2105 u42 42),Z5833,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3018,Z6886,Z3018,Z3018⟩⟩,⟨⟨Z599,Z4068,Z599,Z599⟩,⟨Z1393,Z5019,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6150 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u110 Z3211 110),Z7015,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩⟩,⟨⟨⟨Z88,Z3439,(R Z7229 u82 82),Z88⟩,⟨(R u15 Z762 15),Z4460,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5465,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2690,Z6538,Z2690,Z2690⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3663,(R (R Z7481 u44 44) u108 108),(R (R Z297 u86 86) u102 102)⟩,⟨(R u22 Z1084 22),Z4732,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1897,Z5649,Z1897,Z1897⟩,⟨(R u104 Z2888 104),(R Z6751 u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z480,Z3868,Z7732,Z480⟩,⟨Z1297,Z4900,Z1297,Z1297⟩,⟨(R u110 (R u106 Z2181 106) 110),(R Z5962 u82 82),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨Z3082,(R (R (R Z6912 u44 44) u82 82) u108 108),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z634 15),Z4132,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u84 Z1429 84),Z5051,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2526 113),(R Z6198 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3235 63),(R Z7051 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z152,Z3500,(R (R (R Z7260 u44 44) u82 82) u108 108),Z152⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4555 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z1753 106),Z5508,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2744 113),Z6590,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3701,(R (R Z7600 u44 44) u108 108),(R u79 Z340 79)⟩,⟨(R (R Z1151 u24 24) u31 31),Z4764,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z1977,(R Z5757 u102 102),Z1977,Z1977⟩,⟨Z2935,Z6791,Z2935,Z2935⟩⟩,⟨⟨(R u106 Z501 106),Z3971,(R (R Z7782 u44 44) u108 108),(R u106 Z501 106)⟩,⟨Z1320,Z4954,Z1320,Z1320⟩,⟨Z2241,Z6027,Z2241,Z2241⟩,⟨(R Z3121 u108 108),(R (R Z6941 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z693 u46 46),Z4174,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1480,Z5112,Z1480,Z1480⟩,⟨(R u49 Z2543 49),Z6286,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3260 127),Z7107,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,Z7171,(R u65 Z24 65)⟩,⟨(R u110 Z717 110),Z4356,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u32 (R u22 Z1511 22) 32),Z5156,(R u32 (R u22 Z1511 22) 32),(R u32 (R u22 Z1511 22) 32)⟩,⟨(R u49 Z2610 49),(R (R Z6430 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3561,Z7344,(R u1 Z200 1)⟩,⟨Z969,Z4628,Z969,Z969⟩,⟨Z1812,(R Z5555 u102 102),Z1812,Z1812⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z6684 u44 44) u108 108),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z390,Z3767,Z7651,Z390⟩,⟨Z1241,Z4836,Z1241,Z1241⟩,⟨(R u104 Z2076 104),(R Z5807 u102 102),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u106 Z2997 106),Z6854,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z562,Z4032,Z562,Z562⟩,⟨Z1369,Z4988,Z1369,Z1369⟩,⟨(R u110 (R u106 Z2386 106) 110),Z6094,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u127 Z3166 127),Z6990,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3394,(R Z7200 u82 82),(R u1 Z41 1)⟩,⟨(R u79 Z748 79),Z4412,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1549 u96 96),Z5418,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨Z2668,Z6490,Z2668,Z2668⟩⟩,⟨⟨Z256,Z3633,Z7432,Z256⟩,⟨Z1063,Z4708,Z1063,Z1063⟩,⟨(R u104 Z1856 104),(R Z5608 u102 102),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u127 Z2852 127),(R (R Z6726 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3837,Z7694,(R u65 Z434 65)⟩,⟨Z1285,(R Z4874 u102 102),Z1285,Z1285⟩,⟨(R u106 Z2112 106),Z5863,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3037 63),Z6893,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z612,(R Z4086 u102 102),Z612,Z612⟩,⟨Z1398,(R Z5024 u102 102),Z1398,Z1398⟩,⟨(R (R Z2478 u40 40) u46 46),Z6162,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u110 Z3215 110),(R (R Z7030 u44 44) u108 108),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3458,(R Z7238 u82 82),(R u65 Z115 65)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4476,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5472,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2694,(R (R Z6551 u44 44) u108 108),Z2694,Z2694⟩⟩,⟨⟨(R u15 Z302 15),Z3670,(R (R Z7573 u44 44) u108 108),(R u15 Z302 15)⟩,⟨(R u22 Z1094 22),Z4741,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R Z1919 u102 102),Z5670,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u88 Z2898 88),(R Z6755 u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R Z485 u42 42),Z3876,(R (R Z7743 u44 44) u108 108),(R Z485 u42 42)⟩,⟨Z1301,Z4906,Z1301,Z1301⟩,⟨Z2203,Z5990,Z2203,Z2203⟩,⟨(R Z3094 u44 44),Z6917,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z648 79),Z4142,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1436,Z5055,Z1436,Z1436⟩,⟨(R u113 Z2530 113),(R (R (R Z6214 u44 44) u82 82) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3241 63),Z7069,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3506,(R (R (R Z7267 u44 44) u82 82) u108 108),(R Z165 u20 20)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4572,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1770,Z5517,Z1770,Z1770⟩,⟨Z2755,(R (R Z6611 u44 44) u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u79 Z346 79),Z3716,(R (R Z7624 u44 44) u108 108),(R u79 Z346 79)⟩,⟨(R u88 Z1158 88),Z4803,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2002 u40 40),Z5766,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2952 113),Z6818,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u106 Z505 106),Z3990,Z7794,(R u106 Z505 106)⟩,⟨Z1327,Z4962,Z1327,Z1327⟩,⟨(R Z2317 u46 46),(R Z6035 u82 82),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u63 Z3126 63),Z6959,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z697 u46 46),Z4182,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1490,(R Z5118 u102 102),Z1490,Z1490⟩,⟨(R u49 Z2547 49),Z6307,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3266 63),Z7117,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3324,(R Z7177 u82 82),(R u65 Z28 65)⟩,⟨(R u15 Z730 15),Z4368,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u32 (R u22 Z1515 22) 32),(R Z5161 u102 102),(R u32 (R u22 Z1515 22) 32),(R u32 (R u22 Z1515 22) 32)⟩,⟨(R u113 Z2624 113),Z6442,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3589,Z7360,(R u65 Z221 65)⟩,⟨(R u84 Z1004 84),Z4638,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1817,Z5562,Z1817,Z1817⟩,⟨(R u63 Z2814 63),Z6706,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u104 Z394 104),Z3793,Z7658,(R u104 Z394 104)⟩,⟨Z1257,(R Z4859 u102 102),Z1257,Z1257⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5811 u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z3004,(R (R Z6869 u44 44) u108 108),Z3004,Z3004⟩⟩,⟨⟨Z576,Z4038,Z576,Z576⟩,⟨Z1381,Z4998,Z1381,Z1381⟩,⟨(R u110 (R Z2398 u102 102) 110),(R Z6103 u82 82),(R u110 (R Z2398 u102 102) 110),(R u110 (R Z2398 u102 102) 110)⟩,⟨Z3199,(R (R Z6996 u44 44) u108 108),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3410,(R Z7217 u82 82),(R u1 Z45 1)⟩,⟨(R u79 Z752 79),Z4420,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5427,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2678,Z6498,Z2678,Z2678⟩⟩,⟨⟨(R u22 Z263 22),Z3642,Z7442,(R u22 Z263 22)⟩,⟨(R Z1070 u86 86),Z4714,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1871,Z5615,Z1871,Z1871⟩,⟨Z2870,(R Z6731 u82 82),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z446 65),Z3849,Z7702,(R u65 Z446 65)⟩,⟨Z1289,Z4882,Z1289,Z1289⟩,⟨(R u110 (R u106 Z2167 106) 110),Z5872,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u127 Z3051 127),(R Z6902 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z616 u108 108),Z4100,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u32 Z1406 32),(R Z5028 u102 102),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u49 Z2509 49),(R Z6175 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u110 Z3219 110),(R Z7040 u82 82),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3465,(R Z7246 u82 82),(R u65 Z126 65)⟩,⟨(R u79 Z786 79),Z4492,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1712,(R Z5479 u102 102),Z1712,Z1712⟩,⟨(R u49 Z2719 49),Z6562,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3680,Z7580,(R u15 Z314 15)⟩,⟨(R (R u22 Z1098 22) u24 24),Z4748,(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z1930,(R Z5679 u102 102),Z1930,Z1930⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6763 u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z491,Z3880,(R (R Z7762 u44 44) u108 108),Z491⟩,⟨Z1305,(R Z4912 u102 102),Z1305,Z1305⟩,⟨Z2215,Z6007,Z2215,Z2215⟩,⟨Z3106,Z6930,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z659 79),(R Z4154 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1452,(R Z5093 u102 102),Z1452,Z1452⟩,⟨(R u113 Z2534 113),(R Z6223 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3249 127),Z7095,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3528,(R (R (R Z7284 u44 44) u82 82) u108 108),(R u84 Z175 84)⟩,⟨(R Z888 u20 20),Z4588,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1787,Z5522,Z1787,Z1787⟩,⟨Z2764,Z6626,Z2764,Z2764⟩⟩,⟨⟨Z364,Z3735,Z7632,Z364⟩,⟨Z1167,Z4812,Z1167,Z1167⟩,⟨(R u104 Z2009 104),Z5784,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2958 113),Z6826,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4000,Z7817,(R u15 Z518 15)⟩,⟨(R Z1336 u82 82),Z4969,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u110 Z2327 110),Z6050,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3137 63),Z6970,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z705,Z4314,Z705,Z705⟩,⟨Z1495,Z5128,Z1495,Z1495⟩,⟨(R u49 Z2551 49),Z6326,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3270 63),Z7129,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3291 127),(R (R Z7140 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u110 Z710 110),Z4330,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u32 Z1501 32),Z5136,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u113 Z2573 113),Z6339,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3540,(R Z7292 u82 82),(R u84 Z183 84)⟩,⟨(R Z939 u20 20),(R Z4606 u102 102),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1797,(R Z5542 u102 102),Z1797,Z1797⟩,⟨Z2781,Z6667,Z2781,Z2781⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3759,Z7641,(R (R Z378 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4822,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u104 Z2063 104),(R Z5791 u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z2988 u42 42),Z6836,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z544 79),Z4012,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1341,Z4977,Z1341,Z1341⟩,⟨Z2347,Z6070,Z2347,Z2347⟩,⟨(R u127 Z3152 127),(R (R Z6977 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3351,(R Z7190 u82 82),(R u65 Z34 65)⟩,⟨(R (R u15 Z741 15) u31 31),(R Z4388 u102 102),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u22 Z1520 22),Z5179,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2636 113),Z6458,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3615,(R (R Z7389 u44 44) u108 108),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4680,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1834,Z5581,Z1834,Z1834⟩,⟨(R u127 Z2837 127),(R Z6714 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3826,(R (R Z7679 u44 44) u108 108),(R u1 Z408 1)⟩,⟨Z1265,Z4866,Z1265,Z1265⟩,⟨Z2096,(R Z5816 u102 102),Z2096,Z2096⟩,⟨(R u106 Z3010 106),Z6881,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z590 u44 44),Z4048,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1389,Z5013,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6130,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3208,Z7006,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3432,(R Z7226 u82 82),(R u65 Z68 65)⟩,⟨(R u15 Z759 15),Z4452,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),Z5442,(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨Z2687,Z6530,Z2687,Z2687⟩⟩,⟨⟨(R Z294 u86 86),Z3651,Z7451,(R Z294 u86 86)⟩,⟨(R u22 Z1081 22),Z4726,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1892,Z5639,Z1892,Z1892⟩,⟨(R (R Z2884 u24 24) u40 40),Z6746,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z455,Z3863,(R (R Z7725 u44 44) u108 108),Z455⟩,⟨Z1294,Z4897,Z1294,Z1294⟩,⟨(R u106 Z2172 106),Z5951,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3063 127),(R Z6908 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4116,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1423,Z5046,Z1423,Z1423⟩,⟨(R u49 Z2521 49),(R Z6191 u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3225,(R Z7047 u82 82),Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z139,Z3495,(R Z7254 u82 82),Z139⟩,⟨(R Z810 u96 96),Z4510,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1736 u42 42),Z5503,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2738 113),(R (R Z6582 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3688,(R (R Z7592 u44 44) u108 108),(R u79 Z328 79)⟩,⟨Z1141,Z4758,Z1141,Z1141⟩,⟨(R Z1947 u40 40),(R Z5753 u102 102),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u49 Z2927 49),Z6784,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u106 Z498 106),Z3922,(R (R Z7771 u44 44) u108 108),(R u106 Z498 106)⟩,⟨Z1315,Z4920,Z1315,Z1315⟩,⟨(R Z2237 u108 108),Z6019,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3118 u108 108),Z6936,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z683,Z4168,Z683,Z683⟩,⟨(R Z1471 u31 31),Z5105,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2540 113),Z6250,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3256 127),Z7104,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3296 127),(R (R Z7164 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z714,Z4340,Z714,Z714⟩,⟨(R u22 Z1508 22),Z5153,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2595 49),Z6406,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3555,Z7332,(R u84 Z187 84)⟩,⟨(R u84 Z951 84),(R Z4616 u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1801,Z5550,Z1801,Z1801⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z6680 u44 44) u108 108),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u88 Z385 88),Z3763,(R (R Z7647 u44 44) u108 108),(R u88 Z385 88)⟩,⟨Z1235,Z4828,Z1235,Z1235⟩,⟨(R u104 Z2073 104),(R Z5795 u102 102),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2992,Z6846,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z555 79),Z4020,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1364 u31 31),(R Z4982 u102 102),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u110 (R u106 Z2380 106) 110),(R (R Z6083 u44 44) u108 108),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u127 Z3163 127),Z6984,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3380,(R Z7196 u82 82),(R u1 Z38 1)⟩,⟨(R u79 Z745 79),Z4406,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1545,Z5190,Z1545,Z1545⟩,⟨Z2658,(R (R Z6476 u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨Z244,Z3619,Z7422,Z244⟩,⟨(R u22 Z1025 22),Z4696,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1848,Z5585,Z1848,Z1848⟩,⟨(R u127 Z2847 127),Z6721,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z420 1),Z3830,Z7688,(R u1 Z420 1)⟩,⟨Z1274,(R Z4871 u102 102),Z1274,Z1274⟩,⟨(R Z2107 u42 42),Z5834,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3019 63),Z6888,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z602,Z4072,Z602,Z602⟩,⟨Z1394,Z5020,Z1394,Z1394⟩,⟨Z2454,(R (R Z6151 u44 44) u108 108),Z2454,Z2454⟩,⟨Z3212,(R (R Z7022 u44 44) u108 108),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3452,(R (R (R Z7233 u44 44) u82 82) u108 108),(R u1 Z91 1)⟩,⟨(R u15 Z763 15),Z4464,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5468,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u84 Z2691 84),Z6546,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3665,Z7486,(R (R Z298 u86 86) u102 102)⟩,⟨(R u22 Z1085 22),Z4733,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1911,Z5650,Z1911,Z1911⟩,⟨(R u104 Z2891 104),(R Z6752 u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R Z482 u42 42),Z3873,Z7733,(R Z482 u42 42)⟩,⟨Z1298,Z4901,Z1298,Z1298⟩,⟨(R u106 Z2182 106),Z5970,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3086,(R Z6914 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z645 79),Z4134,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1430,Z5052,Z1430,Z1430⟩,⟨(R u113 Z2527 113),(R Z6202 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3237 63),(R Z7052 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z159,Z3501,(R Z7262 u82 82),Z159⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4556 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z1758 106),Z5509,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2745 113),Z6594,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3703,Z7604,(R u79 Z341 79)⟩,⟨(R (R Z1153 u24 24) u31 31),Z4766,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R Z1998 u40 40),(R Z5758 u102 102),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2940 113),Z6812,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z502,Z3976,(R (R Z7788 u44 44) u108 108),Z502⟩,⟨Z1321,Z4956,Z1321,Z1321⟩,⟨Z2295,Z6030,Z2295,Z2295⟩,⟨(R Z3122 u108 108),Z6943,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z694 u46 46),Z4176,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1481,Z5113,Z1481,Z1481⟩,⟨(R u49 Z2544 49),Z6298,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3261 127),(R (R Z7113 u44 44) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,Z7172,(R u65 Z25 65)⟩,⟨Z718,Z4358,Z718,Z718⟩,⟨(R u32 Z1512 32),(R Z5157 u102 102),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u113 Z2621 113),(R (R Z6431 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3566,(R (R Z7348 u44 44) u108 108),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4632,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1813,(R Z5556 u102 102),Z1813,Z1813⟩,⟨Z2806,(R (R Z6686 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u88 Z391 88),Z3771,Z7652,(R u88 Z391 88)⟩,⟨Z1247,Z4837,Z1247,Z1247⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z5808 u102 102),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u106 Z3001 106),(R (R Z6858 u44 44) u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z565,Z4034,Z565,Z565⟩,⟨Z1370,Z4989,Z1370,Z1370⟩,⟨(R u110 (R u106 Z2387 106) 110),Z6098,(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨Z3175,Z6991,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3395,(R Z7201 u82 82),(R u1 Z42 1)⟩,⟨(R u79 Z749 79),Z4413,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5419,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R Z2669 u20 20),Z6491,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u22 Z259 22),Z3637,Z7434,(R u22 Z259 22)⟩,⟨Z1064,Z4710,Z1064,Z1064⟩,⟨(R u104 Z1857 104),Z5609,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2855,Z6728,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z437 65),Z3842,Z7695,(R u65 Z437 65)⟩,⟨Z1286,(R Z4875 u102 102),Z1286,Z1286⟩,⟨(R u106 Z2113 106),Z5869,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3045 127),(R (R Z6896 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4088 u102 102),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u32 Z1400 32),(R Z5025 u102 102),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6166,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3216,Z7034,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3460,(R Z7240 u82 82),(R u65 Z116 65)⟩,⟨(R u15 Z767 15),(R Z4478 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5475 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2700,(R (R Z6552 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u15 Z305 15),Z3672,Z7576,(R u15 Z305 15)⟩,⟨(R u22 Z1095 22),(R Z4742 u102 102),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z1920 u102 102),Z5671,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u104 Z2899 104),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z486,Z3877,(R (R Z7754 u44 44) u108 108),Z486⟩,⟨Z1302,Z4907,Z1302,Z1302⟩,⟨Z2204,Z5994,Z2204,Z2204⟩,⟨(R Z3096 u44 44),Z6921,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z656 79),Z4144,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u84 Z1440 84),Z5056,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2531 113),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3244 63),Z7070,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3521,(R Z7270 u82 82),(R Z166 u20 20)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4576,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1782,Z5518,Z1782,Z1782⟩,⟨Z2756,Z6618,Z2756,Z2756⟩⟩,⟨⟨Z349,Z3719,(R (R Z7625 u44 44) u108 108),Z349⟩,⟨(R u88 Z1159 88),(R Z4804 u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2004 104),Z5780,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2953 113),Z6819,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z506,Z3992,(R (R Z7809 u44 44) u108 108),Z506⟩,⟨Z1330,Z4964,Z1330,Z1330⟩,⟨(R Z2318 u46 46),Z6038,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3127 63),Z6960,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z702,Z4184,Z702,Z702⟩,⟨Z1491,Z5123,Z1491,Z1491⟩,⟨(R u49 Z2548 49),Z6310,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3267 63),(R (R Z7123 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3325,(R (R (R Z7183 u44 44) u82 82) u108 108),(R u65 Z29 65)⟩,⟨(R u15 Z731 15),Z4372,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u32 Z1516 32),(R Z5162 u102 102),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2632 113),Z6446,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3591,(R (R Z7365 u44 44) u108 108),(R u65 Z225 65)⟩,⟨(R u84 Z1005 84),Z4640,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1818,Z5564,Z1818,Z1818⟩,⟨(R u63 Z2815 63),Z6707,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3794,(R (R Z7662 u44 44) u108 108),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1259,Z4860,Z1259,Z1259⟩,⟨(R u104 Z2081 104),(R Z5812 u102 102),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u106 Z3005 106),Z6873,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z577,Z4039,Z577,Z577⟩,⟨Z1382,Z4999,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6110,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3200 u46 46),Z6998,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3412,(R Z7218 u82 82),(R u65 Z62 65)⟩,⟨(R u79 Z753 79),Z4432,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5429,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2681,(R (R Z6514 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨(R u22 Z266 22),Z3644,Z7443,(R u22 Z266 22)⟩,⟨(R Z1071 u86 86),Z4716,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1873,Z5616,Z1873,Z1873⟩,⟨(R Z2880 u40 40),Z6733,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z3854,(R (R Z7707 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1290,Z4890,Z1290,Z1290⟩,⟨(R u110 (R u106 Z2168 106) 110),Z5879,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R u127 Z3056 127),(R Z6904 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z617 u108 108),Z4104,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u32 Z1407 32),Z5033,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u49 Z2510 49),(R Z6182 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u110 Z3220 110),(R Z7041 u82 82),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3467,(R Z7247 u82 82),(R u65 Z127 65)⟩,⟨(R u79 Z788 79),Z4498,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1724,(R Z5480 u102 102),Z1724,Z1724⟩,⟨(R u113 Z2727 113),Z6566,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3682,(R (R Z7583 u44 44) u108 108),(R u15 Z315 15)⟩,⟨(R (R u22 Z1099 22) u24 24),Z4749,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨Z1931,Z5700,Z1931,Z1931⟩,⟨Z2912,(R (R Z6774 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u106 Z492 106),Z3881,Z7766,(R u106 Z492 106)⟩,⟨Z1306,Z4915,Z1306,Z1306⟩,⟨Z2229,(R (R Z6010 u44 44) u108 108),Z2229,Z2229⟩,⟨Z3108,Z6931,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z660 79),(R Z4155 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1464,Z5098,Z1464,Z1464⟩,⟨(R u113 Z2535 113),(R Z6226 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3250 127),Z7096,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z176,Z3531,(R (R (R Z7285 u44 44) u82 82) u108 108),Z176⟩,⟨Z917,(R Z4590 u102 102),Z917,Z917⟩,⟨Z1788,Z5528,Z1788,Z1788⟩,⟨Z2767,Z6627,Z2767,Z2767⟩⟩,⟨⟨(R Z374 u24 24),Z3739,Z7633,(R Z374 u24 24)⟩,⟨Z1168,Z4813,Z1168,Z1168⟩,⟨(R u104 Z2010 104),Z5785,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2965,Z6827,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z519 15),Z4002,(R (R Z7834 u44 44) u108 108),(R u15 Z519 15)⟩,⟨Z1337,(R Z4970 u102 102),Z1337,Z1337⟩,⟨(R u110 Z2328 110),Z6054,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3138 63),Z6971,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u110 Z706 110),Z4316,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1496,(R Z5129 u102 102),Z1496,Z1496⟩,⟨(R u113 Z2568 113),(R (R Z6330 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7132 u44 44) u108 108),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37810 ok37810)
