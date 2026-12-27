import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s33697 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424553) (lf 9002758786880050085908) (lf 57349)) (node (lf 1826959) (lf 7822239221555506102288) (lf 1826959) (lf 1826959)) (node (lf 7315628107) (lf 9298275998224501112872) (lf 7315628107) (lf 7315628107)) (node (lf 16846250187) (lf 1099000914021089292) (lf 16846250187) (lf 16846250187))) (node (node (lf 92368171745412) (lf 3514795) (lf 990883183661023270) (lf 92368171745412)) (node (lf 10994520702000933650442) (lf 1080956277062172696) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8929206034056095482002) (lf 963872580610506804) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 1098979471933562936) (lf 16846315731) (lf 16846315731))) (node (node (lf 114909770817673) (lf 117660831105048) (lf 1062958370958917680) (lf 114909770817673)) (node (lf 31339772796967) (lf 1117012562409111576) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 1008922877246472250) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615675) (lf 6936642379230459625480) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107144219) (lf 138553499082876) (lf 8707854105766852788298) (lf 6107144219)) (node (lf 16980091037) (lf 1008923974744850460) (lf 16980091037) (lf 16980091037)) (node (lf 1990851) (lf 9298239993616737894484) (lf 1990851) (lf 1990851)) (node (lf 8658067577) (lf 8707854069482969071624) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 873778601320824964) (lf 3506485) (lf 6936804515414115024916) (lf 873778601320824964)) (node (lf 1876137) (lf 981863889644355600) (lf 1876137) (lf 1876137)) (node (lf 131405532717255) (lf 9150404811357684154414) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 1062972117538930708) (lf 1957999) (lf 1957999))) (node (node (lf 15944059559947) (lf 3482023) (lf 8560199068592405823526) (lf 15944059559947)) (node (lf 1941693) (lf 113254932578328) (lf 1941693) (lf 1941693)) (node (lf 6241820693) (lf 1117005965339246644) (lf 6241820693) (lf 6241820693)) (node (lf 139104664576213) (lf 1044943972181205062) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161207443) (lf 107214061240366) (lf 1099005860212703280) (lf 14161207443)) (node (lf 1107986125593821334) (lf 1008898685977034780) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12839492372788973043740) (lf 981897974504865864) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68727329235005) (lf 8707610875103090622472) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51129237020685) (lf 1116971880478343184) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 9150368779262130241576) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 9298276037806919712880) (lf 7047274567) (lf 7047274567)) (node (lf 3219847) (lf 7674593209172499939340) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 9002857866071852417044) (lf 1543577607)) (node (lf 127005875298439) (lf 8855401004873196158992) (lf 127005875298439) (lf 127005875298439)) (node (lf 62127843385361) (lf 1135002771931070510) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722695761) (lf 1004423674591936554) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301739535) (lf 3416479) (lf 7453331375972059414570) (lf 5301739535)) (node (lf 62125695688721) (lf 927843783054671896) (lf 62125695688721) (lf 62125695688721)) (node (lf 1108007568553951430) (lf 9297996782744185028662) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986667575) (lf 990906273606893648) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980840616371656237060) (lf 1116999922186387510) (lf 9003001997752602951730) (lf 83418980840616371656237060)) (node (lf 136901614297257) (lf 837755296490618908) (lf 136901614297257) (lf 136901614297257)) (node (lf 1135030266232471708) (lf 123159932780616) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139104664527069) (lf 1062924286098276360) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506840682645) (lf 756683905725431824) (lf 121506840682645) (lf 121506840682645)) (node (lf 5436416071) (lf 837761894499958824) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642281) (lf 990866691188293640) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375377) (lf 8707691942095406694412) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1122313) (lf 3457359) (lf 8560280123490093989908) (lf 1122313)) (node (lf 57728185999369) (lf 85766739034136) (lf 57728185999369) (lf 57728185999369)) (node (lf 12470512451469814947858) (lf 1080987067549089838) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 9445818464107210014928) (lf 909824987639660594) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 44531361882121) (lf 107212047974416) (lf 1098976173398310960) (lf 44531361882121)) (node (lf 133053390676114) (lf 954876376337989656) (lf 133053390676114) (lf 133053390676114)) (node (lf 1549285556453179416) (lf 1080987068085960758) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 113643749955258445950943288) (lf 1099005860212703327) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12282159251) (lf 138551552344136) (lf 9002947960054632546364) (lf 12282159251)) (node (lf 1126003273486450842) (lf 9150422815860589019164) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 876645) (lf 1008926177123582030) (lf 876645) (lf 876645)) (node (lf 1007711) (lf 8560136001704948105224) (lf 1007711) (lf 1007711))) (node (node (lf 778273) (lf 7895990169053459496976) (lf 778273) (lf 778273)) (node (lf 7047028745) (lf 7896161319033439420456) (lf 7047028745) (lf 7047028745)) (node (lf 9150666052579048063144) (lf 846753702135431180) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3391773) (lf 9002920912068589207564) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155659) (lf 3326251) (lf 9002776801278559600660) (lf 155659)) (node (lf 2214830097) (lf 9297978747454954586128) (lf 2214830097) (lf 2214830097)) (node (lf 663565) (lf 954858784151732270) (lf 663565) (lf 663565)) (node (lf 1941613) (lf 801722103908155412) (lf 1941613) (lf 1941613))) (node (node (lf 2885787659) (lf 3178857) (lf 6936777503711955402790) (lf 2885787659)) (node (lf 11745452171) (lf 819750793317302296) (lf 11745452171) (lf 11745452171)) (node (lf 5704933397) (lf 1116994970222805044) (lf 5704933397) (lf 5704933397)) (node (lf 2007157) (lf 936852082962071612) (lf 2007157) (lf 2007157))) (node (node (lf 936836693155233928) (lf 136352529055768) (lf 1062960569982206000) (lf 936836693155233928)) (node (lf 93696104730989123407855638) (lf 1117024657037197336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 9150548933142830039098) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599019) (lf 8559955857719852957704) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550643867) (lf 756683904919994384) (lf 8117513262709334491216) (lf 12550643867)) (node (lf 12685090977) (lf 1080987066341130268) (lf 12685090977) (lf 12685090977)) (node (lf 7852597349) (lf 1080987070233444438) (lf 7852597349) (lf 7852597349)) (node (lf 17249050865) (lf 9003074032256896827400) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 73733) (lf 3506487) (lf 7748461254658811691028) (lf 73733)) (node (lf 30239321546759) (lf 1134986279256653840) (lf 30239321546759) (lf 30239321546759)) (node (lf 8781650092566125297862) (lf 8043618181331607306286) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194347) (lf 1004411579695415334) (lf 16175194347) (lf 16175194347))) (node (node (lf 1946296333) (lf 3277173) (lf 8707800042780114944038) (lf 1946296333)) (node (lf 1433647) (lf 131948911951896) (lf 1433647) (lf 1433647)) (node (lf 134704470319253) (lf 1117009263874179124) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664461525) (lf 1099000917913403462) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7748434236364146507923) (lf 107214866432052) (lf 8560136024794692288562) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 783712100559470620) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103053766869) (lf 1135020364117164104) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792889672658288700) (lf 7453250292487068925960) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127537679366701088780) (lf 702640710196887568) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12027736546106405347334) (lf 92363808997416) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16577798375) (lf 747672311309844488) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 7674611223571009454092) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 3260741) (lf 7674755343157132083220) (lf 2617434119)) (node (lf 1035927981128999046) (lf 9298140877041540218896) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 132506252353681) (lf 7896161322331974303790) (lf 132506252353681) (lf 132506252353681)) (node (lf 111225898279995991999184976) (lf 122608834625584) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11745239183) (lf 3539325) (lf 8560199070791429079082) (lf 11745239183)) (node (lf 1369155862660448272) (lf 123157785034776) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 9076798001593970114710) (lf 123157516714038) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 990907373118521426) (lf 16712130743) (lf 16712130743))) (node (node (lf 954848892909928580) (lf 954870335869190202) (lf 8560199078488010473528) (lf 954848892909928580)) (node (lf 33539064487979) (lf 1080949679992504348) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 136354475212872) (lf 778319) (lf 778319)) (node (lf 9445872513900345131228) (lf 8560090965708674318344) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506572181645) (lf 7600815242275805528080) (lf 121506572181645) (lf 121506572181645)) (node (lf 7047028807) (lf 1008908582387138600) (lf 7047028807) (lf 7047028807)) (node (lf 108807456308923179341512744) (lf 666609717040283660) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522833) (lf 7748479264659274694668) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40133852274697) (lf 3195219) (lf 9003056024455457079316) (lf 40133852274697)) (node (lf 15637749927) (lf 981870486713761816) (lf 15637749927) (lf 15637749927)) (node (lf 133605092925651) (lf 9298239972726016966702) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153054011731804368) (lf 1062947375842844722) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 44533509398537) (lf 123158389719056) (lf 990893079265738800) (lf 44533509398537)) (node (lf 64325255864371) (lf 1117005965339246616) (lf 64325255864371) (lf 64325255864371)) (node (lf 1794139) (lf 9298239977124063477814) (lf 1794139) (lf 1794139)) (node (lf 141303956283625) (lf 6124949611188743929864) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429905047) (lf 123159530987604) (lf 8707908141265799938108) (lf 14429905047)) (node (lf 33539064504349) (lf 981870486714122268) (lf 33539064504349) (lf 33539064504349)) (node (lf 942183) (lf 1117015866715603022) (lf 942183) (lf 942183)) (node (lf 115457138689183988937637950) (lf 7674737322161552801800) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 188431) (lf 9150368766067990708240) (lf 188431) (lf 188431)) (node (lf 129207314800843) (lf 9298113868637915480104) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621449384) (lf 909804096918732812) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3522845) (lf 9002947933666353479692) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 936830091722620948) (lf 1204357)) (node (lf 15100813469) (lf 8043618164838932889616) (lf 15100813469) (lf 15100813469)) (node (lf 1695823) (lf 1116988373152989230) (lf 1695823) (lf 1695823)) (node (lf 139104396091627) (lf 909808494965243924) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624254603) (lf 3178861) (lf 7453313359374526644262) (lf 13624254603)) (node (lf 1053944579064422538) (lf 963865983540641816) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 64327135158293) (lf 119852807815220) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528305913909) (lf 1062952873400983612) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3422724115) (lf 107212853280796) (lf 1062963868517138480) (lf 3422724115)) (node (lf 135802102669491) (lf 756690502795198492) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398294557) (lf 1080987068354396218) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315707) (lf 747672308155727880) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 837748699420622864) (lf 9003056057440805912656) (lf 12550627467)) (node (lf 140750106329248) (lf 9298239962830412316700) (lf 140750106329248) (lf 140750106329248)) (node (lf 958565) (lf 9298276023513268551766) (lf 958565) (lf 958565)) (node (lf 17249018081) (lf 7453151215494289850380) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9463472261) (lf 3326265) (lf 9002839851673342902292) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 1008919575892967440) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712209) (lf 9297996778346138517550) (lf 1712209) (lf 1712209)) (node (lf 16040943823) (lf 1004423674323501094) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537246859) (lf 3408249) (lf 9003074048749571244070) (lf 10537246859)) (node (lf 131403384938639) (lf 927841584031383576) (lf 131403384938639) (lf 131403384938639)) (node (lf 134154714497172) (lf 1117012562409111604) (lf 134154714497172) (lf 134154714497172)) (node (lf 1117027414004498644) (lf 990902975072010314) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 46731190542357) (lf 15033983028) (lf 8707755013380910923826) (lf 46731190542357)) (node (lf 31339638497305) (lf 7822203199355556839452) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709890928797) (lf 1080980466318344264) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067245805) (lf 828737101985349640) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736230924) (lf 7600761199080276983824) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118211393151111) (lf 1080956277062271016) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911015) (lf 828737104602660872) (lf 16040911015) (lf 16040911015)) (node (lf 3260681) (lf 990868890009862156) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 9002920916466635718676) (lf 11208302727)) (node (lf 26940786663433) (lf 9150666003643397701648) (lf 26940786663433) (lf 26940786663433)) (node (lf 1080987069898670224) (lf 9150539919346505515054) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 111225898279994892218925104) (lf 120952655151152) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 11745222791) (lf 3441023) (lf 8560226092389193351210) (lf 11745222791)) (node (lf 92487031319405306755432466) (lf 113254932742168) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8120885321) (lf 1008919578443104310) (lf 8120885321) (lf 8120885321)) (node (lf 16577781943) (lf 1098993765584724050) (lf 16577781943) (lf 16577781943))) (node (node (lf 116558702747780) (lf 1135014320964337722) (lf 7674755365147364638780) (lf 116558702747780)) (node (lf 94905178124558541550665754) (lf 7822239228152575868956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 1135043453861691464) (lf 1827023) (lf 1827023)) (node (lf 9335178535360133824700) (lf 7305739390291907379208) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8117288054694580748428) (lf 8855193839290336739344) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7047094345) (lf 927833887450136616) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803303) (lf 765688908842614796) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277077) (lf 7453376395475658784780) (lf 3277077) (lf 3277077)))) (node (node (node (lf 79791760605864921497911300) (lf 3211609) (lf 8560054953404329705510) (lf 79791760605864921497911300)) (node (lf 12416524425) (lf 1134992876326060056) (lf 12416524425) (lf 12416524425)) (node (lf 133605361377491) (lf 954863182198259764) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679219) (lf 891813887665029176) (lf 7852679219) (lf 7852679219))) (node (node (lf 82209907429036952849072136) (lf 107214061027352) (lf 909830483788398640) (lf 82209907429036952849072136)) (node (lf 33538930286613) (lf 1117009263874179096) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733439179) (lf 981886979388538938) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315284712) (lf 7305541231908302716936) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 31337759285257) (lf 1080981571400237142) (lf 8117504250012521594950) (lf 31337759285257)) (node (lf 1423205656064065564) (lf 1134992876326420508) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 1925349) (lf 1008923978502946900) (lf 1925349) (lf 1925349)) (node (lf 2105567) (lf 8560199052099731406856) (lf 2105567) (lf 2105567))) (node (node (lf 1319063) (lf 79169669464080) (lf 1319063) (lf 1319063)) (node (lf 981897982089117834) (lf 1008926174573445160) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960491) (lf 1004418175020449804) (lf 7449960491) (lf 7449960491)) (node (lf 3473695) (lf 8707908114877520871436) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597575) (lf 3162419) (lf 1098959680723877908) (lf 1597575)) (node (lf 319523) (lf 9297996761853464100880) (lf 319523) (lf 319523)) (node (lf 131405666967755) (lf 7822239238048180518958) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175177957) (lf 990873288258060308) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624369291) (lf 3285391) (lf 8560136018197622521894) (lf 13624369291)) (node (lf 12684976269) (lf 1135002771930857496) (lf 12684976269) (lf 12684976269)) (node (lf 958549) (lf 138546787188788) (lf 958549) (lf 958549)) (node (lf 112434676543674628493180980) (lf 936857580520210502) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10403094675) (lf 1135014318951071772) (lf 1044956066809086000) (lf 10403094675)) (node (lf 828762948696850582) (lf 7600815248872875294748) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8389369941) (lf 9298239979323086733370) (lf 8389369941) (lf 8389369941)) (node (lf 9298289549712696230074) (lf 7674593206973476683784) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1286173) (lf 963849490866044944) (lf 9003074078436385194076) (lf 1286173)) (node (lf 1663171) (lf 6862972514117985091624) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 9298239996915272777818) (lf 16443613413) (lf 16443613413)) (node (lf 2105569) (lf 8707529812508821061644) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1155205) (lf 3473723) (lf 7748479269057321205780) (lf 1155205)) (node (lf 100616656707719) (lf 8855391997673941401616) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535523123217) (lf 981880382318772270) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040714415) (lf 1098969576328912934) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537246853) (lf 3187075) (lf 1062942977795948586) (lf 10537246853)) (node (lf 130853629116558) (lf 1080963973643681816) (lf 130853629116558) (lf 130853629116558)) (node (lf 5839151175) (lf 1117024657037197364) (lf 5839151175) (lf 5839151175)) (node (lf 8121147479) (lf 1062960569982378058) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980732527781374738436) (lf 927848737836482614) (lf 8560226096787239862322) (lf 83418980732527781374738436)) (node (lf 11511308765289750364184) (lf 8855220867485170778140) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1008927827197329564) (lf 123159664312392) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224719085) (lf 936823494652854280) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506572230797) (lf 1008892088101863440) (lf 121506572230797) (lf 121506572230797)) (node (lf 963883583311200390) (lf 7822239234749645635624) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076870068535266164902) (lf 909801897895477256) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244301) (lf 8560090967907697573900) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3162443) (lf 9002947938064399990804) (lf 11208417415)) (node (lf 57727112241161) (lf 783712100156669976) (lf 57727112241161) (lf 57727112241161)) (node (lf 63227757764691) (lf 9150548926545760272430) (lf 63227757764691) (lf 63227757764691)) (node (lf 141303419347177) (lf 129749620613168) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1187857) (lf 107212047581200) (lf 936846584397054000) (lf 1187857)) (node (lf 133603213598867) (lf 15032975384) (lf 133603213598867) (lf 133603213598867)) (node (lf 5704851481) (lf 8855392018564662329398) (lf 5704851481) (lf 5704851481)) (node (lf 66528306077753) (lf 1098999263142862940) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691175955) (lf 119859854393416) (lf 8707773033276978577468) (lf 3691175955)) (node (lf 138001394393267) (lf 837755297430192156) (lf 138001394393267) (lf 138001394393267)) (node (lf 1013431976714698912) (lf 9150539936938691559502) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1056879) (lf 8707691939896383438856) (lf 1056879) (lf 1056879))) (node (node (lf 8117414157133615890572) (lf 6715398548333900709904) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7047028745) (lf 123156577189928) (lf 7047028745) (lf 7047028745)) (node (lf 132506789388457) (lf 801717705861644300) (lf 132506789388457) (lf 132506789388457)) (node (lf 3408153) (lf 7748542315054057996300) (lf 3408153) (lf 3408153)))) (node (node (node (lf 92918464454791) (lf 3391835) (lf 891803990382477350) (lf 92918464454791)) (node (lf 1044936279962468488) (lf 837761893560287256) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8929206034056162730178) (lf 1116992771199516724) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662547) (lf 945857083193573432) (lf 16443662547) (lf 16443662547))) (node (node (lf 114908697059465) (lf 13086818328) (lf 1062952873400696880) (lf 114908697059465)) (node (lf 11363464596172608782356) (lf 1080981565829988376) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 121510733373595) (lf 1135009369000837178) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315186360) (lf 8707493781512778776584) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 84626873552489231146975240) (lf 123159933640794) (lf 8707800062571324244042) (lf 84626873552489231146975240)) (node (lf 12685107357) (lf 1008922875233206300) (lf 12685107357) (lf 12685107357)) (node (lf 1990887) (lf 1080987070099226708) (lf 1990887) (lf 1990887)) (node (lf 2023663) (lf 8707800026287440527368) (lf 2023663) (lf 2023663))) (node (node (lf 1269903) (lf 1080943082922737680) (lf 1269903) (lf 1269903)) (node (lf 663627) (lf 1117015864165466152) (lf 663627) (lf 663627)) (node (lf 15906726091) (lf 1044957718492545036) (lf 15906726091) (lf 15906726091)) (node (lf 3211559) (lf 6789149498030877360148) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 6936741465019331723284) (lf 155653)) (node (lf 999887088542466190) (lf 8043600150440423374864) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 7315480589) (lf 819750793317351470) (lf 7315480589) (lf 7315480589)) (node (lf 16846250155) (lf 747678908379611156) (lf 16846250155) (lf 16846250155))) (node (node (lf 92368641532038) (lf 3162467) (lf 1044926379994775590) (lf 92368641532038)) (node (lf 10994736874783047434250) (lf 1116985074618007576) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1744981) (lf 981886979388424244) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 891816086688284732) (lf 16846315699) (lf 16846315699))) (node (node (lf 720655664502898824) (lf 119859854393368) (lf 936859778536783920) (lf 720655664502898824)) (node (lf 65424767508519) (lf 131956428636184) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191345281055680184474) (lf 8855392020763685584954) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255266875) (lf 7305577260705321746440) (lf 8255266875) (lf 8255266875))) (node (node (lf 6107389979) (lf 1135039060579942512) (lf 8707908148962381332554) (lf 6107389979)) (node (lf 516155) (lf 9150548916650155622428) (lf 516155) (lf 516155)) (node (lf 1089999768121016514) (lf 9298276022413756923988) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 8658067569) (lf 9003001974662858768392) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1089541) (lf 3359031) (lf 7305739396888977145876) (lf 1089541)) (node (lf 15302197380) (lf 123154966577168) (lf 15302197380) (lf 15302197380)) (node (lf 113813078204559) (lf 9297978763947629002798) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211023) (lf 1004400584578973734) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140957195) (lf 3506545) (lf 8707773021182350671910) (lf 1140957195)) (node (lf 1941645) (lf 116553870114840) (lf 1941645) (lf 1941645)) (node (lf 7852433429) (lf 963886874261880884) (lf 7852433429) (lf 7852433429)) (node (lf 139104933028069) (lf 1062958370959122502) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013756563) (lf 963877534318641198) (lf 1099008059235991600) (lf 12013756563)) (node (lf 1515577) (lf 8855193845887406506012) (lf 1515577) (lf 1515577)) (node (lf 123709890978005) (lf 123159127375944) (lf 123709890978005) (lf 123709890978005)) (node (lf 68726792364093) (lf 9002758780282980319240) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51131384569877) (lf 1134986279256260624) (lf 51131384569877) (lf 51131384569877)) (node (lf 47834058006599) (lf 9297942731852075089960) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274535) (lf 630578720997998600) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 8560036924712169029644) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 8560181044298291658772) (lf 2617319431)) (node (lf 819750800968704134) (lf 9150548910053085855760) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 132506252353743) (lf 7822347324439237607470) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722695729) (lf 1062972119015325738) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5301985295) (lf 3441021) (lf 7674755355251759988778) (lf 5301985295)) (node (lf 62125695639569) (lf 954865381221548056) (lf 62125695639569) (lf 62125695639569)) (node (lf 999917328870719638) (lf 954863182198407222) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130803) (lf 1044949469739343952) (lf 16712130803) (lf 16712130803))) (node (node (lf 117108525670547) (lf 1135014320695902262) (lf 8707908135768241799218) (lf 117108525670547)) (node (lf 16711622825) (lf 85766739230748) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 1080983764853276744) (lf 1826911) (lf 1826911)) (node (lf 139104664527037) (lf 1098953083654111240) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121506840682637) (lf 6715371526736136437776) (lf 121506840682637) (lf 121506840682637)) (node (lf 598087) (lf 7822257249148155150376) (lf 598087) (lf 598087)) (node (lf 62129453998121) (lf 1044909887320743944) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408145) (lf 7305757406889440149516) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13745036271623) (lf 3490127) (lf 8707854076080038838292) (lf 13745036271623)) (node (lf 10920940896786848227366) (lf 927827290380009496) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 12470512453668838203410) (lf 1117015864568119342) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 1153054011731837160) (lf 936846585403932722) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 26940249612301) (lf 927848735286345744) (lf 846777889042399280) (lf 26940249612301)) (node (lf 1089973376620322962) (lf 963883575726948376) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1549304248285167640) (lf 1117015865104990262) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 136905775554793) (lf 1099008059235991647) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429642899) (lf 123159128334414) (lf 8560280145480326545468) (lf 14429642899)) (node (lf 1126003273486385306) (lf 927827290380369948) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 942181) (lf 9150566958536455831630) (lf 942181) (lf 942181)) (node (lf 974959) (lf 8707709954294892953608) (lf 974959) (lf 974959))) (node (node (lf 221207) (lf 8043564121643404345360) (lf 221207) (lf 221207)) (node (lf 1663051) (lf 1008922876038512680) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461608) (lf 1004406080392364044) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3440925) (lf 8117504218126684389388) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 9518673074317735018500) (lf 3359023) (lf 801722100888240148) (lf 9518673074317735018500)) (node (lf 2214797329) (lf 837748700360425488) (lf 2214797329) (lf 2214797329)) (node (lf 893021) (lf 963865983540690990) (lf 893021) (lf 893021)) (node (lf 68727060930667) (lf 828743701672427540) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5033517067) (lf 3211625) (lf 8560090982201348735014) (lf 5033517067)) (node (lf 15772016811) (lf 837765192095219736) (lf 15772016811) (lf 15772016811)) (node (lf 6241820755) (lf 1135009369000722484) (lf 6241820755) (lf 6241820755)) (node (lf 68727329415221) (lf 990895278490615868) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 936836693155217544) (lf 138551552344088) (lf 945870276460675120) (lf 936836693155217544)) (node (lf 93696104730989123407757334) (lf 1135039055815114776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 1008926175781404730) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 8707529810309797806088) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698127515) (lf 783705503086870544) (lf 8707854109065387671632) (lf 14698127515)) (node (lf 17248526521) (lf 1117015863360159772) (lf 17248526521) (lf 17248526521)) (node (lf 860261) (lf 1117015867252473942) (lf 860261) (lf 860261)) (node (lf 17249050849) (lf 666609713886167052) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1409392645) (lf 3522871) (lf 8117396136133673811988) (lf 1409392645)) (node (lf 56628540153895) (lf 7822347307946563190800) (lf 56628540153895) (lf 56628540153895)) (node (lf 8781650092566125297806) (lf 1008908582789791790) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194343) (lf 909818390569893926) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887580933094851559428) (lf 3309941) (lf 8560280133385698639910) (lf 9887580933094851559428)) (node (lf 26941189349415) (lf 136347495333912) (lf 26941189349415) (lf 26941189349415)) (node (lf 134705007206549) (lf 1135023662652096564) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298276040563618513108) (lf 936859779543466058) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1220629) (lf 113262784528436) (lf 8707709977384637136946) (lf 1220629)) (node (lf 31339772715033) (lf 6715398554930970476572) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733455517) (lf 963886874261880904) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672121417788) (lf 8560054936911655288840) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280084) (lf 6715317483540607893520) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027736550504451858438) (lf 954855485616848936) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638257863) (lf 1004393985495842824) (lf 15638257863) (lf 15638257863)) (node (lf 3178761) (lf 846753699786522636) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 8117477200926966628372) (lf 4765048839)) (node (lf 1035927981531652230) (lf 1080987065535823888) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 131956429430990) (lf 8043735274921919152174) (lf 131956429430990) (lf 131956429430990)) (node (lf 111225344864161882050265136) (lf 111057050353712) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 13892722831) (lf 3359103) (lf 8707773023381373927466) (lf 13892722831)) (node (lf 1466419) (lf 1080966172666970136) (lf 1466419) (lf 1466419)) (node (lf 5839167561) (lf 1080963973643829302) (lf 5839167561) (lf 5839167561)) (node (lf 16577880279) (lf 1044950569250971730) (lf 16577880279) (lf 16577880279))) (node (node (lf 116558702747794) (lf 963877535123947578) (lf 8707773031077955321912) (lf 116558702747794)) (node (lf 33539064422427) (lf 1116978477548339228) (lf 33539064422427) (lf 33539064422427)) (node (lf 1843423) (lf 138553498501192) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345131196) (lf 8707664918298619166728) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121508719730837) (lf 7822176171160722800656) (lf 121508719730837) (lf 121508719730837)) (node (lf 4899528713) (lf 8855274917277769089064) (lf 4899528713) (lf 4899528713)) (node (lf 108807751456828358694338600) (lf 1004384090159480844) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178773) (lf 8560136003903971360780) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40134926016521) (lf 3277139) (lf 9003074038853966594068) (lf 40134926016521)) (node (lf 101716168335497) (lf 123155771523096) (lf 101716168335497) (lf 101716168335497)) (node (lf 118211795902611) (lf 9298276001523035996206) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153054011597586640) (lf 1062972119552196658) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 82209907356971112272592904) (lf 1080971122617221136) (lf 1044936275599491120) (lf 82209907356971112272592904)) (node (lf 33538661834773) (lf 963886874261880856) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398278219) (lf 9298276005921082507318) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283577) (lf 630578717843881992) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 963870385950048390) (lf 1117009268907638868) (lf 9003074060844199149628) (lf 963870385950048390)) (node (lf 68723570860085) (lf 123155771883548) (lf 68723570860085) (lf 68723570860085)) (node (lf 942187) (lf 1135030265225117774) (lf 942187) (lf 942187)) (node (lf 2105595) (lf 8560181037701221892104) (lf 2105595) (lf 2105595))) (node (node (lf 778263) (lf 9297942718657935556624) (lf 778263) (lf 778263)) (node (lf 120410416439435) (lf 1008923975550156840) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925227) (lf 1004413776973873164) (lf 1925227) (lf 1925227)) (node (lf 3359007) (lf 8707809035685718540300) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 990873288056373268) (lf 1597573)) (node (lf 1319057) (lf 1008908580776525840) (lf 1319057) (lf 1319057)) (node (lf 100949364644900102929465358) (lf 1135002771930906670) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177963) (lf 1004413777510744084) (lf 16175177963) (lf 16175177963))) (node (node (lf 11476787339) (lf 3195245) (lf 8560118003799113007142) (lf 11476787339)) (node (lf 1548459) (lf 123156979630104) (lf 1548459) (lf 1548459)) (node (lf 761941) (lf 15032975412) (lf 761941) (lf 761941)) (node (lf 68727329169461) (lf 1062972120223285308) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5570207763) (lf 954870333855924252) (lf 1098992666072973360) (lf 5570207763)) (node (lf 101717107859607) (lf 6715371533333206204444) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369947) (lf 1117015865373425722) (lf 8389369947) (lf 8389369947)) (node (lf 16846250203) (lf 6789149491433807593480) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111115) (lf 79169669234704) (lf 9003074071839315427408) (lf 14698111115)) (node (lf 17181409440) (lf 9298275991627431346204) (lf 17181409440) (lf 17181409440)) (node (lf 15906709733) (lf 1080987070501879898) (lf 15906709733) (lf 15906709733)) (node (lf 2105593) (lf 7674512144379207122956) (lf 2105593) (lf 2105593)))) (node (node (node (lf 10000343173) (lf 3359035) (lf 7305757411287486660628) (lf 10000343173)) (node (lf 100617059377319) (lf 8855364976076177129488) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436465225) (lf 927837185985019950) (lf 5436465225) (lf 5436465225)) (node (lf 16040943791) (lf 1044926379995160614) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720901) (lf 3424633) (lf 909820588183650346) (lf 86321394720901)) (node (lf 96218677297294) (lf 954863182198259736) (lf 96218677297294) (lf 96218677297294)) (node (lf 1098999269653364884) (lf 131956428636212) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1135041812513980628) (lf 1004423676739420234) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 46732801155093) (lf 138551552344116) (lf 9002902918560800620594) (lf 46732801155093)) (node (lf 66524279119913) (lf 7895990175650529263644) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103322218653) (lf 1117009263874179144) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067245789) (lf 846751500763267080) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 86322065875085) (lf 7822122127965194256400) (lf 86322065875085) (lf 86322065875085)) (node (lf 127007486173319) (lf 1116985074618105896) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577781959) (lf 846751503112175624) (lf 16577781959) (lf 16577781959)) (node (lf 3293449) (lf 1044912086343614476) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 8117504222524730900500) (lf 13355786375)) (node (lf 57727649128487) (lf 9298239956233342550032) (lf 57727649128487) (lf 57727649128487)) (node (lf 1080987069898670224) (lf 9298113871936450363438) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192107241) (lf 122610311200816) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892706439) (lf 3473791) (lf 9003074050948594499626) (lf 13892706439)) (node (lf 102816619585683) (lf 116553870278680) (lf 102816619585683) (lf 102816619585683)) (node (lf 5839069209) (lf 9150512902146787754038) (lf 5839069209) (lf 5839069209)) (node (lf 16577650871) (lf 1044956066809110620) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 113262784528456) (lf 7748542341442337062972) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 1008906382558543900) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 141302345474257) (lf 7896161339924160348238) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445872510601273245884) (lf 7453313342881852227592) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8117414157133615939732) (lf 9150341744470226436112) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5436416009) (lf 954855485617012776) (lf 5436416009) (lf 5436416009)) (node (lf 132506789404841) (lf 1004396184787566604) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293461) (lf 8560181039900245147660) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79791760605869319544422404) (lf 3277145) (lf 801731996492890150) (lf 79791760605869319544422404)) (node (lf 15637881001) (lf 783718697226534936) (lf 15637881001) (lf 15637881001)) (node (lf 120410953375891) (lf 963870381587218484) (lf 120410953375891) (lf 120410953375891)) (node (lf 7718199347) (lf 1004411580903374904) (lf 7718199347) (lf 7718199347))) (node (node (lf 82209907429036952849055752) (lf 13086654488) (lf 936852081955274800) (lf 82209907429036952849055752)) (node (lf 64325524332597) (lf 1135023662652096536) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003542139091) (lf 123157785149498) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854497302812360888) (lf 7453115184498247565320) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1677893641) (lf 1117010363385823267) (lf 8560226107782356140102) (lf 1677893641)) (node (lf 1548475) (lf 7822347314543632957468) (lf 1548475) (lf 1548475)) (node (lf 1990885) (lf 9150548947436481200212) (lf 1990885) (lf 1990885)) (node (lf 2056439) (lf 8707773004689676255240) (lf 2056439) (lf 2056439))) (node (node (lf 1319055) (lf 954842291477315600) (lf 1319055) (lf 1319055)) (node (lf 1053955576127045770) (lf 8855419032465845207080) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7181262891) (lf 990868890211549196) (lf 7181262891) (lf 7181262891)) (node (lf 3490079) (lf 9003056020057410568204) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204363) (lf 3375413) (lf 7674647256766074994708) (lf 1204363)) (node (lf 352291) (lf 927820693310603280) (lf 352291) (lf 352291)) (node (lf 114912858300559) (lf 7896026214343152943150) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980517101) (lf 1004423673115541524) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624500363) (lf 3408241) (lf 8707709970787567370278) (lf 13624500363)) (node (lf 15906349227) (lf 100059182432280) (lf 15906349227) (lf 15906349227)) (node (lf 696341) (lf 963883575726948404) (lf 696341) (lf 696341)) (node (lf 112434676557187076642734132) (lf 945864779774967878) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12013707411) (lf 92363808899107) (lf 1062970465587003440) (lf 12013707411)) (node (lf 1107986675685277862) (lf 7822176177757792567324) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6241820701) (lf 9298276008120105762874) (lf 6241820701) (lf 6241820701)) (node (lf 2072701) (lf 7748380183268449107976) (lf 2072701) (lf 2072701))) (node (node (lf 33537051025429) (lf 981863889643962384) (lf 9003074085033454960744) (lf 33537051025429)) (node (lf 1728707) (lf 783718698971414568) (lf 1728707) (lf 1728707)) (node (lf 1941733) (lf 1117024664016584816) (lf 1941733) (lf 1941733)) (node (lf 3162371) (lf 9002677717688710758412) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1220741) (lf 3506491) (lf 8117414150532183326740) (lf 1220741)) (node (lf 127005875314855) (lf 9150539902853831098384) (lf 127005875314855) (lf 127005875314855)) (node (lf 7583965257) (lf 123156979843118) (lf 7583965257) (lf 7583965257)) (node (lf 8855513644349823500462) (lf 1099000915765919782) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 702640716170477700) (lf 3219847) (lf 7453286339975785627690) (lf 702640716170477700)) (node (lf 1071952929991475342) (lf 1116992771199516696) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804116164807) (lf 1135039055815114804) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147447) (lf 1062972121162809418) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980840616371656237074) (lf 954870335600754742) (lf 9002947954557074407474) (lf 83418980840616371656237074)) (node (lf 94300641405253634983526424) (lf 9150368772665060474908) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9298167940976811344028) (lf 1080981565829988424) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224719069) (lf 945830694041813000) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121508719730843) (lf 8855139796094808195088) (lf 121508719730843) (lf 121508719730843)) (node (lf 1035941177349128326) (lf 1008906383363850280) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1908841) (lf 1004413776705437704) (lf 1908841) (lf 1908841)) (node (lf 3260685) (lf 8707664920497642422284) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13355901063) (lf 3342667) (lf 8117513229723985657876) (lf 13355901063)) (node (lf 31339370061833) (lf 85765396856856) (lf 31339370061833) (lf 31339370061833)) (node (lf 47834460741651) (lf 9298122879135705120814) (lf 47834460741651) (lf 47834460741651)) (node (lf 132507057856721) (lf 129757338239024) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 26939175854093) (lf 878287698908119056) (lf 990889780730806320) (lf 26939175854093)) (node (lf 102266796662930) (lf 131948912115736) (lf 102266796662930) (lf 102266796662930)) (node (lf 8120868889) (lf 1008923976489680950) (lf 8120868889) (lf 8120868889)) (node (lf 8121131065) (lf 1099000919389798492) (lf 8121131065) (lf 8121131065))) (node (node (lf 5838659603) (lf 15033983048) (lf 8117504244514963456060) (lf 5838659603)) (node (lf 138001260109995) (lf 7822257242551085383708) (lf 138001260109995) (lf 138001260109995)) (node (lf 1153045214564941984) (lf 8043744299713359953998) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056863) (lf 7305757404690416893960) (lf 1056863) (lf 1056863))) (node (node (lf 270363) (lf 6862972500923845558288) (lf 270363) (lf 270363)) (node (lf 7047094345) (lf 1080956277062434856) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899561) (lf 1004400582834143244) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424537) (lf 8117477196528920117260) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92918464454789) (lf 3490139) (lf 909818389160394790) (lf 92918464454789)) (node (lf 1400875) (lf 92363808899096) (lf 1400875) (lf 1400875)) (node (lf 8043744303020015894674) (lf 1135007169977434164) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662515) (lf 990893079467360312) (lf 16443662515) (lf 16443662515))) (node (node (lf 88520417976457) (lf 113262784528408) (lf 1098981670956531760) (lf 88520417976457)) (node (lf 11363716799950966136882) (lf 1117010363385823256) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 138003407855819) (lf 1008919578711539770) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410180968632) (lf 6124985639985762959368) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1946378259) (lf 1135026965952036954) (lf 8560235117180634153034) (lf 1946378259)) (node (lf 16980091067) (lf 8855392004271011168284) (lf 16980091067) (lf 16980091067)) (node (lf 1892547) (lf 1117015867118256212) (lf 1892547) (lf 1892547)) (node (lf 2023647) (lf 9002947931467330224136) (lf 2023647) (lf 2023647))) (node (node (lf 1826971) (lf 1116971880478572560) (lf 1826971) (lf 1826971)) (node (lf 761931) (lf 1135030262674980904) (lf 761931) (lf 761931)) (node (lf 15906726059) (lf 1062926485121916940) (lf 15906726059) (lf 15906726059)) (node (lf 3227943) (lf 6936723450620822208532) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90119) (lf 3195179) (lf 7453250299084138692628) (lf 90119)) (node (lf 1318945) (lf 1008906381753237520) (lf 1318945) (lf 1318945)) (node (lf 761937) (lf 837765192095268910) (lf 761937) (lf 761937)) (node (lf 15772246187) (lf 1004393986301149204) (lf 15772246187) (lf 15772246187))) (node (node (lf 92368641532036) (lf 3309923) (lf 1062940778772693030) (lf 92368641532036)) (node (lf 10994736881380117200906) (lf 1134999473395925016) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 696403) (lf 123157785034804) (lf 696403) (lf 696403)) (node (lf 16309182643) (lf 1004411581171810364) (lf 16309182643) (lf 16309182643))) (node (node (lf 7674566190327676371080) (lf 15033983000) (lf 990902974870536240) (lf 7674566190327676371080)) (node (lf 93694038668630720082395158) (lf 136354475212824) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029675162) (lf 9150539925943575281722) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 7674512142180183867400) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361555) (lf 1135043458626453624) (lf 9003056054142271029322) (lf 10537361555)) (node (lf 516151) (lf 1008926173768138780) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 1008926177660452950) (lf 1876069) (lf 1876069)) (node (lf 8658034801) (lf 8707908112678497615880) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 872488965) (lf 3408183) (lf 7453313349478921994260) (lf 872488965)) (node (lf 1368103) (lf 1080943082922901520) (lf 1368103) (lf 1368103)) (node (lf 131405532717199) (lf 837765193034842158) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584210991) (lf 1004403883113906214) (lf 7584210991) (lf 7584210991))) (node (node (lf 15944059559941) (lf 3539313) (lf 8117504232420335550502) (lf 15944059559941)) (node (lf 15906349197) (lf 119852807651352) (lf 15906349197) (lf 15906349197)) (node (lf 134705007206611) (lf 123159530078260) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028053) (lf 1062972120894373958) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161240211) (lf 123158389964846) (lf 9002839868166017318962) (lf 14161240211)) (node (lf 31339772813353) (lf 9150341751067296202780) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103322218715) (lf 1080977167783411784) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419804) (lf 765686706665242632) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384569869) (lf 6198808649475800924176) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027736550504854519879) (lf 819747494782468136) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 6912794663) (lf 1004379691844468744) (lf 6912794663) (lf 6912794663)) (node (lf 3293443) (lf 8707610877302113878028) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 8707754996888236507156) (lf 4764803079)) (node (lf 1035927981531660455) (lf 1008926172962832400) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 123709085573265) (lf 1008919577906233390) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129722499121) (lf 1098971775352168490) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9731956875) (lf 3473789) (lf 7748542331546732412970) (lf 9731956875)) (node (lf 1369121227842846736) (lf 963872580610506776) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1108007568553951382) (lf 963870381587365942) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130791) (lf 1062963868517261392) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670533) (lf 107214866546746) (lf 9003056040948131495986) (lf 117108525670533)) (node (lf 136351858475176) (lf 954848888547082268) (lf 136351858475176) (lf 136351858475176)) (node (lf 778331) (lf 1117012562409111624) (lf 778331) (lf 778331)) (node (lf 139104664395965) (lf 6936777487219280986120) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121508719763613) (lf 6862945479326081286160) (lf 121508719763613) (lf 121508719763613)) (node (lf 7047028807) (lf 7896044225443127574568) (lf 7047028807) (lf 7047028807)) (node (lf 66527500509225) (lf 1062924286098661384) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457297) (lf 7453331359479384997900) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13745036271621) (lf 3539279) (lf 9003001981259928535060) (lf 13745036271621)) (node (lf 12416524455) (lf 954848888546885656) (lf 12416524455) (lf 12416524455)) (node (lf 12470512453668972421138) (lf 1135030263077634094) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 1085498367919587536) (lf 990889780932476978) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 44533509398541) (lf 954870333050617872) (lf 909828284765110320) (lf 44533509398541)) (node (lf 33538930286643) (lf 123159127375896) (lf 33538930286643) (lf 33538930286643)) (node (lf 12691900401952093700120) (lf 1135030263614505014) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 136905775554745) (lf 1099008066416705644) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12282159239) (lf 1135020368882270286) (lf 8707854098070271393852) (lf 12282159239)) (node (lf 1126002723126591642) (lf 954848888547246108) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 827427) (lf 9298140911126400680014) (lf 827427) (lf 827427)) (node (lf 974943) (lf 9002857859474782650376) (lf 974943) (lf 974943))) (node (node (lf 221199) (lf 1008901983706660880) (lf 221199) (lf 221199)) (node (lf 6107553867) (lf 8855392010868080934952) (lf 6107553867) (lf 6107553867)) (node (lf 1117020816129425576) (lf 891789698409218060) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3473693) (lf 8560226075896518934540) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1106053) (lf 3457327) (lf 828743699055116308) (lf 1106053)) (node (lf 10805813393) (lf 7822257235954015617040) (lf 10805813393) (lf 10805813393)) (node (lf 761869) (lf 123156979679278) (lf 761869) (lf 761869)) (node (lf 8389533805) (lf 891794096455729172) (lf 8389533805) (lf 8389533805))) (node (node (lf 9597722763) (lf 3309929) (lf 8707664934791293583398) (lf 9597722763)) (node (lf 12550758539) (lf 95662343831576) (lf 12550758539) (lf 12550758539)) (node (lf 7852433491) (lf 113254932742196) (lf 7852433491) (lf 7852433491)) (node (lf 68727597867093) (lf 1004423675799896124) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1204243) (lf 107212853116956) (lf 990906273405468720) (lf 1204243)) (node (lf 101717107957927) (lf 1135043453861691416) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869909) (lf 8855419042361449857082) (lf 6241869909) (lf 6241869909)) (node (lf 16980598971) (lf 9002677715489687502856) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627475) (lf 79168327057424) (lf 9003002014245277368400) (lf 12550627475)) (node (lf 12617973920) (lf 1135030261869674524) (lf 12617973920) (lf 12617973920)) (node (lf 7852630117) (lf 1135030265761988694) (lf 7852630117) (lf 7852630117)) (node (lf 2105597) (lf 6789068428839538032652) (lf 2105597) (lf 2105597)))) (node (node (node (lf 106501) (lf 3178809) (lf 8560117993903508357140) (lf 106501)) (node (lf 88859811120685952419553314) (lf 7896134284241535614992) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8781650092566125265038) (lf 8855274920576303972398) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194319) (lf 1004418176765280294) (lf 16175194319) (lf 16175194319))) (node (node (lf 86321394720907) (lf 3252619) (lf 8707908129171172032550) (lf 86321394720907)) (node (lf 91277957943850287122137102) (lf 138546787024920) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134155184283858) (lf 123159664312372) (lf 134155184283858) (lf 134155184283858)) (node (lf 1135043461982863588) (lf 1004417079669555274) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 29139004465171) (lf 116561319460916) (lf 9002857882564526833714) (lf 29139004465171)) (node (lf 66524279136297) (lf 6862972507520915324956) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766813) (lf 981901273039798344) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852565098911132447113276) (lf 8707628889501600137224) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127663781805736280076) (lf 6862891436130552741904) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027736550504854511622) (lf 963862685005807656) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15638257831) (lf 765686709819359240) (lf 15638257831) (lf 15638257831)) (node (lf 3211529) (lf 909804095509233676) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 8560199058696801173524) (lf 9597689991)) (node (lf 1384489) (lf 1117015862554853392) (lf 1384489) (lf 1384489)) (node (lf 123159329751184) (lf 1008922876441165870) (lf 123159329751184) (lf 123159329751184)) (node (lf 111225898279995991998988336) (lf 122609103093808) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 11745222795) (lf 3383707) (lf 9002920928561263624234) (lf 11745222795)) (node (lf 32439284441139) (lf 1116994970222805016) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120885333) (lf 1116992771199664182) (lf 8120885333) (lf 8120885333)) (node (lf 16577880247) (lf 1062964968028889170) (lf 16577880247) (lf 16577880247))) (node (node (lf 116558232961156) (lf 123158390063162) (lf 7453376421863937851452) (lf 116558232961156)) (node (lf 94902964506261946789871642) (lf 1134992876326256668) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827035) (lf 1117024657037197384) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345000124) (lf 9002812823478508863496) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121508719730829) (lf 7895963147455695224848) (lf 121508719730829) (lf 121508719730829)) (node (lf 57729259986953) (lf 9150422822457658785832) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487591464) (lf 747674510333100044) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3195157) (lf 8707709956493916209164) (lf 3195157) (lf 3195157)))) (node (node (node (lf 40134926082057) (lf 3342675) (lf 765703199339659302) (lf 40134926082057)) (node (lf 128105521160359) (lf 1080949679992307736) (lf 128105521160359) (lf 128105521160359)) (node (lf 133605361361107) (lf 837769590141796404) (lf 133605361361107) (lf 133605361361107)) (node (lf 1990771) (lf 1098976173398417458) (lf 1990771) (lf 1990771))) (node (node (lf 82209907429028706310520840) (lf 1135014318145765392) (lf 1062950674377408560) (lf 82209907429028706310520840)) (node (lf 64325524299827) (lf 123159530078232) (lf 64325524299827) (lf 64325524299827)) (node (lf 104576584825608357357961242) (lf 954865381221662778) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905641238713) (lf 6789032397843495747592) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1677910025) (lf 1135023667417153620) (lf 8560199086184591867974) (lf 1677910025)) (node (lf 68723570860061) (lf 1080949679992668188) (lf 68723570860061) (lf 68723570860061)) (node (lf 13060808272824844976162) (lf 9298276019115222040654) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 2105591) (lf 8707754990291166740488) (lf 2105591) (lf 2105591))) (node (node (lf 86441664369572614215221262) (lf 819734300642934800) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129206509461643) (lf 8855401018067335692328) (lf 129206509461643) (lf 129206509461643)) (node (lf 7315742795) (lf 936825694683004940) (lf 7315742795) (lf 7315742795)) (node (lf 3408159) (lf 8707854071681992327180) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3309873) (lf 1044916484390125588) (lf 1138823)) (node (lf 15100813457) (lf 8855274904083629555728) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644900102929432590) (lf 6863008546213539004462) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980484331) (lf 936830092729516052) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624270987) (lf 3244397) (lf 8707691956389057855526) (lf 13624270987)) (node (lf 1400973) (lf 1080959575597105176) (lf 1400973) (lf 1400973)) (node (lf 7852499029) (lf 131948912115764) (lf 7852499029) (lf 7852499029)) (node (lf 112434676557187077582389332) (lf 1099000917242314812) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570453523) (lf 123158389817372) (lf 1044950569250865200) (lf 5570453523)) (node (lf 135802102669479) (lf 6862945485923151052828) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869853) (lf 1135030263882940474) (lf 6241869853) (lf 6241869853)) (node (lf 16846250171) (lf 6936723444023752441864) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698373275) (lf 927820693310210064) (lf 9003002015344788996178) (lf 14698373275)) (node (lf 17181376672) (lf 783718697629237288) (lf 17181376672) (lf 17181376672)) (node (lf 16443580645) (lf 1117015867520909402) (lf 16443580645) (lf 16443580645)) (node (lf 17248952545) (lf 8117234002149041668108) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1122437) (lf 3391803) (lf 7453331363877431509012) (lf 1122437)) (node (lf 96218610196615) (lf 9150512881256066826256) (lf 96218610196615) (lf 96218610196615)) (node (lf 7583965263) (lf 954858784151896110) (lf 7583965263) (lf 7583965263)) (node (lf 16040911055) (lf 1062940778773078054) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731940485) (lf 3449251) (lf 936842186350526506) (lf 9731940485)) (node (lf 130853629149350) (lf 963870381587218456) (lf 130853629149350) (lf 130853629149350)) (node (lf 134155184283796) (lf 136354475212852) (lf 134155184283796) (lf 134155184283796)) (node (lf 1135043461982748884) (lf 1044946171204460618) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 29139004465157) (lf 878304194132918326) (lf 8560199075189475590194) (lf 29139004465157)) (node (lf 66524279119897) (lf 8043564128240474112028) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103053717661) (lf 1135023662652096584) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067245757) (lf 891787497708060680) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103914386186389) (lf 7895909104260166680592) (lf 103914386186389) (lf 103914386186389)) (node (lf 127008023044231) (lf 1134999473396023336) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781927) (lf 891787499385962504) (lf 16577781927) (lf 16577781927)) (node (lf 3326217) (lf 1062926485121531916) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 8560226080294565445652) (lf 11208351879)) (node (lf 31338833174537) (lf 9298275985030361579536) (lf 31338833174537) (lf 31338833174537)) (node (lf 131956429430928) (lf 1008923975952810030) (lf 131956429430928) (lf 131956429430928)) (node (lf 132507192107217) (lf 127550328922160) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13892968591) (lf 3506559) (lf 828760191729549360) (lf 13892968591)) (node (lf 133603213631667) (lf 117653516124184) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120885273) (lf 9298086854736732602422) (lf 8120885273) (lf 8120885273)) (node (lf 2039929) (lf 1062970465587028060) (lf 2039929) (lf 2039929))) (node (node (lf 3691192343) (lf 116561319460936) (lf 8117477222917199183932) (lf 3691192343)) (node (lf 103916399648939) (lf 8855256896282189807644) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890896033) (lf 8043735292514105196622) (lf 123709890896033) (lf 123709890896033)) (node (lf 1056891) (lf 7674674271766769500168) (lf 1056891) (lf 1056891))) (node (node (lf 8117414157133615939724) (lf 9297915697060171284496) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 860233) (lf 963862685005971496) (lf 860233) (lf 860233)) (node (lf 136904835915945) (lf 76972189679628) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326229) (lf 8707754992490189996044) (lf 3326229) (lf 3326229)))) (node (node (node (lf 79791760605869320014209030) (lf 3342681) (lf 828753594659766310) (lf 79791760605869320014209030)) (node (lf 15637749897) (lf 92362466721816) (lf 15637749897) (lf 15637749897)) (node (lf 133605092909203) (lf 123157516566580) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577896691) (lf 909828286174543928) (lf 16577896691) (lf 16577896691))) (node (node (lf 79724190736521) (lf 107214597963800) (lf 990895278289027120) (lf 79724190736521)) (node (lf 64325255864341) (lf 981902372551442456) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733439131) (lf 1080966172667084858) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315284664) (lf 7674476113383164837896) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3825410069) (lf 1117010368419266646) (lf 8117504252211544850506) (lf 3825410069)) (node (lf 12685107357) (lf 7896134290838605381660) (lf 12685107357) (lf 12685107357)) (node (lf 1876163) (lf 1008926177526235220) (lf 1876163) (lf 1876163)) (node (lf 2056431) (lf 8117504215927661133832) (lf 2056431) (lf 2056431))) (node (node (lf 1826977) (lf 963849490866274320) (lf 1826977) (lf 1826977)) (node (lf 1053962173196812426) (lf 9298140890235679752232) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040960235) (lf 1004423672578670604) (lf 16040960235) (lf 16040960235)) (node (lf 3522847) (lf 9003074034455920082956) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597579) (lf 3391797) (lf 7748434233061047418900) (lf 1597579)) (node (lf 417827) (lf 954842291477479440) (lf 417827) (lf 417827)) (node (lf 131405666967751) (lf 8043600166933097791534) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484325) (lf 1044916484390510612) (lf 16980484325) (lf 16980484325))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 8707755006783841157158) (lf 7453250302387237781643)) (node (lf 15906201741) (lf 102258474123288) (lf 15906201741) (lf 15906201741)) (node (lf 7852433429) (lf 981897974504865844) (lf 7852433429) (lf 7852433429)) (node (lf 139104933028083) (lf 1004418178912763974) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161191059) (lf 123158389915688) (lf 1098999263142838320) (lf 14161191059)) (node (lf 1107986675685277846) (lf 7895963154052764991516) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725718556701) (lf 954876376337989704) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366109) (lf 8117315064743311228936) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 33537319477261) (lf 123154966183952) (lf 33537319477261) (lf 33537319477261)) (node (lf 696393) (lf 7822203205952626606120) (lf 696393) (lf 696393)) (node (lf 2007269) (lf 1135039062526099568) (lf 2007269) (lf 2007269)) (node (lf 3187075) (lf 747674507178983436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3244349) (lf 8560136008302017871892) (lf 1105927)) (node (lf 100617059360903) (lf 9298113855443775946768) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436416017) (lf 1080959575597318190) (lf 5436416017) (lf 5436416017)) (node (lf 1974385) (lf 1004406082405629994) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 3375485) (lf 9002812842170206535722) (lf 1171471)) (node (lf 26941189333009) (lf 1135007169977434136) (lf 26941189333009) (lf 26941189333009)) (node (lf 118211661586583) (lf 1135043453861691444) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986896951) (lf 1098989367538212938) (lf 7986896951) (lf 7986896951))) (node (node (lf 83418980840614172431630340) (lf 963877534855512118) (lf 9002956961756329164850) (lf 83418980840614172431630340)) (node (lf 12416639145) (lf 9297942725255005323292) (lf 12416639145) (lf 12416639145)) (node (lf 1135030266232520860) (lf 1117010363385823304) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224719037) (lf 990866690986606600) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88521223348365) (lf 9150287701274697891856) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035945575395639430) (lf 8855256902879259574312) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500754985) (lf 936823495659749384) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293453) (lf 9002812825677532119052) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13356032135) (lf 3359055) (lf 8707809040083765051412) (lf 13356032135)) (node (lf 57728186064937) (lf 819740897712504856) (lf 57728186064937) (lf 57728186064937)) (node (lf 12470512453668972429395) (lf 1008926174976098350) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 141303419347153) (lf 134148203995184) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 26939175854089) (lf 107212047810576) (lf 1044932977064558640) (lf 26939175854089)) (node (lf 133053390700723) (lf 136347495497752) (lf 133053390700723) (lf 133053390700723)) (node (lf 8120770585) (lf 1008926175512969270) (lf 8120770585) (lf 8120770585)) (node (lf 70926621024313) (lf 1062977062656868447) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 3691175943) (lf 131954482479176) (lf 8560226102284798001212) (lf 3691175943)) (node (lf 846779546229620890) (lf 1008908581581832220) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1153045214564843680) (lf 1008923978100293710) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1007735) (lf 7674692286165279014920) (lf 1007735) (lf 1007735))) (node (node (lf 270359) (lf 783705504831881232) (lf 270359) (lf 270359)) (node (lf 5436416009) (lf 1116985074618269736) (lf 5436416009) (lf 5436416009)) (node (lf 136905372803241) (lf 828739303625916428) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490073) (lf 8560199054298754662412) (lf 3490073) (lf 3490073)))) (node (node (node (lf 756683911430455428) (lf 3277149) (lf 936839987327270950) (lf 756683911430455428)) (node (lf 32438747488267) (lf 954855485616750616) (lf 32438747488267) (lf 32438747488267)) (node (lf 8929188018558074372242) (lf 102259413696564) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 1044936275599810616) (lf 16577880275) (lf 16577880275))) (node (node (lf 114908697043081) (lf 116553869975576) (lf 936857579513495600) (lf 114908697043081)) (node (lf 93091568025198314593337364) (lf 1135024762163740696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 120410684874907) (lf 9150512904345811009594) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056315) (lf 666607514862911496) (lf 2056315) (lf 2056315))) (node (node (lf 1946378251) (lf 131956429316208) (lf 8707809069770579001418) (lf 1946378251)) (node (lf 1548445) (lf 9150539909450900865052) (lf 1548445) (lf 1548445)) (node (lf 1990891) (lf 1135030265627770964) (lf 1990891) (lf 1990891)) (node (lf 1958111) (lf 8707809033486695284744) (lf 1958111) (lf 1958111))) (node (node (lf 1237135) (lf 1134986279256490000) (lf 1237135) (lf 1237135)) (node (lf 893003) (lf 9150666016837537234984) (lf 893003) (lf 893003)) (node (lf 16040943819) (lf 1062972117002059788) (lf 16040943819) (lf 16040943819)) (node (lf 3309863) (lf 8560036929110215540756) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155655) (lf 3244331) (lf 8707628896098669903892) (lf 155655)) (node (lf 2214830105) (lf 9150404794865009737744) (lf 2214830105) (lf 2214830105)) (node (lf 893009) (lf 95662343880750) (lf 893009) (lf 893009)) (node (lf 9224444023324234301610) (lf 81370236190740) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1138699) (lf 3342691) (lf 1098969576328527910) (lf 1138699)) (node (lf 12550791339) (lf 95661001654296) (lf 12550791339) (lf 12550791339)) (node (lf 7852433491) (lf 1080966172666970164) (lf 7852433491) (lf 7852433491)) (node (lf 9224480056519836713138) (lf 909830485197799484) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 936836693155233932) (lf 131954482479128) (lf 1044946171204288560) (lf 936836693155233932)) (node (lf 93696104730989123407855654) (lf 138553498501144) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029609626) (lf 1008923976758116410) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599027) (lf 8117233999950018412552) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361547) (lf 702640708586242064) (lf 9003074068540780544074) (lf 10537361547)) (node (lf 516143) (lf 9150566931048665137180) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 9150566962934502342742) (lf 7315726437) (lf 7315726437)) (node (lf 17249050873) (lf 9003056017858387312648) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 7674674278363839266836) (lf 1409359877)) (node (lf 30239724216359) (lf 1116971880478736400) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405532684431) (lf 7822257252446690033710) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449731119) (lf 1004406082137194534) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140957189) (lf 3178869) (lf 8560226090190170095654) (lf 1140957189)) (node (lf 129754989936780) (lf 15032811544) (lf 129754989936780) (lf 129754989936780)) (node (lf 121510330785941) (lf 1080980466318344244) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905641205973) (lf 1098987168514957382) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14161436819) (lf 107214597963828) (lf 7674692309255023198258) (lf 14161436819)) (node (lf 31339772813337) (lf 9297915703657241051164) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709890977949) (lf 1117005965339246664) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658419772) (lf 6936741458422261956616) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85835946946058649289785356) (lf 6420169578360718196752) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12027664488512367419398) (lf 837761893560385576) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16040927463) (lf 666607518017028104) (lf 16040927463) (lf 16040927463)) (node (lf 3326211) (lf 7453250294686092181516) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 9002902902068126203924) (lf 2617368583)) (node (lf 1035923583082487942) (lf 8855419019271705673744) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 132505178595473) (lf 9150512897748741242926) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129454063665) (lf 122608163455024) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731956871) (lf 3506557) (lf 8117477213021594533930) (lf 9731956871)) (node (lf 11216124826914795094032) (lf 981886979388424216) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1108007568553853078) (lf 981884780365283382) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130775) (lf 1098992666073096272) (lf 16712130775) (lf 16712130775))) (node (node (lf 85771907383428) (lf 927848738104918074) (lf 9003074055346641010738) (lf 85771907383428)) (node (lf 1531963) (lf 123155771719708) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 131956428636232) (lf 778327) (lf 778327)) (node (lf 139104127525053) (lf 7305712368694143107080) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 103914386137229) (lf 756683907067609104) (lf 103914386137229) (lf 103914386137229)) (node (lf 4899528713) (lf 8043618178033072422952) (lf 4899528713) (lf 4899528713)) (node (lf 108807751488355205487820872) (lf 1098953083654496264) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490065) (lf 7674692288364302270476) (lf 3490065) (lf 3490065)))) (node (node (node (lf 22541666230281) (lf 3162451) (lf 8707908119275567382548) (lf 22541666230281)) (node (lf 11342766217) (lf 963856087935844376) (lf 11342766217) (lf 11342766217)) (node (lf 120410953392339) (lf 9150666020136072118318) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153054011731837136) (lf 1004423675128807474) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 26940249612297) (lf 981891930814890000) (lf 936849882931986480) (lf 26940249612297)) (node (lf 31339638579221) (lf 1080977167783411736) (lf 31339638579221) (lf 31339638579221)) (node (lf 1549304248150851608) (lf 9150666024534118629430) (lf 1549304248150851608) (lf 1549304248150851608)) (node (lf 136905775456441) (lf 5460866824533992112136) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429642887) (lf 963886881576763476) (lf 9003002003250161090620) (lf 14429642887)) (node (lf 1548349) (lf 963856087936204828) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 1080987069696573518) (lf 876647) (lf 876647)) (node (lf 909407) (lf 7453376393276635529224) (lf 909407) (lf 909407))) (node (node (lf 778267) (lf 8855220860888101011472) (lf 778267) (lf 778267)) (node (lf 12175328519692063694858) (lf 9150539916047970631720) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1117024664621465768) (lf 1004411577950584844) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3490077) (lf 8707800028486463782924) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3506479) (lf 846758097833033748) (lf 1138821)) (node (lf 1319069) (lf 7896044212248988041232) (lf 1319069) (lf 1319069)) (node (lf 892941) (lf 1080959575597154350) (lf 892941) (lf 892941)) (node (lf 13429788193594314408036) (lf 1004411578487455764) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10403029131) (lf 3342697) (lf 9002812839971183280166) (lf 10403029131)) (node (lf 15772115115) (lf 954858784151683096) (lf 15772115115) (lf 15772115115)) (node (lf 5704933397) (lf 116553870278708) (lf 5704933397) (lf 5704933397)) (node (lf 68727597867061) (lf 1044938474623066172) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1543675923) (lf 878301993364799516) (lf 1044949469739221040) (lf 1543675923)) (node (lf 101717107957911) (lf 6420223628153316507676) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605909) (lf 9150566947541339553850) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315739) (lf 6272640657369000624136) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111123) (lf 819734300642705424) (lf 8707908152260916215888) (lf 14698111123)) (node (lf 17181409464) (lf 9150666010240467468316) (lf 17181409464) (lf 17181409464)) (node (lf 893029) (lf 9150666042126304673878) (lf 893029) (lf 893029)) (node (lf 17249018097) (lf 6936642381429482881036) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 172037) (lf 3309881) (lf 8707691946493453205524) (lf 172037)) (node (lf 88859811084653856798556166) (lf 8043708236831480463376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092016033906830) (lf 9150422825756193669166) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194287) (lf 990883183862710310) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731940491) (lf 3375481) (lf 9003056034351061729318) (lf 9731940491)) (node (lf 91277957943849737030778894) (lf 100060390408216) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 120960574963860) (lf 123159932780596) (lf 120960574963860) (lf 120960574963860)) (node (lf 1135043461982863572) (lf 945866978798223434) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 29139004497941) (lf 119859854393396) (lf 8560181060790966075442) (lf 29139004497941)) (node (lf 66524279136281) (lf 783712101901647900) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218709) (lf 123159530078280) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792886373586534460) (lf 801715503818473480) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663780156267462668) (lf 702640711539064848) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 127008023109831) (lf 123156577026088) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 74773166424072) (lf 16040911047) (lf 16040911047)) (node (lf 3227913) (lf 936825693676109836) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 8707773011286746021908) (lf 10134560903)) (node (lf 31339370061863) (lf 1135030261064368144) (lf 31339370061863) (lf 31339370061863)) (node (lf 131955422773392) (lf 8855392014166615818286) (lf 131955422773392) (lf 131955422773392)) (node (lf 111225898279995991730552880) (lf 114355585286192) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 13892706443) (lf 3408255) (lf 8117504234619358806058) (lf 13892706443)) (node (lf 92487031301390908245950482) (lf 1135009369000722456) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839167513) (lf 1135007169977581622) (lf 5839167513) (lf 5839167513)) (node (lf 16577781975) (lf 1062972121699680338) (lf 16577781975) (lf 16577781975))) (node (node (lf 954848892909928580) (lf 1116999922454822970) (lf 8560181066288524214332) (lf 954848892909928580)) (node (lf 94905178124558541550665770) (lf 819740898920677404) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827031) (lf 1135039055815114824) (lf 1827031) (lf 1827031)) (node (lf 9445872513899808129212) (lf 6936804508817045258248) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6936696433977169445004) (lf 1008898685171728400) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 663625) (lf 9297996775047603634216) (lf 663625) (lf 663625)) (node (lf 108807751488355205353373736) (lf 1004393985764278284) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3227925) (lf 9002857861673805905932) (lf 3227925) (lf 3227925)))) (node (node (node (lf 79791760533807327459983364) (lf 3178841) (lf 7453250308979743342630) (lf 79791760533807327459983364)) (node (lf 128104447402121) (lf 1116978477548142616) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410819158163) (lf 100060390408244) (lf 120410819158163) (lf 120410819158163)) (node (lf 7852679251) (lf 1098976173398679602) (lf 7852679251) (lf 7852679251))) (node (node (lf 82209907429036952849072140) (lf 107212852920344) (lf 1098979471933243440) (lf 82209907429036952849072140)) (node (lf 64324987412501) (lf 1080980466318344216) (lf 64324987412501) (lf 64324987412501)) (node (lf 104576584825608357357895706) (lf 963872580610621498) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956185273) (lf 6936606350433440595976) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2214797333) (lf 123159665205334) (lf 8707773038774536716358) (lf 2214797333)) (node (lf 68723570810909) (lf 1116978477548503068) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892581) (lf 8043744303011894837332) (lf 1892581) (lf 1892581)) (node (lf 2105583) (lf 7674755336560062316552) (lf 2105583) (lf 2105583))) (node (node (lf 1319067) (lf 837748699420852240) (lf 1319067) (lf 1319067)) (node (lf 1053962173398212802) (lf 9298122875837170237480) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315742763) (lf 945832893937762316) (lf 7315742763) (lf 7315742763)) (node (lf 3440927) (lf 9003001976861882023948) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3326257) (lf 1062930883168043028) (lf 1204359)) (node (lf 1843361) (lf 9150422809263519252496) (lf 1843361) (lf 1843361)) (node (lf 114912858300615) (lf 819750794525327406) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104396091621) (lf 945837291984273428) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476885643) (lf 3260781) (lf 7674692302657953431590) (lf 11476885643)) (node (lf 1941675) (lf 1116988373152940056) (lf 1941675) (lf 1941675)) (node (lf 6241820693) (lf 136347495497780) (lf 6241820693) (lf 6241820693)) (node (lf 112434528969722038816768052) (lf 909835982755938374) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10134659219) (lf 1116999920441557020) (lf 1062964968028782640) (lf 10134659219)) (node (lf 135801968418983) (lf 756690504137375772) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 9150666026733141884986) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 7453232278088559411208) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618171440365453450) (lf 954842291477086224) (lf 9003056064037875679324) (lf 8043618171440365453450)) (node (lf 1630403) (lf 6715398561528040243240) (lf 1630403) (lf 1630403)) (node (lf 1908965) (lf 1135030266030424154) (lf 1908965) (lf 1908965)) (node (lf 2105585) (lf 8559955859918876213260) (lf 2105585) (lf 2105585)))) (node (node (node (lf 10000375941) (lf 3440955) (lf 7674692292762348781588) (lf 10000375941)) (node (lf 127005338443943) (lf 1008922874427899920) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436465169) (lf 963865983540854830) (lf 5436465169) (lf 5436465169)) (node (lf 16040911023) (lf 1062972118746890278) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537279629) (lf 3473785) (lf 1044928579018031146) (lf 10537279629)) (node (lf 130853629149326) (lf 123157516566552) (lf 130853629149326) (lf 130853629149326)) (node (lf 1761367) (lf 138553498501172) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 1044957722653294666) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 107214598111286) (lf 9002920932959310135346) (lf 46732801187861)) (node (lf 66524279021593) (lf 1008901984511967260) (lf 66524279021593) (lf 66524279021593)) (node (lf 1135030266232520916) (lf 981902372551442504) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139105067180253) (lf 909801896485978120) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506572230805) (lf 8043483056850111528976) (lf 121506572230805) (lf 121506572230805)) (node (lf 1035945575865442498) (lf 819747495990444072) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15503777959) (lf 1004411577682149384) (lf 15503777959) (lf 15503777959)) (node (lf 3178765) (lf 1098955282677366796) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 8707800032884510294036) (lf 13355835527)) (node (lf 57728185999399) (lf 756690501989793816) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728595) (lf 8855401021365870575662) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 129749620351024) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7600842263877932630150) (lf 3539327) (lf 846774590507466800) (lf 7600842263877932630150)) (node (lf 133602945163411) (lf 119852807815192) (lf 133602945163411) (lf 133602945163411)) (node (lf 8120868937) (lf 1008922876978036790) (lf 8120868937) (lf 8120868937)) (node (lf 8121131113) (lf 1062972122370768988) (lf 8121131113) (lf 8121131113))) (node (node (lf 5838675991) (lf 117660831105096) (lf 8560199080687033729084) (lf 5838675991)) (node (lf 103916399648923) (lf 9150404801462079504412) (lf 103916399648923) (lf 103916399648923)) (node (lf 1153045214564942032) (lf 1008922878588649550) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1056887) (lf 8560117987306438590472) (lf 1056887) (lf 1056887))) (node (node (lf 8117414155484147122316) (lf 783705503489703952) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 598025) (lf 981877083783888936) (lf 598025) (lf 598025)) (node (lf 136905372803301) (lf 122604942131212) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375385) (lf 7674755338759085572108) (lf 3375385) (lf 3375385)))) (node (node (node (lf 79791760605869320014209028) (lf 3359067) (lf 846767993437683750) (lf 79791760605869320014209028)) (node (lf 128105521160329) (lf 819747494782369816) (lf 128105521160329) (lf 128105521160329)) (node (lf 133605361344659) (lf 1080963973643681844) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846332147) (lf 936849883938816056) (lf 16846332147) (lf 16846332147))) (node (node (lf 114908697059469) (lf 107214866432024) (lf 1044938474622779440) (lf 114908697059469)) (node (lf 64325524299797) (lf 123159664312344) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003542139083) (lf 1116994970222919738) (lf 138003542139083) (lf 138003542139083)) (node (lf 1121531563521933496) (lf 8559919828922833928200) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3825410057) (lf 1135024766928781398) (lf 8560226109981379395658) (lf 3825410057)) (node (lf 16980091067) (lf 1008919576698273820) (lf 16980091067) (lf 16980091067)) (node (lf 1925351) (lf 9298140914424935563348) (lf 1925351) (lf 1925351)) (node (lf 2056415) (lf 8560226073697495678984) (lf 2056415) (lf 2056415))) (node (node (lf 1269911) (lf 123154966413328) (lf 1269911) (lf 1269911)) (node (lf 8634058124478159274122) (lf 1080987067146436648) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846266603) (lf 1044912086343999500) (lf 16846266603) (lf 16846266603)) (node (lf 3162407) (lf 747678905225494548) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597587) (lf 3424565) (lf 9002812830075578630164) (lf 1597587)) (node (lf 1384581) (lf 963849490866438160) (lf 1384581) (lf 1384581)) (node (lf 114912858267791) (lf 1008906383766503470) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135039063399416036) (lf 1062930883168428052) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1155085) (lf 3457393) (lf 7674755353052736733222) (lf 1155085)) (node (lf 1548429) (lf 4832264216) (lf 1548429) (lf 1548429)) (node (lf 7852499029) (lf 123159127375924) (lf 7852499029) (lf 7852499029)) (node (lf 136905641320661) (lf 990900776048754758) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12013723795) (lf 107214061076526) (lf 1062977062656868400) (lf 12013723795)) (node (lf 1107986675685179542) (lf 8043537106642709839900) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8389369885) (lf 963883575726948424) (lf 8389369885) (lf 8389369885)) (node (lf 68727329366077) (lf 8560036922513145774088) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537050976269) (lf 1080943082922508304) (lf 33537050976269) (lf 33537050976269)) (node (lf 1459221260487163908) (lf 1008901985317273640) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 1892455) (lf 1135043460572610680) (lf 1892455) (lf 1892455)) (node (lf 3195139) (lf 6567788564747913576460) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 8707709960891962720276) (lf 1006706695)) (node (lf 127005875364007) (lf 1008923973939544080) (lf 127005875364007) (lf 127005875364007)) (node (lf 7583965201) (lf 1116988373153153070) (lf 7583965201) (lf 7583965201)) (node (lf 62129856946225) (lf 909820589593149482) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3154255887) (lf 3391869) (lf 7453313361573549899818) (lf 3154255887)) (node (lf 62125695688745) (lf 102259413696536) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804116066455) (lf 1008908583326662710) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 945870277333106768) (lf 7986798647) (lf 7986798647))) (node (node (lf 83418980840616371454885892) (lf 123158390030390) (lf 8707854092572713254962) (lf 83418980840616371454885892)) (node (lf 16711622839) (lf 819740897712701468) (lf 16711622839) (lf 16711622839)) (node (lf 1135028616763703452) (lf 1135024762163740744) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224653533) (lf 1044909887320358920) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 103914654638229) (lf 9297861653864642740240) (lf 103914654638229) (lf 103914654638229)) (node (lf 8486466157489704943750) (lf 9150404808059149271080) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642313) (lf 945830694914506760) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326221) (lf 7453313345080875483148) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7305658333200028598407) (lf 3408207) (lf 9002956945263654748180) (lf 7305658333200028598407)) (node (lf 57727649128457) (lf 837755296490422296) (lf 57727649128457) (lf 57727649128457)) (node (lf 12470404365078758055954) (lf 8855419035764380090414) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 141303419314385) (lf 1004411580500721714) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 26939175837705) (lf 878304191582781456) (lf 1062947375842476080) (lf 26939175837705)) (node (lf 133053122240658) (lf 138546787188760) (lf 133053122240658) (lf 133053122240658)) (node (lf 1549304248285167688) (lf 8855419040162426601526) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 8121032761) (lf 1062977070374420584) (lf 8121032761) (lf 8121032761))) (node (node (lf 5838921751) (lf 136352529055816) (lf 8707800054874742849596) (lf 5838921751)) (node (lf 1126003273486450858) (lf 8855274910680699322396) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 843877) (lf 9150548944137946316878) (lf 843877) (lf 843877)) (node (lf 1007727) (lf 8117414143935113560072) (lf 1007727) (lf 1007727))) (node (node (lf 270351) (lf 7822203192758487072784) (lf 270351) (lf 270351)) (node (lf 57729796874249) (lf 1134999473396187176) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117024664621465828) (lf 1004403881369075724) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375389) (lf 8707773006888699510796) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79174032212100) (lf 3318163) (lf 945847186716229670) (lf 79174032212100)) (node (lf 58827831894059) (lf 123156576927768) (lf 58827831894059) (lf 58827831894059)) (node (lf 8929206032956583854226) (lf 954865381221548084) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880243) (lf 1062950674377728056) (lf 16577880243) (lf 16577880243))) (node (node (lf 114909770817677) (lf 116561319460888) (lf 1044943972181000240) (lf 114909770817677)) (node (lf 1499191) (lf 123159932780568) (lf 1499191) (lf 1499191)) (node (lf 138003407855771) (lf 9298086856935755857978) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615707) (lf 6789068426640514777096) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959660571) (lf 136354475827320) (lf 8560280153176907939914) (lf 3959660571)) (node (lf 2072765) (lf 9298113862040845713436) (lf 2072765) (lf 2072765)) (node (lf 1925315) (lf 9150666041026793046100) (lf 1925315) (lf 1925315)) (node (lf 1153058960071049438) (lf 8560280116893024223240) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 1826967) (lf 819734301850910736) (lf 1826967) (lf 1826967)) (node (lf 614413) (lf 9298239969427482083368) (lf 614413) (lf 614413)) (node (lf 16040943787) (lf 1098955282677751820) (lf 16040943787) (lf 16040943787)) (node (lf 3326247) (lf 8707610881700160389140) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p33697 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15340a552b184ce4ac2980c21725094abe1cd92aea47b16dc91e52738be649ca91dc3992475490e3429242a4430e64910520d84224832909c383242548ce1cc9232a43f153490f51c58a5a4712217c551085d14062a6850087ef0e641fb43f187320fc21f7c39907dd10a62a88428885b154421644818736120223dc39b08f50ef61cb83bc8993153c26444c78a9e131a262c54f09890efe1cb83be87770e5c1dd43b7872e0eda1dcc39707710fce1cc83f287eb0e641fa447f873611fa260c54f0981130e2a784c28ab7152c2ad45098a9a1422282c54d0a09140e2a685028a0f153428345598a9615622abc54b0aad4b661cb92d888f30e6c23c52ff8b3a491a92dc20f24b547ae2a791eaa5fb0dcc64452fb8b2a1ab297cc62f0cd14bde08882cf24aa04fa97ac10900aa091a3edc8b50fb54bce08e814e8fdb1fb40f652f1805e0e7a977c5950bc24bb62bc86ac900322d44004827916a209a975c62f0cc54ba60338f30a5cf067c77c52e584860914006856f04454b8e34b92e1873e212c45552df82224afa96ec7d311554b6e0c9814a85631dfc1588202a5b301742db83bea5af03440668020a5ab14bc2ad52d3a02643d40cf8fb0a35f06448d752d181920542967c17f03554b362c985e48fd321043f452cb8b5a1792964c4db099a2bda963c62b0c52160a459c8b511654b167b08ef7033e3c22961c5ad0bc13f861fe840f1fc14b06832848f23294afe017813d257b49b41cf52bb873612c295cc7890c361d2a95bcbe715e2019c51d52b581522682959cb0517f2019c52652b1806a014403e4809907e2022957c11d08fd4ab695492ab80a2092223cc54d0a9e11e2954c5b50b621dfa167c21d059d11f61cd811d08f94a9e3868360a41f1e2490752a58f1a0e42951c39b08f94a862d080450b9601cc94fc88d0f6721fc3d9529d8b5a091294dc0bf05594a663868362a52f1e043478728a52b083c1c652938b16172a948c2b5251f18dc3198582a51b12e4272528b84360224142528989ba34e2943c4d509a63522942c799072949fe93f928507fa3fb2942c3fb24fd4a0e1ec92818b160e7a93fcfdf08163f6a93ed00d02e63cc293dc03b028d49e63b9876b0df13e8e12f82511f4549de7908f4104a63e1293ac6770cf60d7a939c21b01160a12938c6af0cf212ba425c87f109549be2ce86ac8fa721fc3e9526d909a1f5641f87d4a4d7102c2068ef8a4d315dc2bc8718a38716dc8e15267826e06aa932c5930b5a48e2931c799042e0e42930c78d0e9d497e3cc82170725497645f88c11135496e1c092598f1a0e4a92bc21307251d4e05b80b10ea60154010525590321f2a929d2390f0e1dfa928c3970aa2153c1df455d8f321572927c6e70dde1dfa926c173093a04f2925c2bb012a03541f9524981160a0a40cc8b91031491e01d82228abb152c10b855c820b032c08252458b061a7430f5243824e1202184c385061149063d68844a47f0e5c02b80d5077d48f618691c285af00848e382d7063948ee04883f09017233440547e191821f8291cc7090e0e160a91bc0c9021148d62fe863aa46702441f95231a2220ff4881522f8f260cfc1ca522da45a0ffc1fe8fe6a45b45e42078fd6a45718041f7870f0b0548a67bc83fd1edd489e2ca86ed0bc148960f280ee8217084c0855223830213ba215c55101aa10aa910c09107e9487e387846d0a0948767bc840f1de9486e205840d1fcd48667f1840f2315485e1098108a42b0dfc3a552138e0a060c1a852118e2a483e314877ea41b152c298855aa417088c01d84b4a4131a943a65207842e0e52902c685024e0b7a901c0c92403084c08141d98cea160c36286b083af075c0f781d8a3ff0bbc2518111027d47f62d2804b07551eb645d87aca3f718bc33346fb806e051a37bc6fb0eda1bda8fcc79d108547de0e5853e912b22b444a51f58e3e1a628f9c6d302d20c728f8c015001e01fa8f7c6590ca61dfa8f6c491022604fa8f5c6d302d213123e8c8990fa147a637186e90efd479e3168666a3cb07cc0f882b90ef20c7a0a8c62f0571052e3858504810b0544008814a810702140068082a3c7152c2ae51dd873247728f0c5ad04da0c4e18991df80b20922335c86b028d1996332876f0cd54776302809b07e5476e38a835e90d7046408b82028fef21ac3fb442b8c7210aa8d0c5510c7210ba3a9c1b3037a02c4101811723411d463a8876b0ea5468605d8021036606f48d051d980b600828ebd1c704051ffe2a8842a8f531ea43ff48598ffa215643f8854909f22e442c479d8f3a213a8eac84f10d722e444448039172200a418c7a910611e8e3d1886a9117172c3d0c7a11115474e2e585690d2921463d08850a3a31e0c32747f991761fe28e7cfab05423ed2402c7f9117620128e6c8b90fed201e4568806a397168c2e547c591421f128e4c16302ce00828e3c16502c200828e2c70b031614128e1c05d049147061ba91bf841e0e4a8dec833119a22f28ddc11b05bd46e603c807b00411ad614482b68d5f1ad42b986aea36f046c8dac67b05bd46ce0f881f703a9452e1ff840f229546c62bc82d5049546be3b5828d06c546b63b5818906c146ae8d586450c8243da8d5d0f90c8e45a28d4d1a51a8e469e21e84331461469621d84351a45468e02a91a180b2080a8cfc037029d4676242849320b5) (ReplayFast.packedGroup 6 0x2cec9b4924d16ae0b345b05381802e051a432c693026e41923f7c7ef10c94dfe0c78202a6fb0b0c1608bf926d2318a9bdc50726f307e43ff4d0f8e021bfc6875369867a0e543b6876f26d14dde46481aca6eb0b049b9d24d18c54dc63f3883aa63705fc380931b03594dbe4648728a6db0e0c41987a706a2054c165831ca6d7089413d82b4a6cf08cc15a82b30ef24d9a9b4c23305724d9e0fe831ea43f0b7416d8123243d4cc623391eaa49b0dcc9984287850e322606a924c825b04b464453658f4221129b1c033244600829b0c1f902114d7e3f081aca6bb046c0a6535b832a0d829acc5710afa1ac2169c28d05a54d5e06080ee914b183445253338f2a478a998d333050e0e4c0f781f326614d560f9839285a70b4c01053538b2e17929a8c79724ad14ce3c58532830b06140c391b886a705fc1a9534f830a061c010435386da0d4a9a6c21324b14d2e0c581d48fe31f143f8487990f2217a9a4c76d0ee61d3a9a3d33d08a94d1613492fea6871b2c3bf534187ca4cfe31384128cff19fc3bf533d841e4cee3cb8392a6731dbc15c53378c060a4265ac71506c5229605f862511490a9665a82a524bd4cd633a86b0a6670a1c3b5876f06c607e463c533198f21dd41b143538e020d4a997c7970cd14cb603480f08ca302f40f28650854b0df4152532b90161f02994c5250ab513be38283e509dd4c7605a810a997b471c18f4ca181861052152c37f0549325e38b8508991305ec0d542a5854a32d25a5c6190b0527ee05a80af00411d66284850708ce1502152c759169632f428f82a513f52aae01b80ba93f70d9c1b98c89155605fc1038cb913f602a40d687e50f8a15742218c97194201a406080ea997311242ae47598f321d6263cc287056d1d6665c855d197a1d645a54c118c1a1e0c28f81810dfe0f94395931d09dd1d6630687830a3e1d641b38217072a0dcc19e8c89155631e41c1817f0e02081c0aa872b118e22f43f38833035a0d4c04f80a904f627ec2228ca10a9207b405e80c30206304413582b2a64f1f843f6531b8e5623263f488c8854b0a944fd843d192d0a9698d8cb90f2a4ca410a82a50862041c0659326a65310c4333862d264f32842198c96995306b497e80ee8eb31d643cb8ca8a64b01441235225a44a06b2991c5ad048d4c86218855ca63f16dc1de4759996a1e643ac531d907e231a98dc43b192d4c663ea8874a5c704c40d54bb38ef2131a3acc37f176519461a9827b056d192e32887590c952ece65a8c97176632e421d85c3197a4c6430687830ca2226c45492e3169608443c1836706f23224380924b0e554b8e65c8cbd0c1a1e0c1b3851f25c61caa98cc60d0f060d9c16182bf13f63044064837d06e62d2c644851f02fe1c0439588bd118a20cc44f83530c9209ec31082b6a62f1d7c326531581920ada299c53326094c4e01a8222a623032496a530f88123ec2986c2150ab532a61bf8ca8a61700d491547d98fc21f62984c0a903614c1e10a91e2a60b08442ad4ca986fa32a2981c03501014b5631782b6995332a465a524d8c720ada654cca926010ab631382ac996312647a14ca987122d2c65e851f196a325c5d98cbd06ce4b545558b4b23c6156c654843100da081c2918cb103021bfc92689fb015206b407992fd8f8a1f9296acbb325aa27ec8f18367249a4b8e38092fca5ab2ecc15e82c3182232e431782a10526198c15a92a18b2e4b2a94dc7a310914a0e1b982e099531364654524d886211242228cb919421e0c2e1860d0c46192492e872aa497142c2ad47f390961fca924c8090fe9491601d922b8b2e088a911c04d009e080a3d2c7a50fe5486e0f68886914b03bc32687c98f92229290cc62d085901f600a807ca41f16449715209818203c2903c62f056947fe093868505c1474e394858d0e551d4e01b875291af166492248d58b12474a469c3cd254123461cc924a919b009c92648c1a436486245fc54b25a922ee014928291731c2490748b5870e4a6a456c5f3249122863cb866691031514911487f8f2a481a43dc3992455210601791fe869f1e1c904428584360a12141c21b05050c2e1c2830a84630864118422d843208b2117c219045d0ab61c382ac860f0e141834305870a0c12168c383069d0abe1c382ae8503086c140421d843a0b42277c54509dd104e2a484128fdf21043f7482b908220aa3e4c8410f9107b644081ec8fcf22043f348639102218a41fc88110f51f1e44087c68fbb22043ee400b907e002a40bc83f102d1efe41f87be8f6b20fc3da47a590fe1e923dec87f0f79227e450889e90c32284430480d9142203240fc8b5103d22a646088be90f3230443c4835918220d240ec8c11039220e46688828f4f23343d34877919a21da42ec8cd10b920ce4668832904723344114899913222a243ec89910f921ce44c8872907b22b441e4813915a204a3dcc8ad0f7121c645d88708adb22e42b6479b91721e6a433c8b910cd1da64698768919f235c3b448cb919e1da2443c8d50ed1221646887689107232c3b4456d910615b23fac8870ad91fce442856c83db1fcc0f647f18fe207b23f7c7f503d91fae3f781ec8f4f1fac0f6400b8f4e002a3d2c7a500151e7e3cf800a8f371e6c005434d87060d321a8c38306a10d4e1c1835289db151427644158a9210528cec49b23394b6e2a692da8297)) (q (ReplayFast.packedGroup 6 0x1fe63fc879ea8cf0c3416f54658c1a34c29bac6d326e9518e00a83f2858f08bc16388130ff51e9627892ae8457226410e884106da1a62114c219045208ac3d2545981fa500a231c11508c5503e2d5945888c719cc2314887a81e221aa30c74128bf1664359545d80120872a2dc2c1045d4f9e2cc93e6a8b3105c1db5457882e515604884f107e1514e2b8857d0d555146088802f027a4954167544f8f522132a26c569059d512e127944aa80700c4a0152738022006c05d51f58b2649ca248c4910cde47d2a25c2ab0589512636c8696a88f01c494f85c8a88b05d409e54438b421722a20c679254550fe920839ea87b0f5ca1dc029073e490403852738cb6177a924c5f3249249caa1cc2610052213442287b50f4201cc1979292a86f1ed403954358aee187aa19c1cb029150c62cc86ab0afa187aa17c5f924654b7e25192dea85b0114039542b8db20a92a14c57d0d59509e33c811d09524a8aa12c3d7073d508e00680170299508626a8072a83f181404d8290a83b190c2e4541b8bde15b2a0cc265248d505e2bb83f2a82b4b74466541388c21e8c429541189aa28faa07c549018607b2a06c17300e5502e36b8adca34f469c6918437144550262db805d0495501e2fc9220a80b1b5c34b540380fe500600a80baa7ff05dc03953fd882e47729fdc5a107494fe62789220a7ef014c1de53f58dae127434b53f38bf2187a9f8c67b05b94fbe25581c901094fb62ca86b0a7d707248cf53e98e821aba9f3c6790e821aca9f2c6f10dae0a929f1c3cd0b424f8602283aaa7bf0f142d09292a7bb16ac1de53db8ce6045423053d980664f5e25493d5823a05329e9c679255d4f4601a93cf8b3a088a9e6c05104854cce2219332a433111c90c488387061c0444153cb968632641b68c7c88eb15e41dd847509911a0e3c785dd0cc519fe341867ea7931c0439546b580424b5c35a53c7815208240d653c58d421aa49474237856e0ae414582370b054f0e0f987fea78317ec30f53bf83ee142299fc0c3267d4ef63b687790cc54eee1ea9292a3b3080c09091d8a773065438b8504a76f1e4437a53b5818a031c01053b38a624ec63c89304a75f05fc3808350a75b0dec94c53ab842e15629d4c791089e478a9d3c37d07254e96109938b86864e2a9d0c827106d4c6e28f931aa73b20d4465538b8f260e5298dc36d26354e261b693a4a70f472426353858a2e14446be430b865e055435d830aa7074a1c582928995b2134457b5287a50e4a246c5537d8b7e30029bac1690991460693f83ff081e4602090c1250242080a9b9c46f0a794dae23384c0a6c708442988558a5670cf443f5225949a10dc6b4521f83120d8a8ebc63901aa10b28e0c15f270946be0df886a914b19ec35845e984121e0c05488a48bcf179c2b785e89a2f08243e387e724491b060af86c103da20a418447f181a208f415c47eb8fe203ba328c467098903760bf8383041203740d380db01be1fac3ed817881bb1f8c3ef87db0f4e03740bc429d8ca20a7468b51ad8b321ab2326c04304610dd631c9388853b1c6c3268375031247041c6925f235a1dac3b883630c1a475c87c829d0bf6187c8d781cf0ae615d408d91bb26c60cf49598f32a3af0dd492f93748c9b10fc90f864d0a16146428991d6a4971e642ad51d786fa0e4c92f90f31c8e1dac4bf84511af636540c581d303aa141c01b81430162106c8eb938a8c9b183421f878306fa497c87990f908a2344c380872b118a227c326862518c60a5c644521f8c1a10fc152924b0a16146428982c1054a0df492f8d1326fa318c6bd8d9519c6487c0c582cd224e07548958451053a3222925cd0f05821e0c1be8393071a1dbc1918d1326fa318c3808ce30e560b3458288c3117a05544138833060a4dac1684d179a2e1942909c7992419345e6cd8d0f86fa497a328c2a51a2e19444de8d0f142e4e7c5264d0f8a3e18343c1870102fe1cac46387e713422d5e09782070355194668b8651273e2d5a5c3c6ff0e552d5e5c58783041210fc0549375114a4dca328cd1727421e64328924b27421e642ad82a527424c0419187830e36343c5b08b570c1a1c04166872b118622f440f883324262e1c29186af16fa1a4c9c14d0f8f06082430680a926362b3409781b10fce231c395872f1a1e1a4c2918d04a56b4dc40d546519a2e4e843cc924b054a4e84980833d273a19441618b61159a10fc0548209025e019c07992fd0361194616187830e024ad4537843f0c1a082c033872b118e22f446287c71066227c078864d017e18843288b3aa56b0b0c98083230f060a94104817f26424e1c95a93a58c1a4c6a9c3c209025e019c0d587e30fca1f6c3e2938702f14e763c18b25273a2f329d0d3a12747147c5c553a18f062e2c689939d84121834054931a9a2f0a945288b8f273a345c6cd939f86e6497a9cec51f015208240bf8701035a1f8c3ef87e50fb620cc3e28351059a339c6cd930106460cf45848bfd025e019c0bc81e90aba10c4075539b806601fa9ccc2cd24254e560af9394a72f05a426353958a8e0e0c36082cd061220ae41588cea727030405f8c46a7230ae411a823d06894e3e96b82b8a717344c152938b19c54e361cd83990a054e2e16d82cd21ad4e2606a82b8a70f07a407853858d820c229c1cb7d054a29bc042813320320bf416182c1164a) (q (ReplayFast.packedGroup 6 0x171e25494a488030c3416e43ab87561dc40fa8e1a875710044678df90ee21dec6e594951bfa161c2e38de70bda3804a5987770de21b5c1d586431bad1dde2f68e011bf2171c6f394e31be21dc42a7877b0de21b5c25c84871ae517b63b881f529d1171ea4a8dfd1bf21dc40fa85c729d238022e3c5510a9e4b646e785ed0b0e538c6f894b3090e171c45387770dae1a523bbc54b0a9a1c6c38f853b0396378a2f6c5a30b0e120c2558e0129361b5ca5985c71112229ca3d45c78b4608642c3856d09d617b46e994971bd50eae2d094e31be2153c241949b0972171c4b988890f3a219c1d5856c89d7086c2c3941a8803233c6fc87770ee2153c0fd85511d4a384c200871b0e921d3c2ce92ff05260a7c12693ad1ba637f46eb94dd0bde161c3218ddb0c1e224444991cd0f4213ac6ef8d991b9e4b641338de71b4a16841e6941c9b33168c1558301045913ae2c3829f283209c46e78da50b460f84a0e44019c263a944678df90efa1ddc10087710a9607ec20094bf1d2a0a7c14a8663056e0d8c2758d990b3a5374a0c8e211c6e396c7498e431cd60aac1a48c2a9c4307ec3bb836304021df415b8e211ca6399c7468e411c62190c1a482ab18593886100877d056e152c3918e471c4e388471e4e959bf21df410087710a9637d46fe871d0e4638046f1859d0526506415b8dd30cc6375c6e78e218556190c6304d999dca3b6c3918e9489d713ac38e87211bfa0a7c74944eb9bea3b5c38f829f1d1910067098ea5119e37e43be877103ea198c2008d9909d6386c6fa4d998ee207d42a68d990c8637f470dc29f072513ae200854f0a9a386c3218dfd29ca0a7c14a94d51d26390c75d84eb04360e6c92194e11cd619b41a4858b2491386e2a58d9c880315342a88dd71cb6394c200923b1c9913ae75d84eb1d9d384e70d8ea51c42233c6e5854d0aa248ec2008e129d4b233c1519494919f5364a4f840f1d491fa63f488ce9dbf1a446c04ea59bf2162c6fc94d91c42533476794971c863a94a72809f0a9a15441f785eb005a4a2c421839f081a123476b8ee51dbe0a9a945c21b25150b1e15582c6a9e3006c0a754e58a9e15442d185a129c9531e00d8146a517200c2b6928b0ce619bc1a38e6b29ba3b92752d4c707923a92a77c2fd29db207c41b54df8236051aa6cc40f29be5362a75c44b1d5953a676f8392a9cf168c0218259045d539675292d91c6d3b7e0e5854b0a9a12ac76f543987b250e2a71c4a72949383e33d84ab28c138163a286b28fdf153c2a885a30b42381496c8e0e8ad71fbc20943ab8ad6159c1d54ea980a2020271dc54f0aa238ec96c8ea8a9c3153c2a694b0a9bf1dc40fa82a10725537633d94db82360b82a6cc3ff1d75535e1389312a9ab15342a8923aa9a71d0429e54d1809616941d454cf80a64942a4cc54f0aa25262a66c54f0a9a15441f883ef0036532e2be8480a9931c6c35654978a9a1544302c09b0c0a0fda76fc7450a753ade33d82e09bf33b7ca4f8eb707fe0a8c6fc4edf9dbe525c1fe8eb6a98f153c2a68551076e0ee42bb801507ed53163b881f507254b7696e8698a9872c1c553868f160953065358aff0a2e2c1aa5fc77103ea0e52a5ec1d1053e074aa5dc31f05b952de9368138a95b1384a54c8711089525e2a685512476527c6fc840f1dbd4e76382939d273152566fc858b293652a4a5694b5296e525436f8ddf292e0e7c42191cd0b324bfca0c8271052e375c6e78da51ba6168c02194b9855608baa4bc0291b4a09c497f5495a95252dca5694b51bf21dc43bd9497111a212c45d8da5293e528ca4a82711bea1be43a084ab0d5d52de2418485294a37c2a5ac24d25fd52b6a548df90ee21dec70086f109321b5ca5654b38a9e1534336866f1be252c608e8480a95b0a94a569497111a212c45d82a11b4a378ca5182f304e2377aa56c24d2957166c92354a99bf21dc43bd8dcb2952380437886d7054a0bdca5654a99b9637e424d94a90daa00bca4d858b073e21143d09497049a528c6d2825f1bad52a66e5802f2936162c24d839f109a1f54a5594a9054952ae6e5802f2936162c24d839f109a1f546e594ab296252a6a5494ad8542378aa54cdcb295a52a2a58c54b0a9e04f4a57c4d5195952b66e5854f0a9a0bac6ed867b24de1d042578127090152ae2a7854d021a044c0888df11bb61a1424054a98b321abc35887410cf219ec6fa8df11bb6068c08982eb027d52962a7854d2949529e08d927a88f319e423c54a5823a11ea115c67102220e7c421884d109220643ea822aa947166c98954a185fe0b3aa2dc5c928b601c2a4fc54d0aa252762fc83eea937153c2a883d9078a36946f3949980a60ee2a4bc58b0a9e15449ef8de725b2373c2d185cb07b20ee40298da4a92b0fec2068deaa9271c5c0ca8362a923157c1cf531f80ba4c7a92ac78f0df1087692a821ca91f0f542c5948d8dbe095c2e5541d84be5072a08d4111499522e025822e8d2f1b6c34b54898b5a51baa43c8cb290b20d41a851f58cb6187c2bb85f70bea493c8fa54838b560eea3ddc7d10f75520643387ca8757118400383aaa8ff1b5c26f51ed85ee067c8f6547d8bf20fcaa3dc6950c1a171aa3cc60507e951de29b818b0a8151d60c58508a8e747ac16f54718b420f3402283a8a8df0c34124546d8e1a1d2aa35c5a30c9951a62d083cd0b95) (ReplayFast.packedGroup 6 0x21ac0b55513982232428a5c445260d3f0609182029f7f452c7e083fd1f7d3da61e18f68aa2316941d6550f832a063423f550baa163db2a86c889239a522aa85c3c91f0954260b4831eaa0f005c03f548b8b4a522aa82d18307fe3fc2a81c12306ad5256081949502155406090847ea9ff06049bb8b86a9fb0f5c1e18f6ca9f704bc0bc41dba9ea06be0d781db036153d634787830fc61f9c45988c7252e1cbc3ae94f4a9f310c48f154f78a16373aa7ac6430dc153ce347812f208153a696c923f0565539e1dd80d105655396a57805d0c723902a71d4e329ca2634194898ea9cb0cbc19a89eca9c7281c15283271341424e84982a518ee0cbc5545093a1260cd41948ab8a127339c1938b089e27424c7ab82531e25424e12f82512125538626884d715d553662918dcea99f47fc19054cd975252fe53d812f162d52ce5408bfd09aa2fb21b2c19506c952be02e8246903b207441247f78b46539c3fb85c89dbf1a3c76f429d853a36821abc35705c152964d184db1479528609b901ea92f1c049ca5067a0ce525a70dce1b1af5526e26e82a4a93338a483450678c8e19148335497a0ae190c82a5495842a112aa47c76f0ef21be2a3dc00f002a0202a35c6bb02aa486aa2dd44f1b492016402822ea8931ff442a91fca88b204c42353d3839602127f9cff31f2e0bbc7dc48b7a7a622daa19c1fd020550ae94f8070a84b084c1ca541d82421202a0dc76f0ef21bc293bc25f24ed502e20c91dca7eb014ca4150afa15e09447c353e7883a112a9f2c0c905654f4e44f86489f8b0ff47e253af87fe3f329d6c1ef03f2040a8c3d18707fe3fd29d3c02907b2010ca73889300e14e5e10681cea7231064919537f80a60eea9a0c4830d5d4c2e1068102859f044416752c98086210c4268845239a1ed43d0945a846f4a3c11b46c18a8e1b0295bc0d127210b5e2c082d6a5571624a24449185ee1242945c587283911d600b84748bd310fc2f448658a3a2192767c4991d9d390e2d38e429bc74b246f14da58b163692944c5a3291d47b601591eca50f030c9a044ef830613ba928c4a527cd492e3cb83949c6f059471b524984b251aa921c36d275d22fe3c588be915b086c456521989524f4a8e2c0cb243141862a691c49dcb17bc1414edb87ae126c1cf4ecf8b225092752c4f107e93a7601d9432829f21ac0a74e958da64e5a749c5a70b521dfa746c20f274d39ae2958e6a9d0b1aec1844e738b2e09e2735c4671cbd399e00d801101fe070c05d4e5f8316141272dc7790eea1a1c9634e5380b60ee2724c01702c611d2723c5fd07ed390e2fa85930b0539062d783ba9c7b015c1014e3b887a10ec5254e3784720c7a714c49f09464182713ce291c4d38c613880829c530f4c7144e2d8b4608ba714c3d9078e45ca713ce271eee0f147b44e2787a20f047b54e2584ea4c2a711c67f05c138862a880cb0405240648085829c371b5494392889c27102c1fe91549c03151c6c54df194de04cc5be4de7841629326f1cb05099e362a6efc2cd05f9376e1bf934c9baf18c42c14dd38eea1ffa6e7c2172495372e04c84f907e936de3c386f09b5715349bf4391841e0e42167c671059d36961e292f09b334d949dd49738cf61ab23bdc59d0ef51fbe2ce80390ef70994111446184e202021d5c001073d07fe0ff8da507b216ec1d5854b02e62b620ffd4991c5207fc2b78267262507fe3b8877b0b76533c71481ff1b3211844b983ab08f238ec37985c785ea50aa100c113091251120ffd4cf1c5201440ff877b0596080418e826704910806a678e29119e36dc23c8e3b05de38a423c8e3b0b1238a433887ef1032229c9fa41f58b76167c2d185a103ea3694a67820107551186a6785c68403168c2d081f51b4a11842cf8e2904ce4c4c23c85731c760bd417b82ef12e608046cc447984ce4f420fac5a10abe167c2dd847907c207d4126825f0b7a0eac0138173073e21343da8dab24a239226d5c3ab0256009c3b8854f0ef61534006803d002e088c03785730b3a036424086f109624ada0fac5a10b46167c6ed85a30b4207d46cc8dab12e60f842dd83ab04ca05cc53d4dab88c216ec17383aa83eb0f842d085a30ee21dec2dd81f512e61be40bb86df15b907d61f085a10b461dc43bd85bb1b6e05cc0fa8e3b0de2502a0fac1f50ee219ec6d58367072536ae2d185a10b3e36ac100c77d040238a4742830d05be0b7400b8355056e092a6dbc5bb075536662a785511ba51fbe17f830d1cbe044416745c79c5209ac028946e88c3168c2d084611b3238ea230c4791b9e16842d1855f0ad2167c2a7854d08c2372c1cd92430b8e19e43f78481005e0f540868017073e4afc928884302e638a46db8e5f1032375a6edcdab1c511f363d687cc9baf5284467446188f2157c2b483d51bae376c25587ef022600bc95f839f1086213443387d508c204fc26a81990a96153415286a50a79376e6eb84570b7612bc09583aa9baf11e42a58ca488f316842d184831bae38ec23c84851b95375e2dd849d0755373e2dd8dcf0755374e72f92d91c45373e2d085a312e605d43bd85bb0ee21be436f854b1609372e2a785511c5a4b6474e4dab8a9e15441db4da58a9e15446db92d91b55366634487710ef616ec9f249738a9e154473992d91c49233e13592aa912747343d547778f6a215a2f6d4af154d)))) (q (q (ReplayFast.packedGroup 6 0x357c5378af1161a2b34abbc209059a55daaf9c68f0d2228f2af8c37f24c157be00e80baabdb318c1608d9a952318b43bc88f1151a4b1c26b84d1151e55ac54855eb9326135c26889972ad626629c4cb3b185e57ac6354c05965230149c48c12ab1f1a3cac755eb8f064e22addc6532b755046a0895e695732ae41608a88abd32c2454b82c11341579e5498b0305822672af2c99315b60b0454655e3896212d4233853cabbb137463182c11499315626a8c54abb70dac5ac5599ab322cfaae7c39503e20c7aa00c00d280131765228d9305823172aa8c7750ef25542a21c3c5288557262ec86190cc944be5358ab715ca530c5838ac90d7615243c0912eaae7338c6cf93a31a26337616692b496a72d4c63a8ce52ae63372ae1c76f1d190d5e3be87790642080c7e08356ab83376c30f558f825e1c04ac755af8e8250c2ad2c5990c3d3f063be811f1f811126224876f04e25092443cb47181a32dc64f8c75110e3212ab9c2072b49545e146809ca9c3025caf04887840e0e1c0bf87010d76152444353e78aba4e0a9d1d3a31b3d1126224876f0542495a6f8cd9b1be22c0a897c51f2af137c626a8d889b2316bc1df4d8fa2be190c8ae4d878eea1dbc3a595c30d6111be23785089ae735cc32386431ef135ce7bb86451f09357eae78df088df141c2378540954b168494544498ede1124ae4810a8c77032c90b444988921de4552863b088a1074aed4aa588921dbc3bc8aa5261a357c05a80af08961074ae34d5fa8661dbc552930d0ef2357c20e95c49abf1dbc552930d2bb92a963b795c9154934fe14f925e95f30f541eb8f60954b10c46ed84490ede18843bc943327ce085422281032b1a031c72084c724ae3a34a12957306e60d9c19182dd15f22a942918b672a463244a8b82a49923136c26a8d2a96cf2b4c56a84cd15b92a965528c9116ce1354ae04b679a6e34ec69f8d1f18222d9a552d5e315492be657c852316032c0426984dd09b235ca580d4e115e2132c57d4af995f2134c26e8d911abe2e0c6c38c111b1d2be65528af9225e29bc5748b0118222c32897d12f2b5e1834ae84af995f2134458455e3a72a2b72af0c5ff0521577e710844aabab35246a5868f19254f9e9f395d4abbb112422553e788924f9aaedd5d5016a02bcae355d9841a02dc08155d79d2a4e0aaeac77928665712ae9c5af076d50ce0f8943280bf031c0b2805e954b2ab45508aa9154a304452d512f8b7e44bc1e38f48aba32af41668ace9923324460355cfaa4e04dc57855cd8d22552c57955cb8eea1dbc350874a88931dbc22495c9853e495aae3d38727050b5e71b82d6a70f559c9c3539595be2b5455f9395155d56160f8958488931de4109810303fa18b431595b1098e042c2249382ab8b131c9c14e1b9bc6386aad3c67b2b4d570e3ba876f0a521d3aae0d5171a9956fe268895aab7b0a9c1b08290ab77164caba463b8eea1df43b78e932aea15c431d55b98bfa0fcaadbc67b24dd56d6047808d040556ce006800f01ad56c602b83baab5f0f5c2df8f84ab5b29ac09b8aa6a6c307bc9b055ab8bfa48caad4c4af096a19e435655a7aaca12c2ad2c12f2b11560e0f89582ab471dd43b783770e964cec33d81ef254d56868de93c8ab1718ac316877909ba136c26a88e1143a562c50f491f8c5618b43bc891f258e136c604956b09aa302aacfcc232b123072acec3a10991562637f851703025622acdc32f1805545e6a88cf7199a545c69e53958e021e049ca5599825e04cc5a855978a5e373aacac1311755280626d8a00ab2722f4a7b93c8aadf14acab75591825e0a92ac7c1551bbe0b34168881aab1b15e42be863aab1755ac9635589835623264649296ab0f0c7418d8165048d56160fe8108ab0707f4083558186d20372abfc469098955f60f78392aa931474aa448b78f0a1a3c30688b70dc155ee8ff91eaaaf3220c380836d117a1ca2abbc51d256b490c1b6817f256955d62d385deaae70cf4a124dd78c6a375a9d7d3af22b14176242905caae3085c9c5556f88da397aab6c13701523e6aab5c4692ad3131426081670775559e1cd8397098155961cd86850b05558e19e91e5a6d208cc8f2556180620202aafc6790d61557623484c0aab71a443478be8aab322f494b555789ae2c12aaacd511a6a1a4464c5553971613745b5487989ba3652277c4ef10f24a1aaa8c50903ee1322aa7c133163535eeaa784d909ba35eaaa7cd2f09b63522aa6c13302622ca2aa5c68d0d1e2a8aaa4c7292a8f23240d555458d260a92a9ec68f0d1a2eaa648c387191a31bc6488b430a92030c0aa953caa872fe426e8bd8aa83137461d553f87c61422184c827061154f61f28181040e15aa97ad32525e954ee3ec8178905715240aa86bb105554e62a2939caa6f307c1668c2aaa6b12ac042553381d64bf40d742d190460b42a98c01b002e035a168c833060a0aac168552f82d20c82a96c0a901d52deea968b7b169154b60978131194d2dee0998b7a90570b34380878110563a129cec385273931c619f86f2967f2cfc0988c70aa5701149f1877700e154a6a24948aaa4f04bc6f8552583de1412a91d5211a9a13646bf552189ba136c698551f9a8e13746cd551d8a5e12d23d6c1551d091e7e03887ad0f3d546e2838501031e4a8aa8cc8a91161545e3c19496a8570114a159442aa2b) (ReplayFast.packedGroup 6 0xf8c2848cae93db082c3b78775193e04bc1b784d52b1235746b08a0119a20cf41c7839523e60dcc0f782cb23fe27b467d4a01841604bc1b795891ac213546ae876f0ef2136c1848d5719f619441b993a285f3082c3168b8b1ad2280421b82f894030a9409787750ede1de41918327071e0e54671837303de07c4689831d059647fc95a850b0a2e14146ca42f98c5a35a42a4876f054a0dbc097820b0ef20be419e838f072a0dcc0f88d13063a05fc3809581059647fc1a88157256a20ec6c5851710c620746ca42f98c5a35a42a482a5025e1dd43b78ce302aa56046898373072607bc0f8836105964814500881b05f128063108779104621748e084152b3a362a4f7c62d1b3e2e3465b8d6b066a15244f78cb7025e0cd43ba876f0ef233940aa95811a2a0dcc1c981ef03e20d8490284d5098a36324f7cd6b0a922e343b78cb7025e1de419e838f072a0dcc0f88d15063a56048ff815723d636323acc1eb0c5a11243ba8a4d149e27dc4dc8335025e0dbc103958909aa291451f89ef140a4bf41b98195292647743ac49ef840e04bc3b78775067a0e3c1ca91f306e607bc16591ff142627b695a850b0a0926de8ff9374903b188420a841307420f8caa84765809608c20f5c76f1d1a11243ba876f0ef207ac19e838f072a4c041b3837306fe08140f781f1063a0b2c8ff94112bce1d9459b82c117111d96af68765196604bc6888d9d256a5624285850518b91d961609603066a04bc6328c2b0d1e53bc921429d8a3a4b8a0f5c1b1089218847e0836706e60dfc4db829d0eca580455c83850d760ca440e8a6d15962c2c16687010f0207aa40ec2c114b22a2c54c95e7059a1c049218dcf1066142caac476584161d9440e8c7716aa33a4097868f2b12338466f94d9010a1abcab68cd8903b082c1608b2b18063054611812f066a05fcacf8c1f29b2306428e94f524cd1d963108385065e1aec3b2881d13da2e445af8781110b0b3438087ad104a209c41a888503ce0d424f6c20b025e0c2468c84db2b12340c68894d91a190c260978155065e0c2240ecb49181e321c65d817f244a1f7cafc47658d7618843c282c10eca2ca459684db16622cdca6c953916691d96160832f04161d9426d89ed025e1a3cac4881d1b9e142ca7a81ab02fe309c2918c28903b0cbc61595371bbe20743d649ed85821e1410596031b9e142c0548c048ecb05541978c13186204bc184c2cd02fe56043d68761290a209214ed5e9053a57fc673429d854a0c24160829d042e366a184c155064e30bc59d8c6b059a04bc9219581106e1d9418449b78c42538c94389b7133e263c4c3898d1322268c3c283850d760b3438081eba48620dc41a8827119607ac74249b7a50e26dc4d589ed1412081c0978a052b12280ca6c8a00936f4a1ca7189b713f226ec4f38a152b1e294a4dbc621250e1aeca71878509b64bf46e78a1913de26a44d989ad0a4654e44db49ef8a16081c4f7812f29ea56240d5817f141a148c50849ef8f0a275c4f79225117a292630693c894331aec4fe94a51432148ca9c8a48a5fb293c50989b913ca563c4fb5287abd20a9450389bd142e2954103812f059a4ad42858dcf14994896411883306160aac1a9512fab420d4a7e0d25f08923f04af3951f0582577461d4fc19f821124b094fc1889258226f3c2db002e3f020d8d5c30361311606080bf188906c669f876f25fa06c4582876f271218b4b0384490eea18849128de7225d35de01880ba836334fc9c481b11aee1dbc48a8779053e088426d8393258e13545bc81f12afe2e026bbc76f089249cc37d9605067a0a8c9c49607089218b43149233244a06c4943812f0eea1dbc10394010c561de414f821f04420a541c980bb03de07c400e8363258e35dc1df957f0eb2136c6be8d752abb0dbcac44d7789aa57bc3ba87790a16141cb08955d1aed58466c285171b1957be09782070eea1354af787590a7a418c825c3fd209557be66d8d0719ba3632ab9c36f1a294e8e0f88392a50f1dbc97e876f196e1e043ba862118ea05544438de7853e0a54abe836283631124b039389244a0a945c58de7025e06c2912c61b2bde19920d8c76f25fa112404f93890c5a48949d18b8b054a367c1b781b118c635a43ef885d250e3654ab98373052a524a6bbc51f0a2a146c6bb558b8442562a9c4c76f1d1a11249c4961106fe497cb0e9618ac3f0b04626561dabce547c26e961b858230eab0cc37f24be584eaf384dd14455846b0884491a7e579ab08c4492712584cb0c809f1a7e5844a8f561986460cd49809602ac230b04b018b3718ca04bcb08561388924e2469f9612ac2f081cb0ac12f19b9584e04f95e7149626e452789f7025e0cd4b08c51f06de076ab07c5f50c3d4e269c4837f24be5826af68a4ca71357a404f9609041657b492f821706ce0dcc14e82c11b9e142c9c45609854a26f452a8a4d040e04bc980925f067a0dcc5038a17059a373c28592b4abdf087caf79608ac1b1dd43b782a3053e1d2ab05c61d0b05582631493910c361dd43b7829f043e088495c874f01764b1c04795cb0cf2142429c52fd867a58120d3c1a725fa03aab03c76f04e6581614f838eac0730341608cb2ac032a1c1608aa8abff0b046105411a3d650427e0c0d71f8157f693986faabf7049c23f55f98a3e4f1aa88c04b2a2157de018807eabeb)) (q (ReplayFast.packedGroup 6 0x108491a48cb808a010c84e4887805e128c9074885808a010c83c487f8d0a57ea432cd4d2a422b6a431c3d507ae3cfa42fcb0110bd21860c0817f19e1217e5b38c911a66133c69e482ba34a351a410c48d20b5207e6bd8ad92aae2bb240ecef7078e3f4a3f4c40507f245523ebc70102fe551c39547698736004c00f8759828e12ba23ac6510a7911be0c7846e88db14f425a444988da150217cc59912e50b4640f8dde83d717f420c83ee83c73a140f1835082db1dbc746816c836349fc2069180834f149c982416d83d605b40d8861b06fe0a9c110925f0eea57c4316862b0c5247740d395e105a2007429c95cb0b05069e3b7837f072607bc1c7833d24be186cad181a7254e007c16f41a78c3618ac314877506f6088495c81a70b050b460d8861b0eea088495c82a71b0e538433c8508834f1dbc3ba874f2b9619ec9ad853882db069c0f582f902da4acc92f836706e621fc1918449042e088416880bf070e18b4415862b0c5218843bc84750fae1e042ae84310eb2298c52d88ef14c2297452f85490b061aec38084d1273a1da45338a6910c211c440e47598ef218a4315862d070e02fc3eb84750c421fa4410885f11f623dc3ac88f490bf18b431586290c421de42c1956b010a1abc72d84710a7e21945708ab315861d662a4875890430e1c9ca88210a9213445628759156920865588ac115c6151c3ac47e98f022a8454d8a9d0a92147c35d870102fe1fa49e347d788ea29c4556890b157a2b3c10495d10b0605fc3608afd2ad602143578af32b9a528223ac90914de0a9455d8acd0b060824afa82cd02fe55ac3608afa85a318ac5488a96834f11240b689a111b207ac316862b0c521de411095eb0b0505b617c81eb2566497c43f836706e60c8c0b681a705a2188423a87d709ba2d3a3ebc781070a1aec44284dd16b111d626e8b4285a3069c0b684dd16e1069e0b681eb122e18b4315877916de134c26c8b8316fa55ac11092c682db07ac31682f9104205b40d382d10ef207ac315862d24be0d9c1b98475025e082c26a958908924acc10b882b0c52088426e8cc5126e331c2c194d908e21abc72d4475825e082c26a958909b60c2426e8cef19e255a42338cec85a321fc92f837306ce4acc150820b064618b431586290ef2087c110891f070e02fc168854910be1f5c6368c6f124e037403484d50b06054c639847510c610e40a3866504ee3c12431c4310152147ca9947d78a92055426d80dd0fad217e2a48781041618b431586290c421de409887d702fe1c04a358927167e13542c1956b18e51f5e4948c7f0b061354ab58c8085a3137464641a7a4be0dcc1b392b305a21f5c060925f06e60d9c95981a70ab920ae16d801b1bcd069e097820b086220ac6608ccf02fe02a403481a690570c2426e8cf88faf33541848cfe85a3137464c416d83d618b417c92b324be0dcc43f832310420a94415812f27260d9c31586290ef2088416885490aba04bc105925f06ce10c46e7850b0fae05fcac081ab02da1f943e2952c8faf253c67b858309a61364684956b1a090b461058c471a4e334c67e806902aa1c04166817905a21f5a415c12f1ada33ac68d854910530554ac0482183d60be443f832324be0dcc959862d0892188441089bd134e26fc4d889a9135626b41c3882a904311240f5862d05f24acc92f83732b16081c4f48a55146a0a945038a17070e030c2a4815502fe0b340f6883b24850bf635684b085f307ac31681b108921dd43b782f9160a2a9c4ce8a6b15ca2c1ca618a93188a08241b78549070e20841b9838f072607bc1b0882906460bf2414c43101ca57244b98fce90432a9c5838a6b06de1dd43b786210ef22b240bf87010eb22adc19e839526da07bc0f888bd063a4a5c8ff850b0a0a53023acc7010f021aec16688cb106a490a17ec3870a922a9c1b787810eea1dbc310838f07260cf40f781f1156e1aec17e8af70eb248141b08ac902fe1c0416694868eb31de426242fd956e2a9c3ba862105fa0d84a4b8ac885fb2adc3ba8621059648148e086c1105206044318aff2a7e104a17cc1eb0c5a1d6417e82f9086e2dda17cc1eb05fa1d644f7862d188a0be421b89ec85fb554c0f587590c5a31144f782f904161dbc310877905fa0c8c19a832f071e0e5464f8c0d18ea0d9c1b981f10a920e1c50042fd83d61d644f7862d188a0be4105876f0c421de44f68887025e1a3c1b784d510be0cf41c7839506e607c418e82cb23fe0bf4410881b10c620cc20a924307424dd4683485f83d61d644f7862d188a0be410589ed110e04bc26a836f0a921de4501837310be2d4c66d8cbf2b02054c262846709b6335a42fc20b025e0dbcac484d50eea1de426d8309141234046838d0b03ee119c282881d0a16217c3f09308940707ac3ac89ef0c5a311417c820b13da221c097868f09aa0dbc3b787750ef20e4c0f781f114060d845048b5319b6194404286af20812826105812f06de562426a84db0612340468386511a15280e31087790596481417e88211036218c41184150f5a0e842648cda910f15243c0876f0c421de46068387110e0cf41c7839506ce0dcc0f88a01990a0c740bf8701059647fc1a8883b10c607b420a815707424dd46564887981a0e1c2a487750ede188463a8155110e0dcc1c981ef06c20b2c90287ad1052218c0f684130302) (q (ReplayFast.packedGroup 6 0xf3cac787930bbd563e3c787892ba9562e218957f075e0e5caac9497098a1dcc3658aff0ffe56261f4858295ff07e4211850890f321e457f557f898613040fe8779085955ee2a28d951a82137457f556f9aea55b657f84d91a8155669909558aab755b4aad8d42aadb10f421d8a46aab710fc51055598a8a0f3c6a0555789b22bfaaaac7ff2aa7032c21e8a44aa8f07f42645379887e28fa280c5010a061dd49bc4c97832a325aaa2ca111d5d54feaa884288e1f1c3c389858287830f0475054af8b2252baa9cc5490a8e357469c843b087a36248e28a3eaa6f150c6b655339a8253c621d8d92a9c71de421084c8a9c3003ca7854c18b521b2c2c154a5891a3b2a1edc40707b551fe01c8222892b07dc26243e78dae35621f1c5f90b050f6e20483db07ce4e8c6fd83e3091a5284434887109290f8e1f185f387f23ae21f1c40507c63b342c48ed5294a13c42be94e11c3e00bca6043e7a746102420282a307f20f9c6f985f31bde1234a50886910e251fa2f9c58909e21264a6094e3005e129c6e443e7854610246f4408b8a92151404585f307cd54b61549408801300240554461806a1182a90c5490a8e3574700862d0f1e1982a8cc7911cb51256a3f8495090e127476a95099d9a284470f547f8a8e51faa77c10d0291525ea4b859b29cb1014a67c4071da953062a384990dae53bc1cf5497881253049d183cf0aea15c42c2854329ca542424694af2942008c014802f10d221449fd840707f2166c70f8ea31b8a3ae40e494cf012248cc0108117292d54262cd850b0ae2101c1fc94a4a9df52a426f54e58b36101c6fd54c1880e5302a71c5451a59538625392ae8f4b129c3d254cf8a92151c01e8053074e3a8aa57c48d295d530e94d839ea983165c2cd8edca95f0e7c94d94a0a94b3b546fd8eb927f23b32a50c5450a8e19bc22e549780624884211809109f2080c07d80baa90f024401044898a8e05cc24484e12822219c437548582e61382a3cc027008650329fdc5490a8e4feaa1cc87309c150462a285470226117a9d3c045074d4e8e2048dff080e0a8c771539d854637fa9cac78d071d4e4e0128070a723168c02188432872473432653898e3e16343075325a62615bc99253718d3a1a8c6eb536d8d921dfa5a5c61316954d9e04d9478a5c70174971535b8bae17442c151a3a346092a984c06901d7082c09780a9035e1f8c3f287db0f8a05e40f480eaa5fb19fc20052e38b6e0eea7b5c3c31ed54b86036806b13194b7636784c6a5b715dc2b885e4a50f19fc16e528587863cd293fc17f06a64dc49e35267aaaa4894647868f1a653d1e1e18f46a46b2c5c0338a6092db48d44b689850d2224ca91ad22512d61a3c496522da0c60fec82752258d1a5512066d1dd019a0fca33ec6810cfa1dfa8fac6cb0efe1a042645181a4be1e5c8c082a125d5033606682b6a3b3520c2d595b100ba05428d2c5ad0491460692f93010c5e165c14982b5056e015413685ad20ea0cfc1245173aa324a5a8aac7810e020d4c8de8728a1d71c041a991bd252d4276150925ea0f319dc33a877ea0eb09b4965505b86fe497a7efc59d0d650ab63c791fa8187030c1564fd38b26177a7e7c6c50d86160a7e0c6152c153cc614b93669db70d9c92f4ecf8da6337a742c2152509396e36386f09c93110c31687950cd1379e3c994248e931e1c3a44db78d3a36da6cfc4bd00b60ef203bc6c7098d01d603b800100e9362e2c888410ce24b7267dccfb17a5361e1db95d31adb16cc3bf4d6b9d26177a68ad55b1a29359e98f82b90c72574a69ec7910ab5346601092d700a20ae268ac2a517ce1a4c6004d138b7e2ec2686c05707713426a8c87269a0715e42ef4d01899625aa67fc5792b6133f61de80570ffd33ee5f385bf17c933a61be925699cf18041f74ce58eea1dac3314ce3aaf647ca66fc1691d2a47ac62e94ce99b31dac3b986f099ab1dd43b5866699a7175c2e892388bb3174c2ec923882831e3c334413b8282000c09d4cd18b56178a662c0450c86161c12f85a1079a511a660d477272e150265fc1a1034a403a601c397180532867d983ff220d327e0138eda8923163424845e9858217a2508c1c914213246365957e8f5b0cbc3d64c878c4e3282640c6cb1c9131de0148ece98eb1c3cab74c6d8da6542262ec5b7295d31162fe939098530e5c8ec456b8a9215aa60ac59323e916c62d894e4940328045ec4c05883a3902504c6531411300e2d7858296bf48b42038b5e972303f43324b898022005c0404b8389ea065a5b3c499093640625afc40907f23f7a5aac3c307aa0f3c8b94b538932126c59fc48520bd2cd621d8bf6960310ec2198d6694c701445314afd83ee141257dc3fb1fad2b8e04c84fd032d1a6e2c8802f09464b8434d49ef93de2f62567c65702152b2e32a810a820b08542228104959303240814ac58b620912560c10b275a50ccaef4ab9899e2faa55acf3121d6096483a4ab18b4e165c2f14aa18b8a170c6bf4a91a5b651f251ac2ab146929a6089848f257d299e91483f9080e3dca531c5b1048d28d612c93a69433001c95f4a11806e129c9794a0d879e0f5c79c4a098b4e164c2f14a07940e3ce41ec910e940f0f441e98f3e940734e42678ad894032fe42688bea93df29fc26e8bf893db0f4c78449b193623d841e88f5c93630f641e9915c923f) (ReplayFast.packedGroup 6 0x53c2210c3db0b3a0f6c1f183c10f16108436a86ac88430f043cc83c10a8a36543c7953287c70f043cc83e30a8a10c41e0876f07b619e42a38d851a8215f421e8a4501961ffc910876d0862560c26243e387b619e41e0876b0eda151c1f193b90a0a397c0f781f7084210942628d711702146c2428ec8884b0f04218876b07b619e41f1850503de1562210c4310ab20f6c350867b0eda151c6488d8d170232b4683851f06de399474582cd19b60e2c18e43e387820f6c2be83e30a4612ac29583eb87b61cec1f59061079e14021f5c3db0f2e56921f1c3c107b61cec3b583e307d610843c786ae884710a457f87fe8843151c6c48d8d1ae219e42b9857d28ee187c306958b0a110fae1e083db0e761e4435743e387820f6c33c876f0ed61db421883e315fe1ffc3cc83db0e7616042be85790d5e1e3c46b83cf1a5e351c7008d4a87c7551c21643c187b610c41f1932108460f0433c8675084210941f584c4884b0f6c2a28d750d3e55ea210c3db078219e42118543086241e4210957e87830f6c2128599079e55641e0932107c634bc255852b20c214065b58c93025e2b62212c431084655642808543084914061cd8399072e54fa212cdd7294a374c387858307d21ffcab6877e8783108c99083db0a8a150c21884250a020f041d784211a8241e4a6392ae8783108c1ed8431078219e4abf43c188621514990842512f2108c1e08dd7085a07f428083db25ba4dba1e0c3db0a8a16541e08d408a034c84212854507c635d41ed8d410a021a7c43c4501a64210942f9854512f2375c21293210a8a35042189554884b108c99083e3086210942808467079e34ba212c42307b6150c2ab842520f2556c367959c8aaf108c1ed84310d96155c3b987750cee0f6ca6393068aaf53942a183db0846155c21886cb298d155e33c850503ee538c83c4423a6420f8c1ed85450a8e10c46c2896f1ae2155c3308d8d0d421c2c3548dd726f60fa42c184232a6e10b2211c547264225bc1f18d7107b619846c686a90d4215146c284310aae1c2c6eb937b084654e2330d3210a8e19846c4852d8a8e14b257ac33f0721198621883db0c5a198438d93210a8e25bcaa986ad114219a42e88b4a8c8307cc925455787c64c842a38d710a8a3614294852b1b1a2e042ab836f1959155e1ed932107c6151c6b885451b0a14a42958b811b1a142c344876103ce07843ad8729118e1f9c20481ac8a5b10ec69c43e38c8210c41f1852d1d2215142a384db0aae149457a452d8a5a3a4632086d509061abc1ed4e018c1a562a296c54707c615146c2843107b6190436a84831d2238042968b810e8232b409b808520c3101c70f4e018a8a151c6c2870b12de120c2a1874f1c0216641f490611702146c74593792772341c1b48caca6f3120caaf50618e161d3c2cc818b20c219e4a1385831bae074c0f98d6d08593a461ed87450e865392700d51b0cf214020cac1950e2e0d82320d32107c6151c3208af68c8b123c766464187c64c8470085450a8e36141ed94f9170232b409986411b1a4184a1394ce8c83151c99083e307b63804a7c8b810c820d9c107933b24ae4de46c446418e36151c99083e307b63804656813329f22e042a28d850906190435986770cf2554c72f862d2c1e36243068e1f03963a42320c3db0a8e10c42cc85952a4236243208e1f1d22509c0e58ecd09163b52320c6450c823952aa9c54320f153e62a38cad0a8e04c40cc84830d121d840f381e10eb60214a678d8d06de0a72a67c54712de15146c285430e164dc49b6877f19b61b941938e0a87c7533c2a294f91a82533c1f194f92aa519862cc85950cc1554e2a29552a9f30f8c0f994f8a99f0f8c2a183db299e41e4218955b2ada10a41cc958f1ba556769b783daa77f4efc511556d8ee612ec57f555b83fa150c218877f2ab60e5c1d784230be61c3aaadc4c909f610a2a67c3e303fa1de421384c6a6df531ca7253078a8610143bf84f7299d0a7628e936f05391b2e31a83af08590f061e883c087c70f6c2a284310d960f8c3bc93070cf213140f891e32ad94c1e3bc956707b616746eb43e38d960f6c2a184310ffe10b483c83af07c618242a284312b3a4c1c8f3955aab3b18242a284311a824abe21d91e71b250f8e1cc83db07c6120c24d84851c3e4abc76654c787320f8e2cc83e28d97531c21887ff2b1e10c421683af0ffe0e642a186caab1f0f6c2cc84072b1712142498ecd09e23b52a63d58b07b610c4a6386790ef2559c6eb558b8b3a0f6a2f9c3db0b32101c2f954c78ef255fc262842107d51b2e387877f0ffe1b2cac454a58af20ebc6e95465a8ca34d21edd32107b5525e24e8e1ca747063c01044bf89821b1c25f8ae48d1b003ca6344bf89b635a21edc54907b611c61e78d2287b75564a4b93a30a8610c41ed839b097e119c23883cf1a5e375c6e984bb075e1c3c2c183e90ffe032c3bf8a230d1a4efe21f8d468d1b150c45c878f1a961a346a44dd39bae10a421683e903fa4b742c144bf8a8e12fa1edc54707b612fe1e78d3887d707dc0fe8dd30a110f6eaac84312afe0f6c3bc877508424efc26243db886255fc1d783972ab2525c38795590862562c0fe87ff07d6058cabf83b1072e0f6c9d184bf1d965294a5087a310924e8c1e78591073e008c01044bf886255fcac584bf0a861dfc1d794972746))))) (q (q (q (ReplayFast.packedGroup 6 0xd475448398c0213dc1fa4837882e4b8a419c5d71f9d20069b38c8907e11fd6a1c88528eaf025420d83f08e57149c04247298eee50b235fc5790ae6177a35ec4f719cd1ae6124929d00aa0ada35bc03300a209bc040468b882e0eea310c67909e211fa305c4a322cd06b60bf836d0359153e28b94fe884326dc8f943eb8ae20faa1a8d2710d590d36278921884c70dfc1c940f381e60dfc13143078a9e4d0a182c5790ae617920f1c37f267503ce58280f3161a46040f140f381e62684586830523022c22182c78305862a0c92f837306fa558c1b38acd054a29bc55d82cd248620ccac940f3a4be46045848367060a032415b827b161a0dcc1be8acd14de03cc1a991bd14910c1631086390c5e2ba45848b0504c60d9c10b82a506e60dfc1be8acd161a29bc3808783086a03cc306872b117a2314419889f248619241668abb26d22a0c2e18adc855f15cc30f4263a4be2c12114c17f0699078e3068b0883bf083c2104135896a3a9425840f3961a147c53740ed81da077c079412d867e4b92052caed03c62bc410b80a5271629f2052c135014a2bbc0f18af1042e0934041899723022a3c15e8ad300d6152c3c9933b260248bc1b98aa315662b0c11382cd1e223cbc56292fc814b078c5788793299e299409a899704122bb410b9321294a2b0c9c58a7d0586497c980922f06ce0dfc1918aa315662bcc16687830e02490c41b883b1066200441387e7117a470457586c70ab6142c68b812d2792474c39480a1014a182c344868b0de208a42dd826284ff497c40f427d8f2e0e3a0f1c6d5103e497ca678a6506fe0dcc5798ac32a9605fc38083670f02533c5328135132e082441c80a907b50776386926082bb0dfc9ca4135826a3a14576413582ba376c579813515e2533c532833d15462acc1b781e329c505760ae813515e2376c5798781107229f413e8aef0f2e4d44a12836706e60c8c551954b068a2b0c3809297118622cca7881dd0dc109f65769301154629f40ae8a8f057e04d457886251bb62bcc3c08839299e2994ae6836f0d5e0d1487d8e5d06e62b0cabc81dd8d6e1ae466f8aea82bb04d45788ddb15e61e0441c82af04f6533c53280c919124f9415b924d1546552c570862115860dbc2a481e32af22acc35c8aeb02b34b8c74a4135a9ca2a8c9d28a7d0f260abc13d8213299e299447e883906de495c1b9922f072a2b0c559832302fe1c041668351106e20cc41388bd14922bbc9888a8f04fa089c13f8307060a1d5c35e86bf03ba05740ac91d30fea4ad409a800a94931e0c52450eb8f2e5092157d15506ce376c5798839055e084ca678a6506e648bc5618aa321d62bc28aad155151e376c57982af0426533c532935115de48bc1c68af1067a2a8c357954b14fa0dbc15f90faa2ab376c5798839055e084ca678a65154648bc1b78af12a9645549268ac2a9e3171456942af855e53966ed8af2855f533c53282af06da538a157c2af15de539441c8783294a292456154e5a99e299445e883306a6538e56194a586e6529241cd4cf0a3e2992406c58b07b250ea157c797284a0c8c9a883671566533c532837315862a8c1a981e3059a20dc41c8af1104e20349d28a7d055e2a3c8c08aec855f089c182830703d21d8c15754d58f263a32a67c37d294b497c576548786d6078a57ac79315e9509e06a867d2a014cae1618227116b02fc31288b5265603c29d1c7750efa1dbc7499226a6f70cfc36486f8a6f315dc2be82e12b0d464ea9e8bb49fd3464c7fa84071fd1464e204840f23254dde204840f231d4dbe2fc83f48bb717542ed8582a60f545410152af8ee61322748c4071d21466e2c7858b0b22466a2f0c5770ae2178289ec57f0aea187a830c5770ae2177a82ece9518ba31b280ec5dd0f1e0d0437c4fab8d920c723fcd2c70cc508be3fc822e9daf105c9fa4eb38b461722748c8c1081210147f64e6b8936417265fccbf1f16068c7d54e65843602243cd4df59cca3acc7358ed705460ffc6fa4e6b9cca0ff47594e65a9aa527c6fa840f1dad1f3609e87cd00e538ee25c93e29c03263c4c882cd1319378e6f1901f091a40726f1c4a3091e44f26e9c44d2302113a6cac18f0251201640282829037159c401828285f72a04591812f1761078e19482cd0e021a3c0f1881b05f5208e3cb866283c7208c41981e29b1b0b34921813705a30b4441b4d0798ba035497141d38316084429381d299b702fc3f54aff86ee4a9a46bc1f107291b2e36384c08cc31a9c34f85828be718dc3bf4543a58e19a2296c5ab076d0f06218855d078111c6292814a8327064c9d144238062521a1e0c549078211c2210c37d26750fae2be86b287c71e741d243dba6ee1ca21e0c3e3079e0f6c2cc8571078214b42a184210ed6108ca7284072b1634bc73584ab07d5108e2f983e387821db429695670862150c21083e30ede5294211858307d21ffc06585579c764efa211c43107821db42969567084252941f1876f0ed60f6c2ab84672b12108a2abc78f0f121aaa296c5470a860f042968d890f120f042a185470aae0f8c2968d890f1e1ab41ed45578a8610841ed85470b3253942ab84ab0a5632b48308b81025e2bda2abc5430a8e0f041ed85990842539439d8d8d0be635c4ac5860d1b121e3c6f145438f320f02212c213071910862a284211a8210841e085450f2e) (ReplayFast.packedGroup 6 0x4c0a3801924be24c448a8213072616042ba87930d5a497c92681ed130225fca79890483db0dbc1b489508033004c10980190af607b49c5922f04924f9414c8081240507b6009801f028e1604926857507361ab417e82a5122e26144a78909040e04bc0f689412c2a142c25985810aea1ab41cd896d167e25aa17ec3670026007c0a382fd07061bf448984db11dd1bf64b685810aea1ab492686fd1292136c47b46fd8b02007c92682e103da1bf4952890a8dfb05fc103812f203e0b3449d89430e021e04aea43838b0215d43568013003e051c95d42fd8b0215d43568013003e051c926890d126624a447987010f0205fc95d8207126625b414e892c8307376c0a9415f82a615d400987db0af6032467495d91b3a1dbc46782b882a724bc0a9815f07060bf40c18d0f1261060e17f86fd2ba20e641cd8d0f249a496c746876b0f2651d40c1897f290e2532382ce8d0f260d1217ecfef0b02007c2ba801307361c141a1891711de051c26d8915122614bc17e4705a60224521c1d18103be24520afc15302bd0b8e18a82488357083c9c5415f8aea057c00987da82bf243c687893e82a724bc37e850b2ba20e5c1cd82090e0a49340af82e3107607b449c8927126a1524060836b025e0e0c0bf870103561f7c3f387a7118e054c0ab9297127a250436384c8907715d400989430fb7558c11142e382be493437e95d1003e160417f82e303321f6c4b289510a9224623edc1550412142c41d894712521524060836f025e0c9c46e81810fb602a40d747db8fc61f6c0bc806911b523760aa8385264e2d5a41dc155070a0824285817f06da5854495854901821e9c3ef93c682bf1bf4ae8815f018223ea0afc6fd02be23d40f6d5631fdd057eae881ed249a057c0bf88f683db152447d415fa49a0e14104890b11ee057c0f6883b24860b34479415f8b0215d42bf857b072e0e6c0a9815f0986240246dc3990736251464b89588e0b1e342ba801306fe05741c981f30e0a186c0a892eb04da088a382c199003a004c05d892f0f1a0dfc1c981ef20b61bf4ae88399073611449c680a916be3f5c39b850912c60f944bc46fd91d2497c1b3918111d61e64ae888e31d1a49341bf88db11be2374476817f0dfa1e0c38288e52baa081c46c47058a46304447346fd87320e6c37e87010e0a23b4473878d06fe55f4284492f925e373c474492f925e496c4c152a5a90e23d24c1c983041e4e2c4bd95929307077cae8837d24be247489e8451130225f4161938d0c1a44424bdc5810aea0e6c35684ac8703083c1c092a48307260c4a8896512f6261448589430c461e141c181830a920304382820b28d5564ead0801f00260e6c1be8e8d2b26496c3c995cd029a25b4acf92c0ab3b0ff48ba492f803a004c05d892eaa371dac1c9538d886e258a497c92f1fdf15d400982229f0707cc96a492f925e4e34a8d959d0536160400f857500260e6c89e918125aa481c0a381f32716492c356826b096625b47c18fef130156063178dd31141546e1cc81b1227a4cec13e81f304ca05429c6c37f24be567430d897c925f57441cc924d036218f4497913c923324cc1668919003e004c485814702aa04bc1939581201524be31e878d06fe098c92f81ef08a24e3448a894d073210fca8d80a906d23f5c49583e5125d57763c683772afa4a9a7f7d24d2ac6245428b8979129a24fc498938d290e07bc9c5897e9f073fbc7c180df2239575609b86932a91574631c83970732035421755cd8b0215d435955c98d8e559aae1c27525fd568e3168428ab43062c9c6559f8a3214344bd559d873206c2ac9d25f12d1468606a91a0ab1f3adc8ff81230295562e19f838eab130cfc364831d03e248baabfc56f0af217443fc557ba3860dd2abcc3751c820ae2ab6c73f0e6e1dfaaafc2a519261374553447588ea1502897c36d225d556e109922eaab30afc4ee5555882e51f2aa9c67d08fd4b3633386690b564b32a9bd53717ed4fde18f85b30da64fdaa8bc1912a2d2c4e58a8b27290e2c4aaa5c0cb088e041aa9fc5b30d8e4fdaa9ed47b07e554e627d84b2a607014c9815537939e0b045cf45f58bea17dc3bf4a7394e60b044c45343a6860e4aa1ac56f286954ce2cc86790d6554be5d582c313e5548694785830bf60ada536cb7b14da04dc554551b8fd2456c2068fc6aa2b1cc439b84b4a9e30dd4adc94f0a85315c4a145501954653fe09391eaa9f307cc3b782b6a9e3477415a54e588d6538e0b18ac2a99f1be43c386b2a94b19e423f537b8d3a1a8c2c14d9d86fa4a526cdc79326f534466598d9b19c23674a438d10a91b0c9c61051aba3860ae26c7d1ab1b1d2e865d082c113a551b636386d3068951763c6946ca8731d147ef542d893612648354e2d855617bc716800505054dde13893d09fe34ddc7f89377080e3f929ffc78f0a854dce9b9854088df11bc29e536989564f4a532c57d14c94d0e0f982b8a5fb032c06283f2a57b19e4a635271816253828e9c62f02d947063b687790cd1459e1a4945d050945563a093f29d0b1d04ad24b058c5a3642579c7910d8e1be2578c49922252ba606482b895c300d403f4acd819618b422387fe95871b1c2624ab3a57a04ea551c6d32a5d29f6278887e94cb0a2c94849b786d60b349cc93a1238123f62d1948c9187010c12a93fe8c43129431048bd84ce)) (q (ReplayFast.packedGroup 6 0x4ffa4dbc0132a412616009937a9307004c7e04981802655fa4bfc013271d20ce009883292fb004c53245db8026176a330c0130cc1108e00984228e1f004c387497b802653023fcc0130ff1064e00981928a87004c2a14979802634624bbc013269d176600985d892eb004c669497180263f3a4b7c013197925b6009937092d7004c9ad496980262d2a169c01305a50616009818492cf004c6eb49658026390a4b1c01327891ad600986b492c3004c9da4237802608da4afc013251d257600989fa92b7004c963495980264a423a9c0130ea5255e009926492ab004c92941d9802607624a9c0132471254600991c6929f004c8e4494d802646e2010c0130041160e00985829297149c6e745ed8bda0a924a4c68109e612024a3c01323d2180c33049458eea19a248ac5731229250e2188e90928309549c849138d86244a49fc7932b1524f63cb91fa9277099c99249398d8636da49bc3c11c2924d61e08e4e92670f046de493187823b0a497c3c11d8124b61e08e6292570f0473b4929878237b2493c3c11d8924961e08eaa92470f0475f492187823b1a48ec3c11d31246600992d6922f0e14a3547d786da1f5a184c369061124562bc95a690572c0441542d78d9a0b5a489c5792ad524461e6952a8d830e14360490f991253a2486c1f10641242e1e08e8892130d0c3d3490782fe5752482c20f2695240e3b7935492030acc3b781f3072923fe86c83492169235e18d83190eda235a47dc2072a76006247cc35d03de546c1af48f7890a126c814472f842214c40e8472d8e5e1d5439648f38686020a478c1c901222aaa477c6550cba41e2474c02f11d123b636285b891d700bc08988e9a96e0e7a473cd2d19da34d469589b719851c561eb83cf1ed1147600987110e2a4d6a288c5110a3a365a472ccbf25a5238e316814091c31424281870b0a81237e7d6840f2211237621f84351329236e2c9861e91b316441cf47f3868605723b4c78f25d51d663ba874c8b031b2418f457fa2360ff4882457ba52a109405d45759fc2461a29ac32326010e6e709915907f645921ccc58b1b4a16843f943978c5a198a131c78d2849054e10680b71591007e19883370549007611280c280330db49674013872e0e6c00e84c303e20064ab3876d0ab6572400f8013120a25fc26d8969095e054c4c0925b028d054e00c839b003a0e5c26181f12ace1db42ad89052b9225fc26d8969095a16042ba94c882931e34131401d803216042ba857f0af60074480896f029214cc9d8897b12ea136c4b341498032007c009839b0eb2007400c801f00260e6c4b381492339007600c801d0ed2236a00ec019003a2384299897b0a69007600c93b111d9006600e839911da006200ec8d91972054c00e8013017607340e1933a91b30e6447880188a6b14d44af84cd12a914d62688d00873314d40cc88ff073114d60a985352ace1db400e801324ae02ea29ac29f02a50e66487895a803325bc1cc80191246054c285801d002615743cc80bb086232e46ed925712e225dc1b3837312ae1e0c306862512960f549e4925d0c910e664b78153039a497a0a9c15311ba0e644b788d9054214d448a95bf11d114d60a988dd073225bc46c85350542066447384e90a7914d60a988dd073225bc00f839b0a6a23643a0927b09610e660a988dd072e0e6cab384c30eda07c41cc826313010e6638d815311ba0e5cab3877907320e6c26181fd085e258c3b981f70a1225e4ae4897f26ea120c2c0801f0aea14f41f2819911ca24c416f86ad0d1e44da46ec52f0a62160400f85750026088c0a392bb2ae249ba0a9c8eb02a616042ba857f0af62374ae488f712cd237646e88e311be25d2471c4db11c523ae4b488eb12de57244bf84db12092386adf897e91b323641cb839b11e60ffc7f584b91fa9236620783fd1221054e1cb839911e2054c65c88db0a62148c47084d311de240c47d88d907460f940548fd091c323c446d8523090632e40a98959121a254c47083e501522442478c8f912121e4446d84830a6214bc291913d11e2134c4ac896112ba243430688f307ca254cae8914b124217a447048f1920e23bc48589030c1a23cc1f288fb2ba2452c47885e911b124461cb839907363f4425c8fd891f3135426888f892132424269895e91cb0e5c1cd84c303ee559c3b988e52b920b2c2c08575122a25a429a86ad126212c416681cb06c22532487d5c9120a13744bf48ffab92237c486890f09ba23bc29888fe921f25ac2988916921b2554298891091bf572446f48f7920213644ab48e992fe00644928af50fb6083c9c5933b127e2414474891d12fa082c21f88f580ce4caa46dc8db11fe132c47c48f3872e0e641cd88f291b7133c46d48f3a2fa12e48b748eb92d2133c48248e787320e6c4bc8c970a5225344c0836d11ce0ffc47548ed920a134c4ad48eb872e0e6c7e184b91f91239e1cb83990736453425c915291cb0e5c1cd95c926ea23d44a084dd126d237e46f890911c7135c47c48dfab92136c26c895e91bb25ac47f84dd12a9236e269895483f707ec3bf48cf8dee0a9241dc271248d11962a3854508c91f6e3c992568f4f1e4c1c7476584d2092237ec4b10e8a12ba1c1c6c920390bf68fc839e83db1dcc3b586f4830716943b2415f8ee61d2a0a9c397073218b422184288033054c0af8183003e) (q (ReplayFast.packedGroup 6 0xf5c1e78f54a96f1dcca5b54c592e21bc27edc3f91fb553061948a88a96f181c368549faa3e2c0aa44cc6d27050d9638b8364a8d71e24331545b8b3223bc35954499fb246b28adc01522b5511e097955ca8571db4ae2538d99e633249c68c92862f0c5c91849458ed62512a13cfd924dd31c63c98c7083a308340e84317862e0c4413c4fd79f923f5aa0ec0ff01ee080aa06c6d10efd4ffe02a824892f300544bc53eb88de00829e4c7871fa94f1e3bf82b90da216d412453c58c5e1e3c4b8877ea76b3f2412453b1862a1dfa8ccc4a32331122e250848aa583122c25192c0a73317dc388c7110b054e462568e1a92f300344bc4307860e1b3c2c1538f85ea0a929c6d4871a914e0656f8abf290e2aba9bdd3150ede509291fc859247d4dc609092a2a09f0ffc8274f919f320ff47c8536d90b20eea9add35b1e120f1c821535b87b20f1478146d18da21b342c146378c6e18cc330941aa6ab18043bf534f9686326464a951319193bc637286eb0efd207640e83e107923bc28adc01b02d527ceaf989f29fa33f440df81b522b52dee5bd8a6d01494d2ead882b8a29f0f0c1ea914ea66b00a42c5942aa6570f5ca85532992e21bca993c38d071e07cc99c5325a75a4e5a983d1dd16bd2d2e5a58682a5e315bc12442e38b6a0b8a96fc67f062e17d42c148e191c214e296bc7870e9525e600b89789d5709bc75544b38966207a969c1c30372080a3b8c49b02e6327c474884d000e1dc28adc16b04051fa63f4915aa3fb31dc36b91fd108923561ec88d485b30b642c1515ba2b60fec8a852cf92e22552964c78d26854b1e39c8fd891ab1b5c24c88d518ed4aee7ec8582a55b004491841078426041a954c0430b46511a953d2550dee16644b852a582360082391c71d0e4643ea1edc1810dfe0f6a4d9c9b3254a263409b8986a54b04c409989a89367265c4f9812f1365499675b82dd02c24992948c70f09fd4a3e152959b150d14160c98504a50f1db43bc8666a4db065c10152658b020c7c2d485dea4a7253c261524f90e6137a920c6c72ad148e63308ebea46319fc16f44ff8c020fda0fdc4ff03f5488e28e877ea4231e5c74941918322063401051fd8f4217328fac59327e547be918840707f244228f4c44723cd472e2c98cd086ab0d548ff51c9892613828e3c78b265146e625d84f309ea1dfc0fa8c04a35f105c96c51a380b20154101519d824e1a14a33517d808a09841e6917ca30f16248e5517d82e2009c039516f8b224bc28b3c25f0b464b22167c2ef059d2106251884124da23628a9c4c700ee4cd28a6c4ab27d5208626281630299122e410848b093e417a410c82120c9452e38683770e99025e04b820298e31b24638513d87e60fc4300850492af255c46d5105895254ca68cc34304f9340e3558d030cea19dc32b865f0efd340e68186aa83eb07d468c4af583ea2bd242cc1f510b123be0fa88ee928f07d44a3507983ea4a1a2fac1f50be940a60fa9552a03b07d4ab64fef83ea4c1a2f9c1f50be53fae0fa91f49c4707d47114d6b83ea35aa7f0c1f52b6919f60fa867c9fb307d483c4d8783ea361a7ebc1f523453f560fa936c829f07d40a74e9383ea3a4a60ac1f5182919fe0fa867e985307d46144fd183ea46ba090c1f502413f3e0fa9222856307d415848b983ea22e27e4c1f525513f0e0fa92ac8ea707d43a94fc183ea493a4aac1f512a93da60fa91e89d8f07d48f74ec583ea4842335c1f50cd521ae0fa886a8eff07d43bf420383ea080a761c17f0e020f6a760c1f50cfa507255cca7f15722f8a75fc9710de93aee0fa81b30cd53ab60fa8d1907753aae0188ea880a3014413793229d3315e42b985e29bfb16446fe4df58b224afa3b8c7b513f513ae33784ea8a9b15e435841f583ea53122a5c643058d07d60fa8df50ee2152c2a68e8d06fe14f2748c5891cef094c73b4183a8b6060a744c26d291139de1ec92c91175398e00682229c9f49044fd4e4d801a4e02721c03b09564d726fec2ef25bd37e62cb8269248d1d962d687649bd705d495f4dbb8066051a6c5c5ad0bc52ace18683448f6700bc559477d897247f22a8c2ef1b1507fe2df85c3164907d60ff83fb03e907fea4f8dfc83eb07d42a58551080a53aa0face4f0efa1dc433483fb0aa2153472183ef1c9a393c6fc81f50c7a152c206858b1bd6113406c80fd1b760f64014825f0b9222343d98071008601140ff4e4f87f615442a68e4307de102c75d84050cb63ab2721ce430aee15f44b44e439bfa102c1fd8eba9bfb15342a8923b081610346fe4e3d8d8a1b0c3bc89690d05385631c8551284d384e27b953880fb003c03e4ded98ba3a5265ec5971979375e338858d0e3e17bc34c88a7100620648b34dbd8b2a1bb44b948d59092211444c87a111a936de36386f49adb119c2614d358b2a1aca68cc05b1c79345e0548d1685a30b449cc4d0181a60082483c701120d334e05c80b1129d32fe3a286792a1e4a9a65ec273248d325e2ca84a90cf21bb4358413d8002001c09e4b878f0618345c34b4b8ef21dbc3794b3f8a46156c0f88650960351240c14af58b5a165437491e920f2180c2c14a658cf6167475b82dd002208cc11145cf80524f8c02288570f3a1ed4444807309b64f7a2e6c5cf0abe17324fdc027281921662d78d6c875b169402582ab075a2164a4540138026) (ReplayFast.packedGroup 6 0x254418e4051959e014402f81610215014602f8acf02c2016c028805f159e560c8e0832114c64cba16ac23f22ea0ffc7f1423f880a3f6a028c0510216111c567805f2b910146028844727ea575c567405180a20b5432c8e8c80a30b5430c86132b06017c567823f00a2530211fc2d50cb2016c32992cd0c32184c30d9583159e1fc496880c9047e4f1c2c186770d021c3c7f5853d27210b5602d8acf2b06017c943832114c6228202fcacf00be58a4379805b0f1e1b2445c82d52ba21fe245cc6c911720044b1148b98d923adc37846f38de62b3c02f86c90f1e016c32b922312751bceb14805b0cca48ac712931c8967536c2b9822280bf017c3169629088e22821abc3571f6a101c7d743578812103c888405f86ae2b3c02f962086af2b3c1ab80af016a254402f9629277a1bca02fc05f159e0d5c05780b512a2016c25988b9283912ce3cb925706e647fc02f8ddb1b7a084c1ab80b7016a537c56580af2c52335408488a112c256e423784b295972b3c05780b512a2016c07d80f5040622e6182950326a1017e1ab962917222b3c1868311015e02d433280f701fe57b402f8ce525a2016c3cb92571b0e0dcc66f4683802a091a1abcacf06ae1a0ca444357ac52016c3cb925706e622e41ab86571277388c008922a86af58a4567830d00b61e5c109925711720c3c331862b06ae4eb475695d686af03e41ab93129173042c71286648e2f1e3c329957c8de71a0c18f43839ebe43d412f916285af150429e84f50961016e567833d00b5058622395c880b72b3c02d86130c32058405a80af05ae25a4368823b12dd0586567805b0706099c0b04683a5c6575a0b0c6190c260e0c368807b063e0c6c4b7829703ee07c40fe81612b060274aa5865d0caa52743bf87171c45174e368831e87071864309810b28662b2c368865d2ada0c7c137c23b25bd016e5678383016a02bc02d80fd04de4a1c4b7405b87062b3c2e985dd00b5174e05a80af12a2199413c93bd283a08e418e812312b9016e5678383016a02bc4a885d32c7e111c8e2928700b638dc18e931f29fe25721c1cacf07061a0c5678b4b270624ec6364683959e50ccacd85dd1f5622e434186290de5566e08584472866590413c93bd2b35590608584472c7f2b3cb10d6212bad1bf61bd91ff0df958f633e84c49173177430d88b8a1d7177471e9254959f2b3c87542d985b20d8aaead5d5215126063c786f48de74ef43c789810de6198433d8fdea55b4ab4111563b8f1e1bcab1cc613254d58de55a89eeac6b010c2d182c69e27103c7ac4ab59e262ad2aecc08100a6576237cd3bd0df12d3e5a78b42ac67146c28f8d7c99032eec5fd8baf17f2521c5e44b4f969e2dba567cc8104e62b3a640d351053e2b3c65c96332c6a0a84640563586862b3ab19c271159f376c567562f98ca307c6318c0d290e30aab16c7810d1e1b829c6d38d1a9556fe5d78bfb06de2c82567d5bf159d1a1e3878686a3d34ef4b114acf868a58b42eb878f2c5226048f48cb903be58bc5678fc10e1e21ecb18c53d036158be712962d868a1e3cb14898119724ef433186f10c52495c1be86610a824ddc90092fd036158ae2698d70ac530a849a843618d52256a16cc28f05b20d82b13c94f098956864ad955299031e5c1098c812705132603d894d129e04842644c818216111c081821f0442258464087f8a57325d437692b896b31e244c086630c5256825a7cb5916e2521c5a74ef39ee63bcc1fe8ef89ee7103c1ff8f72ab4f569c25a5625824240a2b11d5d104453f6e2048fda8bb317643bf4b4b84664b4245cc789277a26045a588b91309588697185ab18da0edab0ec10101f2080a183c3070efd58664ba8fc0ac2b1e3c4c0412988e604a2b09c7890e9d584633c8128ac1718bc562560992e25314b03c7310efd026604c83f0ac0b468c12340b3815a02cc010560386b2388ab00c70b0efd57fe3ba874e9f8f457c2078fc6a9d31dcca7455fb8cf6256aafccfc9048937b66f68aa2abeb064c28155ef83ee02744a855ed92a2008410181230641004e3c791c10026166437955eb87c23cd2af4cbf10a2a2c82355cfd90d55579e28f8b20abc33fac96e8582aa9b1b3c2dc519982c6553223bc4770295298e3178a62959b12848cc405b98da0c7c4b7805b01222b341df55df90d6048425843578ae60d5a954c25925515766a3d95c6abab0ff484f55d18b3a1bc27e2c40f1f8957368b5903f1bfa44aa0acc159154557269c195d725c62a8a5dacbb5150a0cd460055bf853e4d42adad0f71e66096483b55a7929212c20b5c6c702d556864c2941a9f5b10241fc8faca6172584985426f84de2e42acfccf7187e35142778d26ab374b8cae2553b81f654eaac9c17502ee3bf2ac5c20b137155feabf82e905ea406aabfd05905ce44eaabec67f12d555a6ab481fd0ffd55b6368831ca3c307f48f082b8aad726940348b16aacf274c0348bdca9831b44190548d841e492a947d28f29820cd4a4654c1a9822a5aaa9c6070b05553623584c28893112429e52279d26489a62aca9318aa318aa9dc0f510d62532a9cc213158154aeaa68a59026e2a1aa90c5951fb21ab2a8dc4b116a60292a89c49b20c9542e7ec867d0961490633c9240a9e71de43b786f4a9d753fc8f94ec58b564b72388cec50e2153a6303897aa9930f5c1e78f789eab)))) (q (q (ReplayFast.packedGroup 6 0x3a4c2c1431f98da0edc72985b3063d0cde31c84ba865f0cbc53d432b86560cdc66644bb81aa0aea197cbb7065e2f7223ac4b1096a12ec23a46b98b5a1ae2320c64102a12abe5ec8a7f09a62faa196caaf065a2b725c1c015002e2e0c0fa4197802a065c8d151df8da20c6a8a1d58725394236014806ea0bb00a40178efe9fe7065c0fa4fc390921b5c9274fada3be131a5dfcbbf15060ca453b4bbf866a2efa7cfd323002e4de2754c6e90dc625547ec8d349be3145c52243259be23aa41928331155d16d68f591c30982130c2da91de9ea30f5c1e18f509d8341741218c5d048a059c96e4abba70627bcaaf8ba5003e0c941998abb2bae47cc8f58c6d25c60d546444ea994f60c9c5db4c73954e134c1958c72956f0cc41928ab69be331bc54f832b1751375e08f82e087231e4c1c84ca385be4814a714ba5a70627bcaaf905d15f7007c19994fe92870da41b78d1a91832e941de42d59286230211fc23f15f60b522fac5f511b524e649c85af1fd52e96934885895f7103457d41bb83ee375a083c1c50376080a018c0310106041c14f87da8063020c08380fb2ac2014c018947b174a4c041ca8be18eda571a5d2c107010603f42ae81072ac2014c93f4b8983261422500d0f32226436485a8cbf222125263bc94b6927715bc97648ed854a25241528ba5065e29d2409cd9d0175141e3b6838e836f404417b9112820f06dc08344cf90d60532245c36b1791041e712810688d3122c9604107a7a2041a091c7910f161aba083c083020e133c5c4947b088a11a4080812326064c046e7803529464c4c2308ea9273e343c2b88573009e3f3c0cb83f305c213d45a984c32a36141c2698ca311da2f82283cc8f11da2f4a267d3d11c4a204c2838469020e020c08080f9024624ec66c941b0f261bc47e186c30d8e2ba49b88b531572133c15f8c4c9027141caad80828a0f207c234ce2508d10b1640982c488d311a428380830f224c342918107020203e49e887910962506c72d8ec088d34f44712850708d21bda476c5751f220bbc7cf82531fe6103c8a144698a0e1e4c041955b020e03e4981893b28f62e242258e2508d22804353869f11da259c2174a01a8364b3421744698d8e1b2c72d951308d21a9c4b34949866e4232283c50726024e0ca3d850701064c0c01a93870eda5092283c345020e24ec041810101f2048c9818e95006a4c4c9bb8ddb0ae612c425a81211292120427a84f114c63eb4b0e8fcf0a0e254414483451d2a28046f882bf18a949feaeb83449f233e44827c40f209d133e2678d78836f2e246dd81070106040401980811f9e06dc0da8dcf07261db43c995d883f707ecb124135896212d409a84f12995048ea5181070106040401a9313010215c493f8fce823f048c08f8202a4ff237c6e58fb09a270a946898ba90b823252689c5c51a2523b6353869f0dca49fc9aa89670cc23bc447693cd2342200441c92a2aa2701dc9b581fd085e540e9aa83f4a9ff0c9455d4bbf803e0c9c5df54c1a01a43bc17790d4a4db0e241b9926c9f633ec4205840d1f693ec688d840f1f614b3609a84b10afa0fa424048dfa59a237aa4cc4930936404a2fec5fd0c023f042f0532785264c9aa4ac9b305862dea539ca731501511e33d86b2a82f2b4c647812f16c94fd63c69600a7d71acc9efd58d1fb14d562fe9354a54713ec2574e47ab724a8a27fc4ff1c8e3f5223dc4f108f54f1ea978ca6a76b1d0cad252d1a5a245da1f5c3eb2b490ac62f983130561303e7ea93b4972b0f3c1ea910e820f020c01a8b89020d275e4eb8bb113820b045ca49d793ae0af41618c0e93af27e415f89d69ebf1e4c3648f5ea723180c2ff8ef0a6e70cc4052508d865a2a6a7d5c6eb1f552ece5d995e09f3f3e7c207908ca32f362446d4e29a93238a42509196a6a31e1c9945335882e505c9bf531d8bea187a988c7870e994b7ea788194a5a30ffc7f252cd87fa0ffc7da49399272260a283c1930a0e02749f552a390f61dfa93fd5b907e60fc43898ef0a13f55ec8eb4fa19f420ffc84f5223a5462d4a8fed5b9238b20e43bf4d898aee15c42f144cf9606133c6c4514ba296507a0cad367032a507a8e0c4c70982058c310410792c2041a8bad37312c1452e0ca8604a207569c7e04feb8f0e58225d0d1d527bd07fe0ff8b8f0b8a2c8a528ca5117412e5e1608b9694a7294c15f82c313d5294e52982bd18d1294652882bf058627a2528cc67057a29425d0cba117f93f8e4b3842c9fb71b444b742af8afa0aba7d6c4b50962148c240490f98ba16dc4874fab8dca17d43304f5f867e573a6ebc1f1039d1dc61eb87709b1b0f1499a4cdf87aa47f266ac78f244532fe1768dd6920f0dac48348eb891e23aa1b6c69306d92106017884092af17dc4ab4cb9894a32fa5c3c513170d25f62b8897c9697147c5a545518946154248ac57d122912ce01d84b297231e348a5422f843208ba14ec20705390db61b68d8c96af0144a4a4a6d890629b25a5c36d24fd1fde12c87f6959f58cc5bc42d99f5a440c1ff8fae831b063416c4acb89261264a894a63896212d429584809277014404148b9a2c2128c81b407d806201f405d47f18cf65842028ccb900a11bce103944680bf05fc5ab405180a2556c567405ba64600349154051a6a2014402f805b159e0a649888ded2705111e205910c82c3) (ReplayFast.packedGroup 6 0x443c12c8f38962b406c81b916105de449a4a1c94317260dac5b049b796ba0da4ab948b985862ce230ec25304be3c8a237cf95202506360c682a32a710abe3128c0c847f523458a418d8c3a527430e82af286a4efc22a8609047e24fc3c983431d1a0e4c0f994ab0546166c0c682232c1e4ab44db93cb00464e1c12294e922c222e45d9423f847e18749df84550546166c14b93f308de0d14aeb89ef12724122237c81f09060cf413294cb1f424b4416c85a32abe406c7ae9161012e3a4211fc4550c3a207ca1a82a30b36187c9f9960f0bee08fc253938308de3a343b69569098911be237927a9767422481b493999fe317230ec78d072607c430a861d180624e48af86a517664e0a49cc6150c3a207c49c80771405300e92d86150c3a1e34a62881f072607c48949515180544a6a62954d094e454c9c14c03a70632445d98c03060d41267d082d904a64b427c9cf9307fe41225cbcb971779422617788d90b22422489491671e894e665278a05290e284a0c6c2970b364e6447c818d05bd298eaef8a6296732ce415e8b22aaf7003c111555b85860af46304f959e0e037c7ca554d896a12b4aa5c11d24f51e463c894c4aa5f0854564531d8aa64c72a8dcc8926ce4682985d3ad26164e5a16bc2d709691bee01b86fb29be04641ae549d855e50d4a4e83eaaa271bec08bd5fd022e0464a0e550fa63e47aca0454ffa00640f47808a351ff533fe64492e312b233fc15954e9a39e1024879523d84ca48f280dd4e920360bdc89d54e985d60bb482c5041894241020dbc1b721e54c3ea74930f221953a620684051f5d513ea2792488497092c1a08246839f07e40f981cea617050c0a2930aa9970be490284b0a96f246415b43cf87aa0f3c1eb8f76a93b3eac8d653cba7965274aed8b70a93b0dbc1b48cf8a91b2c7c58784ef163151ee600836f1649472e8e587149a0331741218ac500aa10ba113c22713c9033e0678d009ef746441ec8f7a8eb31dbc3ac4a9195225272a31c3af2a994f367e48982a70f301c54f8c9513e231bc5d488f5841623d27aacdcb1ea9454e8a984c4a6fb44dc1ff8fbca6f310ec21e89d0a6e316a480e5313813a253a976c61d12a61d3296fc95106414b7600b946ea50f4df45ff52698a361464593518989264622920cad317a6019c50e51958eda454a8c6d1c3098e1db45d94681a92621fc3405189893212148ca468186be0d74340950e8c17182c81d4cdba31212348c6450f971a143c5c24ae390fe524c8ff4125824a2b8a1c3c38719b5466605480eca3273e3c1ff9034a3070b74ac69078a2bf1a84398885913052d765c6836b16b9454e3b98779060d45461ff840f230543d652680a917153fce0288397872e1992284c70f0a11113668a919305490e5e1cb844c9183230400a80171fe5425600b93dc812f00bc0148f008127024c04b4e238236388a848c3b7077215dca31452d87ae0f5477b40d38a5a0ef400a80d326de1ffa7cfc95b0ccd04d698081349eab106c1014f1386b64b72776c78f19aa388a762d0fb21f21c7487a4ea9a2a20ff48af4e739e420aac7964d6d81364b7a639c2ab0fed2f560e48aaa977f3c4c77646d1812a0fd218dc43d139d0c6618d83190da207f42fc95ee9777050c0d981f500412bee104899c91db2efc57d88ec8bbb58e43c786530b261744309883324723aa437a4135826a11d6150827c826b1e5c09a8e7300a209e42ee881f2706492c0f88c9112b6199ca46827d06fe0a4ca90844d08ea49ec8cc846b082e53a42624475ab5211d46b646418762008209ad301026a4ef492a864127063b045d2c79725d52aee00a88388c834c0409a93bd24aa2aec3208ba4957704d49de92552c6d2ade35086a90b0525be05c80b112dd25ee1ea83d71ead255645f92688d872f7453d84d517a904d6980813485a33b142c1897b2c7904d609a8abb0f1e0b4432b86c303da1bd47ea86c7064a2abc55b8c728d872aec16886570dc6175cb0a878f1ed23aa44aa930d0e1e48e49aa8d9d2c610b4655d85d72c2a1e3c943866723ce1bd431482d12472574c38a8a02826b2aecb0a81351eaa195c3618bba9eab175cb0a878f055a4a1c333929d2b0e57ec37a4bbb8f1e07b437a8fd510664bb412246c38cae01443c786e315ea3f6466a86b912d63e7c644844c85a358543c7866723ce49044ad413595761e3c09a8aaf0d8e1bd43448c6d175e175cb0a86c30cae33545dd827d1b3a1dfc1b3870f14fe2fc45908bc9025e0b42361cf5517b104d655d85d7248e48ac006800f002242542eb96150f1e09f414991530cae424437a86c70d860ef409a8f51140542462eb878f1d523da491c860107fa42428a9d24b03e258543c7928711423d548f386f50c52390491c915314052aee9898abb04f94c4e95085970bca16ac2d4922b001e4b6c40f89ef270642549b583fd07ea42425dfcbbf11d94c3601c922aa5db0a2c35c5091a1ca42441288f529f5b3a547d650959eb2425412890ec9407280c6974cfd99fa14b20cbc017032d49a62919268a4fb564c93e510987f6442296ec6030e314b365f38bd314f6136c5ee4be797ce136426b8a8297cf2f9c05252c197be30445eb52a39f92581293fc0510bcd0c7e971831e97cf13745f3524f80a21132361c7730d8656824a3c9471d51394e21680d3264535b66b6853c8977)) (q (ReplayFast.packedGroup 6 0x425c73b8f5c84ff1c8c094826504fe084c9c58039049a02dc14a82d705924d3410983930ed64d841b1846d879e4f2a164c48301b241dc4d88d8f29fe0b24017919b26210b5e9a6925f0a9602bc05b846d05ae50744a785ec94c712d4969894f14c511b6a4980b708d9152e07f80f709060364aef8af912ba00f42a5427f8e46084c9c5827e94a73d9c6524723853e04a2390c7210e46448a397d11b0e3e447233fc67f1e261dfa094c129096a04a4397821f24be12c4985934d22ea4802397c2a102524eb4529820d0e5e2b02660cef302e63e423cfc0450f3d2016155804b100908be155804b045d294e0949433275a084c1c581031c42031c25a94e714a64db41dd837312a9294e10981032716042c21880c5096a148c1f8951d0a16480c1b3939f1982100e29694fd0806294a660c051269e567c7798f910aea1a3c0b98ade9593168c1184129a75a04a41be9396825301440c6812928664eb4109925f269a38841538cc123ba06c2094d3a5103e0854564810302161114a1993ad04ca014410f896110be54046ed8dcf273e0e2c29f9183025140769aa92fc9413179c6c485931412465c4b8901c9197232c846474b8ede1dd43a555398eba1b82a67d4cf0ded4ede4b893b6a9f334d43998f68a0c321641de4d338086423267dc70d25ad2dbe80a90611df907fe0ff8b1716de17045b64aa199f62a846994fb980ba00822a6c56f0a990346068951a8f771eec09c4f61a2a23ee2793cf8504a63c8278ecf1d1e81152ea7c854b287620342c791688a973c547b08f271ec6168c2a55515997e3d2283bcf3320ee010ca7c55079f120bdc78554f99e66203487b54e1a23e3e1412890aca7bb0f3c9ee8714a87f2e449ee8862a11b4234014943ea75f4c0c5aa519185161c6289ccbd929c23522868d19121a2463c89c8cbf22b9026627c809885774c7c15d83372ba53f167e293aea2071bb48814ac180a22b0287fcf3f079643fa59acb3517b1539e0289538a9c317142e08d46a9972f6c3068bdea5832f445ed92c1162d527689190df1082405a839d073210a421c65f906c95f7081c57d4b9997962e6416089c4a91b003c915546f97060efaa31cecf0689120674a8480a8bb09648904227940a089c4e75409880e5022a22c4071df150262048fcc9e3b3c947998f43197e3cba3acc75904be094c78e504b8816412a9e6c5a3277511ae00d846b2c4d436e1198374910b2214a1d5013a026436c177911c8a0744f4281523f836a051a582d2d527fe0ad2551d23f057105963bc8aa30642059458246ab8b321aaa9e1c25920fd4efe77582591f394e6624d9010a19f0df40424687a21a433c34390a49abb151c2a48d5ca70f147c3eb53138dda4bba988d445073d4bb64c289710be539de2c58e76a5a3579c5fd4b859ec2094484c45f58bea2e342898b848b3f167c2e445b98efe16e43874687855631520a1c1430ea5112629e84490d0d4ab64b8963aa50b185496743eb8e820faa932d4e125e6052c9b751cb8d421cc439c93cc8a1b143428c8d96a25309448944e77805239da716c2531c59359ea008d66a24f0144ae044778ed6449a0c7c18f08ed46f631a9462a2c30ddca2e43178eda0c5a8afc67b24c932a61048ca8a253190cb1a4013802619921edc51707b5340e2ca8d029d7707bc75d4e778b4639da6f5c49b1bd5173e1e485cea24f1dd4b01450f8a1e2de2877c38f29f20e3286ac38f071a1dbc9e14977a37a490a0fbc1f703fa4c4a0eac97703a942260a2814300411b362bc86cd2b0d246648c895f056d23fe47f90f2959f49a45674e1bac4e253c70d4827a112209a0a7c03b029d42ae87190ef05da4352844d08920320bc487d508985e60bd48074827a1c643bc17b900c823f047c16d45f58a3e17d20c3c8270f5902760c3809ca0c309647fb4d01a386468468046b5a2261c848864235846a1ad213bc277006141560089049a8ce15e4a37501b93e232541608c069f2b06fc0da8fce9eff39349cd4f7b8022541a519c43b086610f45194f67825e2de20c9c1930a113c161448b5c9d23014c6024e1b8eda454a699cd310b8234ca6b5c2710061359e9398422831b06340188271031909ae135803099ff014cafb418d85420a8c0c6925f2a712eee3a6940894a70f5c5294b9187ae4a120c6c2a103192ade0cb824694a73d9c1e28f7085bb294c5d18bff058227520c6c18d05ba2adc13991ca956f497c22a4957aaf64dba1e9cf7b07a20f4c7c3474d99121d32068cd6701a203541dc42dda4be0b72481d05507b23c123accf7f04a242aa3a6ccff25c615bca7342dd831a11541e7418d85ba0634139919685bb416c16e4737837a2eea159c2b312060ad22fac5151b2d0b7616e818d0bea0b7439b818c8bdb26dc2f64737a0c2236a383d3d316cd17d637786e70be90b763c6818d156e0b74398922685bb06341bf8ab70e6e255c3c6934d0eb21d345c893430e0e179c19f82dd08aa4efc9c38cbd1629255e2c992c312ae1bb49884737956e1e340c685930e6e3c8a55bc18d068635ac1bf878d072607c42c98e9106fe1e341c981f10c2a260c9768ab703b219e42628e1a9ad71e3439b85931ad53c8e74985e29d2316ac2d495c498071cc439c8d6a831b42740c64b1396262c920c6c2a103192ece0fb850896c329349cc89f696bb24641594b39a0fa) (q (ReplayFast.packedGroup 6 0x7c438782d101a50d2e2c982971271071e1d490cb038e3ca41a582710ad70a8421243a9838e3ca4203840f218603f47d3434b838e00c479441c781b2071c837804307ae171c014834b2192168c12c858b00e21eac3da91cd111e49242e582ff0daa0d1447690be8697171c1d490c1038e41bc028930d248a3e9c802856b217e06341a5456b84aa15aa2e3c5c704e60ea421245c7838e01848648279038e41bc1eb805101b242cc014858b2552190c0c690ca8607128c8b741c78b8e401418182a12196101c20790c3038e3e9a181c30304ca10922e3c30304d243241ec8265217e093406c817100ea1ed442688bb0906123c25084a3218a431c866867928721092181c30321820ea614f82a11f4e0d2e20790ca86070c0c1d4834a8ad705c41788a7487530d9c028818d054d0c0e1d48039016e4f3c8668085200a128c18143a989060a8c865858f016e0c0c80292ff294e433485d871f0ce20bb434c88ab109631da181c2a3219600e41a5830321764b74a3f434b86ce1092181c11105d6163c3bd90cd0e3e19c4a0a8698858b09a46c5426d8dee171a116d48304da3224991415b8dda179a071c497034604ea06dc5e7259604d2053c3d71185012e07e8cfe809301141e39392808f011c150829f2a49011e3fb9125008e3ef414a90e1217a01248a2930d04d2423c15587a721de235c94740498fee44940238fbd21c20a8c8a3864304fa0e343d3838f03e21db418e9092808f44b47368e651e9a38948a2804701b20124126826721c2423c07280e301b6168c20780a70146451c14b83ff217a0aac1ea819d2266522c0259529100a08bc3fe87fb02b617c442a880707520a041a5856a833b014c5704049a9460122023ce651e9a38948a287f7224a011c12e90e0808f39947a68e25228a011c116826721c2423c2d182c5033a42f2116ce6500623d32023ce651e9a38948a283d521c2011c0cec2970093103c8a34047800200147328f4d1c4a451404f912d0fee44947378e6d217a0a9ca518267211e512c15585a30092011c4088815102e200c8e687bd111e0a0c140822d01564a4c38185f106960c0c0ce86dd2435399604f912d0fee44942079147052e438485e80df04b60224893821f1036423c134914507b239940229133203f4c7c8f98bba9ccb022401293930f561ebc3da87b9109a02ac0cc819f203e22ec732848329dd206e12d804328960aac162881b1021449e2cd87f7224a491c80f937d05e217e489389c0a26f09a402d47f78fee4384a7f8f4d226e451412f82a31f7a009406f83d90b1644ec132908f29da4aa289dc18d00a2271a89bc7f705463ef40c6865b081244ea3fbcd6b1e9a0f5c8a387f7081e101c2058fbd22764b248a047f7a28e1fdc896829f2a391fdea9280391bc61fdc8a24de384e648aa3fbd525203e35ac7a691470fee014408280b721c2097c32182fa8fef451c2c795251ad63d346f18265211e438432187f7052a0aac85e4de380720d9ca3f857121c2097c321840b07fa450489b809127f2488405d8de30a56070c99d8be4aa4b451ca8ec40f1f79540627893668f6705cc24d83d70f6553fe1e48e30a9db18f40c654e784e20412a70c3d707aa3e1a857c30720c1187630e90aea9bf468c8d25467805e00b47cd496f98da317421045818d9225bc8d9858099a713140ddccd303754ec63a5946a87033f5c1c0415f8eda057a384c709052112ee39d87331fb212ea9cbd245212f09cc84b536192ea3392916c54d0b3a4aea3a7c7510e9e15342ce8952a097412c916534fa752114a9a6c03b0cd506169d6818500614b762b9856f25ba519a988c7410d554c2e3c485950e62184432992c7097547661ba91d8a59f110c8f3416b9faa05aa927c3d71de5112e927844a821300c408452c98392544a957c03102154a7e1eb8ef8815b4e9435780ac9fdf21ac91f8feea50b17bc1425277a9e64a127f1c5ab1fc5494e2d2804b058920162d28804a487102cace51838ede57fa8bac37f2591377e1668ddf29da490a88ec593259e3f4a87fc5ab0d151bbe377865f0bcd433e0908620967f148c2338b3f0ab61dcca92509784d209d409a507792763f4a80ad1cd29713f5e30d818c9f6f0ebc2634f6b87aa0f5c7b546fb8df63cfa7b3d1a1085e07e40f981fd255e3f5a7b0c4dd01493c568de870e9d77298428f8ade9c430c5412241a9841202a40d44b85a3460b8a500c3750c724ec24a4d27729c11f5e5c2825f04a63c5237dc1732029071e0e39512825301c494f9468820b4e94056c129197a02b40858051031a02b4082925f29cd041609490cf015a0414a73446d881e3eda201d48714b90b2630687d6820b02b409482650442376c9d69433042a080c06280c72112529c149952f020a0d9c21880512a9a142c1c585230eae0b241b9846d08064d3c2ba959f0dae1a3c7b08cf9059a333a236d5b112aa4db2164c949064102b60948cbd079204a405b8085090600dca6f80ad2b0a4d8414f805104ca0a5437d925f04264d34710882b140211b416440ad853e04a401b80f701fe544c75d8203015a253c92f93829e270f5c7b14d8fa4a64e0a48fd25f0a950b16a5c82ab058a1fea094c27302511c8e239853e8b5f085406584450211152e40f95e327050f26028818c85af16bc48f427fa1fe0f24af5412982520a8c13f42c9a2ba) (ReplayFast.packedGroup 6 0x102c8bf92c9209a03642c783d7193e05cc421884d1a66423440187b52142001401e804500ea45b412685b7048e0aa414a8ee5038d2fee1eb94591ee12f868ff9134972f034c953410982124bd2570c58b2885029e01480a69567101c921446b802211aa1bbc795259d07563bc81d483bb0ddc0ee46cf8d9e3eda50cc619031927061be926c862f1de418b49578b2a457a0fdc1ef03f522e612688b8928f16544a348f985ea37d2476c49b0b1e286484648e7887e10dc69247498d4a1d2210ac2151103148c69e46698cd2034c33348778f123fca209c62d08950f96060818107ca06a43ef885d10ee104c3af888091af28a415e8c4091a72ea460382bd13e1233e28f8cdc918718b4455c051234d223e6e7844a8537014414d8c891ba520868d8858304760b7a40bd3b9283e57d2406c0d3265d1ffe1508051031a10923cfc3730e31191e26284c30b660eea23dc0d323cd0f461e88f088853120c911422f845e18d43ff8429075e11ea2b6cae104f111ee0f9938b27cd08be31a87ff03e610a42d5856f265e51fc11742c7944a30f415e8bda845f08bc1508b5e845f2d7c0c6838c833b067483588210c8e0674835901908f641a4321822f058e097c2b6840707fa102c82c905120ca203473b900104ca2f6a23dc19d20d620847128f0d045e11ec0ce906b0b1e101c1fe840b20b24144832880d073e21343da930d04d209cc3cf405b84e6016a406c48316a611fe9fc84f10afa1d5c23f8e67024108be1eb83d5045d1e7e80088c3206111ee0148646858b165c162445b81fa013222cc41726fd0676163818d033a3c342cd9019058e40c422c82a31f36037c40b829705424024044881b20021e9c9614459833a3c3480c903104b600a483483d905460a5c7cd900901be086c0448a3508b240041ff840d20a2419441b9047008a24443cf880d096e043422d848308f6417a323c19d1e19161e13086df02ee234a2b6d069058e40c437b86df02ee2c2222cc061058e416408583df0c8e2892163c2c720d62084163906b08b20ff48284459858e41ac4478665052a40242f7821b188a198c3ca809120d2161c0ce8f0d2032097c31e802907b2102c83288ab208e510c43d85a111122234208856d0f3a212c1f893e3073e13c422c905e9157105c225488f8072024402882c720d6101c82c80bb0cbe3a32163d019058e0674786825f11550b1e16382a31f350b1e0ce8f0d0c7a406406f888f2002010c0699069052e168c1639008911f0674786901901be1864028888f138e0a5c49c83c7208d22ae0699068911f0a84132827c90f7162c12f947123aa510a42ac4170d7a42ba2e4c2a92a1d08be7868e2520d10676712906907aa4064018824d04e2099c80085c920d60a842129019006209c4126826720021724835829720120aac1518f9b0112389483485a3006a0674a339047045e494c08680a916ba367459745c99c4a41a42d185870c8617244448803239a38b480482951043103c7cd481785460a5c13490191f36402480080df0112206a40ad1bd2a32112a39fc5f909e23a940f5801b08fe40a42b9873f0cba4fca408d55128ea10bc3b99546900f352c28f8b6a90030ebc36547e99e2a0c1a39bc5932b76177c9b89434809f506c0a0404dabee500c026804f25a50166a00805500b24b4a397c00f0122064a1b2d1db06ca47da19bcef507fe3dba18ec1fd063a4ffa15dd31f066e343415d4721a64604d2382cec50e421cba35ac40b2211146615982652529141e86b90fb05d2438a0a7c037053e050c0a7890924be141c08e927b01621cdc5f091be8a1b11ac3b987790c0e4652283c037053e050c0a7890924be57f405887371b1d12ce19e92950d1a529c19e850702c1053e0a1829f1212497c3f48295006e02149ae93d5039236748df925b029e0c8c65e8271067a1db43b586af1cbe115441083cf2312239c649435dac3e35e20a7c14f06b9122e17988ce82870a7c0a195fd07371c1494a4321972e270a0a1c1432bfa0a5414f8037016246fc4a8876d0ed60c8490f84b282870a7c14a947f0ade201c49f925f248a4bfc3f482a3006e2accafe81c9036606f40588143237e496c8d1960527aa1dac2828c89100246a4286848b0735143692f84511afa143466d448ba4be114447c80310d6a122c28c8cda8917114486893c72452097c24548079b3a0e3c87794a70eda561a402d0dd223e42dc65f91208ffb42ac3fdc2e505e6011a3fbc597212e51fa3f4c29f267a57f23dec2a30cc51c5e96f8321016a50ca0c4ccb300a227da0a7c1ef03f206240a747038b324c2c60141098192042236ec51317f51a6608c923e8cb305cc69945f183224a622e5c5cb2a9e2c422e5c12f2b29171ea048fc68a3b001401e82830552091a1d4c051138202a40ef8b1086231dcc3b68fc91c4107563b68311246105161be820f028a422405881d481a7425c069434ba32a1302069c65b0cb2194c2c9861307521dcc06985ab12d21c3c33e89570695034e069861307520a8432d855d0c2619643298593267607c40f982d1085a4e0c13e81df0ee6184c30d865b0b26174428e896b0e2e1bb443d93cb08921fa2069c65b00a2171c98180d28b8f020c38a43a98cb2164c7638e93106617921a5c5ab19fa55a416840d38b56196c32c86530b26425c2f2834b026a0a84309933b1f82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3947bc83710e36087209cc2811d6e07746de40a38906123c35886791ef901be02481a31bc6008c65e806f014604e411683d7000a037ca4e422d921e1bb41398cbd0b2e378c007930d054e08ac167804903464cf492f817314d508ae1a8918324c245d4aee87088273028c13980490346378c0118011261a165c09c822b22460a047d841399bc6004405182730092068c011800d261a04e4115c0df000904e62c888eb0812445c88888df1f6213c4902868521fe1202051c06f04e6389402481a31bc6008c008930d253e3e941168043093605cc4fd87710f561ec42af8591239a1f447fa823102720bfc08891b51f7501be02481a31bc60034139930d1c4a1d9474482ff00de4a7c7dd81730936210408888e91fea158ca2882eb121e3f32037cde30046068c02480a3000b05cc1eb849b000900263a28476800b00240378005000e1eec05540098f621ebc3e887b9001204e2051c2731bc6003401181a30092102474485ad261a037c05183d702e6126c11588e9027215842b287cb0f36200c022851d2172440488893fd11bd08ae08890de809309cc6f1800f261a32f42cb8e251e163e640248de3001a09cc65e822b1ffe4c8c154930d1f32389478581a30046003c8038089202e322406f80ab0f6e413c40183f30bd60a0a115c575197a08ac0ce8273261a243c15345759c4a32f47858273261a3e646f1800f0b2e012680b80df081a0124831422b997a09cc2c886891c4a3c2c021930d1f32405ca1680df04a250f20d1c273261a32f471281a31e163e6411580df202d0b3e2cb82730dda1782115ccbd034609cc9868f99045640fc0d290631c4a3c2c6f1800f0b2e0b3c80390170093413c20491dd1072415c208841927fa3f04822804925963ffa024c3c704a253443bb8048859f09cc986822b04f60a9a115c273261a32f40d18f991c4a3c2c6f1800f001a0a4c80b9007209e1024206905720c643fc822822b1ffe0b8c9918c89071647f2115c0df04a21694449804881d3037c0748fe68347378c011800d04e64c3465e85971c4a068c16585750d120bbc11587cd0526232c7a082cf29fa24e473988cc859f0bbc3388303110e210c36a8819059e0d12466d4fd1cda47642d583bb06ee3032465c2ef022223343e8884918ed1f3672f8d2484570bbc0cf929f045515d6139930d0aea1f3446545e1a5de4e8c2f084ba8f9b09cc6f186ed0046068c712930d1a4a165c1538d6d25961f326b6d0f9033e3ed2692d2e71ec51f3616587cd033e35b47e247cd82e604447e6929f1f4a0bac24d804304a21f322bac273261a15d44878ff48aeb0a4c2cb82731c4a378c011800f001a4c344878f8907ae393c2d682e3264632247f485751c8e0fcc32f85fc921f0dfc23bc6ed0b2e09cc23b46ef8b6a243a10ec65f0cae54820d1c273261a165c10e81a3008e3eec69286ed034244fc3a28477860a1ab20d1c2731c4a378c0118011001a4c342cb904903aa068c14984770dde39bc7fa8e4f1f1139be75b837b1b79393e0b990b12246434c24d804301be0944699806f0abe40543d541a383460a04465d16b033e3fd2140c1d50cf636f439d87330efe256c913421d84e6378c008800d261a389410e8367033e349477c929f18ee41244268fa50f6a010c4fd822d84a23ed210ec2731bc60044006930d1c4a087424e8d251ec63f347898591209205cc84d8d3301be43e210ec2731bc600349868e2505260a0424e8f4b1f76437c0b983d70b22037c846821d008a08b48984281852609cc7128de3002200349868477209207544658ef91e823cb47908e7305021bbea7e94c90dde30143bf428181120c0c20488431ef23dcc401879d21fe0a047b683470efa47fc7be48cb9bc60034008827320924c347128e4f0152232a727d1cf253e3e9463b804304a2393a465c173093a087494f8fa50b2234ca10ec173093a0f5c2c888cb02e612741eb8591081234cc10e83ff21fe428a115c4a30b2208aa736c5e30b5653f2732c051150127164e280511795397e0b983d72b99388664492329c0b024420b80bb0896074c1f84df5882e48ca6c7c27326a5169602285a504a252e2531c1c3012213c49fc847f0eae15f453141a39b1e068c0cf8fec9b1f3f340d091649a4b44ac0cf8fba9a1b4a1c5ef4cfd80d2269232cc67125ed08767bc8659215100ae0cf802b022219c41a4821d027d27b63cb86689207271c21b8bd087bf48d44d74129879a011409443d1920627b448183df07a13376069818c8eab1d54a9c4cdb8b5a25624bcc979010130f612a8ff697f700c477e4be18cf63812167c2ff059d045e0e481172299071e08b919e807b0ff401e4075a9c651ca01ec03d1fba18248a8404d8aa61cec2a0403d880e45dc205917f007a01d4964904d005e163c24d8bfb073e210c426884910061f5444c81c722f6013401c8295053e02ec8649157220e021c2f7849105060a148c282ab06d24284100877b2291071e2c7904d005e126c1cf8843100600e414a829f017643248ab80870bde0a141a3834917c101d601e840722ee102c8bf92c9209a163c0cc81cd22ae071c8c282f700e9071e026917b094a071a026c04d11d70f5c0b988ea838f126c0e38f71180705cc05241c7a6ee45240ba80a480eb1ecc026c04d1ee100f62039177081645fc964904d0936101c8bb80fd1ee2) (ReplayFast.packedGroup 6 0x2ad404f82572b6a103c88f859b1fae063414b82230c26003c2048ca1081a2ce49b791190cba1954431949309ee50341cd93ca84af0754150840f223d0756015824d04b207545b794ab210a12e412681d516de4bfc01594ab04b2095414f8295004641ccada41d58056095445d8847112a0f6412c8257090207547ce82a3053e0a5484295b520da1c7c17b85ef0d3617049c441d584ae1204015824d04aa22ec42687d504b2103c1ff840d210a41ec840859b054217e411195b5001e47b475281d484af00ac126858b04b21674a3f93bf04ae41fc1b895b5033e23aa1b8c2a1081e421212bc02b049a1674a3f93bf279e004412c840d21024944310837084ab095424d8b6e84ab093497f8499090108661308255210507569e1911480573cfc1268f1104ae2ad40158f43279e00e49df800f03aa3d047eb818d08120ffc2068f391e6e3cf432e865510723bc4a2441d59e7e09340158f43279e00e425c402b9e7e1a242598b6f043200e49df84cd1e7e1a242598b6f043200e49df8011001e3c4412b8ab509460a840c682972b6a3c9417b802b1e5e075420483ff081a3ce479b8f3d0cba19548e24219849a3c4479f84a30432088c2b8859b1e8213ac77582951e4a17bc20383fd08163ce479b8f3d27f237d479d8f350cde0e62275c24d0446166c266c40f1e8112ce1268f3f295632c47a084b30973103c9df44b3a9560a5414f80231e3912067a1945d210d11de13292dd0445104e2ca80d31d0a1d04b0794350bee3da47e9437191be3bcc4a4825f00790b4e01d84b283234bfc01d859d0cf646dc08d8e431232064400a8e3704723f6c364926f0c2a4d220c8ce43023646dc33d94db25fe00ec2ce81910be232d4adb88210b02529a118c2d3047208c21b6cab322f20fec8c542cf806e166c0a78109029a02140de886a812f0f0c1eb8f5a80c318b48eb8e5280b3025c02c8f012562403c030903f06da40f43218ffb04a6163c1b89003059e3acc444838d90064734716437180c240fc2078370859f0db41674371852a3e3a02cc3d700c240fc2c78097201e0db481e840f0c863e3c20583fd052a40ec81a9003071a31cc7fd805904ca0dc21c6c061207e103c7c783fd206a024401c857a86e351fc2b785711c42091a1b6c061207e0ff420790351f1e024401c8de30af50c3e24f819c812f018481f8097033a0c3c81e900f0c860db4780825f19bd0db604b803129ce1092187c7db1c4a3c042cb8097033a018481f858f00a20364187836d1ff6010c8078251080e103ca1d903708160ff47c78483091a40ec81a847f2071025e3ed8097207a49fc139842486db38947808051078e177c2d59032861f09a4961409781b2018481f836d1e02025c1878f8f016a02bc14a900f2006331489483fd080e40cc7fd9035206e3ee48d78417247603dc07f894f1b550db69bb8424861f0184207903e859f0f5481e428d8bf216bc97e942f16ad01860308fd702b904a60f584190a4a112a030c0611e0204a481d840d07f610147c79035206e0244a0380fd1aee074c9a34129854604a481e859b00c23c048078f8f232610242fc93f3206e18f402886550cba0a5c95890031ff6094c155828d2066014c42a428daa1a2b82094c0611c4a3c02030c3d700c2025c80782970546166c8018f8f2326037c204840d206e40ec146828f207a162c51a8ffb106e40cc022812912210a3e2fc865b23ea1cdc504818d1d0a175493b428da01e097c146865b20790a36807825b031a4082141c747272908c6147828d1fb508b60f9822d007204244b081fd03f21fc4118414986860522118d3cf274a05260a4926e845b0a7c08480b70fb6376c48f41098072258408d80f501ee03140f9822d04620414111829f0ade0424140c7db24ae0d143b68716846300e411680c9052a258408e80cb01ee03140f981f900a21dec97f859d27de02dc2ac913d0a060214286882b068605242fa8686845b07cc14f838c84571ff42834129a8761334094421d882611520eec5cb014a295c09b8a74839f142c5e88b9b17a62f7c5d48bb7178213bc1b68bd70a4e2c5a0a8c4b902a10716a4683f28347225c44c88910b1219bc27585bd0d290546a0993e0827f16b48a141078db20984a3440e582e223e2070c61b2761028e8e9882280df3ed4070911080934f3c0088eb68047050c05b94a680133894139930d00de3be40518023001210347c040239c4a09cc986806f1df2028c1498f410092068c6f18011001e00347c484a324d63dcc2048f8110723de401182ef1e96412473994f101ca106cad983f300a217f2072c273261a389407281072402269a083c273161e378c00881d51172195c77692111b1d03960e28379020e0c3c08f4023852638947a081a31bc6003c0118e7329e20df459440a39c4a01bc7a08273261a3be402481a3197a3d8c0518f892a0e128c0118139162204fc0a889a901ca0af41618f7916522d2432b865f2685054602880c916920afc594413f827e48044d4413f857a0b0c5948151169104e699281cf03be275c99c8e8c804701240d18de30046003471287651d120bfc32c8f4a814709cc986806f1c4a3d8c7a08ef90092068c6f180230022165c37680a302723d2c08882eb027e1f3c41e821d03be077210ec6ed04e64c341538de3001e32f42cb92c3059e08aa0eec0511352)) (q (ReplayFast.packedGroup 6 0x166ca6b8e81117a397402d8ee30a92151c71c824f075a0a5c722453380b63b8c1ff939c80b7103c6ff83fd00b63af21e3c5490a8e01141e383a680b702444908039052a102c76c805b1b8e4cd407e8ea7029e02ec0ce8a631da2123ca0887a3109236947128ee080b7248472e840b1db2391401c858f0122311429980bb01b24c5407f805b1d4e105c6fa80990aee50740fa894f077d016e01485490a8e01141e38cc5074e3b8442b87a90f6a16940388e3904b6016c7404533924206640e4819d14c623ac76844eda6ea3d9a208c03d2a0908f690192e483d300f48c741e59f824b6a0d4c7950cc5060610483da82f3516ca62412d825e2f0c4148bb88193277c11e8a8f019205e45ce803100ce00143c98e8d16620214604812f26e604b477f40c982f20324011823d18121e4c7468b310302314c1b78085151e04bc02c8373184e277c5ce803100ce4dcc6d38eff01ba0cfc0aa8c188303008c11e80c913be05741bf834325722e741618c4e819303240bc8b9d26e630220bcc23d2ae23132064cc4d01924c84547802313be30d40348dcf0a1615742088217089e2a3c01189df03be4cec598836701d63022064cc430046277c61a843d151e01a410b9333189e06046298179019106066e7850b042e2a3c01189df0a66471c6048b31189604bc8cc81810f861f840d441799b9e142c01189df087a2a3c034823d0f0618340bc8b3123321f1c451931703c905e63068dcf0a16008c4ef843d047a252c62586ff03ca20fc0bc41e58f06228c463864b0e4a16ec344951882f308f4363802313be10f4547806904161f743e3850703ca07a4276817908ae04ac1be8cd28993185c3088fea86e3474c33442c98646367214cc4430c5a1e54334426ba91e0ada11ecc51186a137454740c989a63122011c023014a032462884dd186903263c98ce900461e4c109922f072630640118b3100463024052812f040e376c1b98c53119e309a011c213019202b401193a50f2600c41b8839282a71e0c98d40ad899e00cc01b81028047032410980a5059209ac081802326f60a6421240238426032408180af016a054c6ed86af015a0d142e5823d12a225746d581210a7e084c0648103013e48dc2b08023062a223cb1380d084d70294164826b26023674529426b8192084c018807904d62ba41cd95790ef2132442f456180a21582164c0511bb61abc0ce85650592343c6bd4565994e3b7c6bf42c99bb61abc0ce9267249a13746bd8b7d1a0a360c6e782070f06142c16445619c4a04142f3405f86d2017a2acc12f00b1132e50184cb09b258aa265caf709962bb228ec65108ce2bf2288d22b001a1c82287c50f270a14446ba450d806a25e2250c2e7008d0c3e250830e831f006c9ac86b1031e0fda283c20b2659140e1e78cd10e2913be2778c3d1df913be12d824f1df513ae17582ed033913363b98710897322ac41544b382e623b2240d2270e6a4c4a1cdc00f0735106e1498c888737006c7824399a5c60b147134235846a25fa1b8c29f020508f610992b7047a1dbc9f2829907250be697c80d323f50b3e1659588858f0344225428d868643aa140c33d02b9095e23587230989094e30d93bd0c361e242ec8662838f1864309878f01a65312076c1c701da3ce41298051143a34bc21b87951a3a0956316866884a703b479c8d310546042c21f8a1c838f3d0407684071e7103b60e380ed081e3baa076c1c70c1234bc129946506ee34740288a1d0862027c07687c107fa217499f8dd31869071e6978f411a1e2d940e38a1d01520a8c77541c79a5e01441468ad31e6e06341ff927d038e3baa129d05b1a5d086620b909083ab0a9ca0f88de83473ec446f8f5506ad04e624c849b033900ae12682c705865562002c24d006200ac01181a3005604e412e8ab504a60014011824d0b3606341118613001e102478c865d0caa0ffc2068f170eb255549b788390b7250344b8834482730014011809f0056093478f824f156a07543eb840f1e4e52ac0c682971e124b149038f2b055604e417b82eb0c3a08647a4413982722ca210cc59b044600447eb91b5127e0be20eac02b00460a840d1c40f12910016011802b04be09440d1825f04a2037c0ea8ffd005a1f5c0cf800483470a840d141d5849a52ac0d1c40f2159008e015824d0046068c0ea825304aa3ba42518039279e18720eac1a30046120c015824d1dee00e49e7947f0c3a0b3c2518f088347008c241802b049a3e8c12f825100724f3ca3f861d059e128c7fe4023805609340ea82190fae068c12a8ef71e120a8c97f89490c3a0a5401195151e5509560158219049a09741298ab51dd23bec0a18023015e0a0210cc02b0432094c14f8ee884330a7c77b41a383aa00ac126821904a63ba41518039052a51fc4a493cf1e1e15c432183fd081618742f793891e2e1d6438f81a301223a9478d421983aa00ac1268f1f1dee0a8c01c8949279e00f4205861d052a51fc04887590e3e0bdc795857129e20aac9108c130a5230220eac02b049a3e8c12f8251054600e414f9099215a088c9e782950ae215cc30e9071197e422c20390a7007a102c919922104321d62015c24d04aa07540158fb305460a7c14a803928fe447cada93cf0ae215cc402803d0816101c919922122322ce410cc41b2926375c73382e080570754015824d0432) (q (ReplayFast.packedGroup 6 0x48ec2b886d50db6105c6d88db5076e41d46d441cd81ea002c0148c7707ae06e442194af0f3a0f1c0e684871c22515c70b448791e25512211c00b0112108c01483d703720ff4a579508884702241fe8dc4824f12642a3812718ed073674b88f11c19044e2a485470786138443788730f3a212408941c981ea116c045c3ad0016022c6e4802f094602ac6fb81b9038738946d141b98946151c63b8173024f0f5ca5640fb87863b5c6f2408b875a002c07d8def091a52843d18849011631dc6d1408b875a002c7128df7091a528443488710a8e022a07dc3ad094e160409380fb1bd1049e1d68de1094e03d42a284f12a0229f43d281eb1ba21a046ec867d0692154c68540fb875a02241fe8dfa81eb002c07a849d126e0eb449480f50b72002c2438a11124503d62dc83ad12520224493800b01ea24cc01480fb09c6248a07dc93301f600e41fe8925012213c405d863b247503ee2c681990392073449b890b05ee1eca07ac3ad125216e40058089124e16f449b8491124603d40cc81c3037207347e7890b0e3e1544496812708460ff449240f587fa24940488d6701ea03ec018812112991246a508867114e124414f890a8b7b0eb449480390b7202240e4814f021203ec33545b98112249c205892e875b0eb404485a5881e249a2cfce251265160608e8e9c875b103c1d645698a9235742338d56876f15242a39510875b0224005802d093204ec1ff8edd1d720edc7518ed7075a371476684e387ae52ba1dbc089001604ec76e84990a8e0f0c46c884310921e7443983c709be371436d827784ee39fa1d6c5490a8a3b5c2d584171b8a0edc1eb8d2108ce347210dc5471c3a525ca42413b893202aa089c3ab074d02ae2a3813a81171b5c1ea84de81130a8c055808912520ffc49285f9011624c41f3859301a61cdc1d688da8117022427182a31252002c1ff8925015624ac2a285bb0db20f9c04585b91245022e2d282f30542242a044c0ab09c6086c005808b011200b415083ff02263ad473a8e8704ba1b6417983d50a67164446c920f108a15a444541138b3e022c00584e3054200b404480ab0a8e17e429981131d1e1b641ea84df29522362299ce7d051e39c420b83ef09e20f54a578e788227167c00584e30116164404482f30a66044c76594a10cde219c453869682270bcc39f84a702263872299c5f90b3e002c27180890156086c2a2825d0db214cc2c085a51d3616e627886f707aa35122d2d4a10cde219c45392aa8b03105c1f786f70b01167e045821b0016138c1ff840d011202ac7698e7b1d62097436c85f90a663a7c20b83ef0b3616049a892ad0c3d16062a48d5929b235a2044c65b0b2602ac04485808b1310342bac3c31d3d0eb63c38ebe8113196c10d8d890bf617e404580ab07fe39d471f808904ea09a46dc8e2b01be206a045c2a3001615d432d83ad0bf217ec6c48de91ba2022c427884318ee09d46d143ad8aea196c2c980ab075a16ac7e994f3223a187a1d6c2a30436138c2ba865b0b2602ac6f28589276e164c2a485470bce177c12685ad1b9a0eb414b8dd08b13164c6f285450a8e0f0c6a08d2f1a7246549b54575854602ac6ee84e30436002c6fb825d0db214cc6f285750bf217ec6f48dd10116216c4278809108622b445d82ab1b46373413393028aeb166c2ba80ab0b03057430f4575854637dc0558ddd00161b6430c86130cba4ca41ea85491a4e110c6a44533878a2e849fd40ab89c6086c151800b1432063431e861301560f9c32a865b0cba14cc6f98df707f637a42ba94d71b4515d62a4887b1cee379441b8dcc8a6718f42c8840d005a3b4c1ea94af11b23b2442294d70cfa1e846e0858304be167a1f3c929081a24ba055c18d0c260a8c00580ab12520ffc016892507ce13c449194af07aa034c49843e787de18b44f640ab831a184c7eb8a1909c6196c05583e70b1215242a28e490b0232721f3c65b054637dc32e8655001615242998e490f22148c1f34533854637dc2a3844b09da0f5469c44ed860e1fa427b870f09e613b2055c21b09c628640c686130caa196c32e85331fae0ffc06f80a90aea02aca6b8db88aeb15d42c0858983be14f22c0c00b0a92151472487911aca1a3c6b145758a9215d472485230a4e2dca2bac0510aea077c5bc45758016151c2958b8d17021a3c72d90f48a6701442a485470a6615d451b8a3f1462119c18387e909ee1c3c276c5b709d915d60288e490a4628aa299c0510a9215145228e49145d138e24c800a84370a8c005821b1ba90a3e1e288d9049f47e49fd421b84361034728421b926a166c2a3802d09320ffc725828f1caa04ee1ea8fc311b1044e36d8547033e05d42719319027502ae2fc85490a8e28640c68fd7182a195432e80ab060e32b42218c9a8157151435e84f71c9232ba02dc3c527f5002e02d8ee3273a0ffc75e805b1dc624842068ed900163a9caaa8417002a020622586bd0aa64db2005c40d1db20ffc75e80811b8e009402d8ee3008a0f1c42b87bf052e391410d80890016093c72e8ed101be044c08a80ab033a011c0cc94a6849f016c77180811b8e24842a2873f094e13c40ce83d702e62b5a040c24f00a62484748805b1dc615242cd80350a663894a6b80811cba3af47708e8104ce17e410c93fd082e116471c88d11c8a205415586df188d093e02d8ee31d4e) (ReplayFast.packedGroup 6 0x1af42aa8553091f07d49b6448981ea00b47668e691dba049c242929b0845070e2a485471aa60e7468f41238a8e0e746b8403387ce002c8db94dd0066070c091800b069a15242a3848923d6347a244c00b069a15142a3841726ea34dc3958d3882470f9c00591b729ba00cc2a2854702464ee424b848f1a6d048e00591b729ba070c091421981ea103c2068ed48387002c2a28547095612a40e14033801646dc1f380f5091200cc25491eb04321622019c4a300160f9ca6e867b236e4d74006800f0066133c36484e30d661c343c393c926aa10641f944e3801616642ca8edd07b23712267c67b114a4fb42a685990d164caa251c40f01e9125e2a485450a8e47ac6ad41238246003c9ae41238cf646dc23e86d302d2048c20b84c68247112c1f9812326a9123e20b9374891319ec8db84ab069a4d7401981291ed647ac10c41299a6a4fb409494f887cf03d42d2800b091224dc1f384ab27d2151c24789230a8a12140058489126e0f9c707892d022a117c3d1884910d221c407a802d0daa108c26f83d70b3e24c2244c0f50b4a1224491848f87ce002c07a848f07fe2492247c5f91d4a006c310448981ea00b4005848f28221e8c424840f124e16641f3874107fe24949f980d3084624c2243c54510f103ee2ca80fa88cb1dac28e4081882e014c04043c596ea02a451641e78a9215142918b691a4211140548a2083c30d2c3659452839b125c05541c3a77247ac69b41c1807612ac2aa84ce829b002c34487610a9215140f381e10eb634846918d1d0a4e154c2928b631a5202a4aa48a1b06ce495a07dc5f927e63a1439887391d264af4a638a9108324b1a045d3fb0116370a07ac14d0386121c6f780f501f6372400585450a8e1674a538dd908c621b443487a30f6a21c442483c509be37dc36f88bb1bba20ec6d1414d838211946f2814d01f637240cc81cd091200a46d180530289122607d8dc9029a37cc0e180f508460e7c2058df70b0a37ec1fd939724b64fcc6f441cd829a37cc0e184871bde03d400585450a8e210c424886710e621f422e84df0a4219b436a840b0e3646b46fd41c188ca37940a68df3038603d40e6414d81ea11946f280fb1b9224a400585490a8a12ac01d8085029a0704435841f1aae149c6aa4487801603ec6e4847180764f5a07ac0fb1b9203d4005446581f63724005846501eb120c24984851be637bc33c87a51bd20ff407a446588ca1e7442188530f460f0c07d8dc9001615142a3803b27ae37bc22e845f0ac6000c1cf4465878603ec6e483b7078e4fec6e68da30d6e37da1f1c55f07c621ba1e2c0fb1b92002c7129345197a368c6e680a71bb9070e1ea83d7038637da093c673022a119207dc3c51bd203ec6f98487024e11c46fb4127878a37a42fc8127090612244218867282237bc49483d5049e379420b955507de005423383b888e312244248873078a37a407d8df31252151c2384489878a37a407d8df3005e049c24189290a8e102c6fd848910e6108c6fb847188e2196c8e4818d02ea3772244c3c51bd2214c07d8df3005e049c241812b001615242a38423095e37dc33c8471073e102c2af8dfb074a531c2d58de488e30f5c0e140fb805e049c2418929001612946f794110f4621242118df7082637ec2c78c9f073e03ec6d1442387aa4a021e2c02f024e120c00583fd1bf60fec6f98413094a37dc6f7828f87aa162ca619410839b24a42a4828e824f049c6f989290a92125c0e68df707aa093c6f2828f9a3a0fec20b8de8839b38940938df3092e300c6d14127893624a400581271b4607346f2828f1bf61d040dc8df706070f1412741b98b32196cb0781b8849f093c6d2428f87fa37a449485490a8a0f0c68e8d2d1a5e13c427c8555266611c4a3241cd92523a442a481cd1bf60ff46f48459082e16cc6ab86bd0aa61dfa0e6c929001615242a38741037237dc1ea8d1d1a5634bc2a985552666063457986aa8373196c68188db027717dc7b441278016151c1eb848902e637bc270867910e6212464f858f01eb51846fd40ab8a8e05cc1e587f5011715242a393a68113284474f400b8156022c0e6814f011603d400581b9011238642058e1e81eb002c24c81270156022c09d8dc101ea053c70c40f58112022c76a80f5001600bc1fe8eb101224cd474f828f1da63aac71783b70f3a210c1e1830282770224211840b1b8a04ec7128edc8277002c017813a884702ac09380890816053c70f43ad829e3872093c08b039902ae04580ab024e0eb407a808908450eb61d68089090f102c6fd412781ea0eb46f980fd1b8102ae045848700161264014800b0a8e31dc1eb8127015621240bb887309be1b542058e7b0ac23b4a243c0290112002c76a849f024e02ac0bb8edd001239fa211c0fd039107361d680891bf6102c6f941c99b82102c6e241059c3e0ff4708408b8392022c07a81cd2592108c005821b020a36e40dc8e10843700a40178da6820b03d407f8051001612642a380ab092252bc46c884910e6137c36d84870372086c70b8e0b27f204142fe4487890e369a248c3d70786370c6da84170b56026475641cd801612640e4808b01ea108c0e68db911e2369c01780ab1b86121c1e18db5091b105c87f8099089615540fa44878016126401780ab1b8603d42a38303295e210c4248dbf0f3a21cc27893f909be)))) (q (q (ReplayFast.packedGroup 6 0x102c24183c30006002c091821b073e210c3ce83c71b7e12946e041298246002c70b84a51c31048e00584ab09523b2208bc0030016248c499858f07fa19e41e389250f3a210c64f840b126e1e9449740fb8c12000c019800b07fa102c2c78123078e1e7442180fb1d92327c08b8e1681f7000c091802907860f1c3ce8843073e215c3da80fb0016327c0828e191c5e325c0538128824700cc6df8dc108fe36e207dc3c30016165401483c7008a215c3da80fb01b20144038824d1b1503ee1e3879d1086000c01980fb1d5e3b2464f88f11c2d03ee1e3879d108600cc64f81051d62386404880fa820b00cc23f8a11020903ee08e8753155503d615180328133492470140038a9215142a384850786026422f845d0006048a04cc5490a8e21a43d1885110920e941d3855f075500ce0198099037203d401685490a8a151c24283c301f6117c22e8123800e158c17e83a681f702640dc83c30066121407a802d0a92151c43487a310a22124a4883a4806702640dc800b07ce048c0c280fb0aaa07440198e1709360c0c1e181c31d9502661f38123030a03ec2aa8553082e026435e848e8373002c1f38123030a03ec2aa81d1006603d40168e0d03723a6c24d828f1d4107462788757219d06e60198e0d093606e400581c38b2a03ec1f381850aa603d42a281c31a5a48340f341c381f60614091800b0a8e148c29284f103c234aa0dcc12307ce061407d855507aa12440408ea101ea002c20781a588263a8a0c2cdcf01f5053624d84931c31048e0e180f507fe03d4091840f1d71048e1f380fb024605342928523001615240c281b91a39061607d814d0a4a0f9c0058599024600cc70885230a8e110ca18818d263a39d4363817515d505361f380fb01ea002c2a28547029a0ffc2078eb90b321d040c28d6f06ca50c4363931c830b03d41ff840f1d720f9c07d800b0a62104c10c81e6829b03d41ff81238066126c70840fb8a8a03ec6a095570a8a03ec6ba854501f6350407a840d030a0534091418587ce15142a480fb1ac2105c2a38d85001615d425286cb090d053607d81850016534c0e141238a8a152407d81d91ac103ee0eb80fb030a0f9c07a800b0a8e0ffc20780a9024601440d28a3f03a20534511412387ce112c07a81d7081e151c0918349049e34e21a4c0f5081e0ffc0198e111d72067c1508e86849f03ec01983e7001613c41f484171d0a3a8c70f8e6b0696093c2ca8edc824703d420780fb07ce002c1a483e9082e3a14091434981ea103c1ff800b1d72104c10cc3d51d69075e07d818507ce002c2a4854717022ddc5358b6b073a2de425284dd17161a9c3658ac31002105c5d941d18c5a166432e865b0c2613b207dc18507ce03d407d821903a2075c5b5421987ce03d40288a2303af103410c83d50cb63b4a0e8c0a901e906962a48b77015228c207dc18507ce002c2a381d1034a2e045b581c304320e741f4841901f616645bc81c12b4a472c3f441a583a2069407a800b081a070c10c8e8b07d24ed20e8c185006603d42a48b7715ca074420681311c31069601980f5033e069470c41d1806615242b484af1aad06161a4821907ce00cc1a4800b03ae1d0c27181850c5a23bc32e85990c2625a41bc945f0d5a1b143bf8719095e13ec0e1418588aa06140e8434980160d243a086090a16138c34483c10ece1d842a2875b0702350429b8d97094a1c94462889f078a364c1ea8648878b15142a38d85001616641f388ef0c2625a41d7834a8703002c1a483e70a560fac1b2c74128b50d2627181d90a5600cc1f380f507fe103c75c8e1f082e13c47518645078634ba0ecc3e701ea15146a083ff081e053675c841702470f0c751403387ce05342258349029a00cc0e1800b01ea0ffc2078eb90e8251dc2a081d9024616649288509075e20421a4c0330692002a0ecc033001607641a4c4ab038507662a2956f029b002c0a684ab1b9d070e07a83ff081a3ac20a6c03307ce03d400583ff081e103475c8eb10e824da4743814d03730f540dc8eb4829b0f9c00587410066383c7308599025603d42a3814d088656949e095af263a0d9471f86c7069233ba094c4931cf500ce01981290431052e59f876d08c904a601983e7001616642fc81c1025212a40a580d30386454c1a581f1082e156c22541c381ea151c0e18d39081a0f5476941c380a20f9c07a85490a8e110c98283c48297002c1f385f9038216642a285472b4a06343a1873115221064183814b24c636120a5c14b03de0e52094c00b07ce17e40e08599006604a433c847d243213ec27e83070832256cadc960f001e0e04932412980160f9c2fc81290383166439c865d0c3d04a61f3800b0066070c20c8129024617e42cc81c10e620c1a091c547024507061f3800b0bf216640e041c38bf2166454881c1a8b6187a094c5f907ce002c2cc84432b4a1e2c39881d90efd00ce1f3800b0382070c22184a300661d042fc95a48067002c1f381c10832070c2a98fd9069a12ac01981290911070e00584ab0a8e070c091c1231a71070e1f381c1082e1064005834d095600cc07a91c10d961db43b99311081e0f9c20c800b0a8a3b342448595090a0c1c1f48d748383002c1a684ab0386133c0e08549097e355a0e0c00b09560d3426783e70386130c0fe81c0899f133c271c44b07cd133e1f384978132) (ReplayFast.packedGroup 6 0x2342b641238efe1c3ca81411387ae3d1a074c3d7022501be074806e824326e46f88a4e822f147c527411387863c0a00dc7450e6a1d0c08987490d460a7c33d873d022e3f544b3837b003606c2089c113022f0dec9f841138226045c354885e822f19ec358837b29ba1bf2089d1eb06f647fa00dc7450e7a19ec170958f003504360d090108213165479141059f92091a00dc01b07ee13fc2b8818e81ff001455c4003800604b207dc003070d03de001891681eb000c44140ed80061faa06ec00301b9038e00187ec81671cf439a877e813302648888405223502662038446811f4a940b0408d80a609e2045d2d9154502269b08fd480e34904076405b8212053a027c49f2081012e32383b8808b034c0274037861a57e2019c5952575002e80f8278800700cc0058547006e00bc24d80030096011402d8dc307ae05cc01c877b000a13847198875008650da02dc0450066002c01c8273279d011602d80370006126c0178033053e01146d88db302ea0bc405280711b7e5044a40820080e3000c0058679094a01c40e4404587ae011202dc04b000600dc24d80330a8e370c73e8e5507ae05cc14f825b09c23a3c43a82f10faa1ed409e89fa8097000c01b849b005e108c025884302e605d46d88033001600e43bd8295054636a46d78dad071a3712001c03700163894001893126ee012c0ba892a809700dc24d802f0a8e0f54a568422800700cc02580030066247402d8db501fa02241ea8ea104ea020a044c0030066016c6da8037093600bc0058547053e4ddc7418e7102ea0bc4270887510e61f5442480e308460e7c74f8ea10b1e069202dc003006e126c017854707ae05cc270887310920e7c2c780f51d450116019829f006e05cc92f8ad8806f00cc005804500b600dc2548089011602340198037001612a408e942300410236019800b095219e423e800301223f8425e8a111d3e0fec74b408b84224bca044c033001612a408e8089011606f48cf40898066002c08e9219006e000c04680cf004215a402b84930111022e019800b095219e423e808b006e026404781b301750266019800b095219e423e8037040649c44a7408b823a00dc97981b3037a02cc4b081670405016e02280030066002c49b8e0d00b603f407f80f71b4e04841eb808b0132120c0a69441294a13d425e941c813315142a38d391a82119c697408b806603dc07f80fd0a9215142a385af1a3e348405a80af08ce30a468e84f50299016e045805b1b4e0f5c0228545013203ec08681051a82119c40f410580b6369c1eb808b013204340018e0d126e01142a48545020a34842338d1d029a15542a991b8820b000c7068105126d04360018e0d126e15242a38d391a3e041620b84431c220ff40c68e1e81f7016c6d383d70116026408280031c1a24dc00585490a8a348c6a08417083a384407d8ef0820b016c6d383d70116026400586eb0006383449b804508ae00cc2a485450a8e041469b8d1f034e105c9398e1128820fec094410580b6369c1eb808b0132002c37580031c1a24dc02285490a8a041469084671a3a05342aa91b8820b000c70689370016011433c8457082e0ebc70883fd07f6387c09489832a6503ee02284f307f6386204cce1d1b4e151c70581770dbe2b5456c8af315b9022e02d8da707ae000c7068937001615242a285950b56022c705817715ae2b64568870f083a110c7b480aa8117000c70685ab00161bb46c7405b8006383467f8032808b000c01980451c1a03ec67f80451c2e12140018e0d0a8e086c6d3809907ae3874045805b0b5605dc26f8e0b0daa363a04cc0451b4e086c70b848507aa022c04c81771c15026600585450a8e22ec42191cd10ce117c093810d1c1246d417f830d013103ee0228e17090a000c70689370066002c2a3805101fa086c6d38e0707ae022c02d817709be382c36a80ab1c3a39dc3f78e02815716542d585de8117151c24284e100b715142a3886f10e6219c424845d0ac60e7a022c0450066002c0a792ff015e54ea022c033029e0a8c05b81092a26485a001c00b0a8e0e84001804500b63dac045879d108603ec6df8ecb015622ec2e794b51c2d03ee022805b07423dac045879d108600cc00580fb126224cc05588bb126e124c08e914d125d03ee05580fb022e002c33c811328c20412055c05b008a126c05583031b85044e02d821b008a0e847b5808b0f3a210c089858b029a0e7a089c05b008a044a08bc05b043601141d08f6b01161e74421800b090612941cf858b022738746e181cd1da503ee00580fb0065016e022803300b6044c49880fd0759016e08980030016016c49193d9126d016e01980fd00b61e7444485a10226045c0918e0b0dbe4eec12e8e06822f4ddc0054113808a002c2a485470786126c18193771cfa05d427083e3022503ee01b93d6808b002c07d81170cf20114493807181a601c44b2813a80e350d4038413b8e061cc47b440458016045c33c804501a6259403885770b5250d40e0960680e325942ca8fd30276160a022c0fb030a0f0c00585950066036402880fd1cb2371401483c7008a215c3da8071049a09446c58e34830b03ec1e180330a8e06146e28eab1c6a0edc42988730246387c24d84e102ea09da0c2c0fb0246387c24d80aa8247053c019411781f6000c07a8ecc81f7389408b80fb0b1e)) (q (ReplayFast.packedGroup 6 0x71a024c78f25d615dc36285f3172e04a4317814103be01440248d9b2302374c1a1853d06ea13dc68041298f1e01442bb856f25d62e5c0ef862f028201246cd91811ba64934479834305364cec1ba81f10b6e46340d3827f02522aba0d3d3cb17b2201c1c141798c2601240a0878f0c3205e20d2ce9523d646e443f8ded1c2a0562081c58b1bd502760e89027020640bc04e865b034a3e340eb83ff204a0a0c8fa409da05a40340d38103205e027477f81a51f1a075c12f83ff204a17e4742819d0b36187c38d88d4834f06947c68103205e027477f81d1204e18f409a900d01be097c1ff8d8d204a20dc81141a5834e040e0d281d920ba3bfc081902d07b206f442287a103ae0744813840f1f1a163c8069167154a0ff47fc9023052a409420b94550ddd06962078f8d034a02440e241a5838a103c7c6803902060764126905d1dfe40b41ec81bd108e225442287a103a2409c2c7900d04f2190c552928b0b9a408c2b386d5082e46bc7dc860f2476253c38d8cdf08e63654adb819c820707642cb840f1f1a07448138103058a09a403e80da8207076477f83fd204a0f5c2078f8d201a00e40488ff90206069406c881283b3103c7c681d1204e116c0ebc1d71f1a103481541d7854640ac205902e83a310247c68407034f0a8c817409d8ad6027498081a6813b47c404182a31f1a102420683ff204e40ac812865d0caa51f441c84430efe38f404e41cf873653c20e6d5652ad90696021858f034a50ea0e2c3fd2049070612c93cc837b163c0d2839e834f11542ab9026834b120c20783fd0816101c7c690252056409c23f88f6832b1abc68a808503390616349819c809313245ac4013819609340098c712b1224fc1b980488027032c0028013049a061420d92e4830b004c0c286350196001412691c30f2604a492f839324ae07cc22a842c830b04a412680cb000a004c122909f0f26061492f925708a9061612680cb0026001420d8244825304a40658793002618b433182a1127d04a60658793002618b43318005049a0a5c64492e4820713bc77f82511ff100ce37193550065032e06580130f26040c0f9820f042e069422a821d0bae174432d807d02520cfc37383892c323f0466a870f20f214f40c2841703610616217951b032a0a9a094c1a50196040c10b84550cb617442eb821d0026093401887930252069c09a929d048e1b2400a8184825309340188128834b040c0f98013049a1e4c23d8e990b2e3f8c2f141038196004c12680310f2648bc081909f08f6093401585970a05040e3c983950dce0e4c0098e8d06fe305408184432c2a18b42eb807d1f821c3c29e8de30362003c09141038f260e541c9837f182a0dcc74680cb049a11542ad810315623f02081c24d1d32362438c852309ee5254042930d1f21032e009824d0062032c109930d020501de33882ef110d004e0098793049a01dcb0a81a5000a198c97582450c5231c4ac4859d130a1984a2341a580ee093401881a50a22069403b8013034f58543c9839503e618bc96a8947051620cc37a41a580ee014400995810f263a3403b85d700a2004cb0a824d034e378c986800f037a195c7e09291049a00c47c8924f1982069415e8992837b09343338629038a2d7a0d3c5d7049a491a0d2ca8d165e04bc6034143834a069c5304077837a0cfc3c98e8d049a01dc0028143283239349784143849a004c0de8077000a1e4c01881c3028607041c492e31d1a3dac0e693a908a6351c12680311ae60b0c83383df025e264a0e0c793054e07049834143849a0a7ca3f814324be07042ce92dd23522c541cc81cd992a0b0c4f841c3867e1f6c14f823c80ef06f412687931d1a00c474c86e70dda378c65e930d0b2e0b14558877f001a0044a4181c9038650cc03b95a70852008c15f8d3116f603a20e4c2b505264d0a0e1c24d006200ac2278502837b09340188793284a0e541c781bd03e60a4c0e18e990b2e0b144ac85030055070e1268031000a0e64135802a8383497c1c9821308a5004e0098793031a0a841c740138382093430c8613101a18bc3298005158a0cfc00941c1a13a112a0ded4252602114a009c6c92c76251400993c50cf61b320ddc7330e761dfa071d35f01c506e684b86648367179c88f41a7826204dc54f41a5826204cc5a141518b4205420d0c5c100623cfa09dd10f04c23ce205cd2fb0b2a1e249858f9e815b021410680ac80fb0a7c68c82a3261a1e3c331948f05461e3c98686630c5a56ac31493bd2c2a1da409d843100a20c8c05c940100fa57f4125800516b21bc433083971ed62c5c5e98ba917be0dbc09b904b00b216745f083732b12073a05cc0b90f1e4c3415191e8831f14fc6e7418580aa0904091842e82c31b24afc414d84ca3172094c78f026a04a402e8773181d04ee3fb878f027630143de413b80a2077ca00400380062c6a096c3d707aa3e12094c5d7212e1e3c09a86f515ea24e2010c5b3076a11ac010409da12e0274225812d23a64cba04ec21f212e18b4997862d2706207c2cd8613232a11ac14b82a1054604a40a3809d082e130426384a723650276067842f013a1902096d0970cca25145ca861b0c120a8c98782d90bf2372c150829706c653a499e93ca8253184c150861b103e4e0c225865d2a16509c2c1854b03761b3a093c0510f2e0e5a046d09700a2) (q (ReplayFast.packedGroup 6 0x448c7d888df203a1af4171936d0932001444240a79bb601441a194e72b6e50a4937867727be0e2cade40a1806201e4230409fa55e09c4085409983fe2f34103812f011f1e0c306938680331c044648018810f29d45428a7714ae29e428f82cd12ee292203bc60d0f061a3c04388b70c921d7403b40878d1e1d8c3af8d092c5901de92e872680eb1afc97d405b9502010e5ed84dd17f9009e62e8ac5085900060008e25004d00060138001202200bc9cc805b2226443c2c5859d29ae439c122847920f9009e0009399004e010c8874027941a016c889859500ee009c84b8357261e455416c402780b6444c01390d90cf648ac00891b51d6e01d41b9893e80eb01d42ca80da80eb1bb413980b90bcd009e5068077004e439c66e8356804f0b2c506807700024044013807480ef3ce4000901100720a7c6f190f321ce0bc403b90d902220a8c6f5858f222101de01c8de321ce0004808805b22260a7c87982f1013e16540b9867b052a0a8c9869111049a09a4259858f0ee225641048deb03362a1c08780fa80eb0d5c98780d31411016e0009011093a00bc02d80351c4a443c5ca86d7084601dc42290d90f42092c23b907d000a461a02dc5910002404424e86891e722834021817318ee37f48878843109a436440187b500b641f40538d3321ce378c01c8faf00ea093c0db4075800240440b987b314d2067c050910b21e647fc1aa82a1068e42d4942911080b73ce463b884d1062000480881731bfa4364134922b001a3a243b290e705fe1b6c17a8338804b0f848c34001804a444c0008f3915e231dc021884d221e1ed465e90e7014e37e483e4025804a02649f78356800338948878d6b21ce01d497f824d04ce41f49448889239a016c0008ac905fe0c048db90d880b735ac873807525fe099c83e8e25221e4a24446884b004a444420784231f5e120c0a7805b015901d66b58e25221e091c8894025804a38945068025197a439c79c8177054243cc03a911305e62a7a012c0752226443c36b82a121e6009424590e6804b166c1518faf2956093403a91132832535c83e8f390b4600940ba407585420a5c03a8087221e023c9bb8fd700864414242910a811f2e5487990e70322436447f82e518fa0a9493c835e810f0a8c14b92ff054243cc2cd803b2b8632f41348a0d21ce064483e831921b20c041728c6e80eb1b5403a910f01a61c0c83b40758daa1b7c87393771fae4d04021cf390b7622ec421880300ea404401d804321b2046c07290e7128241f4083911325fe167433d91b729ba08c418b89190472023c1a38821216a021c2f58284820f22ec4a0907d108a1e84424887307b2162c08386d921fa05dc98f84b709c9039608d803b0b7600a423b907d000a168c09482ff236a05d4889404380ea404401d8f39117621143d0884d0f6a0f6401480e521ce04ec09e911325fe1dec086824d20fa010c0e080730daa15746bd413d85da094209dc8bb109222641ec858b191e0434889867128090436873803b117621143d0884d0f6a210c43383d900524bfc3bd84a9049a41f48858043038250849ed40e580ea404479c88bb1086219c1ec858b0b7600a409d894120fa03946478249222612a4885858727b643f425b931e81cb0b9412840758256096c0958f39117621343da87d507b2162c2dd80290306439c09d8171128245f4039907d21fa001c09e931f01ca23a4178911321e619ec14f801b021a08347ef910d094a01d20c1c8bb109a1ed41ec85bb030643f491e907d000a51e20c1c8bb10861e740c18e3b2215060e2dd9205233a0bfc83e80050305096e8088f3902e6404486c81110b76281c2c592bf05d60946879829f049f0a841ab4247917a439c36c86890b762e5437b82468497439c34485bb04d9092636c853282eb1a2457884230dae3662094d44f1175040e2cb85ab034d009e013907d04d2443c86c82e70222281c0814027a1b20b9c088824d060205d479c802702e2010c09487ab141a01ca0bac275221e436418082e7049a09240ba86df067620b441791cd0fa604f4564424982564e62123cadd054a0c9c9809489199909161ea88fd26ca108a120c64b0f92466211ec593034d08760a1941684371abc912819c84330bcc178819c836b06d40df8202842343c41fe90f88297148c0a5410d821a3eba106d01105ea0b9c88995b721b108062bb8571034d079e0188f5683c3324c4fb8c0d196e32cc55380bf23a21f2428341d99d26069a025c41f0095075e082800483a31b745f841c7969a04c455641c586362f620dec54f1905069e2f290970bbd05e646e8ae7086e267a0a0c2091d8504a68e68819289a1932038c62f212e14342cb80db009318bc3c78049212e17442eb8071028248e409486c91faa33544c0860325aa481c532831c828301242e890970c5e3f048c0833f160a180c02485d10bae18bc7e0870f23c2034c156878f05a20b1a038c62f0f1e012402881411f82174484b8179160a180c4b5867d0dce3354b0c85d70e1e19fc37680312302535429d850f010a11a405281a700263cf480992e100e1069e5e18be9175e2c6cb0b8bb8832f065c1244179867e050602485d701a61e3c31781290d9202247ea89810cee1aca094c0490bae174484b862f160a251c0f6828b278901263c7862f25d605e43c792eb0bba01243c792eb1f56) (ReplayFast.packedGroup 6 0xd12177c62f00920b9432f859720ea4d0a176d2b9212e0c143c4861b1bc6165c986800f12b6076483a82a70e1a072499b42eb8dce3352172c0d312790b8e2d58b90858f26742208b0285633dec9cd8f951b750ab6980828a85372d84b1782c11a2106d60da8e4c847b16ac11e428fa1da102c874428b80a2527a142c477001a4152141d445243905be28f8d1682a70c3c8314077a60201dc10b938b00622dec92f837320b608e44d9849b014a05bc0b985cb02a60b0c0978b7f0c1a06347a0407796f64c04191925f06e60d9c10b879920b6478c218823913660a1414181370266297c5388a6f290e01dc52e85c1067a295a142c323014a05bc0a9812f2a4e2dfc5ad8077290e17045a8833d0b95054e5a28c7f02a632aa141c2a5038e136c52d8a9d04ff08240a9c0a902a509b6a95802283a33aa420383f922b1062e129925b0a16373c129850b03160742135c33501a1062e0c5820f297a02dc1be890484b7027c6f3425384d609b49688253164e144c12d8b1e84a709ac136851f0a2a094c5fa426b84da49a458d851f17d1094e13692d104a6096e52b84e904d6096a129c26d25a2147c54284e904a6134c5ef426d84da53dc28595e90a362f8c53f95430e160dfc1a7427789ba0342136c26d14ae2c6c26c8b1684db565c590426b89a62c5a12dcb1d02962c7a129cbf502962fba128c93b0b52169c05940b7816e053a127c6df01a1092e2ab800082471e1c0914203970a080a124c3cd1549018684b8060848f1dac26641ff886e07fa0fdc43d11cd07e60fc81fa8037006c4b940c9894e160205ac0510169008e01180c8848b15e4224416b82d61dfa101c2b1254507fe28a83e4835b005439741a58b2a12ea0c1d3af079d04960f881fd1bad039e103851f025e006206cc9890152295a068c2a517f2034411c89d281a3036406880e728f62c945418c0117f2085c5ee9567024a2ff49258323087a05a628f80ea824b2fe431e808e81cf343c5fc40d1a0b62fe204ccd0106e9024e3a586a106c1023e92f930100b70e241c5809f0106016c1be80d1299a049404780e70126142c04c855b14fd049654195911649039e02d816906fa533406882fb06fe0dcc1b3809f01060c8c0478093013226245428a5714f2037c07394f5035902660978cfc811f137453a405b813e016c0478099024905a61c4838b06ce179c04f8083064604ac4f792cd0aba22fc906843105f6034437d8a83150a01dc53a40d185f6344c0ff812f0349023e4f7855d013e113c04f85e707160e241b9837f06fa15746e78169068a016c0478be70796148c82180d11d9e23020b4c0830076113c3358183011d016e04f80830712179c02d8f091e7e27bc01d855d06fa024c227866b01aa275a02dc05b0133069404f837306fe0df46898d0d03fe065410381690132274a0d2ca830b7e29ea04cc1ff0412344c04c816983fe344c2df955d22721b0c0a58bd6824b2a044e8806917b5024e1a283890716027c1be8373024a024c42f881f034a373a092c5e70aba3ddcaeb89ef270646a400281691d9e47ac2158d07024a080a049c345013e0e241b982452bae114c9c1841f07623014998946d02d23b3c15b846b01262702122c4310bce0d1479f8389013e0c8c1be837f06e60d9c6e78523089e034452882dd1d9e1a3c03b8f87296624ec55b800481a30e2c1bf83732a360dd40688c89140216dc1898c91232108e63cc8215813e5092106c4550001070e1d19170838306e4309932f23a60d0c5cb41b7a61a19920cfc417092e112a0a9c60d02a506462c582448307107c7b5417188a605c20bad3830c5a14f43cb84ec82e346a4000413d8bfe180c7e0413b9a9e28a41608c408253055406e41238d464bb2088d2950109043e3c9893f2b123f541ac8e22821b10640914107a83618c431a866081f718bc315862d0d0656e2072c37306fe2d3a063d25f015a1152062cdcb2a061b448ad8202816b18bc3169530815f4e444c240ad813e1092053c797212e094ca248662813f01441098ddb031a027c14f80b7016a0a54116925f0fb64d3405380ad279e052419e9275271902b605b854a814f027c109829f24be01440c6822d016e4d343ed8ddb0a96027c14f925f0142084c05b80b51bc61f6c14a80af1bb616749e78149285219e493a8af91c3617b204fc0a100a206346ed8213013e4804a1993ad24062b0422280c7018a497c3cc8d0f014e0d9c05684810b3a4f7c9f5926f042a070c6e78005094a4b040258f6a815b02b410980a11582027c2228051031a4eb49019201018a029c3cc80e51b124bf492740e5818e032c97e860126da2074207932a81973bcc1f08410815b084c0508ac1013e1114028818d275a480c90080c5014e4e7c68787991bb602b4065808f000a0c4480e8ef304be1042047cba917b629ec5ef8b17178252fc103808e8197084c0508ac1013e1114028818d275a480c90080c5014e49142f38d8901964bf405cccc114f502b610980a11582027c2228051031a4eb49019201018a029c9cf8ddb015a2ac492285e71b123a642cb80091f822d9c2c18dcf12aa5192056c21301422b0404f844500a206349d69203240203140538799015a084c0508ac1013e1114028818d275a480c90080c5014e1e646ed94cb000a0c4480e88de815b01440c6919b018e111405080d91e82))))) (q (q (q (ReplayFast.packedGroup 6 0x22f47128ff1042a4fdc1ea8239015a096c6ed83732719085603c95830472085412d942a821701e408582a300f208b490b42498af216b4a5d424787de0fc42b8957a847f0dec67d42138a724fd42a04079842608e403c80ad053e2b020fbc5bf0b8603420c9cc871602030a080c70f0a0903f601d92a4801b00340dc80f9814e11d203dc43726ad01e603c8e250062539c37b807b01f2040413193011b3a19ac2a54081a9820bd4174900a80f322f405680f9006201ec14980791bb608fc93786790102167433a82712b6e50a48ef893b01fa04040c984c1098a11640fb41939fde0d42040cddb047e1abc252893b006201e403d82710b3a49bc33a93011b3a14f40c993830102470211fd3a50061061609981848223120c0888acb24c6120c9ca92950a81078665982af03c1086e00887a6827b2d4c25880768023027c1a1823f04361e4c92f839303e204e42cb8de3027a2ac40088d8900ee0b44881423f997a1e9a10dc15b0f4d0536042814c83ff240415a41e7ab5a04c40998b4682b71bb448781d904e6056a0e8c59504a2069a0e0c1d12476171a0c6c29f0af505ee228817a82eb1b2494e411d92ea3da2044c65b0cae1e2484b80890092586471280dfa53a04d203bc0030996535404280770006029406f80d316f23294097811d013a4dcc1938be319ae31b4ab18d2f044a008c1ae8069088222d208ec12f068604745f14077946e000ea6a80772602497c1a1808520b6034c0018a3d1396004c0ba4003867e0d0c191808520b60294069811d17d22eac0ba8373000505d6053860d202d0476009818c81a7035c08e8175023e034c51c801315de2dec042818d80ce2fea0bac1751b02416c6bc417582ea55c46bc41758e3604742b286af010a2dec0ce411d9a1e35e206bd52315dd034e04f8de715de34c406980d7023e01b404f8aa10bce079a06bc09f274a0ab2069caef194e4dcc19a811f274a35fa053c0a703be0632053c0d7031a2864309861b01a6425c1a1879703fe05d40e0803b01ae06340698085028e04741a1879703fe18b405384ac83ff112c25c83710001035e0e0803b01a6063484b80511c92460410b80d6838307fc0c680d3038200040c680d3212e4cbc2ae88c28383425c0e041ff81a60d0c84e818d0cba186c32a94490a95050e0a192670339034e069818c81af3934335868d01ad053622681dd0339034e069821705424cea069c18d0792186c66e80d30646077c0a68005043505360ff844b052e3224972814d067e575a10dc24717b107fe66e800c81a70f242ab80d309720f242ab84310c5a4cba0e2c1c500a22cd20b2c71b043504161b7855881bf2becac5400d801a4cbc3b7862f03fe037c0ef8104801b00342d8932e801b001401881350cca186430d89450c7a00343c788e30a86361c9b6891328460192006c665006204d430c8613128a0d143cb932f02ca21643168e412ba6559400680151c35037e11f80df0c5e4cba06fc031026a037c12483450aba575a124c6650c32238cabd947c847f0a8c33240dfab4607fc018866500a22d544818b9b138e0a5c16c8fa1066e0aac06f8fa8820b18b44a2805118ba041407d94011c9a2d544818ba9297e3e4a0ffc6650c32251400287971cc60412013d09f004d01567ae83e122b9009e1218055004d07d64728a60835f1e4c75f417d8b3a51fa0bdd1a906d903be160826c81c70f2c394877c81b307d421383be81731ad42bf406580ca09140ee4065823e0914018806300ca00c45ec8acf0a82414c1ee8f0680cb2b3c028807d0a8211bc4e74063823e157403e84311b9e085c9998245017201440419181067e0c8c92f836700c6038c92f855d0862373c2858217023e4ccc8c0806501b1038e2ae807d0a59036608f805107520dfc1b980d901c602a411f40e3823e01444ea89a51386585c4e24065823e01448c082172666373c2ae843124be0d9c03180830a460774042886306e601941d480d9023e014426c80031395019677383e11f2d018e28589c714f62ea458b94cd12362edc5e88b9b040e02a41c28155018207fc31380eb035e038c5eb806300ca1f7c3f287e702fa05ec291852510ba1f14463879b010a2f4c5ef841501de22247cb869304921cb205cc0510106085c2eb85d101a64ccc2ae807d0cae3f043878ce7197a493c05c40e186fe0382123cbaf164256fc4e78a7f03164c22122c1df023d089e3c78ff2823f047c021cbf71b9e14c40218b22823f2f945ed84d91501010e92f8a8106fe047c5d8812f06e62f2c5ff8217008627441048d3d0a16585c95a82cf1779047e5d8812f17fe066406881950de613545f9814b17d9010e732825b008502d64a9878d2429011609e82e5048a1bb43c780450cce0e2419f822706e60b6c05a811e848b425c18280510f2e0e2423d822706e6375ca9882e0844f425c11383450f2e0954ae44227a12e00c402886ed0dce1e3c2eb804523ce199c25c895b00020dfc1be833f0026091494e8bd914fe062c8528f7500d2089a030d09718ba018209ecde3001e003484b930d05de165c65e8e2503b21b9c3c785d101a60a9c09e829112d60bac12386570c5a390438a839303de07c4ade84c7122a280a0ecc2ef03b2165c84b830512b6034c45041d99b1e16a41008de3001e425c98691370b2e196c32f82a703b20a441ad8393121a) (ReplayFast.packedGroup 6 0x89497180c3187e135474a8c36845b03e41008f41081e0ff477592331e6d087610e80e517b2324c1988ad8843b077c10e833f01420394041802b17b2288c9748ad8843b039401580a117b2288c6a4808315b2019c26a8d390da6140477e881f007611ac0a3407b8056028403d83df24122d8a03dc02b00f6466200ec0e5138e00ac07c92eb000a00744ee407b805601ec568806717a103ce079899281cb0874129925f06e609541298dcf0a16497c1b39097001a4acc07c88230c5a10c45d2828d00a200ac1168b4f015202fc654817f10c233e467b8c7d157e148c26d80e484ab343c129c051212e1e5c07c8396843b425c07c80510f12416c1cb413b810a087402c409f81f24ef2021cd47260204ec02180d304a60df45b6809f06fe0dcc19f8a25192a08746a78cf52aee332a129c04310c9092e92d94d50d5d04ee92f8d468087010c09d420d8aae083209dc13b013e379c145413b808600ac125804308a901e603c84548087010c129813a8087094c6a193b316da373c29780431a9d094ea6c8d4684730cbc195832c807b08e412a840f007a3f2a11cc25504723f2c12d83ff22ae067c129425ba2c610347e54255a2ba096c12a916884b7101c8ae4255854610247e54253a29e00ac87b403d8472102c01e807922c602445ea803921ee01e4702914f005508e61519168844f03e443b408d80a2020c84b81b901f201440419097277a47c401a9301117a0234ae342158972112c06041b9a60203e411340c1801a03e40dc80c0836f00e46f140c1836e389410a823901f20304207800884a3389411cd0970a21085684b808f00e106060ad8071212e4f4428840c183023894060418183023bd20f8d359245903067f283d5018106061eb80c08287256c334407b815201ea09dc13b20b6353a09dcd430f3204ec7468b6c8277353411c8a25192a1e041b7868f01520602075c6af0285010e980832315b61574218851f0472289410b8c9506de1bcc0758d4d00ce4e2c02140c18056000205fc0bf018230ca085ca050882338200bc01729ca0ef207bc2df1946425206bc15b000902b645e839880570284015863d015a04ec06b810b17b2018c07b410ba4be2f6206bc02b0276029c3cb801301ae497c0ec839681af035c0f8837f0216085206bc01301ae289c15e8c3e842b035c46b41f181ae00ac0ef8b2f057a26ba085c781015a035c46981f106e608544c98a0b040e1bcc483810a842b1e0405681f106e6035c46982bd04122a3461286f3120e30e4a6c802283e3035c51182bd187504ee06b802b015a020c13e930106e604d45ec8c5d25ca004c210938281ef00ac05680d711a60dfc1b9836703be271c5ef8bc101a2533458b820904a6006206bc02b015a035c13e924b05263e0a06bc0a7174a023e024830503b2363c2cb829319b500ae05680d70056023c19f930117b100ae05680d70056271c1608b9b249a2f045db80f729aa2c5c53d8ba9064a055409440f7815a035c047c08f17b1035e056801301ae0d1406b802b058603dc4f840d780560b0c9808a22805702b45ed80130056179c926800519ea04ec64481db1a9e035c9808d4681af35343c08bdb0bce001451281f106fa32545b694870412332c48380d715b613543798d3b2662350a0f8c0a724be0a9c22991a90072053c3bd8285162a32520edc15d06fe496405382a703e60adc01c877b2c1904ee09d8d4f20b6351a09dca25015a2f6c015924d19ea09ec09d8b4b16d904ee6878d4681ef02b419f89c70056493450580f706d60da4514925b135d03de05689c7005649345058a25144e1e142e085e7132603dc511905b1a1e28a44d7868f0e021bcc14e810b9442536450e40f782fe26bc687837d0aae031c8ae40f389aa287a072cced290e330a056c0ad051a02b43cb909723a6028c053924b03e2039405386130c3255b413785d281cb02b484b80a3014e09f41b980a72602042a056c13b015a03dc10a80f303b6497c1be80e504aa33dc505905b04a2136c3798ced29b233c212ad25f06fa039410393010646416c116812902aa33346658ccf0f0a241c3798cc329b2331a072c0e524bd076e07b821501e6288c6648d4919e609540ed40f7842a03ccab881ab1446332407b8b6b02aa0c9c0948cf2815b085409d80ad2ae2324a10ad563067a4c0410a413ba73e03de9268214815b324c07980ad191a27c464a8c7d054a095463780c120b6082c3118785168632640bf870101ed03ceaf28ad92ac64934ab880f3153d04a6097836901b902b605690db050e04a4ab894d50fe6288c6498ad90a0233246798b6b136e055419380dc825302b4644827b06ea089414390db04aa04a46498c6f153e31f41528b4320b60c2c64c813b104904a6644827b025203ca12ad25b1a1e4e32094c129144633246798d4903b70c245b54129a4be4c0482d836701ca0c8c116812f03b633340948cf683b704bc980832324be0d9c1288b4b0152147c0ed8cf484a3333c1848cf881e72b64079905b270104ee41a8352821705749c640ad815a04ec82d8214815b406caf2871b042a55c4687925f2602042c1b3837306460cf409780ad045a03740aa8c170582332a116c9ff144e27c45059487145108566a3961b1445042e4d78b6d05822cba056ccf514160b0461240a18216028414f80ac81431ffc05080792b06)) (q (ReplayFast.packedGroup 6 0x22402494d50116056c3738011071201942d38639010e04f401d868d0d3219acb1380d90155021e03286390116169c04480110712056c024924d29aa552c043808d018201dc5658b8329050306233946f0969021ea6a954b00ca18e43198089011600441c485a729aa0cfc926819707360fdc1bf83670092004c08f8031014e021a046c0650c7202aa032c089011600441c486e702b60cfc3c9924d29aa01247e091e1011a03041ba80d5234216b403294df032e04f470981f88183022419f808b011a02ae01882d3009205ba046d1c30b560dd49a5408b81120cfc3c9803106c2470c0e480890f2600c41b0833f23860dd4045897d0092004c08f94d5014e1dd431b812303ba02148338169010a029c1b091c30736493492f94f106ce021e043829f1981022e3788cd928361b1c0454089811a02243c9839503e6523c6cd91aa811b02240188360811301240448793072a07cc15c8775021253ca044c0490589019608781b52349012602480ab0026019404680f90cae175cb0a8fc10e1e0604044863d03be036c031853d2415023632b81811c4a1e3c0f680c080cb1e3c07c866328364bfc3c7808d01f258543c786630c52261433080130c7a0192060cfd501bd02ae00980c101f20834015403d8156097c01e437b801e378a1bccadf17be019c15a42838506102490e42ad8e8a497a0fdc1fb086a0ab21a4c0a100f20d2401581e907b2299a1b8cf6b06db00ac050436b8c7a0074072834486cb13740154287887a10ec143436380562eec0b78e2686c33dac015435f89a600aa19bcdcf02810b4e38a802a841b071419b8433087a0ddc16940a18142083205fc0a1017d03ce05080f286bb0284527435b814228da09ec0a10279078605081e080070284001435981423dfa1aac0a1146501de05080768563028415842c781420b1a14dc0a1053505c60508170821702840854353814255aa1a7c0a1269d045e0508116824302840904179814205e2190c0a10641053e050814e869702845cc43498142155a19dc0a114e50b7605082dc86730284a9b433781424de2198c0a1278d0cbe05089d6865b0284528432b814227ca192c0a113650c760508e0086370284a004319814257ca18bc0a124e50c4e05093a88177028405d43118142265a187c0a1133d0c3605089da861702844fe4305814227c2181c0a113e90c0605089f685ff02844c642fd8142273217dc0a113490bbe0508a1485db028450942eb8142283a174c0a113210b9605089e285c302844d342df8142276216dc0a113d50b6605089e485a702844e442d181422652167c0a113450b2e0508a4c856b028451442af8142264a156c0a114350aae0508a3a852f0284520428b8142292a143c0a113f10a1605089ce84ef02844c4427181422812137c0a113c109b6050898a84c702844f4425b8142267212ac0a11331094e050898e848b02844d0422d81422752113c0a114a9089605089ba843b02844d641e38142261a0ebc0a1135506a605089bc832702844f3417b814226d20bac0a1137d05be050844e82d3028422841618142291a0acc0a113350506050817a827f18b4411408d81f21be2041c78f0ff101fe07c81a8806b0284718808d006a08340508e31260100d601a80a100fe014c041827500562d540508e3126020284718808d08a9038602980a1273502ae0558af901c102ae10d81411e66425c09f8f650156056209fc13f043605041398f4f0db60a941748f45212e1afc16991ba827f086c0a082731e9e016409f8f650db64e3a09fc141212e086c055813e82b3025c0154141a61a3bbc0a080f9081e3d8a0a0c5970bc616ac09fc09701c10396072804281cf05d409f40e180563cca06dc63d00a209140428064815f1e3c07c925524f24bac0b0409382ba014606d805101f2056c5d281df06fe4cec82d81ef19ca51ac15395f10c5a18ac31480930b3a02bc2c188a50cf2452c47040db81c20dfc176815c80a31fdc02840c381f233940eb4051801a089c028855503c5014692d80f9053e460c028940128d6039c06180f9053e1d44b09859512ea558406d40e781f20a7c3a8918302b651aa061c0f9053e460c84b946a80f701ec980833f042e460406084432566007492f81e303be0dcc1b382770646030c15e84d301ce05a4078cecf1665039e26e8c6a81870c8c05080c309ba2952061c0a1017e13744de40bf8a3e02fc26e8a16817f081c097801911f64ad40ab82cb02b2290a03dc01d26020cfca4d401d818208743ca84432602085c19f801d1a4e323456884d509b6347c68e920d117e4cc45b18d290de6348200ec21d26020cfc10b80a101ca00744c98a9f15ba01ec0f1933b03be0dcc56f836707be3aec55f868f0f0202a40a0407ba3022a3405080e5042e020c0608443005608b4050899301ca29ec01581e32676077c56f8367000a29840b78225101e030a00ec21d26020cfc10b80e50142030404184430f2a00ac03d89f1017e08b40f1933b03be0dcc514801d135e282c407851f0fce017a05fd301067e289c4f8821701ca078c99d81df06e628a41b383df01ce282a03dc21d26020cfc8c080c10886039401582ff041602fc0688b9b01e203940ef807a81e31f04405885d09aa064a05fc20b018208742219181017e4c0419f80e50142020c015806701e21f04405822d000a) (q (ReplayFast.packedGroup 6 0x144431801d2c1608e48e1807f21da4e0c1fe84c11f5a4394147857727f1014605180510025028e0518035212e18f443180e48147425c14680a28123024405d410d8062024a07fc071002502f664480128127024c0468f588127024c01c83fd1ea602440c640938c122efa043d30100f2112c84b810481071e042e080830ec61d7c8b986e081071e04327889d113622cc454808680b318c4303405580a6023496b821b19b1014e35180530fe6088a029c03b00a6024ca4c821f0021014e34e86a30106015407f87330e8a1a9492d878702de25b43bf8f690d8e04ec086914f00a62be202ac0ff0e661d1404986a524b61e1c087877f1ed2021409d8059017a0154a9f914e821f03fc3a087450d3a1a8c352925b12ce021402c810f0a4a0702087c09324b6079a07fc09301fe0ab408784d91925043e07f82ad154d03fe34e86a3021e1de43a286a524b6086ca67834301fe0ab4590869d0d46043c3a2821b1b36257c3bc86a5299e0d0c562800481ff1d1492f8369021e1d1410d8d9b0d3a1a8c4af87790d4a533c1a18ac501fe328c08b80051791045e65c849515fd03fe08787450436366c34e86a312be1de435294cf06862b1407f410f8e8a1ccc7788787071d024e3528092821b41848a7408392b604740414093812601da041c0f9010504262418164816b023405a40258dae0092025c1fd0095028e07c80a2820b03e409f40f381f2208a078c08d2be10026053800881bf05b400940db821a391a06cc3cd02a103460b182568187056c4ab402584b2009202bc20729f5012e02b804a80671ba401940c19fe20f6414140bf87a60f4417b89b0817b29b4220832481570d540fd8042809f013c305408da13a01ee03d80a705421e9a044c3cf005501ee2cd8089005602ac03d80f9014e0234045815d00f24f045dd8b54815703e405080f90bce00ac03c818280f7166caeb80bd015603e4053831f00f6022c798823b2a1e4c7c6cf91f329d6073434285f900f24a0c86a407b806201ec1e740bd81f20db2055c23d2bad023610080f9014e057446d408b806a09e2044c0f9014101ee07c807880a303e45d24049a49a0acc20090ee8033004c64480110056179c3a6816916a9004e0098049014e006403d925f024d0066044801324be0ce4044801324be014400c40898092004c00881d880f7004c92f80190672014615f82bd0515012600c801300920b0415e827d023d0126009804924be09f419c404980320afc009925f04fa0a2a00cc0490032004c008805100f60012028c04900260044028807b83b209f2028c04901f200640098ce50f2e077c99d827d1046030c0f780370c52005418d95bc80930064009925f2ab60b6200ccb9f24be004e024801900260dcc5d34049868e0064008801314ea2ebc03d835f17590066009801106e60cbc152863d00320af417f818900f61354181401980260cbc00882a5150e13540288c0a802701240ef80490126004c00c82bd0022022459e8b3b06e62964596948709aa03c459540898026006415e801101120dcc54b8c2f003e04a40aa815718423b3c62c40898032004c15e833306e6022454c8c31061204a461181571d9e316a044c3730092082400982bd06ce0044347878100a231546e7850b10be00ac054852309ba0f6c7618ac6810f1d5494b405186e63b3c1a28ec104a2001200cc0490032014404982ce80a30044024801906ca024c11340198026014402480f906ce004400c8373048a007c165837726020d14015806d017d0196122871b010a1abc0c282aa803301441b38065010e04bc10384d506e60bac28f8018810f095426880f280cb01941b982e9290e3b3c129406586e60144008806500f7518c98040658e36081c097836705da045c00c405180920dcc0498175002206a410e948703ae078c26a8ecf02f50126009836706fa0dfc1b982dd0092014417082bf04490146008832d0f021a3c02882bf05de1c040bf830f0de60a74145816109aa034c0a5829680a30c34380817f04da1e0434786f3053a0b6417284d50046052c137404980220cb43c082c3057a22e41048c2d120e034c54a86f309aa556c62f814b18ad004e0098049023e0df403240498026004404981df06e62c4c52b8b2103be03e41bb8b1905f600ac1a9843900f5004e00880d100260124049930106e629fc64084d512de2faa024c01100260d14191836700a20dcc0248a85045a2f3c09780dd02ae3b3c5f7404980260dcc0288199002203440248a790de604bc26a8bc9178e06540a58bc48093004406887810d1e01241b38087025e09dc0c580a91d85021e00880d100920d9c0c580188093081c104827680270044068836706fe0dcc16e834b067604bc103833929ee0062008c0490022004c04393010671021e0248011065e004c19d8087025e0c8c19f832101121a24045836706fe0dcc16e8ddf0695022e024801100260232044c0490022004c044808b011b497c19c408b80920044a6a80850076051ca72801306760cfc19081550646021c103832f07120dcc9a6834b017a0b34094817f0d820bf2044c0490022004c19d833f064205540538323010e0cbc044837f06e60b741a581292c2e142c6e7828481130124008832f00260cec043812f020a016416e8369047e0d2a043c0490022004c08f94d500cb2c3c16082fa8023) (ReplayFast.packedGroup 6 0x56c01080052995008600684f709e213e42da91af06e2154c2aa8202802f003415393fd26ce074c1b84015829e0054a9a80171ad6056c05383611f61005e01092ff002e0d0c49d401788e2005404284ab007639342ce8101028e1a3401080a7002e50a41fa81b080434bfc2ce803b002a029c01f84ab0d42010411b802112ce1a34a53814702322bfc022895301e101162bb85b3052202cc1534021802a393401f803b002a01141dd868d0041011600692ff007e1a842ce8041046e12ac238803b014e0efc6c885b301660a9c40b8605066d010601f86a125fe07cc0a4403f810a005612584ab1b9e00346b5815b014e0d24006803f25fe167412584a9095602dc05380410dd61b9434f834126aa160c00a9089076605a416a4015801a005404d8095054e06fc7e88801069e0b52020c4ab24b649bca148c7507ea00540a2403f801a35ac0ad8370807b3d0c38e8f3c803b007417b8007081e3e2a01cc01d005e389401e8039010100f6006802f1c4a00e441382930b2e02345b38a0d24fa2e442d581030bc607b4a79803d122a029201ec5db01ee181c20b831e807300342cb827305c6178a017c03510c5007600e808d000d00762368019853e497c016829f24be003403c801924b60c5c01f8013053e00e414a8091003a0a8c01e802e807f006400e8295007252dc4b1960c805f0154110802f1232572c11a402f81be00bc35080b4807b006401c829524b60c5c048801d054615bc2bc822f1232004c01e800d090600ac01a80ab015a00fa01ec2750b560b4a017c9532aa500660178019052a00e414f803d0162497c28c8909031a46fc19e800d0ed6487c14d403f94ce07a473b95d4807b003401c8091005e006414f82a324be242401a8349018e040c169402f9a7e00b600680a0805300340b84019801a0a54014829f24be0062014c00d02fa0074014802d053e00e400e817d005200bc058925f0a7900be00680bb0a620282016c523014100a60a784b4803b00a4125800d005a00a42ce829500720a7c1518091062e007402a802f0d6219d433b92610376037c6448b5d0466099c1348362805f05f4014401d801a497c2a0801d017a0502016c29f005200bc02a925b1a7e167401c86b10a9a19e401e8539005900f692d81ad017500be0148039053e4f3c48486ae805b00b40a79498805b00bc69f82a3005a001a017c02f0072496c048402f805e34fc151800724b600b2017c02f1a7e0a8c014859d052a00e405c800d0a8214e4026873302d20c5c18d8b8900b2510433c8967060d00be15191ee805b0034069860d1af900a600680290142343c151829f005200b401e802f0e0a497c6be402f85460a7c01e925f0a8100b60a78b6700530a7c0168909007e0a8c14f8295005200b4017925f022200340a780391bc61504234804f1c521a0457180410c8632cc03e894280832b340a9403f85460a7c014803d8ea21d2c0af925f042500be017800d01a6008c92f82c106b500be159826521dd00b60068029052a0a7c0a78013002200c4986947f0ae60acc926804903b6053401e802d01a60cc4161894309d60cac023402d829e04e2014c02903560042014cd0f103d007648486af0f1a1d3a004c00d0022179a003c0071e8222f484280071e8200240a78fb5005a35ac876802903220072014c009090a126488b84712245009600682c4801300240038f408013405c24d8008803b389488f4009a02e00bc0188d6b21da099c13a90850322447a003c3d7000e053c1ab88df1f620074014912318ee210c42488450f3a21cc3d08009222e540406482a68013009488f8009091a43b488081770db64a32012c6d7004a38ec8429101235e12dc26f4029801a00740a78029069a390c255911721be0454339803f223e108c06c88432202219c20b93fd08c605a415384e90e8a072c0c7403fa5fe09341a69117001212349a290ed220242140bb80e2803b12642429123069a445a003d017093605cc003835723de00e4048801d014a4d8c12d4007801a405c0b9849b07ae00a42188043055e0114003839f109a21243da887300e6139c12686d50b8206ca003c49b07ae05cc72b8007007e01044748199015208247da80ed0072024414f819b04210116006858b223e002498080a0803b0034000806f23de10fc01c809101a64d8c581400d80fe00740068051014603e446f80130056023c065401d801a007402880f91f7d007602285bb0372028c00e804504c2093a022c00d00a2028c07c841101fe237a00ec051001a01fc07c8ef2801b018c022800d00fe028c0388013015e018494e8c5d08622e4400e40af80fe011409a4063820a0032022c00d020a014405180f9008a197c0318d8f1bc6023c749800f002620e47d84063808a197c2e886e70bae0dec06d4045801a0a64022400d8146003407d80f30146003407d80af23ba44dc35c80cd062a1e5c9aa400d814602bc123800d001e56e41f9871303ca03ca006c0af014648ac0e7801301ca001410a800d0862028c31e886300c60daa072d4d70ae254f2057c07f014604d407d80f300e2094204fd5f91576090a028c05100ff028c018405180a206dc082829f24be085203ec69109d6011a028c05100fa04d43c780a305f202bc2eb929d01ce1b2437a867b0285014609a805101464a82028c00d0862027c09a80a301f2)))) (q (q (ReplayFast.packedGroup 6 0xcf4b17403f807a008c024827f05b1008e01e803f000601443c08022807f00f4001803f04c6343c13f8b3a807f1e0c01e8023806e020c6879301001a0cf4a4382df1656082c379890709aa3074011814b183500f601e8c2f15161374612403d800630aa01bc24d006e000c03f4037806e0934009805118c6416c61f85c31a1e016201bc03d009e0934009808d000e183404a803706fe00640ea403d8daa093400980db00920934009803d0daa00c403c804300a63cfa01ec24d011a00f482d803f0b821b541268013006201da01bc08d01061e34aee815d22c21c3401b80d6809f013c0338070812b0b6c0338a9881072e7c018905b174602dc009860d000e02544318b9a80ff004c016407780f23cfa031d4f306fe1e4c0d78db70afa181c03194b10a7a12b48c4807680fb183402b40418b5204941244021816a0c9c057401f801a007c1998329066a01140ae8bb5157a01048f282c11531007e0ae800d0042089c58682c1064e007c63591e519d501ae015807b002e030202cc263167631ac035805880db01ac036804480b310fc02c4073802e3dda02cc60d0481014e36a80d8809b0bd4250401f801a007c135404584b6085c3cc91e31db610c482d82cf00060914039860d0f060134022815900a6078c6088b8705a2231444f82af0b7e1924312805904d90136022815900a6078c28b807e808b096c029807d059e01141888325010a000c0844045808a10c429193aa808b003412d807d059e011410b80030f3209141c9839506e60cf4174948704a5011603e82cf04b6011413b801300a6078c1b780730006091419994f700990116022807f859e01f682d825a808b011492682e8808b0abc02981e30a3e01cc306807d04b61e0c897827b00fe052c2918255057632241688045038501fe157839d062101f602981e300e602ac306851f00b318e406a80730f06014c0f18c8918f209ec89782e880a7096c00192130622091426b82ae809b1a3c041400d809a003400182a500fe0162026c04d001a000c15280531ec2323a029c00d29b201f4306800d011a000c152878100a6497c0038d0f06ce0dcc0158099041209fc05481bc8133003400182a509ba296a03ec00d000601f4152404d801a416c02680990006120c357808516cd0266687800c809b00346e7925f0006416c24186af1a1e4f4c026407da0b6015c26e8aac80a7003400182ff054a1374182403d8026030a000c017000100360068323007a057465b403d807a2d1c02983010bd209fc606924d190900f6164800d801a02cc018400d80fa027c0598c9300a62ebc2e183010586003403d8f41000200a479f807902b6026c02a833f043602ec65b8099071218e48f08f55007902ce649807d0686526c553407d80fa024c04fc301192601a4553407daabe01f41ac82b1072101f601a809d012605cc553400d887e0034182405586fe0152026d05b0006003c241930124be0d9c1b9804d013e01f41928109061501f682d8003001e4c0492f848306e60d9c026809f06460b0c0a6833d00fa48945568b4d191631ec0aa813101b901f682d800f0f0a0d9c1918483033a01f405986bb0dc222bc45888a901a203140e340d1953a04c45a040c58e0203d431f87268167566454d409f89061a440ce8325026e033409982c314ae297c5389563080501f6241905b001e16fc075404d8646003c24180e30212089c68d8b0d17260b0c06e814d02aa0cf4675400f89060132001c2170f320e541a18011006201f4001925f014e0a7c7d8800f0e0d01f62ae8217110201f469e93b3014e03b4008879920b6027c050809b0dce086c14f88df03460314068841902ce1e7c0b5409f842e01f408388811a7a00c405380ed0022416c04f800710c60014059409f8aba1e6468093670eae0adc04f40ed842e48ba073c27300f1039600c82a681c7357c15240d98b8a02f2069d32703fd018e1f4844a80c3014c031832700c1017e16081210602017c193827080bf0c740f182cf256a0ba202bcadf1a9614d40698d4b056a010c6e7855d0a1610c406c8bdf06f2038c19f8c99199e055447a8c411a1e49345b88cf900ae1f6402f40e381a6352c6e7850b01b20de45ef80430056354406dc079034103666a5833d0686343c6678c991aa22dc492f837319f2017c16681870fc5034e9808d4a815b00ac016407f89ba010a026c0ad033a0424026807f004103360778324818f001c2038000804f005c01340c38c1a001a05ec1f7016d003600682868087003402140bb801a0782001c00d000501de00680768173003406940b7801a047a05ac00d058d02ce00694ca8163003406340af801a042a02dc00d00b501d60068074815b00345bd40ab801a05e2052c00d0d7d028e00682d68143003474c409b801a362204ac00d232d024600680c2811f0034aba4081801a547a03fc00d1dbd01f6006831280f300342f34073801a0c3a038c00d152901be0068b0880c700346704061801a2c0a02cc00d1551014e0068cb280a30034633404f801a064a026c00d197501260068c60808f00345c74045801a05ba020c00d161500fe0068c68804300346d04017801a01e2007c0a706ae237c053800f00a61d1439d82a726ce502c29481f0801f029c003801502b6218c007837d002d003e010853d03d6154ca1393cf0dca003ca814021801a) (q (ReplayFast.packedGroup 5 0x218c024400b8006088401a80010526074400d801100560d8402c805100160074022905b06a100763a2838b284d0046000800303a2023401a800f90c6001a001c00304e60044015800f001a00d405880be80070044006800f005600d4000800302063d4410c8096800700d4015808d000200f4a708af9003e000a008c00f001a023400c8035003a209c1398af9000d003e0148273002200ac149800d011a006401a808906c201641bf837d004a003a014c011006a00040138103010e0b4a013c293006a09e41b0931f17760dcc6714011801a023401c80068013416c035400385ee0272000c009009a4bfc026802f00120044000815b006a49f40018ad8800300240088001000a000c6cd8027005100be0268009002200bc050809b0b2a160c2d58e25172100be0048011005d01360468007001200440268055006232f44314055809a00ec004922b0ded01360068009002200e2004c009009302340034033806a3daa004c3430011009625a8023833e032a010c03512f50026004803507ae024a004d38b121207cc004829300460124012948e801324241b9938b040a01540d5800d2ae200d41498221043e00242ea82691ebe00843718033025649ec726808526d24f5c2358101287e017c0304033801a24241b9800904d255c40d58035052608847af8021012200cc08982e701d100ceab8800d0356242401a8293044200241348f5f053e00842ea808d010e2d7c02d8032804300841b98793011a36dc75f94f303da41e4303804d1c9a018c9ee404d809a03a4a07957e801300d40048d9b2a5a3daa007c0130686003c03382c1033a0c640328226801f003c05c400981160022033c2a90199008e069802280270aa4009405b8552028a02cc74d0045015e1ba802280a30aa406f404f8512008a024c2b70045011e037812f008d011600b83ce808701b4000402d805a005c169403fa602005a01ecaf929c21c7c09640078056010c016800720b601f201bc0110179002600280018002000c01b4001806200f4000802b001201a414240098056004405e8009038a01ca000c1c5000100f653f925f20b62a1402280b706fa0dcc52b827f14f100de92f805b2601008e01b939f004500de01b808300460dcc4848c632a822a4a011c03d0046012401b80831532013c54b8a9326020cf401f404f80062a4a024d05b152500fe00694871511008e011803f009231ac26e80568093008c01f803d006e020c82d807b18c60a041bf8c1f24b6003407282cd166e09ec3d68369274208a201fc0370106000c3f98c648047008c38d8037010600fc1078d9d2716012201fc023007e2cda024c0370106) (ReplayFast.packedGroup 4 0x2c00180e100320024431400b8002003c01a800d0016040c0738075002208ac0158f510ff6025a008c0010442002c0d380e7014a003c04680e5000600ec02082312375002e007808d01ca0884001803b0002004400a84712852022c0058033000d00460468007003e09940468035001e218c044803d0022015c92f844a8023000492f8011160d007e007800d006a006e57c94e105e60082007c00f000200d400d801f01ce00fc169401f803600d4007836080370a8401a800f1722001a007c0030002006c00782212832040c013400f8002006c01580350206003c6e78044801f0004081808b006a006c001803b039603240078088803b0a4c02c401b800600ec00d805d263e4b8c2db8019044250641498059203e2eec2e4811b01fa338cab280cf07da545a00dc0010206022c00d808d018e373c00b401b811a000c01d81cb0192031c007c04b071219aa005c5c9263e013c70d40038006006401a800f0016056c004800f006a000c005815b06c20224015808d00320884000802306a100461ae82c10101002e007802b0016003401a80010022040c7a880e905e2025a008c00f0056023400c803504f202241b088370195003e046800b0006088400c80350022056c0074011806a000493e80110402040c04780751722496c0d281f48023))) (q (ReplayFast.packedGroup 2 0x54018800100f2001402981f705260df449c804726b5001e04680070002000c01a807910c500260248003001200640538035000201e4096840f0a590026000800300f200d44318013001a006c00e80328007000c005905b000200d4081802c8007002c82d80ad0016416c92d800300120d6400b8e268013) (q (ReplayFast.packedGroup 1 0x1c015808d000201e401880431f0a00642078ef6800b001c001800100f200c400c800524be01aa002c003001a00242ce8007005600dc12f825d021a) (ReplayFast.packedGroup 0 0x50006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33697 : (runProg 6 (evenMask 217) (s33697,get4 s33697 0) p33697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h38 h44 h48 h76 h82 h86 h88 h90 h96 h100 h102 h108
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u98 := (R u34 Z1712 34)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s33697 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3510,Z7067,(R u1 Z3 1)⟩,⟨(R u79 Z755 79),Z4831,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1932 38),Z5312,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2743 113),Z6100,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3763,(R Z7316 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1044 u22 22),(R Z4934 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2135,(R Z5526 u90 90),Z2135,Z2135⟩,⟨(R u113 Z2955 113),Z6491,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z397,(R Z4100 u76 76),(R Z7537 u88 88),Z397⟩,⟨Z1343,(R Z5049 u76 76),Z1343,Z1343⟩,⟨Z2342,(R Z5689 u48 48),Z2342,Z2342⟩,⟨(R u63 Z3128 63),Z6737,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4720 u48 48),Z7813,(R u15 Z622 15)⟩,⟨(R u96 Z1542 96),(R Z5179 u48 48),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2537 113),Z5851,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3265 63),Z6879,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3569,Z7107,(R (R u65 Z34 65) u81 81)⟩,⟨(R u86 (R u82 Z903 82) 86),(R Z4863 u100 100),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2015,Z5441,Z2015,Z2015⟩,⟨Z2806,Z6164,Z2806,Z2806⟩⟩,⟨⟨Z249,Z3830,Z7374,Z249⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z4971 u76 76) u90 90),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R u34 Z2154 34),(R Z5564 u90 90),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z2997,Z6591,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z447 65),(R Z4332 u100 100),(R Z7565 u88 88),(R u65 Z447 65)⟩,⟨(R Z1393 u95 95),(R Z5069 u48 48),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2371 u48 48),(R Z5763 u100 100),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3196,Z6777,Z3196,Z3196⟩⟩,⟨⟨Z689,(R Z4749 u76 76),Z689,Z689⟩,⟨Z1765,Z5220,Z1765,Z1765⟩,⟨(R u49 Z2597 49),Z5872,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3320,Z6925,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,Z7127,(R u1 Z90 1)⟩,⟨Z963,Z4891,Z963,Z963⟩,⟨Z2049,(R Z5472 u100 100),Z2049,Z2049⟩,⟨Z2871,Z6336,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z309 15),Z3875,Z7436,(R u15 Z309 15)⟩,⟨Z1192,(R Z4994 u76 76),Z1192,Z1192⟩,⟨(R Z2236 u108 108),Z5597,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3037 63),Z6639,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z485,Z4464,Z7629,Z485⟩,⟨Z1429,(R Z5103 u90 90),Z1429,Z1429⟩,⟨(R Z2400 u102 102),(R (R Z5779 u48 48) u100 100),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3220,(R Z6804 u88 88),Z3220,Z3220⟩⟩,⟨⟨Z710,(R Z4770 u90 90),Z710,Z710⟩,⟨(R u34 Z1819 34),(R Z5248 u100 100),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨Z2665,Z6015,Z2665,Z2665⟩,⟨Z3392,Z6980,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z141,Z3684,Z7167,Z141⟩,⟨Z990,(R (R Z4911 u76 76) u100 100),Z990,Z990⟩,⟨(R Z2107 u33 33),(R Z5503 u48 48),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2906,Z6419,Z2906,Z2906⟩⟩,⟨⟨Z366,(R Z4012 u100 100),(R Z7500 u88 88),Z366⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5029 u76 76),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R u44 Z2264 44) u48 48),(R Z5647 u48 48),(R (R u44 Z2264 44) u48 48),(R (R u44 Z2264 44) u48 48)⟩,⟨Z3093,Z6707,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z550 79),(R Z4588 u100 100),Z7717,(R u79 Z550 79)⟩,⟨(R Z1496 u95 95),Z5136,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2510 49),(R Z5828 u48 48),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3239 63),Z6836,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4807,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u44 Z1838 44),Z5292,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2695,Z6059,Z2695,Z2695⟩,⟨Z3452,Z7015,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3525,Z7081,(R u1 Z12 1)⟩,⟨(R u15 Z760 15),Z4837,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 (R u34 Z1937 34) 38),(R Z5424 u90 90),(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,⟨Z2753,Z6119,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z200 1),Z3793,Z7321,(R u1 Z200 1)⟩,⟨(R u86 Z1052 86),(R Z4953 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u44 Z2140 44),(R Z5530 u90 90),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2965,Z6507,Z2965,Z2965⟩⟩,⟨⟨(R Z404 u88 88),(R Z4116 u76 76),(R Z7544 u88 88),(R Z404 u88 88)⟩,⟨Z1364,(R Z5054 u76 76),Z1364,Z1364⟩,⟨Z2347,Z5696,Z2347,Z2347⟩,⟨(R u127 Z3152 127),Z6745,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4734 u76 76),Z7819,(R u79 Z647 79)⟩,⟨(R u96 Z1644 96),(R Z5187 u48 48),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u49 Z2543 49),(R Z5857 u48 48),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3292 127),Z6883,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3578,Z7112,(R u34 (R u1 Z39 1) 34)⟩,⟨Z925,(R Z4867 u100 100),Z925,Z925⟩,⟨Z2024,Z5449,Z2024,Z2024⟩,⟨(R u127 Z2834 127),Z6260,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u38 Z262 38),Z3847,Z7381,(R u38 Z262 38)⟩,⟨Z1129,(R (R Z4976 u76 76) u90 90),Z1129,Z1129⟩,⟨Z2172,(R Z5570 u90 90),Z2172,Z2172⟩,⟨Z3008,Z6600,Z3008,Z3008⟩⟩,⟨⟨Z455,(R Z4376 u90 90),Z7585,Z455⟩,⟨Z1398,(R Z5088 u90 90),Z1398,Z1398⟩,⟨Z2380,(R Z5767 u100 100),Z2380,Z2380⟩,⟨Z3200,Z6785,Z3200,Z3200⟩⟩,⟨⟨Z693,(R Z4754 u90 90),Z693,Z693⟩,⟨(R Z1788 u33 33),(R (R Z5225 u90 90) u100 100),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2622 113),Z5967,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3328,Z6939,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3637,Z7145,(R u1 Z102 1)⟩,⟨(R Z967 u81 81),Z4897,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2076,Z5488,Z2076,Z2076⟩,⟨Z2880,(R Z6368 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z334 79),Z3879,Z7465,(R u79 Z334 79)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z4998 u48 48) u76 76),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2241,(R (R Z5613 u48 48) u100 100),Z2241,Z2241⟩,⟨(R u127 Z3051 127),Z6659,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4488,Z7664,(R Z507 u76 76)⟩,⟨Z1452,(R Z5112 u90 90),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5784 u48 48) u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3224,Z6815,Z3224,Z3224⟩⟩,⟨⟨Z715,Z4776,Z715,Z715⟩,⟨(R u44 Z1826 44),(R Z5254 u48 48),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2670,Z6031,Z2670,Z2670⟩,⟨Z3399,Z6986,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z159,Z3699,Z7171,Z159⟩,⟨(R u82 Z1000 82),(R Z4916 u76 76),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2112,Z5507,Z2112,Z2112⟩,⟨(R Z2910 u88 88),Z6443,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z372,(R Z4036 u48 48),(R Z7508 u88 88),Z372⟩,⟨Z1292,(R Z5034 u76 76),Z1292,Z1292⟩,⟨Z2295,Z5651,Z2295,Z2295⟩,⟨Z3108,Z6715,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z557 79),(R Z4660 u48 48),Z7730,(R u79 Z557 79)⟩,⟨Z1506,(R Z5152 u100 100),Z1506,Z1506⟩,⟨(R u49 Z2515 49),(R Z5833 u48 48),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3247 63),Z6849,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4811,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1911,Z5297,Z1911,Z1911⟩,⟨(R Z2699 u100 100),Z6071,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3458,Z7021,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R Z7088 u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z788 79),Z4844,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1977,(R Z5429 u90 90),Z1977,Z1977⟩,⟨Z2781,Z6139,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z227 65),Z3810,Z7335,(R u65 Z227 65)⟩,⟨(R Z1075 u81 81),(R Z4960 u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2146,(R (R Z5546 u90 90) u100 100),Z2146,Z2146⟩,⟨Z2981,Z6527,Z2981,Z2981⟩⟩,⟨⟨(R u1 Z414 1),(R Z4152 u100 100),(R Z7550 u88 88),(R u1 Z414 1)⟩,⟨Z1371,(R Z5059 u90 90),Z1371,Z1371⟩,⟨Z2355,(R Z5702 u48 48),Z2355,Z2355⟩,⟨(R u127 Z3163 127),(R Z6765 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4739 u76 76),Z7831,(R u79 Z658 79)⟩,⟨(R u96 (R Z1655 u95 95) 96),Z5191,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z5862,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u127 Z3296 127),Z6893,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3587,Z7117,(R u65 Z62 65)⟩,⟨Z941,(R Z4879 u48 48),Z941,Z941⟩,⟨Z2030,Z5453,Z2030,Z2030⟩,⟨(R u127 Z2846 127),Z6280,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u86 Z281 86),Z3859,Z7397,(R u86 Z281 86)⟩,⟨Z1174,(R Z4983 u76 76),Z1174,Z1174⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z5579 u90 90),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R Z3015 u90 90),Z6615,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z472,(R (R Z4408 u48 48) u90 90),Z7603,Z472⟩,⟨Z1408,Z5095,Z1408,Z1408⟩,⟨Z2387,(R Z5771 u100 100),Z2387,Z2387⟩,⟨Z3208,(R Z6794 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z697,Z4760,Z697,Z697⟩,⟨Z1809,(R Z5232 u90 90),Z1809,Z1809⟩,⟨(R u113 Z2633 113),Z5983,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3355,(R Z6955 u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,Z7151,(R u65 Z117 65)⟩,⟨Z976,Z4901,Z976,Z976⟩,⟨(R Z2080 u102 102),Z5492,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2885,(R Z6387 u88 88),Z2885,Z2885⟩⟩,⟨⟨(R u79 Z343 79),Z3883,Z7471,(R u79 Z343 79)⟩,⟨Z1260,(R (R Z5013 u76 76) u100 100),Z1260,Z1260⟩,⟨(R u44 Z2250 44),(R Z5628 u48 48),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u127 Z3062 127),Z6671,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4512,Z7705,(R (R Z511 u76 76) u90 90)⟩,⟨Z1470,Z5120,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5788 u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3228,Z6820,Z3228,Z3228⟩⟩,⟨⟨Z719,Z4781,Z719,Z719⟩,⟨(R u34 Z1830 34),(R Z5269 u100 100),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨Z2678,Z6043,Z2678,Z2678⟩,⟨Z3417,Z7001,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z164,Z3726,Z7304,Z164⟩,⟨(R u82 Z1010 82),(R Z4920 u76 76),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2121,(R Z5514 u90 90),Z2121,Z2121⟩,⟨(R u49 Z2921 49),Z6459,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z378,(R Z4064 u76 76),(R Z7514 u88 88),Z378⟩,⟨Z1300,(R Z5040 u76 76),Z1300,Z1300⟩,⟨Z2326,(R Z5667 u100 100),Z2326,Z2326⟩,⟨(R Z3118 u108 108),Z6722,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z579,Z4684,Z7778,Z579⟩,⟨(R (R Z1526 u22 22) u32 32),(R Z5156 u100 100),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R u113 Z2526 113),(R Z5839 u48 48),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3251 127),Z6860,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4816 u90 90) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1919 u102 102),(R Z5303 u48 48),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2713 49),Z6080,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3464,Z7034,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3553,(R Z7094 u88 88),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4848,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2006,Z5436,Z2006,Z2006⟩,⟨(R u86 Z2792 86),Z6155,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u65 Z238 65),Z3823,Z7350,(R u65 Z238 65)⟩,⟨(R u86 Z1110 86),(R Z4965 u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u44 (R u34 Z2150 34) 44),(R (R Z5550 u90 90) u100 100),(R u44 (R u34 Z2150 34) 44),(R u44 (R u34 Z2150 34) 44)⟩,⟨Z2990,Z6575,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z437 65),Z4188,(R Z7561 u88 88),(R u65 Z437 65)⟩,⟨(R Z1388 u95 95),Z5065,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u38 Z2365 38),Z5706,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3175,Z6772,Z3175,Z3175⟩⟩,⟨⟨Z671,(R Z4745 u76 76),Z7851,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5210,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2572 113),Z5867,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z6899,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3594,Z7122,(R u82 (R u65 Z67 65) 82)⟩,⟨Z951,Z4886,Z951,Z951⟩,⟨Z2037,(R Z5468 u100 100),Z2037,Z2037⟩,⟨(R u127 Z2852 127),Z6291,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u86 Z290 86),Z3866,(R Z7409 u88 88),(R u86 Z290 86)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z4988 u76 76),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u44 Z2191 44),(R Z5584 u90 90),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3024 63),Z6623,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z481,Z4440,Z7615,Z481⟩,⟨(R Z1417 u32 32),Z5099,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R Z2396 u102 102),(R (R Z5775 u48 48) u100 100),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3214,(R Z6799 u88 88),Z3214,Z3214⟩⟩,⟨⟨Z706,(R Z4764 u48 48),Z706,Z706⟩,⟨(R Z1813 u100 100),Z5240,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2645,Z5999,Z2645,Z2645⟩,⟨Z3375,Z6968,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3661,Z7157,(R u65 Z128 65)⟩,⟨Z980,(R Z4906 u76 76),Z980,Z980⟩,⟨Z2086,Z5497,Z2086,Z2086⟩,⟨Z2896,(R Z6395 u88 88),Z2896,Z2896⟩⟩,⟨⟨Z353,(R Z3976 u76 76),(R Z7494 u88 88),Z353⟩,⟨Z1280,(R (R (R Z5017 u48 48) u76 76) u100 100),Z1280,Z1280⟩,⟨(R u44 Z2257 44),Z5635,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3086,Z6699,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z524 15),(R Z4572 u100 100),Z7710,(R u15 Z524 15)⟩,⟨Z1480,(R Z5128 u100 100),Z1480,Z1480⟩,⟨(R Z2502 u108 108),Z5821,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u63 Z3234 63),Z6827,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z723,Z4800,Z723,Z723⟩,⟨(R u34 Z1834 34),(R (R Z5273 u48 48) u100 100),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2686,Z6051,Z2686,Z2686⟩,⟨Z3433,Z7010,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z173,Z3735,(R Z7311 u88 88),Z173⟩,⟨(R Z1021 u88 88),(R Z4925 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2130,(R Z5519 u90 90),Z2130,Z2130⟩,⟨(R u113 Z2946 113),Z6471,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z386,(R (R Z4084 u76 76) u100 100),(R Z7520 u88 88),Z386⟩,⟨(R Z1309 u18 18),(R Z5044 u76 76),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2330,(R Z5671 u100 100),Z2330,Z2330⟩,⟨(R Z3122 u108 108),Z6729,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z586,(R Z4696 u48 48),Z7801,Z586⟩,⟨(R u86 Z1534 86),(R Z5174 u48 48),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2531 113),(R Z5847 u48 48),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3257 127),Z6867,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4823 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 (R u34 Z1925 34) 38),(R Z5308 u48 48),(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨(R u113 Z2732 113),Z6092,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3500,Z7056,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,Z7071,(R u1 Z5 1)⟩,⟨(R (R u79 Z757 79) u95 95),Z4833,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u38 Z1934 38),(R Z5418 u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2744 113),Z6107,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3765,(R Z7317 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1046 u22 22),(R Z4935 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2136,(R Z5527 u90 90),Z2136,Z2136⟩,⟨(R u113 Z2956 113),Z6499,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4104 u76 76),(R Z7539 u88 88),(R Z400 u88 88)⟩,⟨Z1350,(R (R Z5051 u48 48) u76 76),Z1350,Z1350⟩,⟨Z2343,Z5690,Z2343,Z2343⟩,⟨(R u63 Z3139 63),Z6739,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4728,Z7815,(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5181,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z5852,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3266 63),Z6880,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z35,Z3572,Z7109,Z35⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z4864 u48 48) u100 100),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2016,Z5442,Z2016,Z2016⟩,⟨(R u63 Z2814 63),Z6244,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u38 Z251 38),Z3831,Z7375,(R u38 Z251 38)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z4972 u76 76) u90 90),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R u34 Z2156 34),(R Z5566 u90 90),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3002,Z6595,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z449 65),Z4348,(R Z7566 u88 88),(R u65 Z449 65)⟩,⟨Z1394,Z5070,Z1394,Z1394⟩,⟨Z2375,(R (R Z5764 u48 48) u100 100),Z2375,Z2375⟩,⟨Z3197,Z6778,Z3197,Z3197⟩⟩,⟨⟨Z690,(R Z4750 u76 76),Z690,Z690⟩,⟨Z1770,Z5221,Z1770,Z1770⟩,⟨(R u49 Z2598 49),Z5955,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3324,Z6929,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,Z7142,(R u1 Z91 1)⟩,⟨(R Z964 u81 81),Z4892,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2064,Z5481,Z2064,Z2064⟩,⟨Z2872,Z6344,Z2872,Z2872⟩⟩,⟨⟨(R u15 Z320 15),Z3876,Z7461,(R u15 Z320 15)⟩,⟨Z1201,(R Z4995 u76 76),Z1201,Z1201⟩,⟨(R Z2237 u108 108),(R Z5610 u100 100),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3045 127),Z6643,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z492,Z4468,Z7630,Z492⟩,⟨(R u96 Z1438 96),(R (R Z5105 u90 90) u100 100),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2401,(R Z5780 u100 100),Z2401,Z2401⟩,⟨Z3221,(R Z6805 u88 88),Z3221,Z3221⟩⟩,⟨⟨Z712,Z4771,Z712,Z712⟩,⟨(R u44 (R u34 Z1820 34) 44),Z5251,(R u44 (R u34 Z1820 34) 44),(R u44 (R u34 Z1820 34) 44)⟩,⟨Z2666,Z6019,Z2666,Z2666⟩,⟨Z3393,Z6983,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z146,Z3686,Z7168,Z146⟩,⟨(R Z992 u18 18),(R Z4913 u76 76),(R Z992 u18 18),(R Z992 u18 18)⟩,⟨(R Z2108 u33 33),(R Z5504 u48 48),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R Z2907 u88 88),Z6423,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z367,Z4020,(R Z7501 u88 88),Z367⟩,⟨(R Z1287 u81 81),(R Z5030 u76 76),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R u44 Z2265 44) u48 48),(R Z5648 u48 48),(R (R u44 Z2265 44) u48 48),(R (R u44 Z2265 44) u48 48)⟩,⟨Z3099,Z6711,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z551 79),(R Z4636 u48 48),Z7727,(R u79 Z551 79)⟩,⟨(R Z1497 u95 95),(R Z5149 u100 100),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2511 49),Z5830,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3241 63),Z6837,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4808,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1871,(R Z5294 u48 48),Z1871,Z1871⟩,⟨(R Z2696 u100 100),Z6060,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3454,Z7018,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3536,(R Z7082 u88 88),(R (R u1 Z18 1) u33 33)⟩,⟨(R u15 Z763 15),(R Z4839 u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 (R u34 Z1941 34) 38),(R Z5425 u90 90),(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨Z2755,Z6123,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z213 1),Z3794,Z7329,(R u1 Z213 1)⟩,⟨(R u86 Z1053 86),(R Z4954 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u34 Z2141 34),(R Z5531 u90 90),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2972,Z6519,Z2972,Z2972⟩⟩,⟨⟨(R Z405 u88 88),(R Z4120 u76 76),(R Z7546 u88 88),(R Z405 u88 88)⟩,⟨Z1366,(R Z5055 u76 76),Z1366,Z1366⟩,⟨Z2348,(R Z5698 u48 48),Z2348,Z2348⟩,⟨(R u127 Z3153 127),Z6746,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4736 u76 76),Z7828,(R u79 Z648 79)⟩,⟨(R u96 Z1645 96),(R Z5188 u48 48),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z5858 u48 48),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u127 Z3293 127),(R Z6887 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3579,Z7114,(R u1 Z40 1)⟩,⟨Z926,Z4876,Z926,Z926⟩,⟨Z2027,(R Z5450 u48 48),Z2027,Z2027⟩,⟨(R u127 Z2837 127),Z6263,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3848,Z7392,(R Z268 u22 22)⟩,⟨Z1130,(R (R Z4977 u76 76) u90 90),Z1130,Z1130⟩,⟨Z2181,(R Z5571 u90 90),Z2181,Z2181⟩,⟨Z3012,Z6603,Z3012,Z3012⟩⟩,⟨⟨Z459,(R Z4392 u90 90),Z7586,Z459⟩,⟨Z1402,Z5089,Z1402,Z1402⟩,⟨Z2381,(R Z5768 u100 100),Z2381,Z2381⟩,⟨Z3201,Z6790,Z3201,Z3201⟩⟩,⟨⟨Z694,Z4755,Z694,Z694⟩,⟨(R Z1789 u33 33),(R Z5228 u90 90),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2623 113),Z5968,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3351,(R Z6948 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,Z7148,(R u1 Z104 1)⟩,⟨(R Z969 u81 81),(R Z4898 u48 48),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5489,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2882,(R Z6371 u88 88),Z2882,Z2882⟩⟩,⟨⟨(R u79 Z335 79),Z3880,Z7466,(R u79 Z335 79)⟩,⟨Z1235,(R Z4999 u76 76),Z1235,Z1235⟩,⟨(R u44 Z2244 44),(R Z5614 u100 100),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u127 Z3056 127),Z6663,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4492,Z7665,(R (R Z508 u76 76) u90 90)⟩,⟨Z1455,(R Z5113 u90 90),Z1455,Z1455⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5785 u48 48) u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3225,Z6816,Z3225,Z3225⟩⟩,⟨⟨Z716,Z4777,Z716,Z716⟩,⟨(R u44 Z1827 44),Z5255,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2671,Z6032,Z2671,Z2671⟩,⟨Z3412,Z6989,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z160,Z3703,Z7172,Z160⟩,⟨Z1004,(R (R Z4917 u48 48) u76 76),Z1004,Z1004⟩,⟨Z2113,Z5508,Z2113,Z2113⟩,⟨(R Z2911 u88 88),Z6444,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z375,Z4040,(R Z7509 u88 88),Z375⟩,⟨Z1294,(R Z5036 u76 76),Z1294,Z1294⟩,⟨Z2300,Z5652,Z2300,Z2300⟩,⟨Z3110,(R Z6717 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R Z562 u76 76),Z4668,Z7732,(R Z562 u76 76)⟩,⟨Z1507,(R (R Z5153 u48 48) u100 100),Z1507,Z1507⟩,⟨(R u49 Z2518 49),(R Z5834 u48 48),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3248 127),Z6853,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4812,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1912,(R Z5299 u48 48),Z1912,Z1912⟩,⟨Z2700,Z6072,Z2700,Z2700⟩,⟨Z3460,Z7025,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,(R Z7091 u88 88),(R u65 Z23 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z4845 u48 48),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2001,(R Z5430 u90 90),Z2001,Z2001⟩,⟨(R u86 Z2783 86),Z6140,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u65 Z232 65),Z3811,Z7340,(R u65 Z232 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z4962 u48 48) u76 76),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u44 (R u34 Z2147 34) 44),(R (R (R Z5547 u48 48) u90 90) u100 100),(R u44 (R u34 Z2147 34) 44),(R u44 (R u34 Z2147 34) 44)⟩,⟨Z2984,Z6528,Z2984,Z2984⟩⟩,⟨⟨(R u1 Z415 1),Z4164,(R Z7551 u88 88),(R u1 Z415 1)⟩,⟨Z1375,Z5060,Z1375,Z1375⟩,⟨(R u38 Z2356 38),(R Z5703 u48 48),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3164 127),Z6767,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4741 u76 76) u100 100),Z7832,(R u79 Z659 79)⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),Z5192,(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R u113 Z2568 113),(R Z5863 u48 48),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z6894,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,Z7119,(R u65 Z63 65)⟩,⟨Z948,Z4880,Z948,Z948⟩,⟨(R u38 Z2031 38),(R Z5465 u100 100),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 Z2847 127),Z6283,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z284,Z3860,(R Z7403 u88 88),Z284⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4984 u76 76),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R Z2187 u98 98),(R (R Z5581 u48 48) u90 90),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z3016 u90 90),Z6616,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z475,(R Z4420 u90 90),Z7604,Z475⟩,⟨Z1409,Z5096,Z1409,Z1409⟩,⟨Z2390,(R Z5772 u100 100),Z2390,Z2390⟩,⟨Z3209,(R Z6795 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z702,Z4761,Z702,Z702⟩,⟨Z1810,(R Z5233 u90 90),Z1810,Z1810⟩,⟨(R u113 Z2634 113),Z5987,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3357,(R Z6956 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,Z7154,(R u65 Z118 65)⟩,⟨Z977,Z4902,Z977,Z977⟩,⟨(R Z2081 u100 100),Z5493,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2886,(R Z6388 u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z344 79),Z3884,Z7488,(R u79 Z344 79)⟩,⟨Z1273,(R (R Z5014 u76 76) u100 100),Z1273,Z1273⟩,⟨(R u44 Z2251 44),Z5630,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u127 Z3063 127),Z6691,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z512,(R Z4560 u100 100),Z7706,Z512⟩,⟨Z1471,(R Z5123 u48 48),Z1471,Z1471⟩,⟨Z2494,Z5817,Z2494,Z2494⟩,⟨Z3229,Z6821,Z3229,Z3229⟩⟩,⟨⟨Z720,Z4782,Z720,Z720⟩,⟨(R u34 Z1831 34),(R Z5270 u100 100),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2680,Z6044,Z2680,Z2680⟩,⟨Z3418,Z7006,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z165,Z3729,(R Z7307 u88 88),Z165⟩,⟨(R u82 Z1011 82),(R Z4922 u76 76),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2122,(R Z5515 u90 90),Z2122,Z2122⟩,⟨(R u49 Z2932 49),Z6460,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z379,(R (R Z4068 u76 76) u90 90),(R Z7515 u88 88),Z379⟩,⟨Z1301,(R Z5041 u76 76),Z1301,Z1301⟩,⟨Z2327,(R (R Z5668 u48 48) u100 100),Z2327,Z2327⟩,⟨Z3119,Z6723,Z3119,Z3119⟩⟩,⟨⟨(R u44 Z580 44),Z4685,Z7779,(R u44 Z580 44)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z5165,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R u113 Z2527 113),Z5841,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3253 127),Z6861,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4819 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1920 u102 102),Z5304,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2719 49),Z6087,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3465,Z7035,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3563,Z7100,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4860 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2007,Z5437,Z2007,Z2007⟩,⟨(R u86 Z2794 86),Z6156,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u65 Z239 65),Z3827,Z7351,(R u65 Z239 65)⟩,⟨(R u86 Z1111 86),(R (R Z4966 u76 76) u90 90),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u44 (R u34 Z2151 34) 44),(R Z5560 u90 90),(R u44 (R u34 Z2151 34) 44),(R u44 (R u34 Z2151 34) 44)⟩,⟨Z2991,Z6579,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z440 65),(R Z4213 u100 100),(R Z7562 u88 88),(R u65 Z440 65)⟩,⟨(R Z1389 u95 95),Z5066,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u38 Z2366 38),Z5707,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3177,Z6773,Z3177,Z3177⟩⟩,⟨⟨Z677,(R Z4746 u76 76),Z7852,Z677⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5212 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z5869 u48 48),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3317,Z6900,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3595,Z7124,(R u82 (R u65 Z69 65) 82)⟩,⟨Z952,Z4887,Z952,Z952⟩,⟨(R u38 Z2042 38),(R (R Z5469 u48 48) u100 100),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2855,Z6292,Z2855,Z2855⟩⟩,⟨⟨(R Z295 u102 102),Z3868,Z7415,(R Z295 u102 102)⟩,⟨(R Z1181 u95 95),(R Z4989 u76 76),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2229,(R Z5585 u90 90),Z2229,Z2229⟩,⟨(R u63 Z3025 63),Z6624,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z482,Z4444,Z7617,Z482⟩,⟨Z1418,Z5100,Z1418,Z1418⟩,⟨Z2397,(R Z5776 u100 100),Z2397,Z2397⟩,⟨Z3215,(R Z6800 u88 88),Z3215,Z3215⟩⟩,⟨⟨Z707,Z4765,Z707,Z707⟩,⟨(R Z1814 u100 100),(R Z5243 u48 48),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2647,Z6000,Z2647,Z2647⟩,⟨Z3376,Z6969,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3670,Z7159,(R u65 Z129 65)⟩,⟨Z987,(R (R Z4907 u76 76) u90 90),Z987,Z987⟩,⟨Z2087,Z5498,Z2087,Z2087⟩,⟨Z2897,(R Z6396 u88 88),Z2897,Z2897⟩⟩,⟨⟨Z356,Z3980,(R Z7497 u88 88),Z356⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5018 u76 76) u100 100),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u44 Z2258 44),(R Z5639 u48 48),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u44 Z3087 44),Z6700,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4576 u48 48) u100 100),Z7714,(R u15 Z525 15)⟩,⟨Z1491,Z5131,Z1491,Z1491⟩,⟨(R Z2503 u108 108),Z5823,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3235 63),Z6830,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4801,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u44 Z1835 44),(R Z5274 u100 100),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2688,Z6052,Z2688,Z2688⟩,⟨Z3434,Z7012,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z179,Z3739,(R Z7312 u88 88),Z179⟩,⟨Z1023,(R (R Z4927 u76 76) u100 100),Z1023,Z1023⟩,⟨Z2131,(R Z5520 u90 90),Z2131,Z2131⟩,⟨(R u113 Z2947 113),Z6479,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z390,(R Z4092 u76 76),(R Z7521 u88 88),Z390⟩,⟨(R Z1310 u18 18),(R Z5045 u76 76),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2338,(R Z5683 u48 48),Z2338,Z2338⟩,⟨(R Z3123 u108 108),Z6732,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z619 15),Z4708,Z7805,(R u15 Z619 15)⟩,⟨(R u86 Z1535 86),Z5175,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2532 113),(R Z5848 u48 48),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3258 127),Z6868,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4824 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 (R u34 Z1929 34) 38),(R Z5309 u48 48),(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R u113 Z2733 113),Z6095,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3501,Z7057,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3519,Z7074,(R u1 Z8 1)⟩,⟨Z758,(R Z4834 u48 48),Z758,Z758⟩,⟨(R u38 (R u34 Z1935 34) 38),(R Z5419 u90 90),(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,⟨(R u113 Z2745 113),Z6108,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3773,(R Z7318 u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1048 u22 22),(R Z4936 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 (R u34 Z2138 34) 44),(R (R Z5528 u48 48) u90 90),(R u44 (R u34 Z2138 34) 44),(R u44 (R u34 Z2138 34) 44)⟩,⟨(R u113 Z2958 113),Z6500,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z401,(R (R Z4108 u48 48) u76 76),(R Z7542 u88 88),Z401⟩,⟨Z1362,(R (R Z5052 u48 48) u76 76),Z1362,Z1362⟩,⟨Z2344,Z5691,Z2344,Z2344⟩,⟨(R u63 Z3140 63),Z6741,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4732,Z7816,(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5183 u48 48),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,(R Z5853 u48 48),Z2541,Z2541⟩,⟨(R u63 Z3269 63),Z6881,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3574,Z7110,(R u1 Z36 1)⟩,⟨Z917,(R Z4865 u100 100),Z917,Z917⟩,⟨Z2019,(R Z5444 u100 100),Z2019,Z2019⟩,⟨(R u63 Z2815 63),Z6248,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z258,Z3832,Z7379,Z258⟩,⟨(R u86 Z1122 86),(R (R Z4974 u76 76) u90 90),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2168,(R (R Z5568 u48 48) u90 90),Z2168,Z2168⟩,⟨Z3003,Z6596,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z450 65),(R Z4356 u48 48),Z7577,(R u65 Z450 65)⟩,⟨Z1396,Z5071,Z1396,Z1396⟩,⟨Z2377,(R Z5765 u100 100),Z2377,Z2377⟩,⟨Z3198,(R Z6779 u88 88),Z3198,Z3198⟩⟩,⟨⟨Z691,Z4751,Z691,Z691⟩,⟨(R Z1786 u33 33),(R Z5222 u90 90),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u49 Z2610 49),Z5956,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3325,Z6930,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,Z7143,(R u1 Z92 1)⟩,⟨(R Z965 u81 81),(R Z4894 u48 48),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2065,(R Z5484 u48 48),Z2065,Z2065⟩,⟨Z2875,Z6347,Z2875,Z2875⟩⟩,⟨⟨(R u79 Z328 79),Z3877,Z7462,(R u79 Z328 79)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4996 u76 76),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R Z2238 u108 108),(R Z5611 u100 100),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3049 127),Z6647,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z503,(R Z4476 u100 100),Z7631,Z503⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5108 u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5781 u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3222,Z6807,Z3222,Z3222⟩⟩,⟨⟨Z713,Z4772,Z713,Z713⟩,⟨(R u34 Z1821 34),Z5252,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2667,Z6023,Z2667,Z2667⟩,⟨Z3395,Z6984,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z152,Z3688,Z7169,Z152⟩,⟨(R u82 Z998 82),(R Z4914 u76 76),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z2109 u33 33),(R Z5505 u48 48),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R Z2908 u88 88),Z6435,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z369,Z4024,(R Z7504 u88 88),Z369⟩,⟨Z1289,(R (R Z5032 u48 48) u76 76),Z1289,Z1289⟩,⟨(R u44 Z2266 44),(R Z5649 u48 48),(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3101,Z6712,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z555 79),Z4648,Z7728,(R u79 Z555 79)⟩,⟨(R Z1499 u95 95),(R Z5150 u100 100),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2513 49),Z5831,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u63 Z3242 63),Z6838,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4809 u48 48),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1873 38),Z5295,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2697 u100 100),Z6067,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3455,Z7019,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3540,(R Z7083 u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z786 79),Z4842,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 (R u34 Z1942 34) 38),(R (R Z5427 u48 48) u90 90),(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨(R u38 Z2767 38),Z6135,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3799,Z7330,(R u65 Z221 65)⟩,⟨(R u86 Z1057 86),(R (R Z4956 u76 76) u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u34 Z2144 34),(R (R Z5543 u90 90) u100 100),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2977,Z6520,Z2977,Z2977⟩⟩,⟨⟨Z406,(R Z4136 u90 90),(R Z7548 u88 88),Z406⟩,⟨Z1369,(R Z5056 u76 76),Z1369,Z1369⟩,⟨(R u38 Z2353 38),Z5699,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3154 127),Z6747,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4737 u76 76) u90 90),Z7829,(R u79 Z656 79)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R Z5189 u48 48),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u49 Z2546 49),(R Z5859 u48 48),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z6889,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3581,Z7115,(R u34 (R u1 Z42 1) 34)⟩,⟨Z939,Z4877,Z939,Z939⟩,⟨Z2028,Z5451,Z2028,Z2028⟩,⟨(R u127 Z2840 127),Z6272,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z275,Z3854,Z7395,Z275⟩,⟨Z1154,(R (R Z4978 u76 76) u90 90),Z1154,Z1154⟩,⟨(R (R Z2183 u98 98) u108 108),(R (R Z5573 u48 48) u90 90),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R Z3013 u90 90),Z6604,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z465,(R Z4396 u90 90),Z7587,Z465⟩,⟨Z1403,Z5090,Z1403,Z1403⟩,⟨Z2384,(R Z5769 u100 100),Z2384,Z2384⟩,⟨Z3202,Z6791,Z3202,Z3202⟩⟩,⟨⟨Z695,Z4756,Z695,Z695⟩,⟨(R Z1791 u33 33),(R Z5229 u90 90),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2624 113),Z5971,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3352,(R Z6951 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,Z7149,(R u65 Z115 65)⟩,⟨Z970,(R Z4899 u48 48),Z970,Z970⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5490 u48 48),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2883,(R Z6372 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u79 Z340 79),Z3881,Z7467,(R u79 Z340 79)⟩,⟨Z1236,(R Z5000 u76 76),Z1236,Z1236⟩,⟨(R u44 Z2245 44),(R Z5615 u100 100),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3057 127),Z6667,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4500 u48 48),Z7697,(R (R Z509 u76 76) u90 90)⟩,⟨Z1468,(R Z5114 u90 90),Z1468,Z1468⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5786 u100 100),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3226,Z6817,Z3226,Z3226⟩⟩,⟨⟨Z717,Z4778,Z717,Z717⟩,⟨Z1828,Z5256,Z1828,Z1828⟩,⟨Z2672,Z6039,Z2672,Z2672⟩,⟨Z3413,Z6990,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z161,Z3706,(R Z7293 u88 88),Z161⟩,⟨Z1005,(R Z4918 u76 76),Z1005,Z1005⟩,⟨Z2115,(R Z5509 u90 90),Z2115,Z2115⟩,⟨Z2912,Z6445,Z2912,Z2912⟩⟩,⟨⟨Z376,Z4048,(R Z7510 u88 88),Z376⟩,⟨Z1295,(R (R Z5038 u48 48) u76 76),Z1295,Z1295⟩,⟨Z2318,(R Z5665 u100 100),Z2318,Z2318⟩,⟨Z3112,Z6719,Z3112,Z3112⟩⟩,⟨⟨(R u44 Z574 44),Z4672,Z7773,(R u44 Z574 44)⟩,⟨Z1510,(R Z5154 u100 100),Z1510,Z1510⟩,⟨(R u49 (R Z2524 u33 33) 49),Z5837,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u127 Z3249 127),Z6854,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4813 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1913,Z5300,Z1913,Z1913⟩,⟨(R u49 Z2706 49),Z6075,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3462,Z7032,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3550,(R Z7092 u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z793 79),Z4846,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2002,Z5431,Z2002,Z2002⟩,⟨(R u86 Z2788 86),Z6143,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z233 65),Z3813,Z7341,(R u65 Z233 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z4963 u76 76),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u44 Z2148 44),(R (R Z5548 u90 90) u100 100),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2986,Z6532,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z426 1),(R Z4176 u48 48),(R Z7554 u88 88),(R u1 Z426 1)⟩,⟨Z1376,Z5061,Z1376,Z1376⟩,⟨(R u38 Z2357 38),(R Z5704 u48 48),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3165 127),Z6768,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4743 u76 76),Z7839,(R u79 Z660 79)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5208 u90 90),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2569 113),(R Z5864 u48 48),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3298 127),Z6897,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3591,Z7120,(R u82 (R u65 Z64 65) 82)⟩,⟨Z949,Z4881,Z949,Z949⟩,⟨(R u38 Z2033 38),(R Z5466 u100 100),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2849 127),Z6287,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u86 Z285 86),Z3861,(R Z7404 u88 88),(R u86 Z285 86)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4985 u76 76),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R (R Z2188 u98 98) u108 108),(R (R Z5582 u48 48) u90 90),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R Z3017 u90 90),Z6619,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z476,Z4424,Z7609,Z476⟩,⟨Z1410,Z5097,Z1410,Z1410⟩,⟨Z2393,(R Z5773 u100 100),Z2393,Z2393⟩,⟨Z3210,(R Z6797 u88 88),Z3210,Z3210⟩⟩,⟨⟨Z703,Z4762,Z703,Z703⟩,⟨Z1811,(R Z5234 u90 90),Z1811,Z1811⟩,⟨(R u113 Z2635 113),Z5995,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3359,(R Z6957 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,Z7155,(R u65 Z126 65)⟩,⟨Z978,Z4903,Z978,Z978⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5495 u48 48),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2888,(R Z6391 u88 88),Z2888,Z2888⟩⟩,⟨⟨(R u79 Z346 79),Z3885,(R Z7489 u88 88),(R u79 Z346 79)⟩,⟨Z1274,(R (R Z5015 u76 76) u100 100),Z1274,Z1274⟩,⟨(R u44 Z2252 44),Z5631,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3071,Z6695,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z518 15),(R Z4564 u100 100),Z7708,(R u15 Z518 15)⟩,⟨Z1478,Z5124,Z1478,Z1478⟩,⟨Z2495,Z5818,Z2495,Z2495⟩,⟨(R u63 Z3232 63),Z6822,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z721,Z4783,Z721,Z721⟩,⟨(R u44 (R u34 Z1832 34) 44),(R Z5271 u100 100),(R u44 (R u34 Z1832 34) 44),(R u44 (R u34 Z1832 34) 44)⟩,⟨Z2682,(R Z6047 u88 88),Z2682,Z2682⟩,⟨Z3420,Z7007,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z166,Z3732,(R Z7308 u88 88),Z166⟩,⟨(R u82 Z1012 82),(R (R Z4923 u76 76) u90 90),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2125,(R (R Z5517 u48 48) u90 90),Z2125,Z2125⟩,⟨(R u113 Z2940 113),Z6463,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z380,(R Z4072 u76 76),(R Z7518 u88 88),Z380⟩,⟨Z1304,(R Z5042 u76 76),Z1304,Z1304⟩,⟨Z2328,(R Z5669 u100 100),Z2328,Z2328⟩,⟨(R Z3120 u108 108),Z6724,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u44 Z581 44),Z4688,Z7799,(R u44 Z581 44)⟩,⟨(R u96 Z1529 96),Z5166,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2528 113),(R Z5843 u48 48),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3254 127),Z6865,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4820 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1922 u102 102),Z5306,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2727 113),Z6088,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3467,Z7036,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3564,Z7101,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4861 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2009,Z5438,Z2009,Z2009⟩,⟨(R u86 Z2797 86),Z6159,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z244,Z3828,Z7368,Z244⟩,⟨(R u86 Z1112 86),(R (R Z4967 u76 76) u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u44 Z2152 44),(R Z5561 u90 90),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2992,Z6580,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z441 65),(R Z4240 u48 48),(R Z7563 u88 88),(R u65 Z441 65)⟩,⟨(R Z1390 u95 95),Z5067,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2367,(R Z5761 u100 100),Z2367,Z2367⟩,⟨Z3194,Z6775,Z3194,Z3194⟩⟩,⟨⟨Z685,(R (R Z4747 u48 48) u76 76),Z685,Z685⟩,⟨(R u38 (R u34 Z1723 34) 38),Z5215,(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z5870 u48 48),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3318,(R Z6918 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3601,Z7125,Z88⟩,⟨Z960,Z4888,Z960,Z960⟩,⟨(R u38 Z2043 38),(R Z5470 u100 100),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2859,Z6308,Z2859,Z2859⟩⟩,⟨⟨Z300,Z3873,Z7422,Z300⟩,⟨Z1188,(R Z4990 u76 76),Z1188,Z1188⟩,⟨Z2230,(R Z5586 u90 90),Z2230,Z2230⟩,⟨(R u63 Z3031 63),Z6627,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z483,Z4448,Z7622,Z483⟩,⟨(R u96 Z1425 96),Z5101,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2398 u102 102),(R Z5777 u100 100),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3216,(R Z6802 u88 88),Z3216,Z3216⟩⟩,⟨⟨Z708,Z4766,Z708,Z708⟩,⟨(R Z1815 u100 100),Z5244,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2656,Z6003,Z2656,Z2656⟩,⟨Z3378,Z6970,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,Z7161,(R u65 Z130 65)⟩,⟨Z988,(R Z4908 u76 76),Z988,Z988⟩,⟨(R Z2104 u33 33),(R Z5499 u48 48),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2899,(R Z6399 u88 88),Z2899,Z2899⟩⟩,⟨⟨Z359,(R Z3996 u90 90),(R Z7498 u88 88),Z359⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5019 u76 76) u100 100),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u44 Z2262 44),(R Z5643 u48 48),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3089,Z6703,Z3089,Z3089⟩⟩,⟨⟨(R u15 Z529 15),(R Z4580 u100 100),Z7715,(R u15 Z529 15)⟩,⟨(R Z1494 u95 95),(R Z5134 u48 48),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R Z2505 u108 108),(R Z5824 u48 48),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3237 63),Z6832,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4803 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u44 Z1836 44),(R Z5275 u100 100),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2691,Z6055,Z2691,Z2691⟩,⟨Z3437,Z7013,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3746,(R Z7313 u88 88),(R Z188 u76 76)⟩,⟨Z1037,(R Z4930 u76 76),Z1037,Z1037⟩,⟨Z2133,(R (R Z5522 u90 90) u100 100),Z2133,Z2133⟩,⟨(R u113 Z2952 113),Z6483,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z392,(R Z4093 u76 76),(R Z7532 u88 88),Z392⟩,⟨Z1311,(R Z5046 u76 76),Z1311,Z1311⟩,⟨Z2339,Z5685,Z2339,Z2339⟩,⟨Z3124,(R Z6734 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z620 15),(R Z4712 u48 48),Z7806,(R u15 Z620 15)⟩,⟨(R u96 (R u86 Z1540 86) 96),Z5176,(R u96 (R u86 Z1540 86) 96),(R u96 (R u86 Z1540 86) 96)⟩,⟨(R u113 Z2534 113),(R Z5849 u48 48),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3260 127),Z6872,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4825 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 (R u34 Z1930 34) 38),Z5310,(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R u113 Z2738 113),Z6096,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3505,Z7065,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3521,Z7080,(R u1 Z9 1)⟩,⟨(R u15 Z759 15),Z4836,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 (R u34 Z1936 34) 38),(R (R Z5421 u90 90) u100 100),(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,⟨Z2750,(R Z6115 u88 88),Z2750,Z2750⟩⟩,⟨⟨Z194,Z3774,(R Z7319 u88 88),Z194⟩,⟨(R u86 Z1051 86),(R (R Z4952 u76 76) u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u44 Z2139 44),(R Z5529 u90 90),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2961,Z6503,Z2961,Z2961⟩⟩,⟨⟨(R Z403 u88 88),(R Z4112 u76 76),(R Z7543 u88 88),(R Z403 u88 88)⟩,⟨Z1363,(R (R Z5053 u48 48) u76 76),Z1363,Z1363⟩,⟨Z2345,(R Z5694 u48 48),Z2345,Z2345⟩,⟨(R u127 Z3151 127),Z6744,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4733 u76 76),Z7817,(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5185,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),Z5855,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3291 127),Z6882,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,Z7111,(R u1 Z37 1)⟩,⟨Z922,(R Z4866 u100 100),Z922,Z922⟩,⟨Z2022,Z5447,Z2022,Z2022⟩,⟨(R u63 Z2826 63),Z6252,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u38 Z260 38),Z3842,Z7380,(R u38 Z260 38)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R (R Z4975 u48 48) u76 76) u90 90),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2169,(R Z5569 u90 90),Z2169,Z2169⟩,⟨Z3005,Z6599,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z452 65),(R Z4372 u90 90),Z7581,(R u65 Z452 65)⟩,⟨Z1397,Z5072,Z1397,Z1397⟩,⟨Z2378,(R Z5766 u100 100),Z2378,Z2378⟩,⟨Z3199,Z6782,Z3199,Z3199⟩⟩,⟨⟨Z692,Z4753,Z692,Z692⟩,⟨(R Z1787 u33 33),(R Z5223 u90 90),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2621 113),Z5959,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3327,Z6938,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,Z7144,(R u1 Z100 1)⟩,⟨(R Z966 u81 81),Z4895,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2066,Z5486,Z2066,Z2066⟩,⟨Z2878,(R Z6360 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z331 79),Z3878,Z7464,(R u79 Z331 79)⟩,⟨(R Z1205 u22 22),(R Z4997 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2240 u108 108),(R Z5612 u100 100),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3050 127),Z6651,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4484,Z7632,(R (R Z506 u76 76) u90 90)⟩,⟨Z1447,(R (R Z5111 u48 48) u90 90),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5783 u48 48) u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3223,Z6809,Z3223,Z3223⟩⟩,⟨⟨Z714,(R Z4774 u100 100),Z714,Z714⟩,⟨(R u34 Z1822 34),Z5253,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2668,Z6027,Z2668,Z2668⟩,⟨Z3397,Z6985,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z158,Z3697,Z7170,Z158⟩,⟨(R u82 Z999 82),(R Z4915 u76 76),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2110,Z5506,Z2110,Z2110⟩,⟨(R Z2909 u88 88),Z6436,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z370,Z4032,(R Z7505 u88 88),Z370⟩,⟨Z1291,(R Z5033 u76 76),Z1291,Z1291⟩,⟨(R (R u44 Z2268 44) u48 48),Z5650,(R (R u44 Z2268 44) u48 48),(R (R u44 Z2268 44) u48 48)⟩,⟨Z3106,Z6713,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z556 79),Z4652,Z7729,(R u79 Z556 79)⟩,⟨Z1500,(R Z5151 u100 100),Z1500,Z1500⟩,⟨(R u49 Z2514 49),(R Z5832 u48 48),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3244 63),Z6848,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4810,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1897 u33 33),Z5296,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R Z2698 u100 100),Z6068,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3456,Z7020,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3542,(R Z7084 u88 88),(R u65 Z20 65)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4843,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u38 (R u34 Z1943 34) 38),(R Z5428 u90 90),(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨(R Z2775 u22 22),Z6136,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z225 65),Z3800,Z7331,(R u65 Z225 65)⟩,⟨(R u86 Z1058 86),(R Z4959 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u34 Z2145 34),(R (R Z5544 u90 90) u100 100),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2978,Z6523,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z408 1),Z4140,(R Z7549 u88 88),(R u1 Z408 1)⟩,⟨Z1370,Z5058,Z1370,Z1370⟩,⟨Z2354,Z5700,Z2354,Z2354⟩,⟨(R u127 Z3162 127),Z6764,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4738 u76 76),Z7830,(R u79 Z657 79)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z5190,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z5860,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u127 Z3295 127),Z6890,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3586,Z7116,(R u34 (R u1 Z44 1) 34)⟩,⟨Z940,Z4878,Z940,Z940⟩,⟨Z2029,Z5452,Z2029,Z2029⟩,⟨(R u127 Z2841 127),Z6279,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u86 Z276 86),Z3858,Z7396,(R u86 Z276 86)⟩,⟨Z1155,(R (R Z4981 u76 76) u100 100),Z1155,Z1155⟩,⟨(R (R Z2184 u98 98) u108 108),(R (R Z5577 u48 48) u90 90),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R Z3014 u90 90),Z6607,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z471,(R Z4404 u90 90),Z7602,Z471⟩,⟨Z1404,(R Z5092 u100 100),Z1404,Z1404⟩,⟨Z2386,(R (R Z5770 u48 48) u100 100),Z2386,Z2386⟩,⟨Z3203,(R Z6793 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z696,(R Z4758 u100 100),Z696,Z696⟩,⟨Z1808,(R (R Z5231 u48 48) u90 90),Z1808,Z1808⟩,⟨(R u113 Z2632 113),(R Z5975 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3353,(R Z6952 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,Z7150,(R u65 Z116 65)⟩,⟨Z975,(R Z4900 u48 48),Z975,Z975⟩,⟨(R (R Z2079 u100 100) u102 102),Z5491,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2884,(R Z6375 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u79 Z341 79),Z3882,Z7470,(R u79 Z341 79)⟩,⟨Z1259,(R Z5001 u76 76),Z1259,Z1259⟩,⟨(R u44 Z2246 44),(R Z5616 u100 100),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3061 127),Z6668,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4508,Z7702,(R Z510 u90 90)⟩,⟨Z1469,(R Z5117 u100 100),Z1469,Z1469⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5787 u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3227,Z6818,Z3227,Z3227⟩⟩,⟨⟨Z718,(R Z4780 u48 48),Z718,Z718⟩,⟨(R u44 (R u34 Z1829 34) 44),Z5257,(R u44 (R u34 Z1829 34) 44),(R u44 (R u34 Z1829 34) 44)⟩,⟨Z2673,Z6040,Z2673,Z2673⟩,⟨Z3415,Z6991,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z163,Z3725,Z7299,Z163⟩,⟨Z1006,(R Z4919 u76 76),Z1006,Z1006⟩,⟨Z2116,(R (R Z5511 u90 90) u100 100),Z2116,Z2116⟩,⟨(R u49 Z2920 49),Z6447,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z377,(R Z4052 u76 76),(R Z7511 u88 88),Z377⟩,⟨Z1298,(R Z5039 u76 76),Z1298,Z1298⟩,⟨Z2319,(R Z5666 u100 100),Z2319,Z2319⟩,⟨Z3115,Z6720,Z3115,Z3115⟩⟩,⟨⟨(R u44 Z578 44),(R Z4680 u48 48),Z7774,(R u44 Z578 44)⟩,⟨Z1519,(R Z5155 u100 100),Z1519,Z1519⟩,⟨(R u113 Z2525 113),Z5838,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3250 127),Z6856,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4814 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1918 u102 102),Z5302,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2707 49),Z6079,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3463,Z7033,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3551,(R Z7093 u88 88),(R u65 Z25 65)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4847,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2004,(R Z5433 u100 100),Z2004,Z2004⟩,⟨Z2790,Z6147,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z237 65),Z3814,Z7346,(R u65 Z237 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z4964 u76 76),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u44 Z2149 44),(R (R Z5549 u90 90) u100 100),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2989,Z6571,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z434 65),Z4184,(R Z7555 u88 88),(R u65 Z434 65)⟩,⟨Z1382,(R Z5063 u100 100),Z1382,Z1382⟩,⟨Z2358,Z5705,Z2358,Z2358⟩,⟨(R u127 Z3166 127),Z6771,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z669,(R Z4744 u76 76),Z7850,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5209,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z5865 u48 48),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z6898,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3593,Z7121,(R u65 Z66 65)⟩,⟨Z950,(R Z4885 u48 48),Z950,Z950⟩,⟨(R u38 Z2034 38),(R Z5467 u100 100),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z2850 127),Z6288,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u86 Z287 86),Z3862,(R Z7408 u88 88),(R u86 Z287 86)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z4987 u48 48) u76 76),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2189,(R (R Z5583 u48 48) u90 90),Z2189,Z2189⟩,⟨Z3018,Z6620,Z3018,Z3018⟩⟩,⟨⟨Z478,(R Z4432 u100 100),Z7611,Z478⟩,⟨Z1414,(R Z5098 u48 48),Z1414,Z1414⟩,⟨(R Z2395 u102 102),(R Z5774 u100 100),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3211,(R Z6798 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z704,Z4763,Z704,Z704⟩,⟨(R Z1812 u100 100),(R Z5237 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2636 113),Z5996,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3372,(R Z6958 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,Z7156,(R u65 Z127 65)⟩,⟨Z979,(R Z4904 u76 76),Z979,Z979⟩,⟨Z2083,Z5496,Z2083,Z2083⟩,⟨Z2891,(R Z6393 u88 88),Z2891,Z2891⟩⟩,⟨⟨Z349,Z3886,(R Z7490 u88 88),Z349⟩,⟨Z1277,(R (R Z5016 u76 76) u100 100),Z1277,Z1277⟩,⟨(R u44 Z2256 44),(R Z5634 u48 48),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u44 Z3085 44),Z6696,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4568 u100 100),Z7709,(R u15 Z519 15)⟩,⟨Z1479,Z5125,Z1479,Z1479⟩,⟨(R Z2501 u108 108),(R Z5819 u48 48),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u63 Z3233 63),Z6826,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z722,(R Z4799 u90 90),Z722,Z722⟩,⟨(R u44 (R u34 Z1833 34) 44),(R Z5272 u100 100),(R u44 (R u34 Z1833 34) 44),(R u44 (R u34 Z1833 34) 44)⟩,⟨Z2684,(R Z6048 u88 88),Z2684,Z2684⟩,⟨Z3432,Z7009,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z167,Z3733,(R Z7309 u88 88),Z167⟩,⟨Z1016,(R Z4924 u76 76),Z1016,Z1016⟩,⟨Z2128,(R Z5518 u90 90),Z2128,Z2128⟩,⟨(R u113 Z2943 113),Z6467,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z383,(R Z4076 u76 76),(R Z7519 u88 88),Z383⟩,⟨Z1307,(R (R Z5043 u48 48) u76 76),Z1307,Z1307⟩,⟨Z2329,(R Z5670 u100 100),Z2329,Z2329⟩,⟨(R Z3121 u108 108),Z6728,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u44 Z585 44),Z4692,Z7800,(R u44 Z585 44)⟩,⟨(R u96 Z1530 96),(R Z5168 u48 48),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2530 113),Z5846,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3255 127),Z6866,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4822 u48 48) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1923,(R Z5307 u48 48),Z1923,Z1923⟩,⟨(R u113 Z2731 113),Z6091,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3498,(R Z7054 u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3566,Z7106,(R u65 Z32 65)⟩,⟨(R u86 (R u82 Z902 82) 86),(R Z4862 u100 100),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2010,(R Z5439 u48 48),Z2010,Z2010⟩,⟨(R Z2800 u102 102),Z6163,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z247,Z3829,Z7370,Z247⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R (R Z4969 u76 76) u90 90) u100 100),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u34 Z2153 34),(R (R Z5562 u48 48) u90 90),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2994,Z6587,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z446 65),(R Z4316 u90 90),(R Z7564 u88 88),(R u65 Z446 65)⟩,⟨(R Z1392 u95 95),Z5068,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u38 Z2368 38),(R Z5762 u100 100),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3195,Z6776,Z3195,Z3195⟩⟩,⟨⟨Z688,(R Z4748 u76 76),Z688,Z688⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5218 u48 48),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2594,(R Z5871 u48 48),Z2594,Z2594⟩,⟨Z3319,Z6919,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,Z7126,(R u1 Z89 1)⟩,⟨Z961,(R Z4890 u48 48),Z961,Z961⟩,⟨(R u38 Z2046 38),(R Z5471 u100 100),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2863,Z6319,Z2863,Z2863⟩⟩,⟨⟨(R u15 Z308 15),Z3874,Z7426,(R u15 Z308 15)⟩,⟨Z1189,(R (R Z4992 u76 76) u100 100),Z1189,Z1189⟩,⟨Z2235,(R Z5594 u48 48),Z2235,Z2235⟩,⟨(R u63 Z3036 63),Z6631,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z484,(R Z4456 u48 48),Z7628,Z484⟩,⟨(R u96 Z1427 96),(R Z5102 u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2399 u102 102),(R Z5778 u100 100),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3217,(R Z6803 u88 88),Z3217,Z3217⟩⟩,⟨⟨Z709,Z4767,Z709,Z709⟩,⟨Z1817,Z5245,Z1817,Z1817⟩,⟨Z2664,Z6007,Z2664,Z2664⟩,⟨Z3380,Z6974,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z139,Z3682,Z7162,Z139⟩,⟨Z989,(R Z4909 u76 76),Z989,Z989⟩,⟨(R Z2105 u33 33),Z5500,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2902,Z6416,Z2902,Z2902⟩⟩,⟨⟨Z365,Z4004,(R Z7499 u88 88),Z365⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5020 u76 76) u100 100),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R u44 Z2263 44) u48 48),Z5644,(R (R u44 Z2263 44) u48 48),(R (R u44 Z2263 44) u48 48)⟩,⟨(R u44 Z3091 44),Z6704,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4584 u100 100),Z7716,(R u15 Z531 15)⟩,⟨(R Z1495 u95 95),Z5135,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2509 49),Z5826,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3238 63),Z6835,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4806,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1837,(R Z5276 u100 100),Z1837,Z1837⟩,⟨(R Z2694 u100 100),Z6056,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3451,Z7014,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3756,(R Z7314 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z1038,(R (R Z4933 u48 48) u76 76),Z1038,Z1038⟩,⟨Z2134,(R Z5525 u90 90),Z2134,Z2134⟩,⟨(R u113 Z2953 113),Z6487,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z394,(R Z4096 u76 76),(R Z7536 u88 88),Z394⟩,⟨Z1341,(R (R Z5047 u48 48) u76 76),Z1341,Z1341⟩,⟨Z2340,Z5686,Z2340,Z2340⟩,⟨(R u63 Z3127 63),Z6736,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4716 u48 48),Z7812,(R u15 Z621 15)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z5177,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R u113 Z2535 113),Z5850,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z6878,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4828 u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 (R u34 Z1931 34) 38),Z5311,(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨(R u113 Z2739 113),Z6099,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3506,Z7066,Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33697 ok33697)
