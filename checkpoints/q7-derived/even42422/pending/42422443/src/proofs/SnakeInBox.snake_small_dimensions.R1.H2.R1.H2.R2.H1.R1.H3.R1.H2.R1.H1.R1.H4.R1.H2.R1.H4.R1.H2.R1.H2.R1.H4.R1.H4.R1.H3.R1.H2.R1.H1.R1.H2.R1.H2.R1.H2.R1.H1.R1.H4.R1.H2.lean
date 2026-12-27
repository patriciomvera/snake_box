import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s26425 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 57349) (lf 57349)) (node (lf 1035923583015338118) (lf 7896161310237346398232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8929206032956583854226) (lf 778300) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867109) (lf 107756703416368) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1812045835) (lf 89620398833688) (lf 1812045835) (lf 1812045835)) (node (lf 62126769446959) (lf 1135012667535654966) (lf 62126769446959) (lf 62126769446959)) (node (lf 68725718605901) (lf 9127198728) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599027) (lf 120959835799626) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013756563) (lf 131952334995532) (lf 12013756563) (lf 12013756563)) (node (lf 516155) (lf 8855392024062220468288) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 115458116829196) (lf 7315693637) (lf 7315693637)) (lf 8657969249)) (node (node (lf 4093812749) (lf 1008885487811264528) (lf 4093812749) (lf 4093812749)) (node (lf 99740291179273090748661770) (lf 8855446081551400173658) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429734148749317144652) (lf 120952453562404) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3457327))) (node (node (node (lf 1597579) (lf 3441009) (lf 1597579) (lf 1597579)) (node (lf 3825508361) (lf 1008901980485500974) (lf 3825508361) (lf 3825508361)) (node (lf 134704470319301) (lf 1044950569250971730) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980582645) (lf 1098989367538040880) (lf 16980582645) (lf 16980582645))) (node (node (lf 1140957189) (lf 1135002774548742190) (lf 1140957189) (lf 1140957189)) (node (lf 16443138197) (lf 1135030259721961526) (lf 16443138197) (lf 16443138197)) (node (lf 139103053766869) (lf 8707745983091911983112) (lf 139103053766869) (lf 139103053766869)) (lf 114852675792889672658419804)) (node (node (lf 14295441557) (lf 1135039058432458864) (lf 14295441557) (lf 14295441557)) (node (lf 140750441922720) (lf 9298276011418640646208) (lf 140750441922720) (lf 140750441922720)) (node (lf 16040927463) (lf 882786895388868628) (lf 16040927463) (lf 16040927463)) (lf 3195139)) (node (node (lf 778267) (lf 9150666003643397701648) (lf 778267) (lf 778267)) (node (lf 59929625468997) (lf 14966390792) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449927727) (lf 14764703780) (lf 7449927727) (lf 7449927727)) (lf 3178813))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 12550758539) (lf 981880382318805038) (lf 12550758539) (lf 12550758539)) (node (lf 135804116164807) (lf 76974940848136) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130791) (lf 107764488110136) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222795) (lf 105558217064483) (lf 11745222795) (lf 11745222795)) (node (lf 3825655833) (lf 1116994970222952506) (lf 3825655833) (lf 3825655833)) (node (lf 1843297) (lf 8707529812508821061644) (lf 1843297) (lf 1843297)) (lf 1056891)) (node (node (lf 31337759285257) (lf 7084333429808762830864) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926681115943859833552900) (lf 1080983764853276748) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196226605860044900) (lf 129752305074196) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3178773)) (node (node (lf 1318945) (lf 1008889885857595416) (lf 1318945) (lf 1318945)) (node (lf 16040714383) (lf 12818186276) (lf 16040714383) (lf 16040714383)) (node (lf 13577380161132323242088) (lf 1044926379994775590) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3211591))) (node (node (node (lf 13356032135) (lf 113262784528419) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122169870) (lf 9150666020136072118318) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510733373595) (lf 1044909887320260616) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956283625) (lf 14093533244) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 9731956873) (lf 1080969471201927232) (lf 9731956873) (lf 9731956873)) (node (lf 94905178124558541550665754) (lf 927847081589702720) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 990868890009862156) (lf 1876131) (lf 1876131)) (lf 2056431)) (node (node (lf 828750302635278484) (lf 7084387473004291375120) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 15503777927) (lf 9298122896727891165262) (lf 15503777927) (lf 15503777927)) (node (lf 7181262891) (lf 111055640854564) (lf 7181262891) (lf 7181262891)) (lf 3473695)) (node (node (lf 15101075617) (lf 8265006119719660945432) (lf 15101075617) (lf 15101075617)) (node (lf 50033618214931) (lf 115461539381296) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679219) (lf 120957419880486) (lf 7852679219) (lf 7852679219)) (lf 3162451)))) (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 3825524773) (lf 9298113859841822457880) (lf 3825524773) (lf 3825524773)) (node (lf 64327672045651) (lf 1062957271447494724) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936103172250681444) (lf 129749620326448) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5033517067) (lf 954846689523949592) (lf 5033517067) (lf 5033517067)) (node (lf 7583703057) (lf 136347495530550) (lf 7583703057) (lf 7583703057)) (node (lf 68725987057749) (lf 1098953083654111240) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315739) (lf 8560280153176907939914) (lf 16846315739) (lf 16846315739))) (node (node (lf 1220629) (lf 136352529055820) (lf 1220629) (lf 1220629)) (node (lf 1564859) (lf 8855401031261475225664) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 134149814779916) (lf 6778560549) (lf 6778560549)) (lf 17249050865)) (node (node (lf 10478020867438598586380) (lf 7896134284241535614992) (lf 10478020867438598586380) (lf 10478020867438598586380)) (node (lf 120410416439435) (lf 9298240000213807661152) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980484331) (lf 13153894436) (lf 16980484331) (lf 16980484331)) (lf 3277107))) (node (node (node (lf 1089541) (lf 3539313) (lf 1089541) (lf 1089541)) (node (lf 7046897713) (lf 7822257252446690033710) (lf 7046897713) (lf 7046897713)) (node (lf 134705007206549) (lf 15570821224) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549861) (lf 14764703792) (lf 16980549861) (lf 16980549861))) (node (node (lf 9887797105876965343236) (lf 13086851126) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16376021140) (lf 864793388137316410) (lf 16376021140) (lf 16376021140)) (node (lf 1135030266232520916) (lf 115457848393736) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 139105067245789)) (node (node (lf 1677910035) (lf 6862873421732043227152) (lf 1677910035) (lf 1677910035)) (node (lf 581699) (lf 1008919572671742028) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 990873288056373268) (lf 16040911047) (lf 16040911047)) (lf 3285391)) (node (node (lf 1319067) (lf 7084333434206809341976) (lf 1319067) (lf 1319067)) (node (lf 12249124504285601153092) (lf 9396019212) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175194319) (lf 1044956066809085988) (lf 16175194319) (lf 16175194319)) (lf 3440961))) (node (node (node (lf 882786900221427845) (lf 3416479) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 15906201741) (lf 1135002771931103278) (lf 15906201741) (lf 15906201741)) (node (lf 1108007568553951382) (lf 7231790284410349322248) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1117028513516142806) (lf 8117477220718175928376) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 13892968591) (lf 927847087293972544) (lf 13892968591) (lf 13892968591)) (node (lf 8120705081) (lf 8265096210403906191418) (lf 8120705081) (lf 8120705081)) (node (lf 12987084341976450695200) (lf 882782497342259212) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 1007735)) (node (node (lf 10330428896601853558792) (lf 7895990169053459496976) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1630279) (lf 1135030259721961548) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 91263491948580) (lf 136905372803301) (lf 136905372803301)) (lf 3375385)) (node (node (lf 794657) (lf 7084387477402337886232) (lf 794657) (lf 794657)) (node (lf 1695889) (lf 1564708) (lf 1695889) (lf 1695889)) (node (lf 13577380161132323209264) (lf 101166210285606) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3162443))) (node (node (node (lf 1140924421) (lf 864780748316999696) (lf 1140924421) (lf 1140924421)) (node (lf 131403384971431) (lf 102259682132022) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956933029675210) (lf 7231871349203642138632) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315284712) (lf 16375513148) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 720655664502898824) (lf 1116999922857476160) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 855786745484361882) (lf 1008911876090331200) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892515) (lf 7453313345080875483148) (lf 1892515) (lf 1892515)) (lf 2023615)) (node (node (lf 1269787) (lf 9297996761853464100880) (lf 1269787) (lf 1269787)) (node (lf 1908935) (lf 9298167932724164952142) (lf 1908935) (lf 1908935)) (node (lf 15906726059) (lf 129749620228132) (lf 15906726059) (lf 15906726059)) (lf 3227941)) (node (node (lf 352291) (lf 927825091357147160) (lf 352291) (lf 352291)) (node (lf 102158438020455122562727954) (lf 1826864) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846332147) (lf 93462515286058) (lf 16846332147) (lf 16846332147)) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (node (lf 3288653833) (lf 9150593950447406153752) (lf 3288653833) (lf 3288653833)) (node (lf 64327135158293) (lf 945866978798223434) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936103172250566740) (lf 1044942872669356080) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13624254603) (lf 878307492130979886) (lf 13624254603) (lf 13624254603)) (node (lf 11289920813158002606098) (lf 1080977167783411766) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8389402717) (lf 9127297032) (lf 8389402717) (lf 8389402717)) (node (lf 16846119099) (lf 134154512400466) (lf 16846119099) (lf 16846119099))) (node (node (lf 5704458261) (lf 1135020366734786638) (lf 5704458261) (lf 5704458261)) (node (lf 96716463925156082222497824) (lf 8855419045659984740416) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16443613413) (lf 882786895388770324) (lf 16443613413) (lf 16443613413)) (lf 17249018081)) (node (node (lf 10478164998019837231116) (lf 8855391997673941401616) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 1053955576127045770) (lf 105012487553032) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16980484325) (lf 1098986069003108388) (lf 16980484325) (lf 16980484325)) (lf 3473719))) (node (node (node (lf 1409392645) (lf 3342709) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 7896071250339426730030) (lf 1400875) (lf 1400875)) (node (lf 1098999269653364884) (lf 15838576735) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 1044956066809086000) (lf 2023543) (lf 2023543))) (node (node (lf 1140973579) (lf 138549404860470) (lf 1140973579) (lf 1140973579)) (node (lf 93694038668630720082395158) (lf 8855301948771138011194) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 794719) (lf 129751499767816) (lf 794719) (lf 794719)) (lf 141304224653533)) (node (node (lf 5838921751) (lf 7822104113566684741648) (lf 5838921751) (lf 5838921751)) (node (lf 1630403) (lf 1008922871206674508) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 7453367392674450538516) (lf 15503777959) (lf 15503777959)) (lf 3211529)) (node (node (lf 1826977) (lf 8855220865286147522584) (lf 1826977) (lf 1826977)) (node (lf 1695823) (lf 81370236190740) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 765703199339659302) (lf 16040911055) (lf 16040911055)) (lf 3547567))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (node (lf 15839084684) (lf 9298086850338686091310) (lf 15839084684) (lf 15839084684)) (node (lf 51133398278219) (lf 747672307484622856) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950943288) (lf 129754720993336) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 26939175837705) (lf 981890282822516800) (lf 26939175837705) (lf 26939175837705)) (node (lf 16711688377) (lf 8855401027962940342330) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564941984) (lf 990868890009763852) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 974943)) (node (node (lf 101715094462613) (lf 9297942718657935556624) (lf 101715094462613) (lf 101715094462613)) (node (lf 12027664488512300269574) (lf 7896161339924160348238) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1117024664621465828) (lf 990883183660941348) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3375389)) (node (node (lf 4362346513) (lf 8855274908481676066840) (lf 4362346513) (lf 4362346513)) (node (lf 1843345) (lf 12819152934) (lf 1843345) (lf 1843345)) (node (lf 16175194345) (lf 1044926379994873894) (lf 16175194345) (lf 16175194345)) (lf 3375437))) (node (node (node (lf 84122371432583) (lf 927848735286345744) (lf 84122371432583) (lf 84122371432583)) (node (lf 1071961176664260774) (lf 1116994970222805046) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956382669815962) (lf 8560036922513145774088) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315186360) (lf 120959433146436) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5570256915) (lf 1135014321366990912) (lf 5570256915) (lf 5570256915)) (node (lf 9224227823600260169882) (lf 7822347334334842257472) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 7453367388276404027404) (lf 1990851) (lf 1990851)) (lf 2105473)) (node (node (lf 6107389979) (lf 7896071233846752313360) (lf 6107389979) (lf 6107389979)) (node (lf 1908873) (lf 8855446078252865290324) (lf 1908873) (lf 1908873)) (node (lf 16846250155) (lf 101159096746020) (lf 16846250155) (lf 16846250155)) (lf 3424553)) (node (node (lf 1466531) (lf 1008889885857775640) (lf 1466531) (lf 1466531)) (node (lf 133605361361107) (lf 860288695843356722) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880243) (lf 107763548586026) (lf 16577880243) (lf 16577880243)) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (node (lf 7046750217) (lf 9298275989428408090648) (lf 7046750217) (lf 7046750217)) (node (lf 64327135043605) (lf 1062960569982378058) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549875) (lf 13556596784) (lf 16980549875) (lf 16980549875))) (node (node (lf 13624369291) (lf 1008901984982138926) (lf 13624369291) (lf 13624369291)) (node (lf 16308920467) (lf 1080981565829988406) (lf 16308920467) (lf 16308920467)) (node (lf 8389369933) (lf 7748515291257270468616) (lf 8389369933) (lf 8389369933)) (node (lf 68727329366109) (lf 134155183489116) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 117108257235091) (lf 1080987066810892384) (lf 117108257235091) (lf 117108257235091)) (node (lf 96718788228421268019740704) (lf 9150593972437638709312) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1892455) (lf 1062930883167944724) (lf 1892455) (lf 1892455)) (lf 17248821441)) (node (node (lf 270351) (lf 8265123208911926280208) (lf 270351) (lf 270351)) (node (lf 42336231399437) (lf 891787499385962504) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211047) (lf 990902974870536228) (lf 7584211047) (lf 7584211047)) (lf 3391803))) (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (node (lf 10994736881380117200906) (lf 9298023799943902789678) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 47834326425623) (lf 1062970465587003455) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147447) (lf 990893079265771576) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301985295) (lf 1008908582051905594) (lf 5301985295) (lf 5301985295)) (node (lf 1515577) (lf 954865381221695546) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 666609713886167052) (lf 1843423) (lf 1843423)) (lf 1153060609606975708)) (node (node (lf 14429642899) (lf 8855121781696298680336) (lf 14429642899) (lf 14429642899)) (node (lf 11953940565911115702338) (lf 1008923970718318668) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 8121032807) (lf 111060607123476) (lf 8121032807) (lf 8121032807)) (lf 3440913)) (node (node (lf 1237135) (lf 864774695634255896) (lf 1237135) (lf 1237135)) (node (lf 13893198023) (lf 990873288258060308) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 91263492030502) (lf 1974385) (lf 1974385)) (lf 3260741))) (node (node (node (lf 11208351879) (lf 3506559) (lf 11208351879) (lf 11208351879)) (node (lf 26941189349415) (lf 9298113871936450363438) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510733439179) (lf 882780298319003656) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710125199416) (lf 9003074058645175894072) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10035244966473436872716) (lf 1008911876090257472) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1531963) (lf 9298167921729048674362) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 76969840869388) (lf 1892581) (lf 1892581)) (lf 2105583)) (node (node (lf 101715094446217) (lf 1008885487811084304) (lf 101715094446217) (lf 101715094446217)) (node (lf 15503843527) (lf 9150539936938691559502) (lf 15503843527) (lf 15503843527)) (node (lf 7315742795) (lf 93462515236900) (lf 7315742795) (lf 7315742795)) (lf 3490077)) (node (node (lf 12953329817) (lf 7600923333064909127704) (lf 12953329817) (lf 12953329817)) (node (lf 1728595) (lf 11409285162) (lf 1728595) (lf 1728595)) (node (lf 17248952553) (lf 8707745999584586399782) (lf 17248952553) (lf 17248952553)) (lf 3359055))) (node (node (node (lf 10268778629) (lf 1135014318145765392) (lf 10268778629) (lf 10268778629)) (node (lf 4362477615) (lf 954868679756480566) (lf 4362477615) (lf 4362477615)) (node (lf 68725987057755) (lf 828737101985349640) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615707) (lf 8560280149878373056580) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013707411) (lf 117660831105100) (lf 12013707411) (lf 12013707411)) (node (lf 8389140541) (lf 9150512907644345892928) (lf 8389140541) (lf 8389140541)) (node (lf 1876069) (lf 8707745985290935238668) (lf 1876069) (lf 1876069)) (lf 8658067521)) (node (node (lf 14698111115) (lf 9150449830861283524624) (lf 14698111115) (lf 14698111115)) (node (lf 58829979639883) (lf 8265123247394833252438) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129722712141) (lf 1044936275599491108) (lf 62129722712141) (lf 62129722712141)) (lf 3309867)) (node (node (lf 6912663591) (lf 7822347312344609701912) (lf 6912663591) (lf 6912663591)) (node (lf 133605361344659) (lf 882810542673657912) (lf 133605361344659) (lf 133605361344659)) (node (lf 9224480056519836713138) (lf 882806686598234160) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539291))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 90117) (lf 90117)) (node (lf 126455045701766) (lf 8265096191712208519192) (lf 126455045701766) (lf 126455045701766)) (node (lf 8929206034056095482002) (lf 13154902084) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867093) (lf 491568) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 2885787659) (lf 107212584878104) (lf 2885787659) (lf 2885787659)) (node (lf 62125695688721) (lf 116553870311478) (lf 62125695688721) (lf 62125695688721)) (node (lf 6241869901) (lf 990866690986606600) (lf 6241869901) (lf 6241869901)) (node (lf 16980599019) (lf 127556905664586) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161240211) (lf 131954482479180) (lf 14161240211) (lf 14161240211)) (node (lf 516151) (lf 9150539929242110165056) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 120955675049996) (lf 7315693605) (lf 7315693605)) (lf 8657969217)) (node (node (lf 6241296397) (lf 1080943082922934288) (lf 6241296397) (lf 6241296397)) (node (lf 99740291233316286277107722) (lf 9150593986731289870426) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429788191944845590604) (lf 127550328635428) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3506479))) (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (node (lf 7046897701) (lf 1080959575597170734) (lf 7046897701) (lf 7046897701)) (node (lf 134704470319253) (lf 1062964968028889170) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641205973) (lf 14093533232) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 42332338626565) (lf 105564055535670) (lf 42332338626565) (lf 42332338626565)) (node (lf 16443187349) (lf 1117024657037197366) (lf 16443187349) (lf 16443187349)) (node (lf 139103322218709) (lf 9002893888271801679880) (lf 139103322218709) (lf 139103322218709)) (lf 114852675792889672658288700)) (node (node (lf 14295408773) (lf 1135039060579942512) (lf 14295408773) (lf 14295408773)) (node (lf 1153027620231119008) (lf 954876376337989708) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577798375) (lf 909808493555744788) (lf 16577798375) (lf 16577798375)) (lf 3219847)) (node (node (lf 188431) (lf 9298239956233342550032) (lf 188431) (lf 188431)) (node (lf 51132458639373) (lf 990866691188293640) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 15570108452) (lf 7449731119) (lf 7449731119)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 15772115115) (lf 1008901980485681198) (lf 15772115115) (lf 15772115115)) (node (lf 135804116066455) (lf 8707493781512778776584) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130775) (lf 8117450199120411656248) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706443) (lf 105564055633984) (lf 13892706443) (lf 13892706443)) (node (lf 8120639543) (lf 1135009369000869946) (lf 8120639543) (lf 8120639543)) (node (lf 1585337444088922204) (lf 747674506507878412) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 1056887)) (node (node (lf 84626873552489231146975240) (lf 783705505100316688) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 15369674949) (lf 1135026961187029068) (lf 15369674949) (lf 15369674949)) (node (lf 136905372803303) (lf 134150351650836) (lf 136905372803303) (lf 136905372803303)) (lf 3277077)) (node (node (lf 270361) (lf 1080947480969265176) (lf 270361) (lf 270361)) (node (lf 8781650092016033906830) (lf 6375735332) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991999184944) (lf 1098969576328527910) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3227975))) (node (node (node (lf 7305658333200028598407) (lf 783715955024183312) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91277957943850287122137102) (lf 9298239972726016966702) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 138003542139035) (lf 1062924286098178056) (lf 138003542139035) (lf 138003542139035)) (node (lf 141303956283577) (lf 14764703804) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9731940489) (lf 1080971125838446656) (lf 9731940489) (lf 9731940489)) (node (lf 94905178124558541550600218) (lf 954868679756578880) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 1044912086343614476) (lf 1925351) (lf 1925351)) (lf 2056415)) (node (node (lf 828746454143238280) (lf 837748700628860944) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 127008023109831) (lf 8265123242996786741326) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040960235) (lf 393252) (lf 16040960235) (lf 16040960235)) (lf 3490079)) (node (node (lf 1008911880453030032) (lf 8855301930079440338968) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 102158438020456222141603906) (lf 516144) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986896947) (lf 127554489745446) (lf 7986896947) (lf 7986896947)) (lf 3195219)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548809) (lf 8265123213309972791320) (lf 2617548809) (lf 2617548809)) (node (lf 51132995624981) (lf 13288333382) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936103172250681428) (lf 909834881834975280) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 9597722763) (lf 954870333587488792) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446929) (lf 138546787221558) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510321749) (lf 101164197019656) (lf 6510321749) (lf 6510321749)) (node (lf 16846315707) (lf 8707908148962381332554) (lf 16846315707) (lf 16846315707))) (node (node (lf 1677893651) (lf 138549404860492) (lf 1677893651) (lf 1677893651)) (node (lf 1564847) (lf 9150548936441364922432) (lf 1564847) (lf 1564847)) (node (lf 15906709733) (lf 8560280119092047478796) (lf 15906709733) (lf 15906709733)) (lf 17249050849)) (node (node (lf 10478164982626674442252) (lf 8265069165716397735952) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 129207314768011) (lf 9298276029010826690656) (lf 129207314768011) (lf 129207314768011)) (node (lf 139104396091621) (lf 990899676335603748) (lf 139104396091621) (lf 139104396091621)) (lf 3326259))) (node (node (node (lf 872488965) (lf 3178869) (lf 872488965) (lf 872488965)) (node (lf 7046832137) (lf 864786791067549742) (lf 7046832137) (lf 7046832137)) (node (lf 134704470204565) (lf 15570108511) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549845) (lf 15570108464) (lf 16980549845) (lf 16980549845))) (node (node (lf 9731940491) (lf 113262784528438) (lf 9731940491) (lf 9731940491)) (node (lf 16376070292) (lf 7600923351756606799930) (lf 16376070292) (lf 16376070292)) (node (lf 138553499295962) (lf 9002956938666584981512) (lf 138553499295962) (lf 138553499295962)) (lf 139105067180253)) (node (node (lf 1677910023) (lf 7084234350616960499728) (lf 1677910023) (lf 1677910023)) (node (lf 614467) (lf 1135020364117164108) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 1098959680723877908) (lf 16040911015) (lf 16040911015)) (lf 3293443)) (node (node (lf 1319063) (lf 783709903146827800) (lf 1319063) (lf 1319063)) (node (lf 12249052438445024641036) (lf 14966423564) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175194287) (lf 1062970465587003428) (lf 16175194287) (lf 16175194287)) (lf 3473729))) (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (node (lf 1392780) (lf 7822347324439237607470) (lf 1392780) (lf 1392780)) (node (lf 1108007568553853078) (lf 7748299118475156291592) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2039929) (lf 115461069619256) (lf 2039929) (lf 2039929))) (node (node (lf 7600842263877932630150) (lf 927848738507571264) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524816023577) (lf 8855392020763685584954) (lf 66524816023577) (lf 66524816023577)) (node (lf 1585337444088922144) (lf 909804095509135372) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 1007727)) (node (node (lf 10330428900450345598984) (lf 8264925050528321617936) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 56630687948871) (lf 1117024657037197388) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175145189) (lf 882796790993436708) (lf 16175145189) (lf 16175145189)) (lf 3424537)) (node (node (lf 2214797329) (lf 837753098675372056) (lf 2214797329) (lf 2214797329)) (node (lf 16175079631) (lf 778276) (lf 16175079631) (lf 16175079631)) (node (lf 13577380161132188991536) (lf 8560118003799113007142) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3244363))) (node (node (node (lf 1677795333) (lf 864770297789153296) (lf 1677795333) (lf 1677795333)) (node (lf 131403384971407) (lf 963872580610506806) (lf 131403384971407) (lf 131403384971407)) (node (lf 8191345281055680184474) (lf 7453232278088559411208) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445854497302812360888) (lf 111063828348996) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1204243) (lf 1135012667535654947) (lf 1204243) (lf 1204243)) (node (lf 1126004372998078634) (lf 1080969471202000960) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990891) (lf 101164465455116) (lf 1990891) (lf 1990891)) (lf 1958111)) (node (node (lf 221195) (lf 864770298393133072) (lf 221195) (lf 221195)) (node (lf 1630345) (lf 8855401042256591503444) (lf 1630345) (lf 1630345)) (node (lf 16040943819) (lf 134148203610148) (lf 16040943819) (lf 16040943819)) (lf 3260709)) (node (node (lf 417827) (lf 954846689524023320) (lf 417827) (lf 417827)) (node (lf 102158438020456222074355730) (lf 120959097602096) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662547) (lf 11408900138) (lf 16443662547) (lf 16443662547)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 1335429) (lf 1335429)) (node (lf 7046832167) (lf 9298167903037351002136) (lf 7046832167) (lf 7046832167)) (node (lf 64327672045637) (lf 13557555274) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028083) (lf 1062957271447273520) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476787339) (lf 95668450983982) (lf 11476787339) (lf 11476787339)) (node (lf 11289920815357025861650) (lf 1117005965339246646) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725718556749) (lf 1044909887320457224) (lf 68725718556749) (lf 68725718556749)) (node (lf 9298289549712696230074) (lf 8707854110164899299410) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5704425477) (lf 1080980466318344227) (lf 5704425477) (lf 5704425477)) (node (lf 96718788228421268288241712) (lf 9150566950839874437184) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906676933) (lf 909808493555646484) (lf 15906676933) (lf 15906676933)) (lf 17249018049)) (node (node (lf 10478164998020239884300) (lf 9298113855443775946768) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 1053962173196812426) (lf 105012487651336) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135039063399416036) (lf 13288128548) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3506487))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 10994520702000933650442) (lf 8265006131814288850990) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1098995421161226388) (lf 15839518828) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147507) (lf 1062970465587003440) (lf 8121147507) (lf 8121147507))) (node (node (lf 1140973575) (lf 864793393975787578) (lf 1140973575) (lf 1140973575)) (node (lf 93696104730989123407855654) (lf 9150449853951027707962) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778331) (lf 134149546344456) (lf 778331) (lf 778331)) (lf 139104664527069)) (node (node (lf 10268893331) (lf 7895891089861657165840) (lf 10268893331) (lf 10268893331)) (node (lf 1663171) (lf 1080980466318344268) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 107762072190996) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326221)) (node (node (lf 1269911) (lf 9150368770466037219352) (lf 1269911) (lf 1269911)) (node (lf 12322848423038629232654) (lf 909832138022010900) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040911023) (lf 8707628905994274553894) (lf 16040911023) (lf 16040911023)) (lf 3178821))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 15839084684) (lf 8265096203806836424750) (lf 15839084684) (lf 15839084684)) (node (lf 104576584825608357357961290) (lf 74770012209160) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 13872528070710259515448) (lf 134152767569976) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 82208726765350394861289480) (lf 981891934036115520) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16711622809) (lf 9150548933142830039098) (lf 16711622809) (lf 16711622809)) (node (lf 942181) (lf 1044912086343516172) (lf 942181) (lf 942181)) (lf 115457138689183988937637950)) (node (node (lf 101715094462601) (lf 837748699420868624) (lf 101715094462601) (lf 101715094462601)) (node (lf 12027736546106338197510) (lf 8043735292514105196622) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 1044926379994693668) (lf 1925227) (lf 1925227)) (lf 3391773)) (node (node (lf 6509830161) (lf 9150422813661565763608) (lf 6509830161) (lf 6509830161)) (node (lf 1974417) (lf 93464864096298) (lf 1974417) (lf 1974417)) (node (lf 141303419347177) (lf 1062940778772791334) (lf 141303419347177) (lf 141303419347177)) (lf 3391821))) (node (node (node (lf 9731907719) (lf 1008913528579162128) (lf 9731907719) (lf 9731907719)) (node (lf 1071961176664260750) (lf 1135009369000722486) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810525) (lf 8707610875103090622472) (lf 1810525) (lf 1810525)) (node (lf 1153058410180968632) (lf 127556503011396) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5570453523) (lf 113262784528460) (lf 5570453523) (lf 5570453523)) (node (lf 4362575931) (lf 8043708263219759530048) (lf 4362575931) (lf 4362575931)) (node (lf 1990819) (lf 107761535320076) (lf 1990819) (lf 1990819)) (lf 8658067577)) (node (node (lf 12550627475) (lf 8043645186436697161744) (lf 12550627475) (lf 12550627475)) (node (lf 127556637982856) (lf 9298167936022699835476) (lf 127556637982856) (lf 127556637982856)) (node (lf 15772246187) (lf 882806686598234148) (lf 15772246187) (lf 15772246187)) (lf 3162411)) (node (node (lf 1315106069256880132) (lf 1080947480969445400) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 120410819158163) (lf 12819251250) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315731) (lf 97860561813552) (lf 16846315731) (lf 16846315731)) (lf 3440987)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 3825606693) (lf 864786790262161454) (lf 3825606693) (lf 3825606693)) (node (lf 121510330785989) (lf 14094426194) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443662549) (lf 990902974870536240) (lf 16443662549) (lf 16443662549))) (node (node (lf 13624500363) (lf 1008913530592428078) (lf 13624500363) (lf 13624500363)) (node (lf 1089973376418857106) (lf 1080983764853276726) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 105181121531399715726983244) (lf 107761266884616) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 68727329366077) (lf 129757942218856) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14295408787) (lf 1080987068958376032) (lf 14295408787) (lf 14295408787)) (node (lf 106115624272032) (lf 9298167925027583557696) (lf 106115624272032) (lf 106115624272032)) (node (lf 7047274567) (lf 747678905225494548) (lf 7047274567) (lf 7047274567)) (lf 9482761497348356702400)) (node (node (lf 778273) (lf 8855446040869469945872) (lf 778273) (lf 778273)) (node (lf 59929625469003) (lf 945830694914506760) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211023) (lf 1044946171204288548) (lf 7584211023) (lf 7584211023)) (lf 3440955))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 12550791339) (lf 927837185985052718) (lf 12550791339) (lf 12550791339)) (node (lf 12617996332616565440534) (lf 1062970465587028060) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7986798647) (lf 1062950674377441336) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731956875) (lf 1080966176089964602) (lf 9731956875) (lf 9731956875)) (node (lf 4362543159) (lf 963872580610654266) (lf 4362543159) (lf 4362543159)) (node (lf 1827035) (lf 7231790286609372577804) (lf 1827035) (lf 1827035)) (lf 1153060609606910172)) (node (node (lf 14429642887) (lf 9150269686876188377104) (lf 14429642887) (lf 14429642887)) (node (lf 11953868503918561476612) (lf 1080981565829988428) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7584161893) (lf 8707773011286746021908) (lf 7584161893) (lf 7584161893)) (lf 3457297)) (node (node (lf 1564823) (lf 83567984427032) (lf 1564823) (lf 1564823)) (node (lf 16040714443) (lf 1044940126843371540) (lf 16040714443) (lf 16040714443)) (node (lf 62129856946281) (lf 882796790993518630) (lf 62129856946281) (lf 62129856946281)) (lf 3293509))) (node (node (node (lf 13355835527) (lf 3539327) (lf 13355835527) (lf 13355835527)) (node (lf 25841409253391) (lf 8855446057362144362542) (lf 25841409253391) (lf 25841409253391)) (node (lf 138003542139091) (lf 909801896485879816) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775554793) (lf 13153894460) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10035244966473436872712) (lf 1008913531800387648) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 33539064487979) (lf 9150666026733141884986) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 882782497342357516) (lf 1925349) (lf 1925349)) (lf 2105567)) (node (node (lf 101715631349897) (lf 1080943082922754064) (lf 101715631349897) (lf 101715631349897)) (node (lf 13893165191) (lf 9298113889528636407886) (lf 13893165191) (lf 13893165191)) (node (lf 7315742763) (lf 101158828245028) (lf 7315742763) (lf 7315742763)) (lf 3522845)) (node (node (lf 15100813465) (lf 7822284261949826400280) (lf 15100813465) (lf 15100813465)) (node (lf 50033618231379) (lf 105015708942384) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153054011731837160) (lf 8117477210822571278374) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3408207))) (node (node (node (lf 10268844169) (lf 864774695634100248) (lf 10268844169) (lf 10268844169)) (node (lf 3288719377) (lf 1008911876090232886) (lf 3288719377) (lf 3288719377)) (node (lf 6510321755) (lf 74770817613832) (lf 6510321755) (lf 6510321755)) (node (lf 8389615675) (lf 8707854102468317904964) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 119857706909772) (lf 14161191059) (lf 14161191059)) (node (lf 1423205656265465914) (lf 9298086860234290741312) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7047258181) (lf 111060070252556) (lf 7047258181) (lf 7047258181)) (lf 8658034801)) (node (node (lf 14698373275) (lf 9298023783451228373008) (lf 14698373275) (lf 14698373275)) (node (lf 50033081278475) (lf 8855419057754612645974) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727060930661) (lf 1062950674377408548) (lf 68727060930661) (lf 68727060930661)) (lf 3326251)) (node (node (lf 127005338427527) (lf 8265069170114444247064) (lf 127005338427527) (lf 127005338427527)) (node (lf 8929206034056162730178) (lf 12348809272) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2007157) (lf 12348489776) (lf 2007157) (lf 2007157)) (lf 3277149))))) (node (node (node (node (node (lf 155653) (lf 3473761) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 8855392002071987912728) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1744981) (lf 13154115652) (lf 1744981) (lf 1744981)) (node (lf 66528306045013) (lf 120952453562416) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5033271307) (lf 954846689523687448) (lf 5033271307) (lf 5033271307)) (node (lf 4362477585) (lf 123151745384502) (lf 4362477585) (lf 4362477585)) (node (lf 8389369947) (lf 1044909887320358920) (lf 8389369947) (lf 8389369947)) (node (lf 16980599003) (lf 129755928952906) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161436819) (lf 136347495530531) (lf 14161436819) (lf 14161436819)) (node (lf 516143) (lf 9298113881832055013440) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 127552744914956) (lf 7852564549) (lf 7852564549)) (lf 8657838145)) (node (node (lf 6241624085) (lf 1116971880478769168) (lf 6241624085) (lf 6241624085)) (node (lf 99740291233317385788735498) (lf 9298167939321234718810) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091627) (lf 129749620326436) (lf 139104396091627) (lf 139104396091627)) (lf 3162419))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 7046733833) (lf 1116988373153005614) (lf 7046733833) (lf 7046733833)) (node (lf 134705007206597) (lf 14764728412) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114405) (lf 990907372917112880) (lf 16712114405) (lf 16712114405))) (node (node (lf 5167521805) (lf 107215269134390) (lf 5167521805) (lf 5167521805)) (node (lf 12349489300) (lf 1135039055815114806) (lf 12349489300) (lf 12349489300)) (node (lf 1135030266232520916) (lf 111059801817096) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 114852675792889672121417788)) (node (node (lf 954846693886673028) (lf 6420151563962208682000) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1597507) (lf 963883575726948428) (lf 1597507) (lf 1597507)) (node (lf 15638257863) (lf 945837291111579668) (lf 15638257863) (lf 15638257863)) (lf 3252619)) (node (node (lf 778263) (lf 9298275985030361579536) (lf 778263) (lf 778263)) (node (lf 59928551661581) (lf 1044909887320743944) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194347) (lf 15838576676) (lf 16175194347) (lf 16175194347)) (lf 3375425))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (node (lf 102816082649227) (lf 1080959575597350958) (lf 102816082649227) (lf 102816082649227)) (node (lf 1108007568553951430) (lf 666607514057605128) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880279) (lf 8560172056890246201400) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222791) (lf 105558217089088) (lf 11745222791) (lf 11745222791)) (node (lf 66524279136281) (lf 7896134307331279798330) (lf 66524279136281) (lf 66524279136281)) (node (lf 1585320401457348640) (lf 76969035464716) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 1056879)) (node (node (lf 10330320810210796666888) (lf 7600842263873569800208) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 14295801989) (lf 1080987063388209228) (lf 14295801989) (lf 14295801989)) (node (lf 16175145191) (lf 8707908119275567382548) (lf 16175145191) (lf 16175145191)) (lf 3293461)) (node (node (lf 270353) (lf 1116976278525100056) (lf 270353) (lf 270353)) (node (lf 1843407) (lf 105015708942372) (lf 1843407) (lf 1843407)) (node (lf 13577312605488510992432) (lf 801731997163995174) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3260743))) (node (node (node (lf 1122313) (lf 878297594512916496) (lf 1122313) (lf 1122313)) (node (lf 91277957943849737030778894) (lf 9298276001523035996206) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 138003407855819) (lf 1098953083654012936) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905641238713) (lf 15570108476) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10805715085) (lf 1116998268757737507) (lf 10805715085) (lf 10805715085)) (node (lf 94905178124557991190806554) (lf 963875879145537600) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990887) (lf 1062926485121531916) (lf 1990887) (lf 1990887)) (lf 2056383)) (node (node (lf 828750302635278472) (lf 8264979093723850162192) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8486466157489704943750) (lf 8855446074954330406990) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846266603) (lf 120952453464100) (lf 16846266603) (lf 16846266603)) (lf 3178789)) (node (node (lf 303139) (lf 9150449835259330035736) (lf 303139) (lf 303139)) (node (lf 102157552558725185994768402) (lf 1564720) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7718199347) (lf 8707854085975643488294) (lf 7718199347) (lf 7718199347)) (lf 3277139)))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 1106053) (lf 1106053)) (node (lf 7046750245) (lf 8855419023669752184856) (lf 7046750245) (lf 7046750245)) (node (lf 64327135158341) (lf 1044943972181205062) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724918087124272316500) (lf 13153894448) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10403029131) (lf 837765199141748782) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 954876376337989686) (lf 1466419) (lf 1466419)) (node (lf 68725987057741) (lf 8560117987306438590472) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846250203) (lf 120960372670546) (lf 16846250203) (lf 16846250203))) (node (node (lf 5704425491) (lf 963883583041880142) (lf 5704425491) (lf 5704425491)) (node (lf 1581121) (lf 9298122889031309770816) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 8707854071681992327180) (lf 16443580645) (lf 16443580645)) (lf 17249050817)) (node (node (lf 10478164998020239933460) (lf 8043735258429244735504) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 1053962173398212802) (lf 12818571312) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175177957) (lf 1044942872669356068) (lf 16175177957) (lf 16175177957)) (lf 3359031))) (node (node (node (lf 2483101701) (lf 3277173) (lf 2483101701) (lf 2483101701)) (node (lf 7046897673) (lf 7600923345159537033262) (lf 7046897673) (lf 7046897673)) (node (lf 1098999269653364932) (lf 15571083368) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443547861) (lf 15838576688) (lf 16443547861) (lf 16443547861))) (node (node (lf 9731940485) (lf 119857706909750) (lf 9731940485) (lf 9731940485)) (node (lf 30239992635415) (lf 7822284280641524072506) (lf 30239992635415) (lf 30239992635415)) (node (lf 138553297944788) (lf 120955406614536) (lf 138553297944788) (lf 138553297944788)) (lf 141304224719085)) (node (node (lf 3691192343) (lf 684626313297985552) (lf 3691192343) (lf 3691192343)) (node (lf 680003) (lf 963886874261880908) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 101165002326036) (lf 16577781959) (lf 16577781959)) (lf 3318163)) (node (node (lf 1319055) (lf 7822203197156533583896) (lf 1319055) (lf 1319055)) (node (lf 12249124504285601153036) (lf 860280997248581652) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943823) (lf 1062977062656868388) (lf 16040943823) (lf 16040943823)) (lf 3506497))) (node (node (node (lf 2617319431) (lf 3506557) (lf 2617319431) (lf 2617319431)) (node (lf 1933482) (lf 8265069182209072152622) (lf 1933482) (lf 1933482)) (node (lf 9076798001593970114710) (lf 81372987424776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077753) (lf 120958627840056) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1187857) (lf 954870336271843392) (lf 1187857) (lf 1187857)) (node (lf 8120639513) (lf 9150539925943575281722) (lf 8120639513) (lf 8120639513)) (node (lf 17248821469) (lf 945832893064970252) (lf 17248821469) (lf 17248821469)) (lf 1007711)) (node (node (lf 10330428900450345582600) (lf 8855220860888101011472) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 47834057990151) (lf 1135039055815114828) (lf 47834057990151) (lf 47834057990151)) (node (lf 16712016101) (lf 909818389160312868) (lf 16712016101) (lf 16712016101)) (lf 3473689)) (node (node (lf 4362346521) (lf 7822257240352062128152) (lf 4362346521) (lf 4362346521)) (node (lf 16174932113) (lf 1826852) (lf 16174932113) (lf 16174932113)) (node (lf 132507192107241) (lf 909818389160493094) (lf 132507192107241) (lf 132507192107241)) (lf 3293515))) (node (node (node (lf 1677860873) (lf 878307490117713936) (lf 1677860873) (lf 1677860873)) (node (lf 131403384938639) (lf 1008908577555300406) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029675162) (lf 91268592222216) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284664) (lf 8560199085085080240196) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3422724115) (lf 1135012670153392192) (lf 3422724115) (lf 3422724115)) (node (lf 1126004372998078618) (lf 1116998268757835840) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925315) (lf 8117396131735627300876) (lf 1925315) (lf 1925315)) (lf 1958079)) (node (node (lf 483355) (lf 7600923328666862616592) (lf 483355) (lf 483355)) (node (lf 1908933) (lf 8265123246295321624660) (lf 1908933) (lf 1908933)) (node (lf 16040943787) (lf 909824986230177828) (lf 16040943787) (lf 16040943787)) (lf 3309861)) (node (node (lf 1368227) (lf 963853888912982040) (lf 1368227) (lf 1368227)) (node (lf 120410953392339) (lf 120952655151152) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662515) (lf 1098971775351783466) (lf 16443662515) (lf 16443662515)) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1597573) (lf 1597573)) (node (lf 3825524745) (lf 9150666008041444212760) (lf 3825524745) (lf 3825524745)) (node (lf 51132995510293) (lf 13556768842) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641320661) (lf 1098986069003108400) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13624270987) (lf 107214061273134) (lf 13624270987) (lf 13624270987)) (node (lf 12550824083) (lf 1080980466318344246) (lf 12550824083) (lf 12550824083)) (node (lf 6241820749) (lf 1062924286098374664) (lf 6241820749) (lf 6241820749)) (node (lf 2072701) (lf 127558113624156) (lf 2072701) (lf 2072701))) (node (node (lf 10182981044251920580612) (lf 1080980466318344259) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 96718788228421268288241696) (lf 9298140903429819285568) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547845) (lf 9932406804) (lf 16443547845) (lf 16443547845)) (lf 17248952545)) (node (node (lf 270363) (lf 8265105194513416765456) (lf 270363) (lf 270363)) (node (lf 51132458688581) (lf 74773166424072) (lf 51132458688581) (lf 51132458688581)) (node (lf 1957999) (lf 945866977925742628) (lf 1957999) (lf 1957999)) (lf 3522871))) (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (node (lf 10994736881380318601250) (lf 8855301942174068244526) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1098999269653250196) (lf 16376127604) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121147495) (lf 1062977062656868400) (lf 8121147495) (lf 8121147495))) (node (node (lf 3154255887) (lf 878307492936286266) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 9298023806540972556346) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778327) (lf 8560280116893024223240) (lf 778327) (lf 778327)) (lf 9445872513900345131228)) (node (node (lf 10268893319) (lf 8043465042451602014224) (lf 10268893319) (lf 10268893319)) (node (lf 1728707) (lf 1117009263874179148) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 8560172037099036901396) (lf 1908841) (lf 1908841)) (lf 3375377)) (node (node (lf 1269903) (lf 9297942723055982067736) (lf 1269903) (lf 1269903)) (node (lf 12322920488879339945998) (lf 909808494965243924) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040714415) (lf 801731996492890150) (lf 16040714415) (lf 16040714415)) (lf 3195205))) (node (node (node (lf 10134560903) (lf 3441023) (lf 10134560903) (lf 10134560903)) (node (lf 1933452) (lf 8855392014166615818286) (lf 1933452) (lf 1933452)) (node (lf 104576584825608357357961242) (lf 828737101985251336) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872496543863466164280) (lf 8707854095871248138296) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10035172900632860393480) (lf 1008911876090232867) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 136902151184537) (lf 8855446063959214129210) (lf 136902151184537) (lf 136902151184537)) (node (lf 942187) (lf 8560036924712169029644) (lf 942187) (lf 942187)) (lf 2105595)) (node (node (lf 88520954912905) (lf 864770297587744784) (lf 88520954912905) (lf 88520954912905)) (node (lf 12027736550504384708614) (lf 8265096221399022469198) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449976939) (lf 1062940778772611108) (lf 7449976939) (lf 7449976939)) (lf 3440925)) (node (node (lf 6510092321) (lf 9297996766251510611992) (lf 6510092321) (lf 6510092321)) (node (lf 16175079569) (lf 945849386612178986) (lf 16175079569) (lf 16175079569)) (node (lf 16175177961) (lf 8117450189224807006246) (lf 16175177961) (lf 16175177961)) (lf 3457357))) (node (node (node (lf 10268778631) (lf 1080971122617221136) (lf 10268778631) (lf 10268778631)) (node (lf 1071961176664227982) (lf 105558217064502) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332555817045) (lf 765686706665242632) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056315) (lf 129755526299716) (lf 2056315) (lf 2056315))) (node (node (lf 10134659219) (lf 116559171977292) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311931) (lf 8265069192104676802624) (lf 68723839311931) (lf 68723839311931)) (node (lf 1597603) (lf 8117450174931155845132) (lf 1597603) (lf 1597603)) (lf 8658067569)) (node (node (lf 14698111123) (lf 8265006115321614434320) (lf 14698111123) (lf 14698111123)) (node (lf 1663051) (lf 9150666041026793046100) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 909828284765110308) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244331)) (node (node (lf 1368103) (lf 1116976278525280280) (lf 1368103) (lf 1368103)) (node (lf 133605361377491) (lf 11946156082) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 11945787440) (lf 16846315699) (lf 16846315699)) (lf 3473755)))) (node (node (node (node (lf 1204363) (lf 3375473) (lf 1204363) (lf 1204363)) (node (lf 3288637449) (lf 95662612332590) (lf 3288637449) (lf 3288637449)) (node (lf 134705007206611) (lf 14093639762) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028069) (lf 1044946171204288560) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1155085) (lf 1080959579020197934) (lf 1155085) (lf 1155085)) (node (lf 12416606357) (lf 1080987063388209206) (lf 12416606357) (lf 12416606357)) (node (lf 123709890978005) (lf 8117450172732132589576) (lf 123709890978005) (lf 123709890978005)) (node (lf 68727329235005) (lf 134156257230956) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10268876933) (lf 1135030262339436640) (lf 10268876933) (lf 10268876933)) (node (lf 140750441922744) (lf 9150666030031676768320) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449927751) (lf 8707610881700160389140) (lf 7449927751) (lf 7449927751)) (lf 3162371)) (node (node (lf 221207) (lf 9150593946049359642640) (lf 221207) (lf 221207)) (node (lf 51132458688525) (lf 12818907144) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584210991) (lf 1062960569982205988) (lf 7584210991) (lf 7584210991)) (lf 3506491))) (node (node (node (lf 9463472261) (lf 3506553) (lf 9463472261) (lf 9463472261)) (node (lf 11745452171) (lf 954858784151928878) (lf 11745452171) (lf 11745452171)) (node (lf 12618104422856248672278) (lf 1062977062656868447) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986667575) (lf 1098979471933276216) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956871) (lf 1080971125435793466) (lf 9731956871) (lf 9731956871)) (node (lf 35737953558553) (lf 1008908577555447866) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827031) (lf 7453151215494289850380) (lf 1827031) (lf 1827031)) (lf 1139548161054703836)) (node (node (lf 963853893275631750) (lf 9297843639466133225488) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11953940561512599404548) (lf 1135024762163740748) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8121032805) (lf 115458653700116) (lf 8121032805) (lf 8121032805)) (lf 3490065)) (node (node (lf 1564815) (lf 927825091356966936) (lf 1564815) (lf 1564815)) (node (lf 13893197967) (lf 1062954525352886292) (lf 13893197967) (lf 13893197967)) (node (lf 62129856913457) (lf 11140464678) (lf 62129856913457) (lf 62129856913457)) (lf 3342661))) (node (node (node (lf 11208417415) (lf 107215269134371) (lf 11208417415) (lf 11208417415)) (node (lf 61026049810471) (lf 9150593962542034059310) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510733439131) (lf 9127100424) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775554745) (lf 1044942872669356092) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10035244966473436856328) (lf 1080969471201902627) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 32439015923739) (lf 9298239979323086733370) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990885) (lf 909804095509233676) (lf 1990885) (lf 1990885)) (lf 2105535)) (node (node (lf 6789122479188201341064) (lf 1116971880478588944) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15503909063) (lf 8265105228598277226574) (lf 15503909063) (lf 15503909063)) (node (lf 7449960523) (lf 4026925092) (lf 7449960523) (lf 7449960523)) (lf 3359007)) (node (node (lf 12953329809) (lf 7896071238244798824472) (lf 12953329809) (lf 12953329809)) (node (lf 63227757764691) (lf 12818284592) (lf 63227757764691) (lf 63227757764691)) (node (lf 1990771) (lf 8560199068592405823526) (lf 1990771) (lf 1990771)) (lf 3457359))) (node (node (node (lf 684626317392527492) (lf 864774695835664408) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7583703087) (lf 1080969471201902646) (lf 7583703087) (lf 7583703087)) (node (lf 51133398294605) (lf 882780298319101960) (lf 51133398294605) (lf 51133398294605)) (node (lf 8255332443) (lf 9003074065242245660740) (lf 8255332443) (lf 8255332443))) (node (node (lf 12013723795) (lf 123156241842252) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 8043735284817523802176) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 8117477196528920117260) (lf 7047258149) (lf 7047258149)) (lf 8658034785)) (node (node (lf 981886983751221386) (lf 954842291477512208) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 99740291233317385855918146) (lf 8855446079352376918102) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 62129722662989) (lf 107756703416356) (lf 62129722662989) (lf 62129722662989)) (lf 3359023)) (node (node (lf 95668720124038) (lf 9150512885654113337368) (lf 95668720124038) (lf 95668720124038)) (node (lf 8043744303020015894674) (lf 1098983324787834936) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727597867123) (lf 990893079265738800) (lf 68727597867123) (lf 68727597867123)) (lf 3318163))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 286725) (lf 286725)) (node (lf 3288653861) (lf 9150539907251877609496) (lf 3288653861) (lf 3288653861)) (node (lf 51132995625029) (lf 14966882372) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187077582389332) (lf 127550328635440) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5033287691) (lf 954852741401444376) (lf 5033287691) (lf 5033287691)) (node (lf 7583834161) (lf 131948912148534) (lf 7583834161) (lf 7583834161)) (node (lf 53332555767885) (lf 1062924286098276360) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980598971) (lf 134153975529546) (lf 16980598971) (lf 16980598971))) (node (node (lf 7748434236364146507923) (lf 136347495530563) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581247) (lf 8265105220901695832128) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 129751768203276) (lf 7852564517) (lf 7852564517)) (lf 17249050873)) (node (node (lf 6241624077) (lf 1134986279256686608) (lf 6241624077) (lf 6241624077)) (node (lf 129207314800843) (lf 9150666047623862812768) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177963) (lf 909834881834975268) (lf 16175177963) (lf 16175177963)) (lf 3227955))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825606665) (lf 837765193303277614) (lf 3825606665) (lf 3825606665)) (node (lf 121510330671253) (lf 14967079004) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712114389) (lf 1098993765584617520) (lf 16712114389) (lf 16712114389))) (node (node (lf 5167489029) (lf 10939367478) (lf 5167489029) (lf 5167489029)) (node (lf 16376070322) (lf 1135043453861691446) (lf 16376070322) (lf 16376070322)) (node (lf 123160135155924) (lf 8707773004689676255240) (lf 123160135155924) (lf 123160135155924)) (lf 139105067245805)) (node (node (lf 1237015) (lf 684626311821590544) (lf 1237015) (lf 1237015)) (node (lf 565315) (lf 981897974504865868) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 9932505108) (lf 15638257831) (lf 15638257831)) (lf 3260675)) (node (node (lf 86441664369572614215221262) (lf 783709901670432792) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59929625468941) (lf 12818939916) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194343) (lf 16375513124) (lf 16175194343) (lf 16175194343)) (lf 3408193))) (node (node (node (lf 13221666949) (lf 3391869) (lf 13221666949) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 1116988373153185838) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 999917328870719638) (lf 666607514862911496) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781975) (lf 111063023042616) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706439) (lf 107215269232704) (lf 13892706439) (lf 13892706439)) (node (lf 4362543129) (lf 8265069188806141919290) (lf 4362543129) (lf 4362543129)) (node (lf 12987084341976450695200) (lf 801717702841630732) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 1056863)) (node (node (lf 10330428900450345598996) (lf 7822203192758487072784) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1026937276495052932) (lf 1117015860944044108) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712016103) (lf 91262686642212) (lf 16712016103) (lf 16712016103)) (lf 3326229)) (node (node (lf 532513) (lf 1134990677303017496) (lf 532513) (lf 532513)) (node (lf 1974479) (lf 111057050353700) (lf 1974479) (lf 1974479)) (node (lf 13577380161132323242032) (lf 8707664934791293583398) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3293511))) (node (node (node (lf 1140924423) (lf 107212047826960) (lf 1140924423) (lf 1140924423)) (node (lf 96218744414351) (lf 864793387331960886) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410684874907) (lf 747672308961034248) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956185273) (lf 15838576700) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10805715081) (lf 1116998268757762112) (lf 10805715081) (lf 10805715081)) (node (lf 138001260109995) (lf 981890277923455040) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892547) (lf 7231952416195958210572) (lf 1892547) (lf 1892547)) (lf 2023663)) (node (node (lf 828750302635262088) (lf 9150422809263519252496) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1630405) (lf 9150593980134220103758) (lf 1630405) (lf 1630405)) (node (lf 15906726091) (lf 127550328537124) (lf 15906726091) (lf 15906726091)) (lf 3195173)) (node (node (lf 319523) (lf 9298023787849274884120) (lf 319523) (lf 319523)) (node (lf 102158438002440724053245970) (lf 778288) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896691) (lf 8707908129171172032550) (lf 16577896691) (lf 16577896691)) (lf 3342675)))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 1138821) (lf 1138821)) (node (lf 3825606695) (lf 8855446045267516456984) (lf 3825606695) (lf 3825606695)) (node (lf 46734814781461) (lf 1062958370959122502) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936101522781798484) (lf 990899676335603760) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11476770955) (lf 864786796906020910) (lf 11476770955) (lf 11476770955)) (node (lf 63225878470707) (lf 1008919572671742006) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510321741) (lf 882780298319200264) (lf 6510321741) (lf 6510321741)) (node (lf 16846250171) (lf 129756465823826) (lf 16846250171) (lf 16846250171))) (node (node (lf 1677893637) (lf 1008919577168183374) (lf 1677893637) (lf 1677893637)) (node (lf 35738222010417) (lf 8265123235300205346880) (lf 35738222010417) (lf 35738222010417)) (node (lf 15638241477) (lf 81367081975828) (lf 15638241477) (lf 15638241477)) (lf 17249018097)) (node (node (lf 10478164998020239933452) (lf 8265096187314162008080) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 981897982089117834) (lf 666607518017028104) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16980517101) (lf 1062957271447273508) (lf 16980517101) (lf 16980517101)) (lf 3424567))) (node (node (node (lf 4630585349) (lf 3309941) (lf 4630585349) (lf 4630585349)) (node (lf 10920940896786848202788) (lf 7822284274044454305838) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 990909030104334484) (lf 15839256684) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298276040563618513108) (lf 16375513136) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 79174300680324) (lf 131952334995510) (lf 79174300680324) (lf 79174300680324)) (node (lf 65424633258023) (lf 8265006138411358617658) (lf 65424633258023) (lf 65424633258023)) (node (lf 138553499295956) (lf 127552476479496) (lf 138553499295956) (lf 138553499295956)) (lf 141304224719069)) (node (node (lf 5838675991) (lf 7600743184681767469072) (lf 5838675991) (lf 5838675991)) (node (lf 1614019) (lf 981901273039798348) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 9932603412) (lf 16577781927) (lf 16577781927)) (lf 3326211)) (node (node (lf 1564833) (lf 8264925054926368129048) (lf 1564833) (lf 1564833)) (node (lf 12249124504285601103884) (lf 105013292957716) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040943791) (lf 1099008059235991588) (lf 16040943791) (lf 16040943791)) (lf 3522881))) (node (node (node (lf 4764803079) (lf 3539325) (lf 4764803079) (lf 4764803079)) (node (lf 15839084684) (lf 9150512897748741242926) (lf 15839084684) (lf 15839084684)) (node (lf 1794139) (lf 9002677715489687502856) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515496) (lf 127555697705016) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9346855575561) (lf 963877535526600768) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953526425) (lf 9298113878533520130106) (lf 12953526425) (lf 12953526425)) (node (lf 15101304993) (lf 9395535884) (lf 15101304993) (lf 15101304993)) (lf 974959)) (node (node (lf 84122774184073) (lf 9150368766067990708240) (lf 84122774184073) (lf 84122774184073)) (node (lf 12027736550504854511682) (lf 1135043453861691468) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712081641) (lf 11140382756) (lf 16712081641) (lf 16712081641)) (lf 3490073)) (node (node (lf 6509830169) (lf 8264979098121896673304) (lf 6509830169) (lf 6509830169)) (node (lf 1974497) (lf 120959097602084) (lf 1974497) (lf 1974497)) (node (lf 16175194349) (lf 990883183661121574) (lf 16175194349) (lf 16175194349)) (lf 3342667))) (node (node (node (lf 9739988966106397196292) (lf 107212048007184) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 855780147877691534) (lf 1080966172666970166) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956933029609626) (lf 8117315064743311228936) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1121531563521933496) (lf 115461874925636) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5570207763) (lf 1135012667535679552) (lf 5570207763) (lf 5570207763)) (node (lf 1126004372998013082) (lf 1135012667535753280) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925283) (lf 9395732492) (lf 1925283) (lf 1925283)) (lf 9445859000902036996286)) (node (node (lf 745499) (lf 7822284257551779889168) (lf 745499) (lf 745499)) (node (lf 1613961) (lf 8855419056655101018196) (lf 1613961) (lf 1613961)) (node (lf 16846250187) (lf 11945787428) (lf 16846250187) (lf 16846250187)) (lf 3326245)) (node (node (lf 1400995) (lf 981868287690899480) (lf 1400995) (lf 1400995)) (node (lf 133605092925651) (lf 134153237332016) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880275) (lf 801734196187250730) (lf 16577880275) (lf 16577880275)) (lf 3359067)))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 1138823) (lf 1138823)) (node (lf 7046897703) (lf 9298239960631389061144) (lf 7046897703) (lf 7046897703)) (node (lf 64327672045589) (lf 14966931530) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712114419) (lf 13288128560) (lf 16712114419) (lf 16712114419))) (node (node (lf 11476885643) (lf 981880387217866798) (lf 11476885643) (lf 11476885643)) (node (lf 16308986035) (lf 1117009263874179126) (lf 16308986035) (lf 16308986035)) (node (lf 8389369941) (lf 7453367386077380771848) (lf 8389369941) (lf 8389369941)) (node (lf 68727732084845) (lf 129757136912476) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10268876947) (lf 1135026963804553306) (lf 10268876947) (lf 10268876947)) (node (lf 96718788228421268288176160) (lf 8855446067257749012544) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1099008067021611204) (lf 990873288056274964) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 17248952513)) (node (node (lf 270359) (lf 8855401004873196158992) (lf 270359) (lf 270359)) (node (lf 59928551710789) (lf 860288693024784392) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584211051) (lf 13556596772) (lf 7584211051) (lf 7584211051)) (lf 3359035))) (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (node (lf 10994736874783047434250) (lf 9150449847353957941294) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1761367) (lf 16375513183) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 12348522552) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301739535) (lf 102265520750650) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407757334) (lf 927843783054819386) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778319) (lf 8707908112678497615880) (lf 778319) (lf 778319)) (lf 1153060609606975724)) (node (node (lf 14429659287) (lf 8264825971336519286800) (lf 14429659287) (lf 14429659287)) (node (lf 1613893) (lf 1135023662652096588) (lf 1613893) (lf 1613893)) (node (lf 7584161895) (lf 8707745989688981749780) (lf 7584161895) (lf 7584161895)) (lf 3408145)) (node (node (lf 1564827) (lf 837753097467379736) (lf 1564827) (lf 1564827)) (node (lf 12322920488879339913230) (lf 9932890132) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8855513644349823500462) (lf 828753594659766310) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3227973))) (node (node (node (lf 11208302727) (lf 3473791) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 9150539919346505515054) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357895706) (lf 74770817515528) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872528070710259417144) (lf 9003002001051137835064) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10035244958226898321416) (lf 1008911880586788928) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 136352328261784) (lf 9150593969139103825978) (lf 136352328261784) (lf 136352328261784)) (node (lf 106994141370981130044981282) (lf 828739301008605196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2105591)) (node (node (lf 101715631349909) (lf 79169937915920) (lf 101715631349909) (lf 101715631349909)) (node (lf 14430101703) (lf 8855392031758801862734) (lf 14430101703) (lf 14430101703)) (node (lf 8255283307) (lf 93461709930532) (lf 8255283307) (lf 8255283307)) (lf 3473693)) (node (node (lf 10805780625) (lf 864774696439644184) (lf 10805780625) (lf 10805780625)) (node (lf 131956429406352) (lf 12819185706) (lf 131956429406352) (lf 131956429406352)) (node (lf 17248952557) (lf 8560172046994641551398) (lf 17248952557) (lf 17248952557)) (lf 3490125))) (node (node (node (lf 9731907717) (lf 1116999919636250640) (lf 9731907717) (lf 9731907717)) (node (lf 8781505959233624260750) (lf 927847081589604406) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332555817037) (lf 7231889363602151653384) (lf 53332555817037) (lf 53332555817037)) (node (lf 8389615723) (lf 134153572876356) (lf 8389615723) (lf 8389615723))) (node (node (lf 10403094675) (lf 116561319460940) (lf 10403094675) (lf 10403094675)) (node (lf 8389107771) (lf 8855365002464456196160) (lf 8389107771) (lf 8389107771)) (node (lf 8929278100447367282850) (lf 8560172032700990390284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 8658067553)) (node (node (lf 12550627467) (lf 8855301925681393827856) (lf 12550627467) (lf 12550627467)) (node (lf 50033081294923) (lf 9298239993616737894484) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941613) (lf 12348489764) (lf 1941613) (lf 1941613)) (lf 3260715)) (node (node (lf 3691372583) (lf 1134990677303197720) (lf 3691372583) (lf 3691372583)) (node (lf 120410953375891) (lf 101161445589048) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 101159096746032) (lf 16309182643) (lf 16309182643)) (lf 3490139)))) (node (node (node (node (lf 1335435) (lf 3408241) (lf 1335435) (lf 1335435)) (node (lf 7046832165) (lf 954858784151748654) (lf 7046832165) (lf 7046832165)) (node (lf 121510330785941) (lf 990907373118521426) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028053) (lf 1062960569982206000) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5167489035) (lf 1080971124630487086) (lf 5167489035) (lf 5167489035)) (node (lf 16443187379) (lf 1117015860944044086) (lf 16443187379) (lf 16443187379)) (node (lf 139103322218715) (lf 8560172030501967134728) (lf 139103322218715) (lf 139103322218715)) (node (lf 68726792364093) (lf 8707908158857985982556) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 117108257235077) (lf 1117024659922944112) (lf 117108257235077) (lf 117108257235077)) (node (lf 1153027620231119008) (lf 9298239982621621616704) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6912794663) (lf 81367887380500) (lf 6912794663) (lf 6912794663)) (lf 3187075)) (node (node (lf 221199) (lf 9298167898639304491024) (lf 221199) (lf 221199)) (node (lf 59928551710733) (lf 9127583752) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960527) (lf 14093533220) (lf 7449960527) (lf 7449960527)) (lf 3522875))) (node (node (node (lf 10000343173) (lf 3539321) (lf 10000343173) (lf 10000343173)) (node (lf 15772016811) (lf 963865983540887598) (lf 15772016811) (lf 15772016811)) (node (lf 12618104422856248573974) (lf 7231754255613330292744) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130803) (lf 7453367412465659838520) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745239183) (lf 1135009371618508858) (lf 11745239183) (lf 11745239183)) (node (lf 66524816023607) (lf 1080966172667117626) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 81373255860236) (lf 1827023) (lf 1827023)) (lf 1153060609204256988)) (node (node (lf 1253401) (lf 783705503623921680) (lf 1253401) (lf 1253401)) (node (lf 11953940565910645915652) (lf 1008926169741606988) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121098345) (lf 120956211920916) (lf 8121098345) (lf 8121098345)) (lf 3522833)) (node (node (lf 8191210140627507527822) (lf 954846689523843096) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16040714439) (lf 1062930883168428052) (lf 16040714439) (lf 16040714439)) (node (lf 62129722695729) (lf 990883183661023270) (lf 62129722695729) (lf 62129722695729)) (lf 3162439))) (node (node (node (lf 13355901063) (lf 13086851107) (lf 13355901063) (lf 13355901063)) (node (lf 91277957943850287122169894) (lf 9298167915131978907694) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 138003542139083) (lf 990866690986508296) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775456441) (lf 13556596796) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9731956877) (lf 1080969474624847936) (lf 9731956877) (lf 9731956877)) (node (lf 67623924949035) (lf 9298276008120105762874) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876163) (lf 9395634188) (lf 1876163) (lf 1876163)) (lf 2056439)) (node (node (lf 720660063086346376) (lf 1134986279256506384) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14430036103) (lf 8855401038958056620110) (lf 14430036103) (lf 14430036103)) (node (lf 7449960491) (lf 107756703318052) (lf 7449960491) (lf 7449960491)) (lf 3440927)) (node (node (lf 15100813457) (lf 8043645190834743672856) (lf 15100813457) (lf 15100813457)) (node (lf 63228026216531) (lf 111057050353712) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679251) (lf 8707773021182350671910) (lf 7852679251) (lf 7852679251)) (lf 3490127))) (node (node (node (lf 1006739467) (lf 878307490654584856) (lf 1006739467) (lf 1006739467)) (node (lf 35737416622097) (lf 1116998268757737526) (lf 35737416622097) (lf 35737416622097)) (node (lf 6241869909) (lf 909801896485978120) (lf 6241869909) (lf 6241869909)) (node (lf 8255135803) (lf 115462277578826) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 123158389325900) (lf 14161207443) (lf 14161207443)) (node (lf 532543) (lf 8265096213702441074752) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 8707773006888699510796) (lf 7852630117) (lf 7852630117)) (lf 8658034753)) (node (node (lf 4093861901) (lf 963849490866470928) (lf 4093861901) (lf 4093861901)) (node (lf 99739700883462732043010058) (lf 9298276023513268551766) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68727060930637) (lf 491556) (lf 68727060930637) (lf 68727060930637)) (lf 3440943)) (node (node (lf 126455515504802) (lf 9298086838244058185752) (lf 126455515504802) (lf 126455515504802)) (node (lf 8929188018558074372242) (lf 1564732) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528306159701) (lf 1044936275599491120) (lf 66528306159701) (lf 66528306159701)) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p26425 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x80c29383729f5700e419f477190761dc23f6c8090fd91e3e41d878e9f5316ac2ed4fa784760ba27d2c60d1f470cfc417c7bb105d3e860ec83209f3f1d144174f9d8a260d1a2c5c1db02c916162c2858b09ed3e6e02b806106e509b6377826d037d3e66030853106c93e5e0f886870d020a6a7cac0c50182009a19fc327067d3e4e2588705098d3e4625184d09f1f34a4702818119c13ab60bb8eac9f1b1c1424581111eea3c447c44d339f1a10442068d329f1b34f420c8e6e87ff0cd41ff4f8b826e3db27c4c1c705e63e1e0b6818c9f0b1bf42458f750392202c0c6875b8f621d6a7c1c1d51ed53e060b8867f07b611527bfc1d702b93df634382ea899712c42654f7b8b4e169427b4f798392122c25886fd098e193c7bbc803107320ec41c4f758962072424584c693730b3416182c913713dce29385509ee3015c01f807c9ec71b5c36f86b48e8f0c9c01c81150e8e0cfa1ffc5f707fd27167b189c49edf1c242c786b69edb12f4323835d0895389e25e8e491eae191c2254d2b9c2a34ac2078e2687ff04141ff4f6b89621c142638ef7062d3da6273801b04053d9e25c81db0e161342176c30905d93d960ed84d08ef7156c04184d7046e20443d1877a9ec70b1c1608a7e938b271415d89e49ec303ec2004f5f9eaa3d5a7aec01900f93d6e6cf84071b113d660bb82ee9eaf015c1014f558a5e14ac3774f5384760baa148c1eb05213d461418a369e9f0cd407d83fe9e9b1a1c1764f4b95da0bcc5604ed78e123b5a18fc70d063d3d2619a83fe9e8f07b429381fe8f7f02d4181859d0e023bf42e4877d8f7e1df2686c0b504c50bbe18482ee99fb0c2434382ee84eb0c2c13a4cf984e233d62d985af09ed0cee193833a877f0dcc1df836499e333c467c8cf5072e343267cccf119fa0e5467c4cfd873633c667f8cfd074233c27a2c6df0daa19c27a1c6f50d453d0609b84489cf70e741cc8e7a9e7f06a40d9815e9e7b07a404482389e7714041a047bb8ffa1eea3a1c0ef006e1044767874302291d163fe87448e8f1ef43d187469c9314c47244f398a16149c7844f37860e1c640f0831e9e6b1c64799c1e106413cc62ce8305050602d41304f2f8e1a0c82796c6f906291326258870109913cae0ee83209e5313fc0168ed89ddf13fc7774f278ee61d923a0c7850e813c9678487070ddd3c8e32f86670ddd3c8604482368f0b21043c24e7d84fa0a1c4a04d919b22141c2818e7c9b23363c27f8d909b7708741088d4a82cf357c1058dba82c7058c0d581669e3f048421a4f1d820a100a15ac303056913e627c87b49dbf0bfc76f4f1b805e0cf278cc33100b603241b24f1781220e3a78ac8530ef93c4e25884c903163c46400875390921d4a787c13702c93c3638084b10b360edc785c5c90f7e1f62784c6830d0213da100c1ed04013c1e04883909c9307b47244323860e0c8a782c50d0cca1542781c19f01b13c060b784569dff167413e85c89dfb16740fb82629df702441c94ef98d120fc42364ef78f5a201e40488069dd70c0c15d8edf83aa0c6276ec30303ee167413181a3056d3b6e33f817105c13b5e2d286ee9087151c3344817817e0774074473189ae3bac2c1472d858e0b0453a43558a3e01441aa472983ae0592392c76709f3210c39841f389f23b74727850f1aee39040f2803b03e638dc3b6872d0f761dac394882d0ed21c9440b8edd1c9e143c72083271aee00ec2868e530a16394427c869b1db60d042c18ed70ab2391a76dcedd1c9e1434729850f1c82142c72884f909be136c1cb8edb0742391c7268ed707263b7c22c85df1c953bd607180ae8ce708946bb466f8ce61b5c3374ef38fd2214c3a44ed78832104c2068d2d1c9a392c07d8ed69de3001c3d94ed789be1374202840d1dad3bbe34d85829ddb135c775c81510822032774c36f1c8100ce0f280329dcf15642c04ee599d60e647234ee38ab616023dbc7b71dc320cc40b4edf8d36183a76ecd77043e37ea76dc397074a391c0488cea9db307940f94ed79c96116420047c98f9221043d94033806607ca76ac155029e06fa769c505007210641a04ed18ba617343774ecf8a0e07ca3a1c76b10361d0a32dc65b0cc21bba304c6950b1218242ee84f69d9b04bc31b814b0cae3b2e3a7880910793b262d582749d8f0c0c0968639056e195c3c6885310693b16342846c9d830ccc7604ec38a4e01741014ec18ae6026c1c84ebf89ee16dc2f486ee9d7b03dc07a81be9d770c2c13946bf897e16d41e146bd8d7a1b5435f47c78ffa1f1a75bc6d30b9221443dfc85310391c7e42087c8800f1c7c3df4005800e001475b47d5904a1f52215c32f08551dce42087729d730e6c7074813826e06fa3f2c7290fc91c8e39188129d6f0b6c2f082928f131ca43c447c18e461f023e6c6f50b9110ae28a842b068d09be185826e8f0f1cb43e647758f0e20cc3ba4eb5839e12c403684c91d670374758c8050e77209439d413b827204ec0134eaf826a04cc0134321860e0c82724c0610405390e3cb885310890c5e17f83169c7f38fc72183991c9138fe1ce83a31c7d08160f6801b09ce0812756c6dd0daa09041774eab9d56238c436828311213aae755889f04fe21d2755c28105162192754c05900ba06fa753c2810516253a752c045068d3a8e7518d0707463a5a751c3a50742340a750c1d50629) (q (ReplayFast.packedGroup 6 0x403c0da8cfca09305b4179818ea08f0be437c83168b43071478982f70b41411637b8fb2a08708ec36a86d905de06d48075041900a208c39d87ff1e2a0a2405a859d1dfe216410c80daa07f08c4798503da01e1b84177503b82da40e633d82e2902712f440950378df240d618b86a5206720b43d34fd99fb2171a818c4cb1f5e052a809c19f202540be3b787bca05b3ac4265502b9e2a1cd2814c49f09a1409e33f837708ad15d611f8574a04b0c547eb814aa04702e41db50218d2211c280fc111028d40762c684f6a03702b40558026a03311c423783ed095d405e31e863b826210fa2d0c67b02da0c0424886f7039212c43ff88010f2e1d4c41682e305c206340c786a50d463bac041855b0bc203b40528581102a1dcc3c284d7046e0a4431d85a110193dae1458f6a9fc7166c7f15015808602ba809c3171fd20362806c59d05024032808c0bf201f08ec75d500d9fda20a42e3500b8afe1bd424c816f0cf20ddc3528ff308ad4026352884f8eb6213a803c1710cfe0b8a802c17108ad400e757815ea00308c41274fff835a06e40af4ffd80ae0802781cf03031d3fee7f483169ff304bc0a54ff78b360ed27fac16f090a19e422b4ff38f4621327f8c17b0d2211ba7f7c1110319172e373844a8b8b172c36285c49fdb071c7f5c703062d3fa639e87ac9fcf02fc75d4fe5817e3f3a7f1c0b707693f8641185c89fbf063c7888fb29fbb1a1423748298f5e20a27edc1df09a13f667e984ca9faf1d3c3d64fd58b3617227e9c807104d3f4605f823b1f9f16ac75d4fcd8b6a3aea7e5c5a304c53f261188fc7813a15dc1274d2b9a6634aa7e2c0db0e7e17223abc73b0ead3f0e3f287b89f8319e422a4fbf8b3617027decfb30d4a3eee41688009f733e647dbceb101b53eb63dd876080ab1cbc3ff405380a601540df4fa78e561d827d2c50b0aa13ace7598f989f23069c4084f8181b2171c39fc73f10513d7e00b807c9ea714147d24f3b8a163dca79cc35708953cb633c88329e4302dc06d4f1b9abe14146b54f138dee3c062488fb29dfb0304137479f8f3e202a775c6a309fe1a92304c5910c1109b6185826c8ef707a43bd427383da09ca76ec1ed1f5933e61858cf89daf07b47af4ecf83923c4a713c27d1db936ee0f68e268f7f0a243df41679b76059a263c6fd098d3b1e13e8efc9d430b147634e7d86123e9a73dc4b91f2134362598f80938b0e7c73d485b8d063b5a42cc3051a19215e1858f5290ab26e44e24853851239f2424c1ed1e71211e17f8f2c8e8707943a14843864e3cea420c3271e3520ee2b08f20906712cc7804825806e3b3a404c5071db11ff63828eea8fef1904421431985fe0c62130c30504c108d60f48234847307a411c423783d208da1c2c32b07090d3e194834e856f0c0c15b4263860a098a1c0c32b07010ace18182b285630c0c1584265860a099212fc30504bd08ce0f48232852707ac14947b185fe3a8218ac2ff06290c4e17f831286230bfc188433d864e0cf219cc32706710d06193834087cf0cb41f3435186520d421a9c32906a50f8e19683e287d70cb41f543e5865a0f9222bc4b308ad0ed625b83b488a712cc22947af8f621eba3cfc7b10f3d1e563d887948e7f1ec439f41a79012069a3acc8090eb11f5e40487d68fbf20243ef47a390121fda39ec8090e791d3e404874e80171e8c005476f8f461dba399c7a30e651e2e3d1878a8e571ff43954823904a208a3eec8250fb91e0641287808fd720ec3f5482d9092211a3f8c8490fe11f4e42487d28f3321243cc480d90a62032397c8530e5d1fbe42987ee8fd3214c3f447d990a61f623cbc8530f2d1e36429878c9037206c41647fb90361fea3e5c8330f95135e42084d68e3b210438e47e190821f82369c8570da5214642d86d290232164369480f90aa1b4a406c8510da5135e40684d68ec7204426b4761901e135a0d3c763034d1d7e3b081a68ebb1d7c0d3472f8eba069a005c72f00151cae395800a8e4f1c9c00547218e42002a38ec71d00153ed60238427068d0b9618082e485c30c0417042e386020b8a22ac4b308a910f625a843c887712d421d443f896a10fa1d9c4b707650ede25b83b686ff0cac1bf438386560e0a1bec32b06f90fa619683e89f6712c426344c38962130a262c4b109893e761978f9c9f2707547c94f7d86123df2762c4bb1d890c7e183831e9ecb12e47b24f5783da3d5a752c32f1d493d0625e8f409e9b0c247a64f61866a3d827ccc1d309913b7e3828ede9e7b158479e4f1786663c5a78ec5f71e393bee1998efa9da70c9c76940338a0600ca76dc3011db53c1e1998f0686ab0ca41aa4ef989763be2764c30b1d9109c6185827084ef0c2c13b43c3897e0f0a234c4bb08d10d1e1978346871f0ccc1c7438d86660e321fdc33507f50bc618482f085d70c2417542e986120ba2101c1ed040507fe0f681fe88070cd420143fd866a0ff20fec1ed03f9113625e844c889712f42254449897a112214dc1f10535091e0f7824686cb0cc41b2439186660e421c9c3330725100619a8400888b12f42224447897a111a18ec30706390c6e183831a89a312e42684471897611c2236c4bb08d911ae25d846a88df12ec2374f6986623e6227ac4f51ed13b0e0f68ec28857011c2154fb1828e3ebe401874b90761d2a139c1fd040614ac1394fad9c92) (ReplayFast.packedGroup 6 0x4142fb829aa1d3159c2c950e7813a4002872cb1d058a29f27cfc1151f3e1832871c5bf0b0143862f280f307cd437e36e86e90cd943762f0860ca1b717ac7b050d98dba1ba433450cf8616430602b81fca15f16748575097860219ec406506583de07b413850618bea4182352c67b0d4940ee0138f95212d402605281c5031d3fa60ed813709a21b5c2254fbf817241927ddc13702bd382637e86529b0b1b5c37385da9af318dc097843e8637076418d4c9582f61a442364b7f8dee3eea56bc7110cd92b1e7f4831885c305b433d82e095171bdc23c8fb294db074c84049cf8c7a04c415b481783ba02fc40b8b7f1d75205e0ee8ad31e5e02fc11890cf03ea0a44545881720863cd4190831b0de20b3c4e78b8717122b545078a6d1539273e4e78b8b0afe2d1a4e7c9cf0afe2af454289f114db0bdc81d8cf10f371e3c3cd49cf9af2284a40bc1dd102e0b3c18d4817939e2a2c14888171e5e02740ee90431e6a0c845c48ad5141e2d143789008939f205c0718f2f102e2a2c8218f3503ba0c84378831b059e02fc867824915a607d464a89cf05ee284c6bc8b8a939f273c5368ad719e214fc1e48791158e208c7df4c959b0a325410e8e08a013070c751c49918f135e629f8ea29517402486087010392323416782b903ba2b4c54580bf102e433c0fa8231013a3cbc82190c51af228644e389d50a7e18e40b68fb31d9e200c084878f10720acc32890d7851a17ec1544d798afe35e44e550c18392323416781dd15a62a2c1488231102e02747978a170922410c6bc89d0a013072464682cf03ba2b4c5458291017e205c8678269013a3cbc8048a15142e1bf42488c79201e2742804c1c903ba02fc40b90cf191a0b3c5698a8b0522027479783070e020c8436d9043218a402429f90c11ee63b0c2938f0509ba06fc101816900320a6c15481091d9d430612480e31c69402650c8c7913a538d671a8cb7043a36b2646c1dd063531561108d6695b7142419f4ad385a21c4c1914a8b991a315454581dd017e205c04790cf03ea08c40f7809d052202b482183210dae13d47248491039e2b6c569857f158235e60b682f71af12b4e37b81cf18f229c4859812d10061e3c15b863d154a2b4a63cc2f720112b6e56d82f718f135e6860903a991b077415c831a98f32b6c248903b02da430262ac1dd21ae0c6a339cc550ce635e410e8dfe98ab31e4646821f18a9435e1488a8b0dee073c0ee80bf219e07d411882b921a6435c0ee80bf219e09a480750d3839e434a86bd0d721b6436417b8a6ea1b314fc86c50db85ee29a286cc6f7091a15fc7d990d59006201441c882321aa195a86bd0d70a7e1bdc2488fb310061ffc40088390f2e20b432b903b0d9229a42bf86a4a1af1bdc537849120761e7e3cf8fb2a1ab1b3c2e050d181fe009a545d0d11515434e2658cf10f2b1e5440550d183ba1bc41904a8b83ba02fc86781f51515433e13a8b7f8db20c82553c29505d92a2e05f81dd06421b6413a8e4909ea0c6c15c87130dae417c0e78817011e08c40f7809d1e5e02b48218a8b154e2d3c096848f1f66200c3c782b70c7a2dfc552c13b08952a2e0e784cb10061ffc3c788390f2e33c45398aa5151605b429f848f0cb2195c76785fb0d920424154828d05c93a8e7508aa0905f0b144174cf1858a04b431c82b6938b33c44e28ea31cd53f5629f8fd4a19b073c0a550cb8c6e194a417c12d2141205e40b8f2b0e2e02fc36c8275105e3cbc11f8f5709b2164c12a40ff820603fc0df50c99d0a341c1cc8e74a18f0fb422250c58922123c4fb50c39d4639c2850c6fd2063073c818482f9d7609bc2d98f568c0f20bc303479982624282171c2e30f321e9a802c67f200943063ce818ea09b071437a80a520993c0e0e2873d0eb23c0a85fc0a5038a3c4c85eceb101b142ee11d82eea173046408f8026a0eb41d406c502d83a640b406d50b787da11220a1c75d0e96050a852c5b5214942d638c84d0a167072478950b18cf21a92857c2830b8d42b63a78792a1571e740c650a9892212645a34fbb9f663eec35148518f2a21427dec6f71f79429e19a833308d542960648274a147068c06d50a18c7a0ad284fc175037d1d5e06d875703194276427818e8f3b1d643ce500982da19ec804818ea13701b48395099909e1a8a84bc23d1d751e1e09b8f3887070edc1da851b0f0e0e0a84ac23b1f9b03247e65093808a3e72831c30920c5424601f8053004d423e7348d2f0832396a846c0b904624172839c1c9022241cc7ba508b82f60bb2844c1110315421e3f88800a10b0c5c0c790838eb21eb2840c0b701b141fe817833ea09b15fc8265043a08608ec19081a9035a40f2393c6e1201d0a4638b8f2a825708ec67e4129825604a414887890e4d41f6118903982da40e283dc59d1d8e1df42e35079826e112a81cc2f7207141de096814a9e5f077479750758e761d7a3edc7f10fb541ce7d7814c90331ccc40c5071848e094a837c70b0d0e1aea836cce119b60e5466e506b8732384a834c6450ddd419e1bb90658b460ed2831c68b05da41862f886eea0bf1c5c190505d8b4609823b3c7230ecd416e3d68807099541661c087878f0e1d8282bd05707460e7470550579c1e0e6470d50558ae2091a347c68f05dd414e1f6846d20a31b7c224504f8d0a127c35d504d816a16747c0504b8476))) (q (q (ReplayFast.packedGroup 6 0xeec7608efca31b07548c64f93837203a23d8cf931dee1ec28c6c70520b61ec2191c1dd0645462e2da83d6a3131b643738668a30f4404265518587763b028c1c6390cad46068c08d8b0736361a8c0c397074236628bfc17b08e145f67bb84caa2f720e44105179817e09ba8bbc805104617028bac2690b6d45ce8b98d87073e33228b9c3a5072e332a8b8c1a9036a03a277ec5b71dfa0e428b7c3bb1e0d45b60979030a2d7137426c820300320a6a3a2c32d0e8940ee832903aa2d315ac1c944f18c8a13c23a0c6f30e814036381900c9daf433c76b51518a4245428a5c1c9229542f60e990bc868314241a050fd89f63eaa833c30521f9409e05c906682e305c48134f6b83a63daa263c4b1098d3b1e1828ec69d431bf475051618a12458288ec49522390b8617b82e0a08f071c823516783b63c3a8b2c70b1cf520ee0f4883a9c4f0b0c31c8e268f631c143d850db8846436a8b1c70d1f41458601d833c917f458417c82f3117d458645982f711d9457e339821b04523182041c083046f156c11b515d88b20e4a278c4f309e204ec013835f0895456e29085230ddd456631c82b4a2af08ec6015155811e022c75d5153803a004407280aea2a3158c28584f680b7016c0df4c55844e08b462a43b3816e0eca8a7cb9d0416081c5c9514d839a051a8a5c47b1f6545262d684f6a17b0a0c05a90bd1f3142d605b859b076d07860f090b4a28f17b43175145813211841c9434180760d028a1c7070cd1427e25d909e85ab1c4c16a51418b36415a824c1c72091284615f82bd142144fe37e90caa27b3e4c143880b0f5e3b7a876d0ed07f93c9e2f58402904b2f3410f8be883cb07944128f27107544ee28a8ea4a27300f40478ef497af101c1ca8bd69d67074c759474581e617943a247b5813a093a391c7230f691d5e0e28756a26f075438283191dee3e4a89ac749029544ce1f0834d0e3944be05b902ca25b08ac5f44f9d808e3e7288ec4b9097611fc88e512b9fa6171a88ec48b167d1c8e3918540a2373f0c119451f80a2147c1a95105839e1bf47d991019eee195a766c2cd1d9943b626e9100a1c7144c7da46c58d8a3eca836c28b20d9417605c905ca10b40d47d9507f81de177c7d3506d8e06166c0e88fe19fc20c6282bc7011f3240d67e985c89fc33f843d55013a0661a8a78ec0fb08053b8607d83fc986b0cd478e4c2f897612fc614c5670719304e24c80a5038a1bd417c828b20264212601c69102f60bba5ffc2f905ee27225fcc6f90cf240d25f9d05720d92fc665c8d23073234825f7cf771f650b560ec82d506451d0625884890c06131c7bb8652822b1c3c33840ed81da178408a874105252f86342846897af11445974bbd8ace0e425ddc573072500ce3b7803281e302141cf80a881030cb407880810e392ece28d804f06a52ebe34386b6975b08ac1128cc4974f0e9419e4b8d8dbe1b5c534c6290d6d134e120817705d108e601b82db01da08e43bb87730f121d9414984d31db120fe17b860e80132f2460180090ed3142401d840521e513560e390848683446c1a043e98a124472119c0f3046508d6284803b1db108ce2f283e880132ffc5d38bc9009a300c15282a917e600ec2848ed90ed23b843b287850ee629a40048bad220a44ac61a8bb3177a154c26d84eb175e0e5c2c190e30d2a2eec332862e80130b6c41f8235046613540048292907f20fc5ce4a698076142476c87650f0a1dcc5ce80ed14d20b6c14984d5046a09645f24a698076142476c87691dc22f5c882912b186a154c26d84eb185e29a434a862f0cca2f94609912d185129a62c18397182520fe12c8bae8f171ebc41f474585261e2c3b143e78dfe0c6217ec5770499079e26d84eb0c5d069e53a82f314d101365e4804d0a12300a043c011003a02ba026c04d04122e72026cc0317e244bc5ce8207175e2e74103804d17de0a7c5ed404d973a081c01d90ed1db22f845c685df082203bc1968b9d03ce0bf43b2876d0ed61f843a2881b07ce0fa408a860d0c1e18dc0978679090a05bc0e186f30cae3b3441e804d0f46069c38e808708ad2fc65ce829d17e208245fc4c1b812202ba5f8c29d054243b41468c1b20fe2fc2898c2bf0596269a83fc03b20fe20225f8cb9d04122fc261ac3090616441a60dcc35081a306a7c0c57f1f0144be1068b9ca25b0e5c871512b86120c2c2b49106a2530a0c14589a897fb17ac7a44bf197fa0a845f84bd186120c2c8924b9d97a20c2c7a38b9ca24f13ac12344f989f20cfa892c255049615a412347c786163d1a3b0c7c70ec12e765ce8c28a2471e3c3ae4b9d973a2f22890c4e30b252e765e890cf044a2e7288fc00d0032049288bc2ab222e0a9a88ec03b21e5446e3de876f1db14466288862f09d6164a88bc309222b03e414d5113825e432c888cecb028d443e1458283145d2a5e15d8a96a21b159c783510b8a221acc31751099f5a0cfa883c08f048d4416184830b220715cc04d8246870315841c050ff93ea43fc544510180220d1a87fc2bd058a2bb287cc6dd0dd20c1c87c50fd896e02e40d350fb924e0afc49550f985ae189c33440618a62018410050f78a9e19a277dc5671df543d600b80aea1e741fc76c434f8a360d3a877c4591df51e4e28a90ee8e9f1e4c3a781469437286c16289a8a1e317ac31750ef884a3a92876c30921d7) (ReplayFast.packedGroup 6 0x1b9c013926f0c320a6415480fb0bf148c637086d90d6e053430c8cf4953f284454f4adf85f20bcc56f517da46249d21f8c3f1095d44fe37e917d227d4a46941897aa51f1b64268849f251b15ac1dd838ca4731bb4375856d048e48e404981bea51704240b1528983a64a223cfc1c92072124437b879e96ff180c2448b7e9fe71be417a81711fe61a92944c0a5091e3f7a32ac78b0ca94a1e0f7824aa50b173c12a4ca7825e329c8654fef892e3fba780c6f31e0141f63cb907ca5070be417b8960a50315fc3524e439c8640e293fc1ab09a149f625186b8a4f714a42db52798c320aa2926c6e10db2186435c86e721160a5c92685f8a4b31bfc92c47918f021e42910c03d015d443e9108aee84ff443c580827f14a949de4b789910502251a93ac5630b2547760e991dca45348a4057527383aa132a938c231049949be2b1926d8b2213da935c82d0d41395e72b8026a35346a47d9519f8dc2467c2c7814d1ef549a67578164a4371bf490d5267820a1002932c49f0d69498e92f824c8d2f203434b864ea1f7498c87d82cb058a2552931c97912760af44ae4ebf8dda1b8437586d90dce093435b81ef0c3245242b68ebea4c30f142db4f51945615fc51c4ea7a4c23a9c58e827f14c13a9e7538f50a4c349844d05129a4c644a449582811249498e4f1893904fe26c2930cea712f1497e04780aea4bb03ec216525b8026007c05750f5801a43d2132c0b904c949663798b1a83e707cc2c952578a22164a72bc6ed0dd603f472b49df8942277a91cc097247146b60e791aca4ab13a427785b6a3231bb437086eb049a464491c5253955e0bdc58d525188f62b9a927d1c905e62b0a926c6b3094e107c154524b81f60492924c6e10db2128472fc62b0d7133be6778e5f0732396a158c12d0561491e29483649a6f0e6469b52458dfa1bfc58b524388f62c4a920c0bd00c543964e182bf13c52a8e55190e4a47f07bc126523d8afe2bb291dcae90afe2c6a91cc56d048d3e4e0d58f92a46313649185237963e0bdc558523588f62c528cfc6191edd2a968cf8aa4a44b070c4f045ed8bda4892919c1ef049d0efe1df852906e548c626d85b6a45f1264916c485167d434637686eb0dce018c226833521a148262739208a45715ac1c852298dda1bac913c08d011606fa90aceaf242a009a76dc28d1db548968c98432a44700740925211a4221d22721ce430d49476624591d8a4431214573521f891e3b3a7c2cfb1033a3e1290ec6190bf13e160888f84a437477431b9100a4330b4479b5217859e3cda90ac11702b9484e0e984caa3f308746364847838e0be4423878b23f148460b7872ea41f139427585b6a34b04440e682f9092e211c3d487ad0e961d648d25111825a18e48884ef989423be2845c297211548360d48320909f125c427520b8c4219b2904c4ed0b6d1d160f58744a40f04448885205893a1342901cf770ca946968d28146a4031b8436c86b6a3ff425c33d82f7108a1a8a8fec5210aa145262d89148a3f70a5c17651f98de6180c3294faf891604442628faf028947de765914ca3eb394472083a519d547ce0218124a3e30ae48f7c12102c5467e19a83310889464e0f883350bee13da6f1c63d02621b8437387eb0f1e378a818c1cf23ba47444014fb1839e04447d88f748d8704b40e786c29a33393c10f8d769a2707bc0f691788cb3467c10f86589a23344468983971a313d063a4878d0fd2378e21e879907b20a342fc46c3a062132a32cc2071bc50fbe1f78f408cab19643618654a06340c44018211232547b631b8656a3d70fbc222515fa2be089c33951e78dee479a8f4c6030d45479e24684c2a3cb0e9c67951c38896470c22251e382e21f6c813484f8d46213c0c64c71843e081c63851e198be087c65a51df843a368a6a9c22b042208746a95111a222194a8eec6fd0995476e00e8019019547667d884c4a3af0e7c65851d5826210f28e9c1110c06444a8e8c12d0e9620e40a5822b2305473e036882e90a30c0c31e8851139d473637b84891f65472e0d4846ca32305cc8c882ec95470b2c15e8aa29de73bcc0a551c989220be43d851c7894610d228bc1cf0a2d471609682c5194e460a8e1c139080147060ce8ece993f363410e8c9ea2b304b48ac51bf88de11a40ba8f48a1a71bf486951bd8e02132a8ddc12d028d11f623e8b0ea3731c0426151b7893e11ba8dac109051a0aa28d9cebd027918b631c82c50cad145e380917709950d0e1a1862d0a2d46c638290309caf04040df4ca79d96052a34fc69f0d36395a621d1b1194e0e646214c77992e31dc65181e5189146c61cb8ca490870e5c42151af82f605cc20051ad8dfa46ae0a58ecb0ca546a675880d4a34f071c858c2f9108d29a674d8d05074a39ca3f8c7f10f4d065607f8400832705bc84e90b0832306440ca8192829b1b8436c8a68829305340cb8148a34b06740c6400180020cf28c0c2c314f936ae114820f1aa5367616689e29b1f21540f94c61a30236746c783951b553146628821318c1468e02e820284db1b8437586d90dce3b0c13651a198ba08446a7518f8182463a54cc12f025a2a623a0c6390e81467e6d182131a9d46761e485b6a3371bf40e784caa3333e6c1015197872e21028cac39f0769464e3c789cea04b0734812519181fa06fa8c3c1d5230d463e047826e9dfb)) (q (ReplayFast.packedGroup 6 0x28a41798a2e8c2337546c5820d1cf11486282803908323e8c308426d8176381a07dc279050e295205dcd5d041a36e2015c0fb250a0f4429080fb005602ec2c8802b05a609b2418c0bf01d11dbe1798abc8d87393c1098dc8805703ec01582548a4303ec12a451781723b1a035c52b03fd00ae79780fb0dc21b6437385631892192c31086b9005645c47c9928707924ac415c92b30a420db41b485b7089602fc07481c1217601ac29a84730aee1b842ca86e70a2e45443618ae914f627845838af5155e04b431e8de30fe605c458784a115fe04447a081468d8716542628c4f100629f46f18b0880d70a1c37086d90d7211cc361891b153a2df45078ad522a2378c0b682f30bba1d546488e691cb6063403592ae8d871b8436c86b908e613143ff87ef10061d2c382918d09620a1c2ca89d118e220c492491510ede2834108885115321b0c548817114dd2a665af817115a12746143918d0e0a20c44e886c3152a3e3453749d196d63e34568483185e627423b7ca990295170e2e192a28c1329f416089e280571b8436c8c490c421ae4239864b0ac615dc79780fb0b2a1b9c94383c925620ae49598c8119be38bc290836d005616dc70680bf0a0a03a40e08c510c1220c43b78ed91ac531d69618279050e296a638c287231a0bcc45e4c5198a2236c305891a98a344dc84488e298931644136d1fd0ac603ec1364b7b8e022dea0f2cda103ca089474a426d84960f2462480bd84da4b1205dc1d71f264a1c0748f7f017602f405f811d24124852305c60b2545313e38091771f6531262959174988b072408891d89683321c1128d6896772cec6f38dad041632da59dcb3b18c608346394b3b844a31d241dcf930e51170e41485c28dd73fac305c82925410e06044838083cb31bc62f820d196905360ee831e81f70f4c07d814d03ca1864315862123fa313c63f426d9aa631c462841e5a40203ee2b18591049203ec3158621212647f40f240fb81f6164437086d90dce0aac35c90e30cda47f4655860a81f709242b183c901f645e4904920f24aa4544375862b04d91bae2b183c9049203ec8bc85b70b221b643fb860a81f7164441d86ed01be1bac072852b234606fc2b183c90b6e095c0f6916f07a209242c880ab015a03ec79786e10db21ae459d864b05a613d410184f700321774926817d0942117484981251682312462283e918ed2d0610e8b411b1232646d34b419a66369a59dc52b234603948fe8cab21c6057c16b4851957e2d045438b3b0cfe2142695c27d050e223a07dc3d301f534966cd82191a9931d66aa82191b59311e42a8dfa81f731d46238c4b01f618848fe862b0c3231fe94e8c7e9a4703bc2078746994708d4817916098ff09342b681ef0db21b8435d80ad015633d495484f7048e48ac29480df01ca0f448c890d1094e3d248bf4c75989603ec31091fd015a18ac1a38caa989f14ac1268269040a3afa623cc4b01f618848fe80ad0c560d1c2b1824903cb20ec8bc81e4907718848fe861903da14ac94e926e81f7312c37086d90d6e158c12480fb22f2182c3fb919c8ed70aac89582a68c171b8436c86b7049245e490485630d7202ac0568f2f23fa079487182ab055207c416b81d7200509b684981e586e60f2493d40fb8dc21b6435b82490d7202ac0568f2f0d2a1bb437581ed0a5609b4197909321c649bc07d840507a2128415585dd249a006405e805d1df605f40df81ff03ae095c16b864b03ca35846ab8d6b1076182c283c81b0eed07960f2802d0ed6141c717476b9db21d943b5877310361834710883b1bd909b629581ed0dc21b6435b86b9015602b43738c4f188e192c655866d05a607fc27a820324de00642ee929901ca09b40be845d094204946958d6318ea32246518c7c98eb383401690f2988f312c8fe8caa83cb322463a8c7f03ca311a392c02d00de1c9476c4cab8a564662632c52b0401311662c8c4518ca00e47a94ca380763d4a64cc02f1ea5313e78d85070a123852625c5910299312664c8c49189610346274c99993210642078caa9933328c2088c989a43383471784191a4d3216021841f2495314e642822318a52f5e6918d291a422f5c69252cb9b1a352c10c8c58a59332046de820b1ac54b1e29f8654a58b320471582191b794b0e58b827d14654b061438279113d4afe6408d63044a38aa95ecc8b1aee082c6e452b98c524ae295dc6e10db21adc0a692b98c323dea95bc70121094ad66e48e4f0432322a959c6212285434609d90d0937b0afc4de52b18db21b9c9054e9d9cea3a742068e8e9caf07c472b52af88323d4a933c5f724cd00de01b8c48a55b14046c852ab81c60952912c1c724494aa637086d90d6e053430c9148a4130f2490452a78e0240d2597c47b165d29de1628a76a22704448895111858a4442912c1c92449195637f865506314a9637686eb153f03fc1fe4a1194222a7c16589c08a2f21fc471851711b5487637086e724394a8e3818318856718e415952a18e06171a7e9cfd30b89416e82d8edea25703e409250898e023f625bdd12b09892a6e0e190888b871c0c2e14a0d96f62a6c50682bd1bc54a7e734864d1cc94a76198832f06e52b6617c82f315b14a6e08284329fe712047f9529984760a5c7be52978cf205bc2428454a52b0a6c154529384760932918c5b32462186493740fb8dc2) (ReplayFast.packedGroup 6 0x208c817865694032e745c88211178127360d781bb02bd1806300857b0d41222e37c816f090a1352444cfb3210e115a443c3971d710b8e1798fed02da0b8a011c023140e221638982d1063906c610a82190cad008e4428a090e1a22245028f3514064b0c37e92d50572417c0d881ad0b1e4b1449881c5060e221c4458fb3100a1cec4e689ad1f5214d490d8023140127369628931038a09ec05a92d101b1008e2c785ab1f523aec11f8f530a96008a444c88514121c349628931038a1bec29f82891e6a280c18e82b9258638547d986cf2201221696792c512624b1c44289ad04f64b4a442d2c51262222444290430b422732963c491258a24c4144853f258e3f4a96ac71706394b4e05a90bf13d547ee34591faa5a302944f552c5a58a0a4450252c5902e26b49668a070a7e09f496292cf9e6a280a962c817135a16747978a09258a3852966c1dd15a54a0637a9280a58f15fc4f552c5893227aa7e9cfd31f310656064917503294b0e24789eaa0570a240fb80b50b3a216481580daa563188433750358e0240d483d52af918e230c01348839106220401343938ace0e4a66cc27919b14ab636f82eca36746cc0df444d8dbe1132537ca6f145609f45754a6f850e29ba955d26721b60a9a919d28524654aa628592a10b2536761648d9c942b28541638b1ca54f026c12852a189c6136c2a8529d89ce137c2a8529989d213842a8528589de13842c951f789da137c2c951ed8dfe04bc8fb91eca4f70a1c96352779ef6176a937c1f714e93a3e17b8aa89b6f350473a840f1d1d347e86886b699b30aec0fb8db69973347c65c818519b149b659b84911661496628990e8a4ab0114057524582ea041a77bd07b1dee422a908c6430889481e90881468c2b188c30a84f69fbf0c2c2d986ee951f07247ef46d1893e3b120d2c1a50cca12c425b8a8f05822fea0d2c4b709622d545b385fb0da2066c0d286c7240e0b04547417982f249128ecc03d23b1427604a8390a06742743514317a0660c5a926c17b20420ffc926525382f6493634882ec9813308c2078c08a1330be484c4f398c863ce23c5c78b0ca1426624b90991fdd492e286862ea493011c1a3524582ea009a841c2d302c50c568418314803f007c27b5223836a11c290ac68508e140860bd9020a4271a2434684f687c714141f1412581320e4a011c6450ddd004e00980230249483e00792228c8b148c32284f6a413180c5b44c1b808a306a001c4b70966000a5ccc34f173146de01a91b70f920cf28f5c4b7096602242b08384a1e71c44879437f869e302a001c7c3000e1f2c3d9837f00060cf28dbc4b7096646da7e1c4131849126e25984b109350f8e206833f1f8612cc25a85df07c54766048802689371a6424d437d896e12cc2ac837c869f12dc25a834ea36f02141bf519d8072103c19d8fc307cb12cc25a80ef07c946460278350a2ff1c3418e472988ba10041fe864520f101c603887289ed7124417c8f6aa03b1c447b24e2181723882766c58720392eee0e5806d1d99026e04d8bba9d533aa41004a918cb22a428bbc64708951e760b690390f3a4022855c16d215640e2062c0c5040545667609159072145d62f985ef0ddd45be32286ef0be611328acc0c11d7545462938202a267070c0e2892ca25717a42f386ee9f9702e47e550ff8b4607dc42c4e7b8e0a39ea31fc6410c7e13da7ebc2c71fad43462c4926c8b0b1c3c2c2863f0c2619aa2e3c59b0b8d394e0e890d09c97392c729840d1c8143ce3218668a1a32b1c06d508b85164a8a7ebc06d050a43347eb8edea10b3f5c95150658a8e419283dc70124250e261c483c2a0cb1534784505b8e0e1ad2763c53f0df602d477f877d1d8d413637d92131006201441c88230c9e40be36785c8803f007c1c94c498c86112a1fcc3f908e109fe13f9276842f31240a6c14d0446085c6a350238a5a1bba801c71109a13fee83280271f2a015c13a4dcb840e086c6e54f27886a3c9c2174feb83a20c5a710c5a31f7e38841314fa3958e03627c6c1d11ff6034a712c5eb07f534a67078e25081e34a27bfc56f07193d6637086d50bb53d4e2a2854b1e113d06883824c9e371b5436f86689d7f188435e4e7b83aa416a727c5490a863c22710c7df0f0520964128c2c9c3b142c27185651e46154270ac701039242126f6c3770b361bd42bf84810cf2170441387a30fbe115c0cf83b49a3f060c0c38d1e9bcf026c8818aa7004d2aae55582f715f52b6656c9252945309a45144de38e021bdc58f4dd5970212145c44ce39c22338c1cc8e1c9b930a0c8264dc184823d626d6c577255935a637e92589acf1bec9224d578d0a46da6a9c2c522b132de348908a996b19148f54cab83b639ea64cc5a320450fbe32283ee98ff0ca48994c77860a41ea094c12d02510efe94e83be95132a2463b8aec95130aec1648a8898ef0b0c53a4c71a54e46f20a6cdc10412359a015c02b029a4aaa5b6d0ff05920b344eb4a999ce2340c1cc8e80829b163c0158a99256216448fe807b029a2db442a8c518cb237ea5b6c02b00e631941348b6c989337fc6ad820d1b6d2df631082d6957f2bac1798abe96db038c1254b5fa53233d2568c153037d2a66797802b06e200ac03d86e725660b5a548cd631c5608346de4a6f84f22912514c05718c928360d9846c93a3120c2478b6c90a3)))) (q (q (q (ReplayFast.packedGroup 6 0x231a45ac333066a48523e8c86d079e236c0e98c7908e633fc1ea88f10e120154448858f0fa2234c81391e30fb222d43ff86871f661adc37e862111d11f461ea88f10b1e015401084ed06660cd43e84c7999fe0f54478858f10cd233631586bc918f0f1c46547d1a04241c226fc1270fa10f5634a83d523ee0f3c34a83d523ee0f1c46343d587aa233446384df079a238a463c8db03921bdc463849900aa2244199833511963ecc3ff88010fb21d4c41690271f7e234c81088b5258a0e7c35248cd87aa236c0e486f7118e126434a8021065e0054199833510da02bc4e28fb3095620048108753076622d226fc8c700aa22446e483c910d90f5646383d5079e238a1eac055112237241e8886c80ab0154466881711e20f5447184df18f222d433d88c70afe352c1e888da98f3137c4668055102e23c41ea88e32666232c012801b004200541998335204231e446944df87aa0154466881711e2137c17b88b5202249d494943d580aa233440b83d511b63f9411888f10f3e3f4445a4c79a0164aba5f0c49f0b3d233602a80bf0036139c015820304e921fe015901090cf0cbc19989c5118d20ce37d883290bb1cec4028fb2906702dc2cd82890a7e3f123edc79f0aee2004118875304a2027496247d186620cd422346c58c72219a28ec6fd0985015602a8021002a02bc28e46a18df614fc5dd451d84aa4ccc28e858f1e6a0f5a2cfc333066a2f8228ed1f70036139c82f81ad04063b22252c67b05ee352a234c70d241a3d3202ac0550b5631e2051cff70fb620ca02ac05511b60f3c63c405590da231c199833503a611a423980a311a6408445a805511e21bdc7d988010ea60ece05292c480ab0cd419980a311a6408445a8301097611a4239886d03a64ccc46588c718f202dc25b830b0e121a1425086ef08e22334052816d035206cc02a88e90dfa46a47678065021204440af887e80ab190c45288cf0262015426243a990da05c605288c6814711a4239886d03a6130499988cb118e31e405b885d064a113c1bb81710aee1b141d683a90146163c47884a50dee2a2c33c84050ffe20043ec87ef105a0ecc1da84530d4214742cf85df0a0a4422362c7d10faa1f6440286c5076905c6463846908e621b40e98c7919fe429c7d981710ffd429e37886fd1f52153c4744171a666232c3f78171116a08ec1284cff804200540574469918e31e40108015015e4ccc465832f066627142ea8bf308d2234c23b83771d12087c6cc446986660cd481090a708d222d40da86851f9e23c4118879e98f34ccc1eb886d11960ccc19a81c518f24cec4698685093e11a263cc8c71196238c47891f70dea15fc463886d004200541998335015e12640528c7919fe22d41bb93368d4b0bdc352533b90da008400a8333118e02bc1bb80a519f54ce60528eb2a66716d49995337a042234a99ac01b09ce080c10b533386620ccc06483c2a6633a34738840d1d314cbe1988335265b04dc22346bf81921afa995c4d909ca150c93b53298afe2dea993c1cf1e021e546a9532593020a145745323859a0b244f352f18d621aac3774e4385ee390a975c6250cdd372e9788a2b04f625aa6d5d1750801353617a86a49a9712440e48fbc99ab1c4433846c39b9636ac3614cc39a9635341cc8cc3040e4baa661ccd5043e330a990c4d90b254c7e2b185650ddd433609682c521994c7638b8fa0a637023405752efa5de0c82890c4d922414c66008807ca31f463c057531785120a1c495531593460a1458f53138476092a988c28712dd4c3e1428b16a61b33d427b85691d754c2e5808b7123922dda984c6ad0d6210d2983c7070ce148de2b185691fcd2b7691b82f305f22b72982d0a524564c12979c287050a260a779d2f312d518ee31e812f1de618ea982cec104e14c0e11f824ca60336246cf840f1a294bfe49c828513c54bf6309861d09ed19366d1864d1b4d4bee08b8160a5f34be4144828712f14be64d0828516394bde0d68160a5db4bb44c852f5a14a3b02976c2851601377618580c1013206fa5d7c70d175d3426680840d1a11375e167831a81f703ec517827d160136366c6827b04f225ba6c6ca2f050a251a6a5cdd71a96084c6c64dd7843e081c6eb4d4d9a9a087c1038ddc9a9b366c1098d4ca5a713ac96952eb8426334a429c85325da4baa979c28915d54bc6142827912854bbe0d68274a5db09ec13c8976a5d725341428a34a2ab45540574dcb843e372a8a3c511228d4ba612a808f0499276e01189daa5cf163c12652e58d6643a2971c6b324ad4b86114821b1b4535e60978ef31af14b7e38886430ce14b7638386b70dbe450a96dc0bf04e94b663218448a10f05bc84350578512415a96bc48f16f54b4e11f8cf8a58f107496352d1812a0ef41c74f7f88be3dfa967c2031e8e016475d52c78bd611642005123891644da83ec12d2246354a3a8c49918f24b142bb875120fa0932962c16d05ee063a0c9c4850325421e0e4847b0992421c22a5077857a41da961c287051225ea834c50b0baa164a5f2c45921b52f265ce8bc9040e2f92817c825225512f625e90689fdb418414d4f818dea3e027cfc4dd0b25312e14586ea96bf312c5af4eb9813a09525c8c48d13e903be2ef80ef1f3d281e0ba83f308d5066628a834681bb095404e904881af035c0cc80dc94071bec3d487ab1072) (ReplayFast.packedGroup 6 0x2ec689886c81470ddc05140bb916a223c0f781c70176228437c82f90496062404e8897112621c43a8888c817722f405d418983de09341258577013a064a0a4c06d029102ee05d88a1116a223c17c81c7113207c444e90b10f5a1d641548109031222344388897090a02a20c4c8b5111e0be40e3816d03120274943489d913207c415c82a6913322d444780bb11420be444e80bb114217ec45a888f0e06071c454889702de121433c8898915322d444781c7113a02ec45085fb0e0621c4446816d0cf622a444cd033013a48ca05dc89d118e22d444780bb1a56224c43183d11131218e2478f82817722d4447889d10c60a2c3818feb0f56208c0f681ef049a02ec2bb85c4918f22d444781f103de3df4179888c917b07bc97348b583de0a4492d824a8f37354c3cd82e0915707b46dc429183de3cbc1489285049922a624c889290e305ec43848a583e207bc7be489f83923c0244dc01516bd194e37e9182828f18e4096874b0f1e20e40a38d530ca6225608490d69123005430f86df20ca450a441c219044a353a43fc091202921e62e785d722550c4e37c9013062521de0579015007a3eea43accb91f1d21ce0e481c7038a25d2438c1f103de1a44178486f8392123c05291a890db496c943486788e211ac34284ae90cb337470583a51c3d218697682892621217e9798ef282830504640483f8e063f8240dd31725fd1f4628585928f9f0734842914c8f7b141419f47858e1e3ea23bad00f036a39f2399c70f21ed139e31e84e68e271b8435c46c58966044490346a38a6a18c47bc46978d0e3dba326ce3f19d9183671988871c35167e36f86b889db0b2493d44e787b6475226fc281057e3b7a1f0c02b25b50d2e1a583e11f4d0c7e0ec831e87d71c2c655438583a63eda1c0c2c923910cee17b8f86866b49ac40043338b36312a040c5e501010cc62cd8c4e865f01b481543258b3a2dea16dc59d05022dea149c0a5217908161bb8f2c8153071c0b7818c810b19e437c86a2810303cc16d82930eea3cf202ac4b509660faa028c00b0f9e0e12010d0c9010239ac1cf8cf280372a6426f8e6b073a33ca00ac01b0042014400a8cce80a300840288d15030235fa028c3330042365c04284e7073200d4028833b0f7a1ccc05481c500aa36840c38d7e80ab00d41998d9707320cec3dc881b0f66042404283311b260cd46cf801b08e601546d385050bbe18341028d6f053a35dc1b8864c840b177c30787e10e3e1e140f580f304660a4c8708c7f107e0e048554055885223da028c3330042365c04284e7073200d41988d93066a367c2768325065e3d6c2068da11b4e35fc1508d6f03d61794079859f067a1ecc3c2871d052601446a782f300aa08122cfc50109f636946d186b320d10086273832f06660cd41f482350eda1eec8b0886100422a6434b87d1065e0ccc04090c909da0a8c35990690b3e087c99a4697866a1a5c1cc8d01081e32fa010c01b002b008400a8ef48d2f0ccc19a8e7f081e34e2040c3970101167e74184f587323412273c32f1c1a0cbc6c4832f0036087c1b88e7289bf0e541d18cfa861f00ac7f341719afe08746484081874a33ea027c713063900961cc8cde803700946408d630036139c10582031b7900960128331065e0dcc027929d010201540b892cd061d10e68d0820723f10c3e43a827d10c90206198832f06e6009402784ed050e4b0443a80bf07a2246c0409069061e463417988bd0056403a187c227061e3242040c331065e0dcc012804f050e21d4960890307a2246c1998081044e326c652839719610206382927310161ebc8c691a705e6248c43f88bc809f14d41e783d3078e153c2ea88770d8a21cc43886fd009e0b248c3404f8dfa12c4362886f00420cbc00a833300aa219418285a3015e43240e484cb10061ffc41c880d0d2e193c33a88790bf63dba012c59f004a0a1413d805511290096640806d065e383401783311c2e013c1998e19066a388c5f38be30b3e0dcc012801b0042005442f8883265e23e421c84df079e0f1c2a785d511fe23cc4848e2d03a6477405b85010ffe20148cb872f0e761ecc04080d889bf006c00a859f004a3204036802111064cbc198832f06e614d494e890305aa13d445481711b7a0aec26f81d11dee07dc99983c51135167e0668331065e0dcc01080150666167c0668021065e00541998285051209ec02a889f0baa02bc86480a519e60e5c67d486186660cd41ca84071cfd1f4668483991d0e0cbc19983351cd6103473f46c39c1a0e5c70c459f9c1a38641cc80af19bd155636f86d50cd9147e383920a89bf1c0c19281d120da422c4798861121a22ac3d487ab026218f43f5878f104610fc21e82b7056a17242e2851f03f217942aa857d0ec10f566998e771a86103c74843a98dbe1ada10bc6c3042d05c60b880250036008400a83c9255e0ea446d84b107aa23c402a8891060a232c05c87d111a6167c45a847302d2072426287ff09be1cba3e8c3a91196236c0b88055112211dc81387d90ffe0f4c8dc88e287530f440b8ccff10da05c41d488db07aa23c45f088d3096601543e88eab112221b405a8305038a05bc83a84df89be233c09888a487531f44471886d00aa22444338473075242f2433c86d03a6015444887d111c6167475588670aee42223e8c0250036008400a92af0fa2)) (q (ReplayFast.packedGroup 6 0x44aa5d5c4b91d512e8625c8e1c96bf12e476a4b438972456a597c4b920c103fe25c80fe90db12e44364ad18972418a029c4b900a5216e25c885a953312e476b4a9789723c8a3bbc4b90eed196e25c865a951f12e47684a0189723af2377c4b90ddd06fe25c81be93a30ae462a915f18a5248e37991e8924305b433d9032923b04448884315838e0bcc18a8f88923318fc3364769891e246225fcf4d0c5d12ee1658e7a89732f3448e84bf184e12e425d8769094d247e0fb8e20923b301c1b78ba1179a08745f4491b89ba1542488c2c915bd1b8e1648a968db7201439d88f6897f244423984bf0dc61b6c72f44bf897e12e425d8919245a2d2248cc47b09222d0a488c4bf0976244448bc48b165d12fe48b84bf182d245e1ca8c0706da12fc60b8395180e245c1b78ba0922f44b461644bf985e12ec25f8f1718660e9c5d54911897212ec88e818f166106562da84bf06160652486c88b0cd9242e31e91d4921322bc9594903801e005c04b807d02b62b42480c1212105222e312861709ed031e06180c7111523fe1d38e1291f71bd42bf90ae91f319e4242831291ef074c06c48f38e02172246dc48511b50ece0e2849907650a4e247829291e30fb422348ed8ea2057a02dc05f00b523a62a6854709ed0ffe0bd8691192a0ffc17648e3891a1322412cf550a4e209246fc0c7004d236e0b78fc10fe2469a46bc16f039222223b0c1d31f710d4e3b0835291a713a4293852500c6009a2d1c6850d6d09962d1826491a319e423c880d0ffe4112467c49d09a206ac85b48cb891a4ca2330c52703da1434330865b225615c427b45298a52408a00ac0151bcd232600a930c918f005497e48c3802a434245fc015265522f600a9230917700549694615802a185245cc01523b122de00a8d1e916b00549094645802a1912459c01524ed05e600a8178916300547fd48af802a4192456c0151c9d161600a85848c7f005431f48ab802a3d4a454c0151d99229e00a92689147005472b48a1802a4ae244ec0152575226600a919e912f00548a44893802a40ea445c015217121c600a8cf490db00548484869802a406a424c0151ef51e2600a8cf88f0300544244777802a3c923b9c0151e111d4600a8eae8277005409d4027802a009a27bc01509ed17b609791b08ac317cc22d8402890314fc501425d89ba097212cc6fd04b10816240820489e71be46a644ef85f2222a270cb9d205d115e1cc91b687f3075477b43cd84f643fa17ec70524e50b768a78a0080e304d403842db83a2422a0bac17507f10b663828de2855b005412b80bb1f290a4616091d084db074c8d4425d89ca17b212dc1c31f5d0966162903083d709f463b412983d604a211cc1c31fdd08d637e8f84831f12544e8414783863c02044d19b003f0b140a38802800b21b41e8800480271c2c8274005916a08d400288d703de09342bb8238800b07c40f780051efa004c3a882350e0a072405d82f311761674140923f0aee3f62009c1ef000a09b400988b525ce228c05d88af0502218c453401384da07c40f780051efa004c00f88b51165007e0f881ef000a3df405d823511760a0443188b6802707c40f680131b8a022416e826d03de007c12681c9000a163c43692870522027412c88df031e3c44264401f802622ac13c80ba8027022413681c9003e02ec12d825d0962001418281ef05ba0ab497387050dfa1c0446f8013123d09b60f780bb10da093414882350aee235c806891884b3123c46142398176237c46181c90b3a09f496b4235917a0012044c00501123cbc4364089800a02ec12b81ef049a15dc2c7808911ae237c46181c91a56167496b4089800a07bc126858f250e02740448235011202ec12b81ef18ea0bcc6f4423585e61c1405d81ef1bd20a04480816d091e2a3a044c1f103de00147be88b903e207bc0028f7d116607240f881ef000a3df405d824d0aee163c45b88bb091e0b6a00fc0bb03e207b40f78def1be609646e24005916a001445f81ed003e02246a4821d043e319c1b88dd0811302ec0f78259040e356200fc1ef049a13bc0f6906904d9001645a80bb03e207bc43882eb05d219d40b4801f11da22c448b82790576071c0fb80050112115c241890a811302ec3fa87f90f021ebc7e58edf2546244448e83cb1241001600f88b105b202ec0fb88b511da09e40f881ed03de33646dc8d471b6236d479e8561011208e43bb87731a361e243b282a31b860014404401f817622d40f78893112e07dc43882f911a2121417e824b10e2234405d81ed003e3bec11a8ddb1b7e09ec13e886911be0f344618377119108d627084ef0b260f3c255401f90e20b640f884e103da07bc6aa8dc71b66379400f8ddf0ac2022479e82390ee634743b28fb5046a376200fc01509e6138427784e9003d225e17c88a2912722d405d889703ee224a44bc1f103de0bac33a88710176228c4568279038e12144458fc7206d224e00a81ed03de07c4175867510e222d405d84f309c213bc27482fd1ba6224c6e7889711a2230c2c984ab003e37341bb83cb1191225e13c81c7206d224e4388499090a23ea17ec1ef05f9223e10a8d4e85bf14fc2e4401383e20b4416a82a5054e189c00942af826e3122156c2df055a0abc7c8488d816e394a3a8c2f311710cce0e682c7107d064e164853f107d06260e883328177) (ReplayFast.packedGroup 6 0xbdc3ce4ba18ac62e8244ec005113940f61428e7aa077163400288a9109214ca819d26f145540c65768aef0c062b8a817c4c10929356e79e8d5a9ebf003c7af41259ac6328c70640158ae6049400a4ea9813a00246c1cbe3015d1b8e3718a7905862c0a481c0931205324e6798ea8807b00f487a807c9783093412a803d24bd1cb63968bc098f731ec6498c570456360a815cb1b15d2124c57f4a319462486c51b502989222bba657d1df195d106e238846f083612ba813cd931151404e10d8c809dcf10c41a3445d895e12ac22e843299ff11c420d8cfe9bb32f842244a11942237626bbcd7707d239025edcd59118e437a5c9c125037d040608081be842b0b1c5ff9012841f2e7410a820f17252e5e5ce8bdb04222e5a6dfcdbf15b120664f889cb0f3e27da078c0f110323b9a811cec1049d2f064eb82bb137508265ce8209041e2f024dfc2c7057626fa5e2cbc5173919ae387866aa03f003c892501b826e406c83c4dbfa49e36fa80dc6e917d135be6b789e6a0270b1c805c2f313a9125624a849916e53fee14b82ea9fdf2d248d28b309fdb333c1cf8d969fd71af42d184a69fcb22d42fc4ecd89d615c476686ee827704ec2244cad9d2a36841128cac9fc313043d8448989122bba7efc005115a19947b748bf8e1222fc2ed85a51d5d3b2e4568eca9fb3025c1234dbf95520bdc5774c6f98de320c6df820b1ac91306260848f1fb13c9e21780ff1e4d3f6e30d88a898db1c3c6364fd9891649b27e8d0eb05513f1e1258ec100353f162b88fc197922a5a636cc6d0bb50cd637b83351f653ee657789d71f722b8a7dfc48d090e2c127dcc6f720e53ede67890ad21993ebe07380e1037d12f625e86ee9f571c3c45f4fa78e121aea7cac63f1ca61a9c3774bc597b6081c5e24f8f81320e3a7aacf551bf53e262a584f69aa332b46d0821d1c5131be6a88c6f040e317a7c3c43925913e166bf83411cb53df670683411ac53dee115821f18b93d6e6908d6307d238327aacc8b1ea708746bb4e45843e0fa47224f3d994637e2796c1c706313c965e4865a9e471a143774dc7858e39ea2c2c5851b8d3c260e1901e9bdf047408b802698db16942d38dee984f06cc5518c2705511906110820918d916162c28641260d3c160fa81ff104b2e744124f01804e2ef40ba412582f204926b7c2c11501014e0298d6e9def07dc7e54917922e2cfc23f8b30922f123c48b467393a219ca317cbcd0c5d2fa65f4917709ed3bd632385329de72cdc5718b3507022cc2770c16718f93b5e00288c70d6d017e02f813706c93b5650080ff086534963a882d698b7349462d4ed180f62152703c11702bd3576247913698f73574703822518f53b3629186489d971c2435b4ec98bea0a9a597cb2f054d3af6321813c9d5f231c8c44eab966244dc571474f825a1d3c6784ea983724bda743c1b91d8609d26a8c21d042235421f8c3f109553a165a18f049b5f2f243774dad8df6195a284c5050a1236b46d7409181220f0a73fc7111fb539f61ca8e848cdb1b9c36c866c9cbf14948bb4e578236009a729c63f0cd1393e38485da8e6718fc3994ddb802e376a02dc05b06c906f65f08f4881d306bc0de80e89bab1da46ea4e219c3a2f8c0be4bab904a2eaa70ec0e501be06fa70dd1bf07f5385e02c82029b3f005c6cf4df3a14a0f5a6f7c88b231137a672483729bcf16ac12b80bb06161c3c31f86ee913f20941014291913e0a44401447795fa2b8c23b8afe9b3f00346cf44bd897a191c27b4dd994f6376458c4d3b86e60f1c7b44d379fce1b641914cc186ae0dca65ecd371a7532ee65d8cc1072e32f24cec967133a1e7c4d24de582f211ba6f1c257017616cc2d786152311197638382570176197460388c68adf15bc3774ddf837e12f409e46638cba198c3774ddd8ad213da6edc01d0279376616289e0921b1b9c36c890c82bb06b40dc8cf302b924362d7890c9ba7024c0654dd1944a0af44d94dcf979206fa6e6d29f1c6d371e6d886df260d3716002870911561ada6dec4d9040536e629782029b6b0014384889d0bb536ce7b483729b6318846d5c7070d6d367e00c88b09b272f3459782a89adf04f40df4c93843e08746494d598c7e1dda6aac70d25dd353e1e183d69a9b056c0a98be29a97056c0a981be9a93142c00285450e2e17346a44115822a19bc288863e9a932b4427b4d47852a009a699c0f9004d34ae38387730d69347e184829517c6009a68ec17908d9346e31f8d1380561dda551c0fd0279285655190e514292a4e57c82bd152509e64a5827912e9342609d84469a03185448c451794662bd428b8a7a99ff22d42374cfb8ab20cac27f85df1dda3b9a67cc3070e2e2d0a67ac0ff004d33660a7815519b133ce08b811d055933763228aa4848b0e1c3469223078505de1228177207933665f1901499731c2c8144923892e248a655c2c9230105860ed813702c1017602e8059037d325620f8ee098ff14147d54c798d0e1ae263bc6fd0c5a3b2c8664c67812e06fa62ac7810fa1314e0bd82ef05da3b048c9902089730dac225405b8972016a330c4b90cc114a625c8528920712e44814879897221e2625c4b91bb930ce25c931e985f12e46d54c2d89724bc2613c4b92365305e25c8fec980f12e47ef4a9f89722a7a5f4c4b922dd2f8e25c922697c312e48ba4bcd8972))) (q (q (ReplayFast.packedGroup 6 0x3b0412540e7802a08cc7af85ed01ce214c0838bbd07764c141de8f71201e0aac15287e10c320a6a083c23306e20054083817399a219ba00dc6b30035041e00a812510aa2472073c371002a0494119802501ce4bac337862121d1039e00a8c4681c308cc3f082ab1ee2085a039c62100a71c1c48c401584aa0dac0738307024a08cc1c9807700e6205c0ee8f2f2466092c79587e10ad21b5c36a80e10b26005426e8107003a370404b829b00a60aa4222801b083e483a083c027224a2a9407f8a01052a05cc613810687270e4c07382d104663d7c6638bbd049628a48c283bd1162430432c4cc787260dac07382d1024a08cc79a8a2907ae1afc8608cc29453092c7af830704663e9428592a923fa148c3868a29198e1bba1c9c1250726361a551cd9b20d633921c9c1251b3e039c11981251ebe092c79a83d7004a0e4c1dd83bd11624494929829f053a3d6a458c56904ea28a49908f5681cf0954551803f0466049416b8cd111620dc48c48d9500e6039c07083c91a32092c7608cc2954708cc09282d719a222c4002836b05520dc46d1807700e60f441e4824b19ee10cc9088aa317923f1c7d78179094d368e11985ed1cba214a458cda31161367e6cf824a9cdb164469a4d9b872e366a458c1251b0e0dc42f68f5f05ae049411988b11cda0a74892925307260092736c23305ae33447ad48b199a24624458803f1cbb0c2c8c482a9049615a411d8c1705361c1c7cf4dbb805630b26d1c24b024a367e1e48ec10049366e1cf8cda9b0f383466f83a51c5935b6893829a98ab0a246c34bd18c7204b48d641398896111409c92c6824b049412a491b89ca246a4dfc4071d2113664df8a790582276a092c12509b235b4027823306e219bc975862117a2495c2b48c5497a313646b68233009e2f426ccce2f1c1a104c7144d6d89b208cc6688d6c9b2b3d7c2f688b110a5362e5a2828715d1361e14389749adb049426c82d1046635b4039837101c246245378275246e36e47ab92b3264135de01592749adb049426c82d10466217a69ac7071f29346686790c11402224a67bc1ef020a43ac671c241004d334631087e089fb15a43e844d986e213f426c88171b0d33367388ca31b41332e8a382a499934b8468c49a3934609f414489509347268c13d8a629343268413e8289129d2686530827b134128a63868a2925dd3316438827489b3092c27e82331e6a15a409284d914523312663c68722491366119859309b23d5c662cdf3198928a638685ed060e3dc48608a291532410c60b86a7055133166368957125a261412c898098db09ec1448a4498ab29bc628d2371fce00ac2c94a178922285a5f8cb350a7e2cca27ec37105ae2db427e4bd190be04961b781248fc3495c3b3c56904951c8e2758f9e8bdb00447ae4561886a10cc24e84028a833d2c28cc53f157d13f668c8dfa89eb0014636423384aa092c1e9836b1ebe2f441b885690b1a00142eb82331ca621e431f903b00ca0f3c1b783c71ee2015c03e8011005222a428c81150572192c76085b905a2189c3f08f490bda158427e9301043e3a0c27a8e7289fb338c6b184fd0a821d9c76c456180ca0f4c1e7837106de0f1c12582330c9615a4002811505720dac7af8bd10b1a175c72988790c7e40ec7b888a90a32015c03e802905a2189c3f080111e9217b476085b90e462fc42b08d6c8bdb17b409293011946087c73945ed95c62cc459685ed13d51f861e98371049615a42c680050bae08cc7298627022a0b447af8bd110f2173c331858f06d618fc81d8065079e0dbc1e390c104761a4c15c8ec1046236ec222812708b6006c40c8125264a3ee4382924f20491c8e1f487230fc108ce1e98f5f17a216342c785cf0bae0dbc11992d518a218bc20288551aed314611992d507a60dc442a82ab1ee23142119c24b07a63d7c5e8858d0b1e15a42e785d706de0dc41b5800519a221e414f862f0546101416b905f035206ac5f48d8b04664bbc81d92ad048d08ce12583d31ebe2f442c785690bae0f1c760836f06e2015c44f90c100fa08ec00880290d26113c5f882330ac2397469a818119ed158610f8d8884670fa462a856104661f86665839919a508ce27d8cc9067e0e643d98cc7199a1f841194bf197e2331466d81811c01362e7be8f851ada087c66781811a2933161f48cc51ac1334612585690b9e175c1e9837106d63d7c16b905f035233447b8829d25de091c56882ed0dbe40ea668c5cf049615a41e98f5f17a2175c1b882a919a2410c6c3d0c1152135b66d183e91ce533467af8247182e367c98c4ccb9cda0fa46cd472389f61c8a664cd871b2a35b427d911b067d1c8e391833e998b0fa41cc8cc498ab31546658d8b073a3322665c3950732334262acccb1b0e0e8c6cc4bc591523612012ce19004a38325cbc4051aed24767728e4091af070c48e48c988f6235a45ec005119122962b28c549137229444d48bb800a22f23cec4db11751e2616591ec8d1712643ce425d89d609722d6c0050f11083e1078b96848b1a2c7fd420984122f120bbc5ad04890306060817698f31c3463c4adb8dfa3dd2344c03b15b505d63448174904b0014013432b83ea2092028c32b00a11b160e186c4a0c31be484c504f8df64352077c41101dd4116181907c9fab1bec7ea46018df61802394c48f1c29040e08187288f3b) (ReplayFast.packedGroup 6 0x26a3a8c751004d1f1e8fd8cb7052e18643e381b324f248743738713089632523e3c24b009232dc81741e39f3e1f1c87a9151010e092400285890a1638c4433866505a622bc2a388e903c6006c6ef885323e63d6a433c36907ae021c002850b23fa246c16b829b10ce273415486ad1de9219e002811d10fe2e423e3cf9f049600142c483d706d2418c33282d3115e23a40f1801b0f8e429481491251bb632d425383f510cd1f1e7a387c704d22a5a831c24b0a163cec8fe9037214a01241e15037a5ea440a817c09b078540a612583d706d24294881912524723f6604983c29bbf377c12e92789bbf1ac487a8087000a230c30c8773053a405420f808d0116263490e86e91bbd219e8818fd910cd4096156826ea0270a5c8924c5f8456087c62f500f83fe02f27e8c2891fa51b6e7e88432812f025c12544c38db6130a64ecc9d07d2317a6f0c4af07fe063c6f08e2904263a52805c3fb07a93fbe144827b14b53f1e3598f669f7333cc7ff4f199e3209d27d7c22b043e31627cfcde9017937668908dd89063077c41840e1899a038272dcd7f07d2396a7cac08705353e16125808723e5226e44d904a9ca73f3404d86be9c1b394c16b44079c46101c7064e119eea132a63ecd5f1c22089463e4f5d86e6018405e404983de06d404991251e9a0a5414e804911bd3aee77d83c2923324648f94e638d4e1ab430c8f5c9c633f348bc83d69727123c8144b5395ba4b0c144928295fb01b44d7498d91861dcc2fc418996a6263457e818916dd271e2578f711726271a6f1cde31acb0ab475d4c839aca38c41128c829b67380c693818119bd26968bd8dac92cf398c05289a505ee259a035c3c51b65016603081fd00d601641e14f8183fa3d1c7cd4b9191be0f0a50ccb91143120462ce881091bf030c46f47138db21c4a251c4a30e1645948e3842d24fa2d6c0d5811b0d0a1a047b6840284bb0a7412e4b93972639c22cfc6d70b3d3bd6353861911862d0c772436386c63bd27aec32b11850cbe0e5832e8d3f451434f44499cda1122303c7bd0a0a181a73bc06d22d9398e56082f7169d342e4f282f91431333e5a18fa497c33d747314b5b800a16443b986b888fb11f4243847515cd26fe501888e93272c145bb8b5b0312264a1a0cd0b0681245e5f08f4e88274cc448b8413199d245e4df8e76905320a4951418f831e245a7aece690826396a744c13708921b5c7ae4b7395fe0be45b945f383ea39245ce844b0dae0e4a175cc0324ce0bac17485f3235d11f623e8ae89cf314fc2e24d0b9cf2342c1cc8e889efb14fc77f4489890e12227bac53f209d3dc6817926c9dcb3b941b94f5d8dbe1b9c25e4f239f3607f2772c35907ad3b4605280d69d93166c7c0482990521712740c2d300292e865d087d09cdf369c6518e769cdb1b7c37386e90979368618583d70ede1afa667c4091cdd2e4e1f48ccf074636823b7c567077a2e4a2c0c76f15d10cf619e858088e322d42384d6f892225ea568c4c1092e2d22347cad11ade1a3a633d2e920291d463a8806284ef024c633415d82ba09da347cad10d1d396637991d29cab0f4c6e5469f877a06fa34ec69f1cb21a7472a4e5f9d9232ea048c08b0121397662684191965395e3798089839e022271fc63922090cf63db833c9c6733f46018f8e9c3f071449b4d479b82351c1754e0f9b820bac14a82ef004e06cc0da80629bb343d41004da9894623326d1c0050ee63dba6cfcae305e62ae2322ce5f09ee19146ec4d9b97c20fea6cacbcd2495361e3848fea9adf090c27b4cbb854e445415546c38d8638b20dec4a7037a219a5ffcbff2016279a56fcadf197505f600c817c80ef01dc6b74395872a387a02fc05f06e5353e09b91770405222e0f78cdb111534c60d781bb02c931761b48d4e828337ec0a08d2684433d5462e8f55044e088268ccb4309ed190632092bc8a1f143c7b94ce9872e3a02347c68f09ed339e29392ce99cb1bbc294864882fb005c0be805c80df00bc0374ce18a1a154266dc56d0ae2196a668cdb10dbe147a666c06d039620ca4e0c2c31381331e8758430911f073495141238246395a110cc810442358a320c641111d32f672491a3189114be7248445088e14bc8d14c5da0263172447c88f18b92b2657f82f3159132ee55982f7164130ce31092dc868339e41a08da895872b0c1798aee959f2b3c58282f71559309e7f789f0959f0be41798ace97d330cc3e84b9782f23e3a334c66917c223a2551c5891cd928a62da92468953494c25449c7895e49b4666491d82f211c248ccbc9140100f63138434802b0054071803c8203001443440fd81fa040201ec03d0029193631582aa82e738fc3268173072a33a22b7ccbb197a0e7c1d28d30871b15bc1c648ff8e7e171a458c8b119b623fc70748b191620e841d18ce4916338cc1d28ce0911b25f45998ae310cb2c8c381888c8eef2a8c432476b8e1a3c8a2b7c56b0add170e2ce85c28ecf00143bb45ed81f24a6a2e5c3f108650e4e2e58be8846738b470c839f19bd00561b7801483e71d9c2c941739c7e339a092c6cb206d039e79582d681c330cc2c9401b8e0e1ae200ac25500360054119917f191a013c95480e080ef0b1c15d89c68037095400a823306e205cc07383c9020e039c76880e7046601dc00a812503e6006c5cb876a83e7092c2b481f2820f)) (q (ReplayFast.packedGroup 6 0x11c1548307004a144c60b829b23fa462c27282cf002a403a1aec6ab00ae1c341838025001a010444f8f8683c748bc0f1411b86ba1112023c0250a26015c87181e1008e046c0438c1b0bf249d422e45f9a1c60784023871308b9046e01285132492015c87181e1008e0c1c08d824b0ad2164c2cf87130ed6026c22e452ba5224a0c17989688a1f004402392948783029457741f3853643ac0088ee6818b0114043845c80af16dc002805721b246245519121004a144c02c81ff0b2615a43918e810782092c1548f1b008a00141b38e0f1f2901662c991210e461e7406288bc80af00941b7802506da02f416b80250a1e07cc0fa8b9d07820aa402c80571eae43046dc852b2242412c6168cc680b307d45ce805904923ffc87a827280b30094289824b0ad2164c1f58005068a3cfc1eb805901363be42508ec5118633dc0fd885310e9016672486bf00b116de1b680248ac7120c24c8b148a47076c0af41f3804a144c849852303e515860ed8fba8a470b5c09f80250a260d1c008800f21260f0400282a90ac2214c80988c31f163d242918d628ac3144c44d8347001a0044154829b09ca080c02080bc8a534b0c98a45239a4e38bc3a18e22894734fc74c84111d191176002836717220f5a1e0c3c1024200941b6802507820b5c002918921f22a8c00a80470236144c2c991210ad2378c807426b90a609aa1e0cf9d004909ae6f58e031c3237d40408e2280532f245a1402580520dc401280291bae0052133c0051206374c67a420b800a009c4819024804b14a42b186ed0dc21b64373802904de082c01282b922421c8c92b826704d645f47fe84a302b2054c0ad807920f23d9421a88531dfa0f048df81bf2636148a135c2670a521b64014826f000a082c251815302b601d403c8f651b41099e01285290ac6495c8908029094605640a9815b08ba16dc13582671df9117637683c5078211740df426b841600a425185290dce41e403c807502b6054c0ac80250ac6495c391826f000a3684133826b0ac2021c2fc8f5a84d700a41378529094601e4133918f0052009429484a302a6056c03a8079000a09ac12545f99986217a135c6ed047a09ac013909f0959099e37086d9153107f686781fd04ce03fc44945298052128c03c815b02a6056413780250a5200a42518075004a44841018dd702b209bc0028f5b10a6217c85282710f3a08ec8ac824916a633ba294d2570ad23aa41254403979214a2012c02904de100c37684a302a6056c03c8d830bf23cd4014826f09463f1c201815b251e0fac0ac83c500ca0ae430388531a42009444646078bf2128c7b3802904de100c0ad8cb904161b9c83c807500f20fac12585b3000a1bb4481826b0dce164435984cf254a228c4c645f9805209bc20183d70b6a128c0ac815302b6458c03c8853245236ca291c4a7153e063c69487c6880700a4137800508063cd4385820b0b12164403282b9078a128c0ac815302b63f1c1f58079203632e461485231a42223475480248a472f244308d9b07a9128e00a8028880700a4137800507ae00540a9815b00f201d42018bc90edd100e014826f000a082c1eb801500ea056c03c81531b420f0c0da80c311be00a41378087224a1a1c5534393800a021c45c42818136092a137c07b0029082e1b58028835f2afc1798281144d05d621681bd0805012620e90f0805305d402483d11f3e012479a80290cca3f1c16b40298bf243d40438249013a3e7c02480051e6a1c2c2c486950a1606bc32f8547115e006c93e849f0052082c00492610ddd082e16991f2805323a42ee864b04de218476e90251dc200a43038d6b1b86082c644426f9dba0c2c812826f008606e41ea83fd06d20e4a0d7c5f9010e09240248f351f3e142c7d28f3b23fa246c29181af04e23bec4298e0305ba30b47b384a3080247cc5eb818518dd06be3858cb90d0a06bc5a145f99f3e012400285f9115e151c32f870b0b122f2437792611f3e17e432f80490e160014457824b17921bbc1348f868bf301247cf8fa50a1647f479a85f91ece0b5a2fcc523179230b2024c04902e9078e5a48483170905d67cf8bc9174101367dc8274809301243868321009a3cbc0d68f9f05a20c1c2858fa523fa1494291876b1d760f5a026c0490e1a0c1c7cf804d0d4e3a12026cf9f009201343868b5b0a4a1c4c0ba8c791e5e078c1eb41758a163dcc452866500350136024870d060e3e7c3558b4305a23e92024c04d0ece00140248f9f02ea1994457801a82eb001405680ab1e763e946928525248221a40728e0705ad01363b38049009a3e7a0b8c1711c05039e6c4821d19350136433802b1e8e001435586b10a16162435980ad015602741e48369221a3374073865f152e23a4004804d02ea107c2fc40e781be039400280ad01563e9469280e71c0e234a433c2490a1631423b3c04901d23e7c28588670cbe151c015876690cf3cec7c347c781f62fcc75543ff86d249020ded25d086906ee659840d195105d625381751e0249040d981bb0379078e852824b224a40dc7ec404983c63e7c02480050b1223a41ff868704923fea1ffc1e30d0e0c247cf8049152e0f5c2da8369000a16243e388e88093078c7cf850b23fa412c42983090d0e3e945a18ead0d5a148c616852507ae012480a8f5a8093092c825804905ae0f0c7c58f1f07fe) (ReplayFast.packedGroup 6 0xa7402184d3015d060602980050116033c1248245115215146018309009e0aa416b905f035606b487a84ab1eda09cc61a84311bc1033e04580cf00a6013c002858705ae417c0d481ab23f635244548f6d030d033e045824b000a014c989804f05520a5c17382d7115233e438b8f050179022e029808b019e06040ab804302a20b746c1418184920aa44e68fff010e43d414d82730bea17c454780bc819f022c02982b9019e04847ce85d51f3d033e029931d027e163479f8181019e12bc6a840cf80a6163415490eb0496001421884ab019e0f1c2a28ec108e1033e87580ce838314ac63d40cf8e8614ac6df80a510e9022e06781c10492405487a808b179209cc7c341c1809e014c06782d70baa0702068cc8301a247820e0d05f0356161c2c68005030e17cc7c34187817a05c443a8d3b1f3a109c0c38d50819f014c02782a9019e0b5c1838717010e173c60b40cf809e0b5c15c8053000a0c1c38b80cf0a8a173481340cf80a6163482f81a903020aa402780ce81a3087411580d119a5060615490eb08e610c40c78f7108da0f542fa850f068d033e38b80050b0e163482f81ab21d611240d681c1060e092c118828d0aee1ccc2e78c17003a0904892867525de07d40b882b310ea0604052896702fe31340678bb7150a411440c48759a0a2eb462047339f0e07d43994791850a09ec5c98a328567131440187ff0f1e1e5c159879b13aa29cc8e787908f3705b417242b3a0721bdc3c882b3136e39dc535479194e20ac44e94733933a1ccc4ac8937133e1e6c4b247338a3a1bf4401878f0566254c721895e8d2707d45ce85870bae173c6c988a90d260caa335c4c12056125461342658f22099226cd0a9091e2e2a1f8c6ef0a6622d2175c4ab07e23f92029c047009f001402782eb09b216242c8870700a619c226cc4d90a16151c391834b24ea0db41b8802519ce190226cc0530cdd013e002804f05d716342c38732809f013c029c88500ad013e002804f0b121644029404f855619bc28590df0cda001433588b7009e0db443a8ad7203a1c449078643122e405402c841310a6136417548758cde19b4002866b054e03e439185470a1600141a5887507ae3174125804311bd22de00288b70cd716342c3854f0c7e19aa45bc4af0aaa1c44002866f0a16016478283710c8122965ff806d0a551d0e7348e611afe1d0c69748a395b224445c9488d8b12356243ac56717b643a2338c63f0ce2151c6804867884a442a3b4ce4d19d60e8c720436186c22a4a1c9d0f50725078e3b481e28f8f07b473146479d8238ca2d8c3d31aed046e323811a86c716c41b1476b860e1daa3cec4e91f551dbe002879c83e307c4699434b83de3772196c32d06951d9e38090408ddb0394710435389662342194c32906a51b8645a8cfe8dbb15b4766460783e2347a2fcc69118a5161600288b688fb073483044778e0e3b5a22ec0050b09110e23e847686c30b2c53b435b9ba228da0a4c2cd02910bae6fb8cd7030e37f202dc9cd00b50ab622181be80b73cfc1b98fbb00b50a6637e8e10812701e403a802680c71b5c736405f8126092a023c0630e46001402f8025008e144c15485930aca15a4125808721ea01140f9cd470535017e02f8dd7002a018c954867280c7017c031917e83130da41e1405f80ae017c1554179891e4ce20aec60325f105363398f730c81017e02f814d00ae00547aa405f829a015c02f88531bf5017e090814d00be015c0ae8723095e32ec8ab818f1c990576090814d00be015c0ae88611bf5053602f8057054e03e40028855023a04847ce86e302f2214c6cc84af094e1ac43558f05029a0c2465b8dc1199e230c01380751dc9053665d891b029905e642a81210dc63e7402f805702ba1c8c2578cbb082608ec175415d8b221624679830b02423e7408e82a701f2001444d8097197643ac48d85f11d12104c1b98c2d07ae0d6c514405f9e6a017c02b82aa81c31b5c93f40c186e60f141b2405f82ba017c02b8723054e03e442a829b1bf6214c060823b202a092a02fc15d0e4644840ed805f060e3cdc0f08025008e144c1b78fbb0c92038202fc057055600140ae91210e464aa402b81f30dba017c03c80750daa15dc09081171f3a009c756818902f22d7c04a84cd08dd06267b084ad08260f145678dcd0312264c5ac8b3516063fcc566405f82c6017c8f78f9c80bf076c1e2805e83e73d941e2815d2552076c02b872322420014155911721c604740908117095a017c03a8cd902f22d7c1568dd30495017e02f816482bb1c2c799870b00ae0a641f58f670d56127c2c4859103e6015c00282ab054e047408b92ab02ba0d841b890c1042d0d860ed81651a62459c4538135199e37041df8c1682bb045c08e81db000a0c2c6798e89199e025c453806b06c208f40ae4097800a01d466c8b5f012e009a1b0c165026a0efa1aec2c90586255214cc70b053249f434380571cbd0a6642a80570e160aac15380f91f3a3e5c6fd86b910c2127c9558e4a83e70dbc7da816280c7015c79a804700c6015c012870d16b6139463c851303e60aa2031c04705521aac02b870d060e00942898321035a018c120c005003a006414c8087052a227c662912480c7015c3868005064206ac0d681a9059e00541ae804705521aac22e8cfd04820a5c01388c306c20cac031445d80ae))))) (q (q (q (ReplayFast.packedGroup 6 0xa8c0028869037e090c02580e706be3e2c83c932d09e20dcc0818551171a46bc0378be115b2122c6a840e780960f241e9802503ae01ec1698273049a3b04151824302a2042416783d1026a04fc066826725260a5448d88d31e9e05c40738c810e4a358a0b8c2430d7a104c037cacf00dd039e1e9891b02d204d423984af048a161437880e702e23b3c2c040e787a600941218135027e0334073806f243e2b22073ce9d01ce06ec1cb821d1b2d0a5603d8f9e84cf01ec1338f5c84e723b4274929900b509b61e9826b804a0952133cf4707fd054e621815282b7056c63e424b9eee36b2122c463094d090e2848d9080df090c03783e918ad090e6478e01043a35f2120c4ff0b061edc769406f80de00bc27c421b874239f210bc4611f1d082e4488daa826b048409a4209a57e3dec657415f968e3f54594413580f6075c0af8133000a04d44348f9283fb2bd453d891f146507ce78d846e83c7123c92841c18386387a0dbc8ab1eb1061e24892348303061c14e80090301059e770816718b2081c6344187830e0f1c1e78433086a0024154825521d644e434b824309563e7c2a2854b0bf1061e004824c830b0e5c62d418184aa4ba480a82a882b73ebc64f41539942325c1cf8c3e822f40ac7df8ae3091240aa08acbc919c903e67e78e1704e103ae5e48d9281a3078c63740cb8a2218ba062c9bd13b1017e0528d0280b312c425a84b716b9014e13d8a36808f42a426c8b4e808301d44764009800a011c00485110b121a9c356804100be014c7e3858f00b1017e463863f180d014e00a804700121a9c356858f00820c2c667805322fe21543e392b480a7011c004858f0082014c7e380598f8e37ca029c009008e010435385890cba1ab416b87c711764bba020c0090082011c35686a7000a1864461805304122d0a029c009008e1ab43538f05042e010602982d30012014c023858f004a10ac288829f0c5618648498347001e01048928f3f097d014e02380090b121444002805300b2231c31f8547260d0166004805322fe163c429917f188d014e02380090c420024023858f004a144416b829f0c5611a4849901f068d009e30b88e88013017c0238511004e1c8c890834b018a00241258053000a01640ff80cb0c82082466c40cb808e009c02f85110e4644841a580c51f0a0022062d0930495002601380470a2249d42c9856500be446439191210696092c04e80090cb6014c12582a5000a025c841807500f2021c0f94097802a19ca02fc04700a6009c288861b22420d2c31392a9000a01641258dd9042d014e0138025008e014c84987e080a7009c0128047068a144430d9121069649d41259155053e108492c80c51e6a09aa013c047012e009c2a785d30b9a2f246ca402780a60014110801500ea01e4065811700be009a065c047012e014c0028587022a332a04bc047000a032c0238053012e10ac068836f02c503460238097000a014c2c38115084a10ac96a88551c6e34b40c28e4c812f00140238097019715147ed4097800a011c0298221002a186c4548f8b024214444248587022a01d403c83cf00ca101496a85fb0aee0f1c152804f01d610bc61a81051fe237944498675012e032c4518e5a8197034456c852b0f22123c6ad40978196025c6c0821b1c0903ae2c3804f000a045420292d50bf615dc239841d0956408448e86750196396c04bcad90a5621cc04b8911066a0f02065c0d115b214ac56f81d3066a44fc06580a51679025e56c852b15be244404b40cb819603466b88e451bed032e56c852b15be0cd46b4913f04da02dc5b04097955635a405b826c81171514298837280a7011c1518047000a014c2a285d30b9a22a45e685eb0bd2186c1e78b9d036e12bc23681e3179e081c5f5405380a6005403a8079079e011c74085110bae173c1e3836f06d6022c5e4862e8117161c00a80050a22173c2eb901b009e054c0ad829f0c36022c04b830924a6134c3ba80cb1e4d025e00a842f080a161c027815302b604fc002809720761ba46c1824b04ce082c07583f303c60d0430883e909f61d1c68b40978b9e430434981fd140e3592045c4ab083a491448e88930dbe1b9486083f080a70f3c0238053053e494c0f184ab1959014e02385110bae173c04582d300a60b7431740538b0e0f1c0278047000a186c79f88a91f16014a045c0bd012e173c2eb808b008e0ae400281f509c222a42988373212612bc0e0866b01a1025e04580470c4e0b5a045c30720be221438b81a90356161c0238511000a173c43c83c70c5e22a40278f6d00a702f43498d3b10ce1084235404f9e0e041a023c04f00a6163c02340538116005403c807500a60a9c15580f903e2017e5e4807919b2017c04b40538116005403a8079000a056c0ac81530552014c303829519c6092a029c08b002a056415490eb00f2014c1e781870301034e0e88ac701a5061e00a830b02a605640ad8d8306de0f5421989c6830300540ac82a921d6005498e836f07aa10cc6c68f71159e12bc70240cf8b9612ba045c053079e0884029800501160c240678181049209144548545030e055e0ab804302a2360a0c3cfff21ea09cc05e4181819e022c029800503020a740909253095e063c6a8418184960aa414b88a90a8a02f415482970b1a21242eb83090552364c173832b1151033e04580cf0302) (q (ReplayFast.packedGroup 6 0x230c24981f5173a0c8e0158b2e841f1aac35884a70b2200142c48671041e09bc191420f84de0f4c1078cce894f0f4c012836d092716442c48f2f000a1ac40258e0c86471ac4191804b10aa4ad222ec55b1dda3b8a22ac01b1c6d069e249928080e731544cd401f8e4e215a00dc01f00e60bcc00d89d71e96012c22e82b9034e18e422a8ae1094e2afc42f8541134a3f5222ac07305e6006c7a583c508a9134e87a825488bb117403f801f00e60bcc4eb804b0a1d117622e84a7879e01cc17984a688bb01cc179801b1e96069c31c84d3158618ac6cf85fb00fe007c4eb8abf0a821bec02583011ef22ba400983c515ce2b84259867f0b36217c75b407f80e60bcc26c4073803e134c56189cb00fe3d2c03982d319a101ce00f89cb09a62b0c03f8f4b05a60014039430b8012334203fcaa9003e272c025896300fe2afc14581a7057e0b6c501807f0a3106be2cb85990bfe1814398407f835e14d42698ac3003e272c2c7807f1e96012c4b18aa9038e37142fd84f0835f134c561813b8b1e36d203fc2d309d2117200fc01f057204fc2698ac3000a069c16b812d0c421c1c00d82f300fe16043828fb11572082c3fb85910b12002431f8d1306162e740fb8a2680ff134c561801f027e0c1c16b401f803e13642698ac305e601fc55c862b027501fe08884f91e960b2c17984d31586007c2c78abf038601fc3e7828b035e258c1f081f50e9e069a03fc12d034d007e27c8f4b00fe134c561801f0bf618ac6cf88d7034d01fe37d86ff00fe2afa00fc4f90a1e0f4c2a08abf09f23d2c37d81c3034e007c1b187a9107218b2287c2ab09f7319c12a413b89f23d2c09f84d31586001455484fb0d7a0ea428785350a3e258c155825525d204240568c850f1204ec55d451f89a62b0c6e28abf0d7a11cc55482cb05b61eb4403851e8a1f134c56184f91e962aa4165850f12c636d41538abf051a0b6c3d4878f1aa6069a28fcccd1f322adc1e28abc8a1f13e47a58aa905960f4c55f8541050e37fa27dc4fb0a130024137867289f7134c561858f157e00242bb84f91e962aa416581c30a6a13ec0d785c3144d13ee01585910b1e3dcc96d44f989a62b0c00284f900e716442c4807289f3134c6688ac289e30a14164865489d300143108eca886310c4619447f8c421c1c7f5407f879e129a00fc1a7025a006c7a58639027e2db45548301118223142698ac30df6136400f801315ce36a46cf88d70c0a17fc78486c50e9611fc33f84b302da0c043aa87f3101e2a6c802859b0b2e166403f9058803f069c26c801b1e961bec096813f16da070c2698ac30b023ec46cf88cd08e6007a26cc00900363d2c1e88454894f006c22a8f4a8037134c56180050c42129c6d88f6f003616442c4863f0a3e015c6dd830b20662e72183c62107a20c1c0048c32860f0f440048306894f134c56186df000a242222ac4550c9600142698ac311321c242c783d30bb6095445586b70d7618ac2534455957e160437e864b11822aa446284d31586150426c85fb08aa012c4eb8b6d23363dd440187ff0aee13fc41c87d90fde1af46d684730c6a18cc3988559200a2b9c2508d9f1f62068c7fb83c915c1115626c85fb0c96150455f858103922aa40b688c1118a134c561896b10be002435e84730992415c7e987ff0d96165c2cc84ff0fde1cc42ef85ff08aa367c2508ae689b3192c2a08abf0b0213a4025896b10be1362274c64b13ae2db422444d9a09a1602253c47309a62b0c04e84a7093e1362253c4731e96367c4b58aa902da230446284d3158616042538adb0dfa1a144028ecf0e76208c089810d09d2130c53680b101662b8438e8815078e2afc2a08e79209a415c2cb8eee89d300146e5885f0616163c38488991ede3ea437785fb0d45136626c83d112d513665738d9f013a03341e78abf10be1364270c3c515c113660e28aa902da02dc06c87350e6e1cf43ec87ef0ea6209c85a8d0d15363f541a48ae513ae0abc7a544d385f23a3a25fc3d30011122620c8c7e88d7324c13a44699a9a3d7a231c3b906e511863418574889b33a474b4449a406466a213cbc9084d0ea636b83a8860f001418344418d5e1aa43108b430aa110c600288af1b61109e35786a9179a3462212d1c320150ffe6ba83971af5008e0118b3316462cd4666897c87e70f4400440f581ea38721f8c7171f51032e35980ca83030f4c0c043d58afe38b21e0c3771fc50e9e00485da8737068c8164363850e0b1c18c434b80da0d1600a8c8086830b2c4df43358c161eb439e87df232a036200fc01f098d0c1e4578daa85bb0b7486142e79792336a16ec2dd23ca39d216ec3a30742341a159c4a111990a6e07f92c6852f12741f688cf09a21b7c8e542958c06480c8e641b985f229620d6c6bf078606d40d681b9089a2eaa139c363116909b62b1910e81131bf40444267838a02940c5424580960b5a120c3d30b6d075e2ac8240837f0e6c73541bb8a2600920b8c18f195905967cb86b682a32ca482e8a42826b18e44d241339c52337c1d38e2c8207317c74a4101888214b42f7864881cf04cc97d407b81360932025cbc900f6012a038c6870e161ada025c04b00e2075c0b28133020220ea025c04b06da012c037c36f0411012e1e98025026a075c09f80cd00f60f441e482d3059e09b404e80df015602b41398a0102a2) (ReplayFast.packedGroup 6 0x7d404187090dae0f3c1e9802b1c924c9419e896b12ae261c0ea8089125a41e44bf913f1ca21a6c8c6433d850a29d404489d720f22b944e7879523b908e604185d91521020e14883c70b56176c1b683710b72020c11c8e5119163904017833d0aa615648ac8e46847300ac3258a8881072f2414885ab0bb615142a5800501062f3498184f681070a441e985ab0bb60db41e383cf09f215142a5802b0c964c9415c82912526368c737903100363f82015c477090600ac041854f10bd020e442848280570a4440b83d1047211cc1e9802b09fa362c2a4808284730f4c01584fd0472141c6c585430a930be4025872d0f61141e73f84828473120c73f808387a611dc148804b13ae070c575802b09fa0cac12b8d8b0a86020c5e483d30522404437386d917d24a4a041cfb3100220b43a987ff0f2e006c554867b02da12943cf82e1258a3bac7a182390106141c86e44fd89fa2bba2a1cd8b01f2124427ec287169903e65c98ae8805703e40158bc901f2120c23b8291000a4b6c2938fe7047e15346ac40f989fa120c23b8291000a217c2d585490a8622b46f3823f01f113f62418477052245fc33284fd0012480227ecbc922fe2a5c6aa878109a5120e23b829109fa120c1e985ab0b1e26141428aed1aaa134e269915089fb0a442a88291130a0a241428aed1e6a410c5a38ac1169e241c48285a088ef0a4423b84fd169e156c4c28289050a2d2c57683f11e6a410c2bb8b47094a2b022adc4fd052215461e98b4b050e205c57644fd831e13f22a0c015041113f62a082910e1e16ac1d3447788ee13f4384858f0bb513f623b848309fa1506442885e89fb0a447f38097186511de14885ab08ee120e5a5828705122bb4797898488ef0a442d785b3000a3aba148c48309fa1c5c148858f22fe15442a08fdf0f3a176c7ac85a508ed154614884fd0b1e36d42a88291852213f41e9898704f629222a8c5350aa2120c79a917f0ac60ae48cd88031072194c2ad456389fa0f4c2b14291852213f41e984831e6a158e4c0827b14850a4624184fd263a0f4c37b9133110a15042a882910ab713f41e9895704f628722a8c48309fa4c741e989ab04f624b22a0c4fd07a6261413d8a4689fb13f42a08c6d1305150613e8483110a375c79a8a471356290c0448a1c89fb15442418f2f009615044428c8d1e560ae4378855b09fa2d322adc55b04fa290c5238a1d092214fc71f455b83862d2c54382911689154679a84828a8327cc13e89aa8a5b439c81c44839caa29ba174cae3160a15fc58040a38906028a0dac3051021007e11d82e9036a007a1b0c5ab231503161b080c513f9147e31c8e088a331c0c79644f983020f5a026c04d05ad096627c851904fa252c12c893e8a33256c12c899a89f33fbc13d828909f1143e3679104882f128c20b840b1d21142651c827b12f50f9e0e383e68a072f246c1407d84de01f2012c4bf004913f613e8287051229245778817130d06760ce88010ea62a6a27cc0891445129e40e8f150f1a389a131c59d04c50b7e37d82de82bb21840ae852888ab140c76c406f9d060e5c0378e72871303d48f940f7826e2f8c25340f581ee03d40434363839a0d8a1a6c70b08a9030e0618388838307240e0409787a6025a196c34d065913c60e9876689d315ac77e41ed83da17ca19ec50106791366002868e842b0c3410a43538dee0d4a253c04b10ed124e30f905a88c3127480144558d0a4992200c19f251107be24890b30fb612920ddc1db2409053618186f30c721b4a074c1c3038a071c4954097812e012c2b480e90b261f440dd866f191a363a074c02b0b220924025856903de0054074814d1a6a151c6ac414d809600542c8814d004a0db410441718376164a04bc26f012e15a40f781710d4e1ab412480e91686230c463891a82e313f404bc04b012e09248b885110ad2009497192570d4e18ac1a383f30792003c5de846f02e1013e2c7804f061300941b68009031f09bc104404f8a120024797858f0b2216242d88005009e07d42938f3b173a2232027c00500960f84537804f00362f746fb840116d9013e1f08a6f000a012c18486870e5a1004667870b0d621ab46fe804f031e300c7f883c91d8110062a38d1a873f036c39f88f2872b188c2a6866e86570cac38186f916990cae57586f515dd03fe877845909d64b44200915301fd0c8e137800881e30e7c07842ed8ace11648ae928d003a100461784dd0d62175c87442ad873e34e2139c27309790a9e3ca84c684830e841ca420f8b5e11820decbc919b105d634e8e3d1c721a6471d405780ae09520b9c00510da229a06fc26f044101fe15686ee809f083c285858900fe090400280ad015609bc1b483c906da037c02781bd085a33741539193186a234c0d98fdc80ff0f4c2db8f2f041e09bc191859f0e2605d436a8f9322e20da41e4836d261210b4225807f1df217dc61482ed02e6115203fc26f06da0f248b880051e5e0f4c4618f1d0a4e11bc96d864700fe1da4537407f99ae37dc6fe8df9074601fa0bac20f0e2600142c4850b16b61ae427286e50d0a09bc7c9836d0c8a05d2191c5891e5e142c002832b0ce20c8a195cf2f0e0e0c8e0258854841f124c107832b0d620c8a195c1f5173a1aac35883d3199e197c6dd432383ea2e74355832b000a0c8c4614493800a1aac358820f0656))) (q (q (ReplayFast.packedGroup 6 0x30c21fdc025186100d601a827386da0dbc24d8c2a806b30141398369181600d41fd87b3000e09cc1b883e1173d09ce6158c05006a09cc22b449b973e11c61158be688af302c2b483fa85db12dc25984b5164a2c9c1f68b2284e709cc61b850508ae0bb40128c37096e12cc7e18c31182a11641d283b9164d0bb661b850508ae00d401284b709661ef43dc8c31182a1fec1d2849b0772309422c8b2684e730dc01a83e3183908a61a783e118420dc45cd417180562f9a012c171004a08a42b383670a260dbc25b84b100120f241e88f93121e0164031844a8453009461b81710a260dbc25b84b3096200241e4836707a23e4c8b8890f16c601647b684710dc231241fa88c316aa48245b34025804a2fec1398c2b04522f9a139c17105da09ca298c3991829117e03190c684e712dc25984b1001209bc1e4836907a23e4c02c8b5511e22d8a0d6c4bd04e6117c45a845b0a6206b2176c171186e2f9c6028fc317521034202802b073230541768c1c8ad33bc41a74171986e09240b88bd3178600240718b95005a20243b2871f23d62f7c2adc21b221905c600484bf096e12c41e883c916ca09f41438a4d02e22bd225cc28504f628ca257c7e507c9113601a83fb8a022e9a1f0c4b7096a46421bec39706f9086e1e48008837f086c0df8e74861f113473842fd82220512160c04b07a6182402583d3058e0aec4e142bfa1da0fea13fc4db09d615a42ad88b28083003400b8040837307447d140fd826e12e4787405b878a0da41b5805a81f703ec430825701f905f615f817d110a36320bec17d04fe26b41608a1e82fb28f40dc8a5302fa28bc15f848f05a20b2c2578dfc85970b448bf41b982fa28bc90c82be82fb05f41e283cf14960b2c52a417d84fe26b408b894714a6072c0be83110f5a201c17e417d82fa294c0dc83e114a90b2e08b830f128d05f60dc8a550b0a1eb44038117128e09fc4d681cb057e3e6423980091d7e05f20dcc30d057e214416581b88b0b0c3408b894704fe26b40e582bf111e0c6452a86f914b22144165c6870b1e36c213fc2bf05a60b2c15f82d5145e045c13f8dfb0576287a23fcf0515210b2e1e78a530596296451e8117128e074c37b848d1f66202c3d7931d145e36343fe8a1e85970afc2a781170176002445f42bf859628bc15f847f263a26b2251cea506e511fe08b894700da0afc1e78a5314ae20bc50f42cb857e0b2c1e78a528597045c18682cb1b1a39ea165c2b9057e295c23f89ad05964b54517447f94ae11fc1648a2e88ff4c7415f430f851628f215fc30f145e295408b8947057e11fc1fc8a5288ff0afc52a830f145e0f8608b8947147a0a2c1e28a4a857f0c3c5178a57057e287a187ca5514ae375c4d6830f058a287a187c9ad07c2294c08b894720f62014411880310720c3c52b853f05be1b3c6d643e1822e251c52b83c5199a292a187c1170512251a0efc5351521045e07e8117094505f652c88e31479045e07e8117061a0f4c07d804b1b8e26b207ec117061a02ec2c2847f061e025c1f0889b017e012c00a81df1062004c48c817d10d203f41528b7d055111fe186830f012e012c23f858d802a0b5c1104585822e012c1e88585061a0f4c2c68a05058e4c2a2c6cf71022e012c143858d141227ac17c88628b1b045c163913c8b0b0c341e98b7116e60a1c2578f711c09128e1e88a5285331bd4751405d80ba15420b8cf2f07a6025c91b81711a6d045e1e8829909464b3457f8a2f022e16d47e6901104622ab42c2879f160916162c28fcc822f0a6425192cd145e045c1878585812e11fa08bc29909464b3457883d31602166c582826f0096276c57f81cf15c6045c17488cb066212bc62f42998096276c2c288170b1a0a6479a8a528b1b205c7978a5907a629542bf8a3c8533073c16683d3053229522c2c04b13b60f4457f808914f1128e581881714ad105e34190708813105c2518d43081234f207bcbc901ed03fe5e480fe8b072f246a540f5979203d2176cbc905d909ce5e4827280ff2f2403f4173979205ca13bcbc904ed032e5e480ca88832f24220429b97920a6a0d6cbc90359055e5e481568b032f2434f456b9792366a0becbc902f915965e48ed481fb2f2407e438d97920e322b1cbc90cd1156e5e486dc897b2f2425e455397921bb22a8cbc9113d15265e486628a872f246ac405d97920172283cbc9182d13f65e48be289f32f2440944d397922d7a241cbc910b511de85b83ed141911a65b78b7709de2c0221ccbc90a8e222a1d3cbc904d2198219ac491039242cc78892c485b7073483b428b83a20a2c2cd80b7066a0b6a1c4c06d13ad0e065e48388867b2f2423492208523070c8dd41c7838a071c4eb804b12d508e630c862909ed020e4788e52809b00146f7402b809a00ac0258dd710bd00ae00a8221009a020c42f804b0056192c16b4083809a0a4440b82cf01063cd411c81f51be508e6026802b04720a2429f892d1d42260211cc98313e62d140368fb681072a1c1448956809b013438b82910b560f4c1d384bf009a4c7400a843907a6134a026c083005601341e983cf070101361e983cf264a1b5c14885ab0056192c4b581d308ee08e416b804d20f22b9490d8213067901361b58e49009911de15c823887034c9438482850702261a041c3d30012020a11cc3d3001200ac3258a890472) (ReplayFast.packedGroup 6 0xbe8288d1c804b1c048e08c44800706fc187400180020da40018471185500060008c0a80072e7c000836b181500060008039004a30ac5db8bcb0546088c5fd4001800600e401a8033183a30ac1a7802f0f86101420a87cb00c600048f58c3104922f6201cc0391862015401284b7096612c4004821b00960f4402c8b6313f60fb40d24055807200d40198c2306e22e6c1f087c30f96015460891eb04922f5202ac55b006500e61b8805500fe301420280350a0200e41d083390f66001c114849b078a0bb201cc405006a00940408039067e1ecc00383e1173610745d14081804a10a42118c1e80ff01546028b9f000214041f080070f6621041d08035183a018e0198c2501fe3052001c0551809000625b84b50a020e5c1be80030e3e0d443d9800080ab009428a803500663a942108c1c806b00cc01283d9006a1e4c612842b176e0dbc20580e3173d00d66028033004a00d4202840f176e0a841c08bf50096300480a887f011e30540408bd8806b01541f28035004a2edc1508bf480ab1f8c3e083e1069e2e7c1b88c2a80670094031807f00aa133c0618c1d00aa0f44004803301e62ea45db8c31074a4672061c45925a20a6a03fc07f00c6015425b84b5078a0f4400483e316460bb40708b2480ff03cc03f8415184901fe0198bb680ab12cc2588055096e2d8c5d483c906fe2cfa02ac0cb01e60cdc25b84b100aa2ca41e483c713022d1403f8459096212d459c84b716520d5c35f8a43150a030c4f882af1d8e2d1a061c4b1065e2a1203fc4b509622ce425b8b2906ae00942fd86c7150a4cb44f89211168e235c59884b509622ce425b8b2906ae05dc47e8025265a117c286801506e5015606580f31752009425a84b1074a029402a83d3000a04e40b8899480ab2ea405280f3074a032c0198337004a12d42588055000a04e44ca800906ae01fc5df8c0f08b20e1c604802f131e30f4286845e80ab2ea407983a5019612dc258804b018627ec0c18c3100aa00920c1cba901e60e640198bb502220fa45e340c3975203cc1d280cb004a030c1c3841e82e330c42d485110bae17542c381ac827312dc2588b29014a262a065c0cb00960f2401980f3175212dc2588b2913f604e41d181111771032e0b88009019505c65d480f3074a00ac0b8818317d905c60158033176104e601980f3066e12dc2588505085e2d52065c03317522efc0c18c3a818703cc2988ba880ff03cc5d48399074a002460c40338066018e0798ba90a6205c2019c063078a018c065807f081a042401282a3254e004c92980c3006604e41b591668273483c1b492df03ce0e42019c07f00664a9a061c0250bf61b3425b81a103361b1c25a8b5116c211dc5624033806601fc1f18063018600941518f370196103425b801324a604e44fc8af1159e2a3415e8bf682731034012925300fe018c009803307c6030c1518f37021217ec36684b70342066c36381bd02722bec555884e837b00942fd86cd096e06840cd86c713fe2ffc427413980c600cc03f83e3002612dc59580250bf61b340d0847c818712dc25a8fe91649018e019807f07c612dc2588b29006601fc1f1806309622a12031c3b9077a0eec019807f07c6115c08480f3066e0094258813921b6119423380c3070e23f403181bd0c863c94552803f08c5018e25888fd08ae009483c84d300c6143423141bd89622d1c01285fb03361b1c88889f082730ee4019807f07c6115c08480250bf612cc0cd86c7096211149088447265a1b7c0d9846d1706444450540cb806601fc1f18025096612c421180cb01c204e41dc8445088e1b7c0d9846d167d04e6019807f07c6009421180cb07f6038625b84b301c20ee45938107852e1b5c13940e1888a038422340cb896e12d422b83c5164901fe10d8106806710340128be500fe032c1e5803318621acc2b3925680672ea460e8bcb17ea00d401987e6819701fc01280f3175212cc25a84b101962ce45bc83a5070e0f1c20f40cb80fe0ee41dd802517ca10a408480f3175217ec0cd86c7096204e4908932d0dae032c61883a513e22a148888b4680ff0424206802508522f9403f81bd1d8204e490885e72216094a03fc1bd1efe085c24484cf099a0bc4968928d00fd122601280f3175212dc2588b29074a015461842f1804a085c7608f7f05e203cc5d485fb0d9a12dc0d0819b0d8e127c1f98c31074a2c8c55b8b2b08ef0bdc42741bd975206f402c441fa5c630c2206c2a100490fee25b84b116510f8e0798ba9074a0e8c61d437f814a2662139c6d508ed06f625b84b507a20f1459280a5131103ce1398c0481c70f843e284af1839015628884bf25c900d62f280f300a900be2b490fc804b00bc1b7836d004a001c1b3803517322e9201ac02f004a001c1b3836d07c20dfc6064025805e1d941b78025186e2e7c6188f29179500be0178c0507f630945f383a1005500be6028035186e038c5cf802f081a2edc0de83e3091230743d98459000e3c5c1f083b9181510365cf802f004a30c461b83e3183a107c07f8c1517960e5c6514039805e00e45c741bd804a30dc6188bb7182a00e420c851281c700d40718c370b0a103420c8c1d176e06f4642458587d22f2a289c37d0f92210a01ac0351751141625b84b100b20fb45aa449b896612d42588b3907da2cfa22bc4b509622ce201ac025006a)) (q (ReplayFast.packedGroup 6 0x9fe57180e1166a1bfc015804b12fa074418c87ad100e09fc59b870b23ba2cc213fcb3315c60384025897d17e241b45918695078a1c6a13bc88504ee0f1438c8fa1004509de59a897d16662cc409c8dd7009d06960d28f07116106960d2860c848309bc5e041a5848206920aac64b0b19053e34383f31b6103f632182d301f9043e2d7866d0b661852078c10f1dd603c2075c33d208d03861648b3481a30c8c03a8155029e09dc6f740498a9e152c2a284bf07a600142ec85d1079e0da41e3837101a2093416b84fb1d820c8412a92e90052038407581a90356021c7a3835b09b209fc2b88d6d088e406402482a881a312fc06883df82ae0952068c371078e0da41e785d10bb2153c2a58545097e0f4c0028f3f04aa4ba4126802901c213640438ec11e8e41548838d6d04fe0aa499690190093012406840e18bb217542d583d3000a0954974824d047e0d6c80a80ea8053163c6e280050672038438486a900520d741e9800504720dc424190f51b723e1a061c16d0cf6030a1e6c59d022d0f2e39d8ed08787217476843a1a1464282153c2a70f310e562fd83a90f0d08b61168219056d0d8e260849507410a660e280a50531064e164853f03260c64367878a86c30fcc009434d89ba13ac27291a303d90cf63f88ff4866b1bdc20090be84b7096c0d18760832f1fb439e843d0346065c06c421f968208ac10f8c62865b0b5c0dc4309a1963ddc2634041800a01020eac1d503a625e2183c2c517a1071e37d8f7c807709bc19e402d807600b20e1c1c3038d0bfe3818362841f1624107417d822e05f2175c4e505d5057e015815e83d307a422e42e3880a10920f9cebd1b5d05460158150836b1434213419d872a19c20abc04b02ad0496384858f0d6903be09286ea8143122c622819d0989013e05089f10056013c86280ef13ae27dc17c8f8281df02844f881b513e6013c4fb86f501de42cc4028823102e22144d58f7d13e903be05089f1036a27cc49680ef20860d82077c0a113e2013c4fb89cb10321294054cfc90669028605082b91e6e1cb4050c04f13ee0c1c32583d1125a0cb405489ef090a0282054c30705c627ac313802b009e27dc19689d7208e1eb43ef83d1125a06d44f9849d20060f140d489e920da3f8c29a837503e50286015804f13ee275c82387a7105a1eb43ac82f9036a27cc37a89ef05fe0c2433c84ef01523bac05080ee85c700ac02789f7065a275c82387ad0eb20be424b82e313de0bfc184841101510b8e02789f7092e00ac19689d7208e1e9478a87ad0eb20f44899892d05c64b141a689ca85c7013c4fb802b065a275c82387a51e2a0f4449683f3036a27cc04e834d139619ec80082e2869b06d44f98c0322ae0f0a196d219060f3cd418343139d824932183c04f060e27dc4fa8603092e00ac4eb82f906261b24423430793ea27ac02789f7036a27cc01583d1078a44cc4f4859b060e275c0f0849d13de19e47ea8823019626ea18ac3df06590c1e2cd8192809f0c542fd81b513e6013c4fa830713ae071c276431586720c1c0278b6d13ae06d44f986bd08e60c5489e89f0862b0ce435e8473060e013c5b681b513e6275c381802b069a01c44f789cb0036146418a87a502121e5c76d82a8878708c479889aa86c30cbc4d54307a2fe0ae40da89f31e5e3cd4496913313e20f5c027800913ea14fc90d89ed06ae26ec12a87bf21ea26ac85283611ca636e43b5404f860e1884440804f04171c1c1058fea877b1c5c1e98009113a37142ed41b5836a0ef444289f4877b0f3c4f881b507a624b437e83bd057226ec31c800923ba200c3ff88391e2a195c29a83f1078e26ac1e689e8877b4b540dac72d13ae0f3c0da89f0874b0dbc1b68672874702ec63243a195a23dc21cfc231200d0a662bf8298872709bc1c9439b84de00245e04399880e38a2176c3d305d90dfe2b68fc486fb010c1aec33904a90d6e2a28f88862f17ac70d40858df20c5c0424351a3ce15fc82741018dce04041e140558fd601521a7c5c50e7e3b4219fc433186a0aa2197c4f120f506e61978c8b04de06e41978c8b1dd20cfc0048e50867f0cdc1978c8b0aee47d41cb83931c8d0ce625f82ec865f3d4c6fd427789fa09dc127430f80de3512184c02b13ae27dc47c89ee85ff275c4fb88db13dd041e24e810685e301bc74f42ed8612037c00442459e5e091215ec02908060dca14bc35d052d0a8e022800924c50a8618182ff0602299a14dc1d3073d0a5e4bc82bb12b909e62558f59083509ce3188032806b00d489a40258222122c0124213a436084c4e7424983ee216436782b6845307fc548421b80ca44ba0f3c6a90d5e36ba0dfc35b2262286a0dec3d30012153c3c241b9805637ea0dbc59b0f9906d60158e7a835b029405b81b8834b384c4438e0a834312e413c4097812e3f9a0cdc0cd001106162748776830712fc2a784f4817b0d9c1b4836b011702f4045919882ef061496541719a2a10646d3414d9ad2195a01bc3ff1ae500b60168036828719e4061413985121bf403682cd07364282029c28500a503fe94988528033006428340f39d6241ea071c005109102ee12b80bb10e103860db8fa6800300040da40cb80020532061c0011f210206000814280ff00048ff40638002425a02cc00120e90156000875c807300043af403580021cba019c0011019) (ReplayFast.packedGroup 6 0xbe40774097850e0f44137860b105216542cd859d012e0f245264097812e087a13bc3c9019a15fc13f82c7050e012c1e89225165209262cd883f043314d40c7826f1bd2077a075c57f009d03361e883d317122c5c0258a0f058e469c3d687a50eb21e8c3cb80cd18ea0bb41e48b65005612641028b8122ae086456a40cd87a60f440258a0f058e0f441e980cd0096283c5c491a70f5a1e8c3d3882d0eb203ac5c087a51e2a0bb41e48b65168a092456a91571806423452d42498932469c3d287970f5a1d6410cc52d2091085e333865f06fe158a0fcc10f1fcd063e1b6818e83e7087c71a41f19efe085c1c7928d25a2373c00b801d03e507a60378e9a8033006410141cd86fa07c2077c49901dd006e697856f003500fe01f911f00f900b60168ed8835b0a8c12a4191815e0dc411041898b3a02d414d417581920622057c50d0cca01240ba8f73015e01e47c340af82ea0ce49748255009602ba0c6c6fd17de19420bac0490cca143400a8f731f0d03de2cd80f6828f166c7858ff681ef1bec2e440f58a161af412a824d09b603dc88392e92402137465d8ec322d60aa41be80f5202a0f7c44985530942447a07bc50b25263d1a078c005115a3c92076c1db01ed034e2f18382810b23fc790403581da1942004ca9501a62dac098827716ea0b0c0d68b77001203ec58090470f521e3c07889910f4a3c54124817d139e07e43cc87a7105a1e5c3d68759061a0be43798915006a455c565867b076640e4279828f1dd607a201aca9504ee2dd416180d316d606b45bb800901f62c0482387a90f1e273c0fc87ad0f4603c418682f9132207144898b6f08d23fd494b8219010a029467d4009952a034c5b5813104ee2dd41618639060606b45bb86f301e226440e2891300122814036863b177600d47fc851b0a7a2b2c3a4878d0fd21fbc3cc843d051a1d14929867716de00cc2ae8ff48013485c0698b6b04ee2dd454a82c3035a2ddc37980f113220714489891516e2051c2488309140a0a9c98585a10bf6002414682cf159612a40ba40d381a628146eb81ad16ee06445b8849104ee2dd454a82c3031a2c020c8c0d3140a09dc5ba81ad16ee1bcc078899103b6485c58080fb061a0be482387ad0eb20b6c26a8191033e04247c680651f75034e0a380f101a63cd4580414781e22644036813f152a06b45bb827716ea2dc40a385fb060d00d60b68301059a01b437981c50c6e04bc7fc8bbb1af2329c01a87490a7214f42fe80b3016e1e5c03183290abe40e20d6c277039a458c58080fb16ea0b240d68b71052244da0d6c2c90dfe03c44c883c5004606b45ab41cd84ee281454a80f101a62c045ba8089039909de011831116e209dc078848f06422c047c1913705f20ae41858b7686430c445b8848f01e22644052827705a20b545028eb50dee45fc5bb431184ee03c44c881c506220f145ab8023016e029406c873b0f560c8c1908b768647411c90b8b00862303c450280d324322c02186c49900450b1624784c28523123c01141cd9e6a2dc20a3ca0516ea2dc40a388030e962a5499382c5236a0a420a7c1371e7103c60a782b901e2012c1638a04829f0f445b881cd1602012c50281b9152a0b440a741cd80460c341e88b71091e063607d9136829f02245ba40f1991a2c02075c6790df207340b782f9090a03ac277821901e20632069c023132202941638991050a074406983230e761eac823831107ce2ddc1798b75029e2b2a191c991050a01b406b40d380da0b1c1428b710e0a034c0d18fd685b7029401142af8d821b2c2e44277910a03ea10cc0eb252e11445fc412982520b920dec339086103862398f630f0d008e01580230432038416a8ae304ee2cc419981bd03ea0abc76f87a90f1e2a0c7ab89cf1f162cb2157c2bb150509de16a8ae3009625f454182bb04ed038610c8023009e038490c83d115c625f4163827780560f3c1e2886516650386027821901c22b8c163802b16623b7c3d4874b009e0b6c54140e1804603841658b3681c3008c966897d1662086401586f701c209da10cc0230432013c036897d055e4b3457142af80460864027806d12fa0f4459882ed11ea00ac16382af1522151c2a691c9226e2cdc23986211a550abe10c804f00da25f41e98b3305fe1e9478a8117005607d47e583c91645086603280230056012c16a897d15c607440de83cf078a2ccc5918a830b360aec951883f0f5208640ef878f1c92273c1578b2c837b008c16a8ae316620c8c59b833306820cf40de8061068b0dcc16983a4867b012c19e897c8683008c1918b3716620b54571804b12fa153c19ecf6b16650cce598804b12fa2a440ef854f15062ccc3df8df302f90c8e011832180960b4c185427f8096013a0e7c02b068903861e3912f1645008e01183d312fa0f3c59881cf00da013c98e8ae301c240f20e7cb3500560f3c59886fd078e2c8c1e9912f12f9008e5f88b33166a00ac13f804f00460d04571402384fe073c1e883c5004509fe13f83211f422b8a190c04b12fa073c5998bf101c241b419141cf96662fc459881cf009625f41908ae301c20fe2190cb3317e2073c7d0827f86422ccc5f88333039e012c13b827e839f2cc459a802b009e04e40e78c71079a25f2199c32117e22ccc015871915c609fc02783330b360c8e1e28b2286431c5438487171de5)))) (q (q (q (ReplayFast.packedGroup 6 0x2fc04783510582330408b42c19e6a03b416b42798f0e045a039c07306464c3a046c339078e0f3c1b983bd011a0b0413c811681bf02bc1044005800a037a0d6c0051219024e0028092812f001404b401f803e06b21e4c01f24c50ef600f9254821f001408740d1800a03420eac01f03a90ece00f84fa8473001411c4027800a009a1d0c0050ea10e3e00f91da8547007c15140ff803e03fa0d0c01f034100be002802e81d3007c0744383803e14220aec01f02b9096600f825886ff007c2944057803e015a039c01f00e506d600281b48617007c18541c1803e07021b1c01f11490676002819c86b7007c2814351803e48821a6c01f13450d0600f8b52852f007c14b433d803e35ba199c01f0a550cc60028b96864f00146844323803e3152190c0050ac50c4600f89a0861b001425e4309800a150a063c005018d0c1e002889085f7007c80a42ed803e21ca175c01f25f10b6e00f881a859f007c96142c1803e306a15bc00511690ac600f8852854f007c87d429b803e43d2148c01f225109fe0028aa484ef007c7534275800a225a043c01f010d09be002877284cb007c4984263803e24e212ec01f10d5093e00f89608493007c4944245800a13da11fc01f127d08d600f8950845f007c4a1421f803e250210ec01f1295086600f8944842f007c4974215803e25b2105c01f1279081e00f896e83fb007c4cb41fb803e266a0fcc01f12ed07d600f894883e7007c49241eb803e253a0f3c01f126d077600f8932834b007c493418f803e24ea0c5c01f12a905fe00f895a82e3007c4a6416b803e24aa0afc01f12e1054e00f897482a3007c4bc414d803e25aa09dc01f12f504a600f89348247007c4b94117803e0f5a077c0af06da012a03bc077004503967a88a3481bf1c3c45940d38a92079c22d84ac819f0c9c7d6844c819b45fc25f83bd009200144508e4e817f00a409d40ada336201439d83a081573ae406b40a9897e0952053c0a52101027e33d8922813b16643bd40979c92353c1a6907903f62f12025c39b0096025c10e8d20812f397464d404b82e2362201ec43301f5007e0258097003e00f431082d701bd025e797801e80ef044402740478702095201ec0df003e091419c801f000a0f44105402586724a4a00fc09700960f4c0668817004a00f458f89e32166200c3c7804700ee2ac411d801f22f20a340fa82b114f901de25280a90f3d00f603b8025012e033401e80470f6101de01280cd102e0f4c56e82ed2525011e40b82c0807b009404b804b07a6034c01280cd102e0f4c1e88dd522ae2b748c68096804b009404b83d3019a205c16c804b07a248941e48219008e00f416390c51f064adc0948214808f2e4c7d992b7100a166c4118afb15c215fc2e2403d84320f241768025013e012c1e880cd102e489400280bf012e063c41f913d25461654239804706c61ea413a8fe7007a189c3b881f5047e08f4091842d045e06947cd82171e7900de91e8b20804b09bc01285350b7e0bb40f94025850e033440b80a70096279c04f8b21012e0f4c16c83d1244a00140c7826f15de2e4c7d988010ea60f2457d833101de02740128037047608fc7608ab500de05b4474802703162a6c08480cf193900de40b804b13ce0f4c16c8fe722f216cc03b91a31c9245b46248b0c804b033440b8287013e029c5908aef0792012c1e89225012e2e4c57d833101de02ac05680e5013a0bb44f38005017e095c0c78227043a009408b86270aca00dc7f381f91bc61b9c2d7922b0a9a23a40a68c60806f189c002823f1d82318403780370a9a23a432f814d84ba0baa077c2ed031e03bc10e824f1d8245ca077c2ed031e09bc8118152814f0a1c02583d1019a205c912809700562e4c2bf83c9189e0cc436585951f7a4044555409f812e0f4c066881705b2012c325853f013e029c07782cd216620144118b6d0afe12942e089c90253165480840a7813e14fc02583d1019a205c9128097014e04a48cd8449209e31c434c850e8253012c1e89225079243148e492b70b362762053c0970a7e054404fc53f019a205c12b809707a2012c991815f050e279c47588ef2336112482788030ffe13fc3a588390f2e053436486330c6a2bbc2bc84d70f4220ac3078235004a3c2417d80a7013e05fc3bd812882bf012c991853f07a248940af913d256e143c4f3415f80962e4c25d90c4808f0f44023415186a200aa077c28705920b1c6858a191f05034e1638a16819b063c0668f811521033613780ee812f0f4402583d3012e07745698817067209341e48231019a283c5c38a5b153a2d940fb826519e1033604b8339049a08c40ee83c9102e2b4c1e8826f019a034c2bf81f301df3d1c7c340d382a21df40af40cd9716297c55084a7038d02e663181f3190e3d1c1038c72812f0f2417680cd07a2025c57a859b16361bd446c804b13c2235491283d301de31d451980b9043e29ec28b81fd025a07ac0fb877f0f063c542ac90670afe15ec3c787df103a05ac0b782b1056e034c2e4421f819a0f4404b8b1b0dea09bc15c89d10c8214d40fa8eff0efa098a077c3d1012e2bd458d80cd04de03bc574821f0932166c37a85c11bda207c587882d22ae1a9455740ef819a0f4491d809787920f4404b804b14260b1c0668287244a09245b44097819a012c1e89225050e09dc04b82c704fe) (ReplayFast.packedGroup 6 0x180418a4097800a025c02783cf00aa0cac5778aeb03860054572814d0e220f1453a8ae1060604c431e80b70b3602e40dd8ae702de050a05cc05515de025c027800514ea0c0c0a683c515c202dc00a8ae50262070c1e78aeb0b3618f419580c31552407425683131805015604b804f002a2b9402a8004812f0534036813f039d01561f58055004500c619c8eb8802b29d4002814d00560054027817f0e5a072c096814b0e9a1cec79084e0802b29d400281db002a03f45764015802a00140e1814d079e0f14575883315c10056002802b00ca459c15c82d3079e0f145768aeb15c23f5429f8134800b053419c8ae903a600c405c8aed002a008c0028803107229d454487410a3e2bbc2fd8d86802b2ba405c8aed0dfa00c41e38ae1029a074c01580cf057229d431c801515ca04c490d8005225e1e541164015802a048407c8f3f067205345748031019e01241a18a7501722bb437e83c715c2074c01581371f160fbc122810b1f661ffc78a8ef71456025c3b7410b88e6414c0f140f9829a2ba401880b915da1bf41e38ae10056086a067cae901722bb401883c7043e2b8205cc183006100160a68ae923ba0012018c117002a00c457682d3045228ac05c86bf06ea00c457685b515d20534575870103a6132c402882310021d4c00a839b1182231401583a502c60d1408485350a9a151c81a85c5055e165c2cc88c915ce0e1c184824515de03e42ee833b0af6024455480cf0ef608ec6f840b9802a00c4576814f15ca2ba40a68aeb0e02074c26588030fd6091a018c64b15d60534574802b0062008c29f904d035e40c2018c01507362bac0a68ae903a600ac29f91f101e100560bf804f029a2ba40e9802b002a2b84790873b100a466c002caed029a2ba40e98339237a3c4c2628aeb15de11cc002812504261a14221401595d2053402783c715d605fc0e983391182231401591bd0172200c40281a3016602c43a5873b0296051406b82b9074a00540188cb1193611343d9810b0e39091e1a4901714e908a6575814d065e2ba204ac0950b05087e37e814d005644bc03291ef02fd06be0a691dd100a208c34a88c1118a00ac575853f05be06040d7904c80ab05341e28ae1016e076c65c8ae702de0f3c57581c3005601541698aed14ea3f541818131104600e202ac3c515c20f3c57581c3029a01540328371256220cc576405583b632e457383db029a0f1457080b702de070c2c58a75024e0c0c02a890a81ef05ec0a6915705de40fc51540cb95de0f3c575802b15ce0f1433c8ae10b3603dc41180cb14e9084e1838492842341fc21e408386ae04dc04140f1a06a46f4367824a814702dc05140e3816e3b2205ec0bd02450016309861d01c603c400241fd95fa0872002c4bf0009029e0e280a6813f0bdc04f4189850606220bac5b502e903d628680f483f700ec17541df8586084a0e6c6a7082d02860e480a0835b0bdc49041a186723faa0c0c2891cf105fe1c4814c82bb00ec0ae415f8a1a110208ac57f13c503ce1ba8452817f03cc47b40bd87b6057a05cc38520f50246767819f0985023623585b30359014e97481cc807b190c13f402980c2014c791805300520ce401e85a71b0a02f4299403d80a608a2014c02900760ac41888f35007a09f413d825904c5014e04682b11e6a00ec950831100a602bc19c80291bae09349748247175e0d3413e827b03f6098c72b817e811b012402940618672007a029c02904f6014c01d82970371014e014827d00764b5418d831104c60b340dc4029807600a4048805303d64b5410f82c90371014e0148091097e014c7ac8a91079e018410e802b1e0a43043848235091a12fc12a8cad017e0232029c049012100a60488115152200a402492d4805304540ef8a910172074c14280910076014c0d082b9005202bc1c1829506da06040be41a1822a2a441b88641022b3d1c04884bf1eb2045438b8f04822b024425f8d8500c202e40e9828500760454113822b00da28c483c89a8822b0a1404883c7145a02dc01580b90076014c37e886e819b0a6c12a40b981720f3c04840b9812212fc01d81a114ba4c7406692d5002a26bc57e8a5f03820ae464886f3144202e431c812d0d3646aa048c2b11e6a02447f7821c81230ac479a803b062200f4048828904b226c2048c03b062205c401e81f3047e14fc63b821121a500f66eb82b08077060c01d8885056100ee0fe803b03062214048833925263a0408a8c91007a02bc6bf82251cc900f6154908f21d600f201dc339252607f4442811503060d043838621186636c41d492010b461a041548e8704d60b8c01d8f9683fb0454048833903060df40fe426b9c9214943b78f1906424b620fec3c904d504561b6809105a61502048ccc9012202ee1be833907920d72048c09108720aaa048c2ab0a1a185c05d8ce70b59023e047815f050e07f2047c28505122c2201dc5ed01f5000e19c82410076000c047862b05361c2c89d8621015e0dcc06084030d52078416b403b80060a6c385862b2276188430c8629011e02bc7b3803b0d520efc08a84a2800718643148003017e045c1b5827501220d42001c08f0c5644ec30c8629015e02fc08b846306e609d41ac826f000600ac01182c1062e0e62160c6210c320b02001c3390c42186400182c18d5e0452047c339049a18ac89d8621015e)) (q (ReplayFast.packedGroup 6 0x704027848f0992201441180630596071c0c74063800e079c0c48265037a000c0fc816b054e448a001c04f00c6082c19c91570492025c0b5870d063a0d7400185a2812f001c0e081e7091e06d426488010ea60ce406e4063836a013c04b81e70dea0ce404e8107078a099410b859b22ae092417b81a7013e21140c78063018318e40d2409d809e025c0f3809d093a03048ab8248818309940ee8339036a15fc37a82f7034e212c4228839013e063c31b860300c6193c2de8e2c813f0bdc13281b5034e21343ac86f50afe12647218231243205ac3da9048813b06d404b81e7009e15fc1e282170b3607840b580e905f2086c37540978392455c0f78248811716740f94077800e082c79a8025836a013c2bf80250672399a012c33902d60bd412481b5009e0f5401281f880e3029c39f8fd480cf304c02740518c720d4a023c67b008e4b14352879f1dd618d4319877a808f1e5c38092c50cf60b84352806305ee1e7c3008f430bc20272022c0670115008631c82c30a7e36b200fc5570cf219f4398401b86ae4cb2007c0a50589001e0078007018601141ae400f800e003c00d8339099e008400f86a901ce04740af804702e6005c0688f0f0181011e08e81b306b6095200fc3390e16007a010c339000e003c38580f9003f01c472f86b68037001c19c80c3008d001e003805106721c2c15486b706ba021c7cb40078556003c359801f001e1acc0cc80070036030c00786b300f601dc3548021053606440e64007878a006c79b800f093e030c0b08077037201ec31086b3018a1b8c08981110c420a9c3718437054a499c08d8db7260208e422a820f0eca06fc0fc8007014e1cd478a87d9012d006e0078d2d00f61884359801b04461e4c04f42238c4234b4007801b032201ec359830f044634420e6c24101831c2c15e80c0833309040b1401b9e6e2a22009c03b019d003e19c86bd046e0ce4837870b0d761af411e80c31eca003c90782fb0399003e3858f651e6e0ce483786bb00261af411e80c304c2094404d9055001e06644e2801a84c31c2c19c86bb0d0641bc11e8f40803701dc00d423d86720984061870b0d7608f40438f67070209aa11ec2510e161aec1308255047a021c17d826b9f2e0a92130c3390d7a08de0018254839f064410440b3865210fa028c00306b900160288b2102a205940028a371b920052002c051164205440b28105000a0a648ab8ab280a305940828b19000a06245818151052628dc8ab8ab303f6041458c848702a202940b281d5099220043a9816d15361c047678113021a0a4c40288230e761f4c40187eb089e239c47280d91d66029c0d180b10166019457c87210e56002c3e08779039e15f42bc823700a20eac19b8d2304c2172429a8bb30876330458542618ffe1e5c47388e502ca1b2c2cc82e50ec60a3c53f41cf899220043e98b7b0b2e01441d6418986720aca082c105156605940a88aed05320d84590410582f61a4408290bb039d04160b2810516422bb40bd869102a2455c51b859d016a23ec40e8f1504c208c4177410582f61a44368870b093e355c8378f4d19fa16242c885f7020a3b0435c8275061a18ac5fe414f829e06940c489a684c70b344e042598e02452c0e990408497033c361424786720f52047c39b12010126024808e81cb0124072400980920022122c04919c103fe02480fe830b01240c2423b80920ba20aec04902b908a6024837e80af012402b4073809201ca0afc04902bd03ee02480fa844b012450a421f809236720fdc04903f5086e02482da84270124950420d80920b620fcc049052107a60248adc83c701246b341cf809209da0e1c049195506ee0248f72836b012413141af809228d20c1c049136105fe0248af682ef01240fc4171809229f20b2c049163905660248b1682af0124558414f8092270a0a6c0491621052e0248a60828f01240b841458092296a0a1c049144504d602488dc825b012447041258092278a08bc049161104560248a448217012458f40fd8092298a03dc04900f6045c1dc80fd0d66007c12682410ae606d41b9407b8d66127c03d40fd80920eec946849f022d03e628a8fb481ef0ce471640cf819e03dc1128d6281ef0dbc64040cf86da38aa065ce2d1c5e1a6c701404582ae0e02021c0cb0086193402280cb00860044067870d067218ac0b282a8819f06f416b40458c56012406183390d7a12841d480cb0086011413c833e81970ce41e440c3867236a204ac049022a279a049c049022d01d603c80750662160c1c78095012502e624783c2811702cc06d404987360884024808a815305dc0378225041a31ac1cb8c688117022c15180a8813f32fc1568d40812f32641aa8fca80ab055c0ac833900420db402a8ca523ae310202ac15703d201541128da480ab08947f6402b80de3414178839d1d15008e8a28581213a373a00ac005012e2bb400a8ae50056008c1e78aeb0a7e01540658aef0c6e40c4195864f106e20b404f8aa90d2220d478a80f6805700141e78aeb012e2bb429f801515ca18dc02a832b15de053401580b9093a0f1457080b70b36051c7ea8375103a3fc40318aa8817300141e2805515de2b9c33c800504da0f3c575809715da14fc19581c3002a2b94460814d00562b8405b88330b36051c16f806906f20dec413881f0f461f7c4169297076e) (ReplayFast.packedGroup 6 0x77c7688014803b05dc10f909b0249005e0b281c302ca000c0ac817723ba201439d88031072074c19c81710ca61d0428f8535021617ec1d4878720f205fc72480b71106196406d4013a2022b6a008c24f02ee1c0412e813b067a0ccc023400d8afe0d3a001c01500060034003826d078a0044009801716422c4c0a8805115f1005e29f80630afe39e4413881f0eb21cf43d187d7105a005c0528071038a0d3c06c83af15e601b40cf8679252e099c3008d22802f08541028122802707ec11482890a7e08546f68122802309b40bb810b02fe05340b280a5038a1bcc05b820502de0ddc3f987f50ff220e439d87d50fba1d6c05380d5075a0ed4804822704561b3c34d865080070f1401d80cf0736004400b8003002619040c8806a80270a6c19c839b015e0dcc035806f1675000e00680171e2e0a6c043803b00221c4400980030fee008c100839b02ce007432040238022005c388800d0076021c00980031e2e0ce4015801d004500ae0ce810f0aaa15d200ec3390039000e00384ad07fa40742098002803b0a6c043840505a60cfc1f4813d05f600746304023802e004c14d871107361fdc1018166803b133c27e4017878a003400b801d099e1c4401d83390466023c0f8401d80760ce40994017800e003413680110e2200ec19c84ad203a0f140018017003a1024209803f223e0db49248dbd03c900761fe82bf0ad600748b489c4802f12b41368e2500be05dc09d80bd0afe3a4a001c207014a00241038b0515e2000c4ed40118c86003438883c5071a0ce401d824a801b00ac011802f002243cc312802b020e008c017801121e6190c66a8711001a005c29783f507461544069868d200606ac0f64017952200460158007020e008c01786430e2200ec00b801106720e6c2a68547056e36bc01c836d1c5a19040c2823b23e603ba01cc547197900be0aa8004802f0034011801700fa0da410440178046003403e80e90056041c1e280070672005c907815503f604143888c49024e06ac01784d1057200e490884730672116c716823b1b820a8401e857f02ee05fc0ab81e900da044405b816d0ead00f609d8afb156a01b408880b702da020201cc02300ed00be0038e2d0282025200bc82507ee0c9a006c0230056003400b835f007a1632011c02b03b6008c1cd8f0e804700ac07683390072010401184591fd20d9c16e4023826e076c996835f009a0474017838b0045010609b8f8b03b6041c1e28561008201d403c8c4b0722209426d83f7068e016c9964039805604dc1cd80388057001c19c805d005607ec02483d50275012601583c503f6017400380490afe2c3457d8a81038a029405b80a7060604c402c873502da3c5455a8ef722ae0392024c02b03f603da01cc52300aa162a015c02b00ba001c19c83c50df600e40148289059e05740248215093218dc2cd915700fe093a01cce2d0afe018a015c05d0072076c003849d1eca118436a86d9000a0f140154063811a04ea015c53f0672048402080631d8211bc01591391e7d00ae4e2836d0055018e29f806302760b3c046c07115f5018e2bf84991c5a3a7c014915104e10176003833902ee042c02e849d078a018c0ab92710d15018e7f88ec118050176003810b093205dc05281c5022e00e419c800900ba00143798603035a055c03191570051018e0678cdf0d8638bc1c981ce80bb05dc05281c503b600ec38883c502e20b4c0bf8303026202dc05380590e6a05a40b68f1502ae3bdc34881af00ba023201cc063007600e40bb834b024900e6031803b01d2001c03b809702762c34036812f1da21ce439a873b0e961f6404e809f0476127401c83c515f500e609d80b71fc60dd47f88ab5060205b401c409f825e0bf204ec03b01ed025e031808b8076091a03bc03b000e0ce404a8e2c80c7001c19c8077093a001419c8063044a0cb2031c0630afe126474b4077800a01dc031857f1c5a057407d86fb01d20a24024821b054e444a03bc0e900120894092810b1cb2045a037c3651ed2138c78380a880c7279c09d86a11619014633c80a28067003c00a40258afe0052001c1cb01c500060288001004a05ac03b8093038202740da81e709921ffc3cb8003025242541248fcd05e60e7a012c1b500ee079c0e0809d03e607e41924001804a00040c74025804a06f4105400180a205ac03b81c1013a06d40f384c910161ebc19c800104924a4c0f984df0349000603b80930382013c04e81b503ce13243ff87ef100e1c040018129060219fc8028375018200cc00085bb03e605d40374051804a082c03b81e700a2010c1ae4025836a013c03b81e70672027400186950afe009425584a518720924821808b012d0146001812904ca027c10581b50392018c124904303e60694182859d110a01440c74063813e082c00181290cf2072417b8b7f00c5027e0da80070596079c0c78adb100620e401081a4813b000c094847b090a079c003820a812f000c0948679036a1c048a587ff00660304031c885031d000e0da80630416000c0f9809703ce027c0b582f90139027e0da9219031e071c25381a4813b03ac80640978006018c10581b50392025c124869102f60bbc11890b30ffe3c540d281b503e6167401481f704bd025e8598801105a1d4c3ff8797092219ec17b82e1067622547a14063800607cc0da800703ce))) (q (q (ReplayFast.packedGroup 6 0x260019219148e002490b804e801304541178ccd0029000e1cd80290006003c00380091492411c3d588230f5a1f7c008800b002e007400a8fd5216a06dc52383490a6a0d12004c029001e001c19c8e2d0022002c001857f078a2944038828b14ca0ae4004401d80ce26d200bc0290022000c00582ff00da1eb439e8ed1001601b4001800f000e292417c8c90802b0f1451d4011801e001c001800b005203f408a904705f2029424c8f030f59003e001800f00220aec0a14011801e051400180291cf5003e01483391c5a000c005800f0afe3dac521400f801e000c38180290016297c52480a51aba008c247809105720b1c032810902c626d2007c0030e0600a419c800b03a2003c5218093037a291c29f82c90976486c0c99137009e28fc2fd80e0801f06f4001800b03a21c0c014800f063235742408a5c801f0aec1648a248017000c0148147045e0ce4716857f046a001c10e8d5d05720b2418581ea80131c440028f4508fd001619c83b30556009c19c824d05ce0aaa001c005037a001401d80090006002c0c384ab1c51002e005801100ca002410680050076003c085813b017e01b40cf89e7002a487c0849082801f0024248800f002e001401d83391c5a002c004820d000a00ec26180b501c9005e002803b0012002c0078491002201941068015066a0244084915721060d8a005c015014a002a008c009000a00ec19c800f0022042c00a91e7100a1cec0554011800a00ec004800f20f6201439d803101ad003e00a800b827605dc04580048013000c0ac800500760ce40de8b1b07aa0052002c003000a054c0e280050006002458c801115fe23540a9807300162c1c31b801d0762005c16f8e790b2e1664007883d0fda1cf402280150afa02940cb80d907ba068c059400f80060014004800f163100760a9807315ea01c400a400b800a000c58c80090016005e4108839001f008453d400b800a000c00589e1163201cc008800906723f5473c81c715ea28cc3c383570d7e005436b86df0afe2c6c0d0807b0d75002e0088003000a2bfc58c815300e601b408881490e9a0f2c00a4005802200240058005059a04e4103803101410016004800b002207ec002815116062c4c036847504b5002e004800b001e07ec0088b0303aa1c040a88005162611d47cc9041146e007429b853b100a208c3ff87ef0fb2200c3f588e711ca29fc18184e7161604dc00b8af90b3642d41e083490896171c00f8272802f0014589801101921e1c00d80170dae04040ca86790cfe026c0d48b2119fa2aca00ec151000a2c4c23a8f99100a208c3ff87ef10061fac8a082af15f2032453f801709ce2c2a00bc787003604041ec80f2801f003c0048011040e122c28e8803107200840c5400f802a123c05280090a7e0a240e980f10012002c14482b91d660194380928b0121002e00487010022000c91289e5000221ec10d887d13b641ec29f8805206a413439d88230b2e16642ff86030c0a011473c87630e62121c0078179014a02c40348091021a002a008c0090006004400b853f003a00ac0128001043627648a0848f0029009600180090022005c00e80250057054c4f08ccd15e900760088003003a2844196401d802e002400e8025827202240c5401d802a000c00b81e3001214fc00892250002123c2648fd1208226a4008821b00020054001801703c6002429f9225012a010c00e835713720b5c35f8375091e003c0528e15033e33b4365888913bd007600880090af215f443e821b10f60004001801703c614fc91289dd20f631c48268637100620142cc87eb0e76123c0078179014a01140d180b100d2084404840178006004400481fb02a227940368015163205e40a840118012000c09f8011163200140a881d51626005c5908479151620043a987d3002a00dc7e8853b08f219e40b79087014a099c69183ae802f00440028b130012000c58c870102a207ec19c80432486452c12c87ff100228dc3cb8753002a0014589816f02a205e4133806502123cfc0958ab30c560aa433f8253051a08c43cd401180060ce40088015002e01cc02182330266010c25092a6802f005c0678011002e0dbc1b3836d0006024c00a80291ca6123c2508102802f005400880090a7e0ce400b802500524294021801d14d100960088015067200942508043026500960088043002a0ce41408232803b03d40dd40178006024a008c39b0006004458d8009004a000c03980f68023000c0f1800905da00441678015027614fc24780a5012204240b182b901e1004600182ed00120ce485987ff100220143a9882d1046071c00a857f030239e407f80108013005c004801d00ca04fc202816523de0ae40b8802b0216010c31580568057000c0f1812d026a05640bb833909221684859815710061e3c41c80ff1d7218e403480910986068c1168035056900760b2800302b2007408b81e302ee4774401878f03a605c40ef80150047074c05c401d803a000c0b281e302b205dc01181af016a00ca00ec009002e000c0b281e302b205dc014808302fe02dc00e402382ee005c004808302fe02dc001816503c6056400ec86f0029005e001816502b2049404481708013000c0ac816503c6002400e80170386045c31b817723ba200c41c878f004606c44e78170804705dc8ee8803100a1cec3c781d302e2) (ReplayFast.packedGroup 4 0x297c0bc8008800f002400381830afe0ce40148e2c800f00a40008339001a01b41ea8003243200a40a286f70045000600680010052052c4d9806d0396003c52e800714ca1bd4004857f010a0f14527400f80120004006814b136601b400b400d8002003c0f540018012003400980110a7e00a400a8001059a0ce4716857f0016001c0fe848f0a1e1ca200ac029001a004c008853f0006066c716857f0016001c8bf81fd0572072407840139bae000a006c029002a00240068147028a1bf4011400d8026005429f80090672000c014801b043a00348b18a5e8037000c004802900360724394848f0d9e166c2648219100a208c2e2857f046a0c7c15c921b031a0e540fa401b8012005e01481788027005c37d853f002a006c00989ae8037005c00e81c90a7e0054014801b01e1007600b853f000231dc11f401b84c60b34161814e802f00540148147030605140e982cd0159005679a80028027087451081cb238900460a3806d0305002e11a806d136900260048a43022a08bc005804f0272291c007c8850005002e00182d507360454523853f000607640048a430e0208bc0e28029143a0b0c31c921b002628fc0be8f8b026e3eec0ff8119023e002c51d83570f0e006c06383a10202026427c400b845e045405b91411e1a11ec1a488f11481)) (q (ReplayFast.packedGroup 3 0x24065839703ad004619c835d054609047cf400f84ae3d1a002c0051abd00360028d62801700146874009800a35aa003cd61000b0ce4002839b04410016002839b0766037c154400580c200240028007053e0a74025839b0672090c016876d0f760934949868902ce149c8b58269003206ec36a8fc080130e6c7cf4007873619cc320852706724ba412a824d000e0e9c122400785f60aaa002c00507360a7c14e80291a42001c7a383e902cd001e690839b07d2056a002c339000a0334029400585560e6c32086730a1a00140dd4001a0860002001c2ab05f60d72000c013000600a4006800124320b2c00380fd0016) (ReplayFast.packedGroup 2 0x440c8800106724ba400140018736001416880bb000a00447c380af0552003c0dd800122d5001619c83b3002202bc0308339000e192c01d800b000a00240658520800f004405780610096084c19c835d000e03ec0064007886a10cc36d90ef01fe001c0058e2d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26425 : (runProg 6 (evenMask 217) (s26425,get4 s26425 0) p26425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h14 h20 h44 h78 h82 h86 h88 h90 h91 h94 h100 h102 h104 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26425 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z966 u84 84),Z5036,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2134,(R (R (R Z6515 u44 44) u94 94) u108 108),Z2134,Z2134⟩,⟨Z2976,(R (R Z7512 u88 88) u94 94),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z199 1),(R Z4086 u102 102),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1191,(R Z5607 u91 91),Z1191,Z1191⟩,⟨Z2356,(R (R (R Z6801 u44 44) u88 88) u108 108),Z2356,Z2356⟩,⟨(R u127 Z3151 127),(R (R Z7808 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4610 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5735,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),(R (R Z7022 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u14 Z688 14),(R Z4872 u102 102),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1894,Z5863,Z1894,Z1894⟩,⟨(R Z2776 u22 22),(R (R Z7244 u82 82) u94 94),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3828,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z984 20),(R Z5439 u91 91),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2170,Z6663,Z2170,Z2170⟩,⟨(R u90 Z3004 90),(R Z7545 u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u14 Z258 14),Z4366,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u90 Z1324 90),(R Z5649 u91 91),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2380,Z6846,Z2380,Z2380⟩,Z3198⟩,⟨⟨(R u90 Z501 90),Z4726,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5752,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2621 113),(R Z7085 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3319⟩,⟨⟨(R u15 Z734 15),Z4901,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1941,(R (R Z6012 u44 44) u108 108),Z1941,Z1941⟩,⟨(R u63 Z2824 63),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1057 86),(R Z5476 u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2229,(R (R Z6726 u44 44) u108 108),Z2229,Z2229⟩,⟨(R u127 Z3049 127),(R (R Z7647 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4517 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u20 Z1402 20),(R Z5678 u102 102),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2454,Z6899,Z2454,Z2454⟩,(R u63 Z3232 63)⟩,⟨⟨Z579,Z4802,Z579,Z579⟩,⟨Z1737,(R Z5808 u102 102),Z1737,Z1737⟩,⟨(R Z2668 u36 36),(R (R Z7165 u44 44) u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3412⟩,⟨⟨Z758,(R Z4987 u91 91),Z758,Z758⟩,⟨(R u104 Z2013 104),(R (R Z6178 u82 82) u88 88),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2880 u40 40),(R Z7317 u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3942,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1153,Z5506,Z1153,Z1153⟩,⟨Z2330,(R Z6761 u82 82),Z2330,Z2330⟩,⟨Z3108,(R (R (R Z7718 u44 44) u94 94) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u104 Z386 104),Z4543,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1470,(R Z5717 u102 102),Z1470,Z1470⟩,⟨(R u113 Z2529 113),(R Z6955 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z614 u108 108),Z4838,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u100 Z1801 100),Z5827,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2719 49),(R (R Z7207 u82 82) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3464⟩,⟨⟨(R u79 Z794 79),Z5008,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2096,(R Z6378 u88 88),Z2096,Z2096⟩,⟨(R u49 Z2921 49),(R (R Z7388 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z972 20),Z5041,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2142,Z6563,Z2142,Z2142⟩,⟨(R Z2987 u26 26),(R (R Z7520 u88 88) u94 94),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z213 1),Z4095,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u20 Z1201 20),(R (R Z5623 u91 91) u102 102),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2360,(R Z6805 u88 88),Z2360,Z2360⟩,⟨(R u127 Z3162 127),Z7812,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z459,(R Z4616 u102 102),Z459,Z459⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5740,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),(R (R Z7030 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u14 Z692 14),Z4877,(R u14 Z692 14),(R u14 Z692 14)⟩,⟨Z1912,Z5870,Z1912,Z1912⟩,⟨(R u86 Z2788 86),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3559⟩⟩,⟨⟨⟨Z35,Z3832,Z35,Z35⟩,⟨(R u20 Z988 20),Z5447,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z2181,(R (R Z6678 u44 44) u108 108),Z2181,Z2181⟩,⟨(R u90 Z3009 90),(R (R (R Z7557 u44 44) u88 88) u108 108),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4436 u91 91) u102 102),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R Z5654 u102 102),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R Z2397 u78 78),(R (R Z6869 u44 44) u108 108),(R Z2397 u78 78),(R Z2397 u78 78)⟩,Z3209⟩,⟨⟨(R u15 Z513 15),Z4739,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5792 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),(R Z7091 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3324⟩,⟨⟨(R u79 Z742 79),Z4955,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1945 u40 40),(R (R Z6083 u44 44) u108 108),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u127 Z2840 127),(R Z7287 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3616⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3875,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u86 Z1112 86),(R Z5480 u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2238 u108 108),Z6738,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3068 u91 91),Z7663,(R Z3068 u91 91),(R Z3068 u91 91)⟩⟩,⟨⟨(R u79 Z346 79),Z4522,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u20 Z1412 20),Z5689,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2478 u40 40),(R Z6907 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z589 u44 44),Z4807,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1765,(R Z5813 u102 102),Z1765,Z1765⟩,⟨Z2684,(R (R Z7177 u82 82) u94 94),Z2684,Z2684⟩,Z3432⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4991,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R (R Z6214 u44 44) u82 82) u108 108),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R Z2884 u40 40),(R (R Z7338 u44 44) u108 108),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3661⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4006,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1168,(R (R Z5589 u91 91) u102 102),Z1168,Z1168⟩,⟨Z2342,Z6769,Z2342,Z2342⟩,⟨(R Z3118 u108 108),(R (R (R Z7726 u44 44) u94 94) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z400 u88 88),Z4548,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1494 u94 94),(R Z5721 u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2533 113),Z6974,(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3259 127)⟩,⟨⟨Z618,Z4848,Z618,Z618⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5834,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u113 Z2733 113),(R (R Z7213 u82 82) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3491⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5021 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2108,(R (R (R Z6384 u44 44) u88 88) u108 108),Z2108,Z2108⟩,⟨(R u113 Z2943 113),(R (R Z7400 u88 88) u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z976 20),Z5052,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2146,Z6607,Z2146,Z2146⟩,⟨(R Z2991 u26 26),(R Z7528 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z227 65),Z4328,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1259 u26 26),(R Z5629 u91 91),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u14 Z2364 14),(R (R (R Z6834 u44 44) u94 94) u108 108),(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R u127 Z3166 127),(R (R Z7836 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u14 Z472 14),Z4646,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1627,Z5744,Z1627,Z1627⟩,⟨(R u113 Z2572 113),(R Z7043 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u14 Z696 14),Z4886,(R u14 Z696 14),(R u14 Z696 14)⟩,⟨(R Z1920 u102 102),(R Z5962 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u86 Z2797 86),(R Z7256 u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3849,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z5458,Z1023,Z1023⟩,⟨(R Z2185 u108 108),(R (R Z6683 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3018,(R Z7561 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z302 15),(R Z4466 u91 91),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1362,Z5660,Z1362,Z1362⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6876 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3217⟩,⟨⟨(R u15 Z531 15),Z4744,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5798 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),Z7129,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3352⟩,⟨⟨(R u79 Z746 79),Z4963,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1977,(R Z6115 u88 88),Z1977,Z1977⟩,⟨(R u127 Z2849 127),(R Z7293 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),Z5487,(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2300,(R Z6748 u82 82),Z2300,Z2300⟩,⟨Z3093,(R (R Z7680 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z365,Z4534,Z365,Z365⟩,⟨(R u90 Z1433 90),Z5695,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2503 u108 108),(R Z6913 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R u63 Z3242 63)⟩,⟨⟨Z594,Z4812,Z594,Z594⟩,⟨(R Z1787 u36 36),Z5817,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2695 u84 84),(R Z7184 u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3451⟩,⟨⟨(R u15 Z766 15),Z4999,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z6274 u44 44) u108 108),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u104 Z2891 104),(R Z7350 u94 94),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3671⟩⟩,⟨⟨⟨Z172,Z4020,Z172,Z172⟩,⟨(R Z1177 u88 88),(R Z5596 u91 91),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2347,Z6776,Z2347,Z2347⟩,⟨(R Z3122 u108 108),(R (R Z7759 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u1 Z424 1),Z4552,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1499,Z5725,Z1499,Z1499⟩,⟨(R u113 Z2537 113),Z6993,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3264⟩,⟨⟨(R u15 Z634 15),Z4853,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5847,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2744 113),(R (R Z7227 u82 82) u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3510⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5025 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2115,Z6402,Z2115,Z2115⟩,⟨(R u113 Z2953 113),(R (R Z7448 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z980 20),Z5056,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2156,Z6623,Z2156,Z2156⟩,⟨(R u90 Z2998 90),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z238 65),Z4354,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1271 90),(R Z5640 u91 91),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u14 Z2368 14),Z6842,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3194,(R (R Z7845 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z489,Z4710,Z489,Z489⟩,⟨Z1631,Z5748,Z1631,Z1631⟩,⟨Z2594,(R Z7051 u82 82),Z2594,Z2594⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z728 15),Z4894,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1931,Z5995,Z1931,Z1931⟩,⟨(R u63 Z2811 63),(R Z7268 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1048 u22 22),Z5463,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2204,Z6693,Z2204,Z2204⟩,⟨(R u63 Z3025 63),(R Z7639 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4498,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1394,(R Z5673 u102 102),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6887 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R Z3226 u94 94)⟩,⟨⟨(R u79 Z551 79),Z4748,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1733 u36 36),(R Z5803 u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u20 Z2656 20),(R (R Z7147 u44 44) u108 108),(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3394⟩,⟨⟨(R u79 Z751 79),(R Z4980 u91 91),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2004 104),Z6155,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2859,(R (R Z7309 u88 88) u94 94),Z2859,Z2859⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1130,Z5493,Z1130,Z1130⟩,⟨Z2326,(R Z6754 u82 82),Z2326,Z2326⟩,⟨(R Z3097 u44 44),Z7687,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z377 u40 40),Z4539,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1447,Z5704,Z1447,Z1447⟩,⟨(R u113 Z2525 113),(R (R Z6948 u88 88) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3250 127)⟩,⟨⟨Z605,(R Z4834 u91 91),Z605,Z605⟩,⟨(R u100 Z1797 100),Z5821,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2706 49),(R (R Z7191 u82 82) u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3456⟩,⟨⟨(R u79 Z790 79),Z5004,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2083,(R (R Z6331 u44 44) u108 108),Z2083,Z2083⟩,⟨(R u104 Z2902 104),Z7360,(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3680⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4048,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u20 Z1187 20),(R Z5601 u91 91),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2351,(R Z6794 u88 88),Z2351,Z2351⟩,⟨(R u63 Z3127 63),Z7763,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4600 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u14 Z1516 14),Z5730,(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨Z2541,Z6999,Z2541,Z2541⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z659 79),Z4857,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1885,Z5853,Z1885,Z1885⟩,⟨Z2756,(R Z7235 u82 82),Z2756,Z2756⟩,Z3524⟩,⟨⟨(R u20 Z926 20),Z5029,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2128,Z6454,Z2128,Z2128⟩,⟨Z2961,(R Z7502 u88 88),Z2961,Z2961⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z967 u84 84) u91 91),Z5038,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2135,(R (R Z6550 u44 44) u108 108),Z2135,Z2135⟩,⟨Z2977,(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z200 1),(R Z4088 u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1192,(R (R Z5618 u91 91) u102 102),Z1192,Z1192⟩,⟨(R u14 Z2357 14),(R Z6802 u88 88),(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R u127 Z3152 127),(R (R Z7809 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4612 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5736,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),(R (R Z7027 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u14 Z689 14),(R Z4873 u102 102),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨Z1896,Z5864,Z1896,Z1896⟩,⟨(R Z2778 u22 22),(R (R Z7245 u82 82) u94 94),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z985 20),(R Z5440 u91 91),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2172,Z6667,Z2172,Z2172⟩,⟨Z3005,(R (R (R Z7552 u44 44) u88 88) u108 108),Z3005,Z3005⟩⟩,⟨⟨Z260,(R Z4426 u91 91),Z260,Z260⟩,⟨(R u90 Z1330 90),(R Z5650 u91 91),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2386,Z6847,Z2386,Z2386⟩,Z3200⟩,⟨⟨(R u90 Z505 90),Z4728,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1657 u88 88),(R Z5789 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2622 113),(R Z7087 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3320⟩,⟨⟨(R u15 Z735 15),Z4902,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1942,Z6015,Z1942,Z1942⟩,⟨(R u63 Z2826 63),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1058 86),(R Z5477 u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2235,Z6729,Z2235,Z2235⟩,⟨(R u127 Z3050 127),Z7648,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4518 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u20 Z1403 20),(R Z5679 u102 102),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6901 u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,(R u63 Z3233 63)⟩,⟨⟨Z586,(R Z4804 u102 102),Z586,Z586⟩,⟨(R u100 Z1752 100),(R Z5810 u102 102),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2678,(R (R Z7166 u44 44) u108 108),Z2678,Z2678⟩,Z3417⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R Z4988 u91 91),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨Z2029,(R (R Z6179 u82 82) u88 88),Z2029,Z2029⟩,⟨Z2881,(R Z7319 u88 88),Z2881,Z2881⟩,Z3645⟩⟩,⟨⟨⟨Z139,Z3990,Z139,Z139⟩,⟨Z1154,Z5507,Z1154,Z1154⟩,⟨Z2331,(R Z6762 u82 82),Z2331,Z2331⟩,⟨Z3110,(R (R (R Z7723 u44 44) u94 94) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u104 Z392 104),Z4544,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1471,(R Z5718 u102 102),Z1471,Z1471⟩,⟨(R u113 Z2530 113),(R Z6956 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z615 u108 108),(R Z4840 u102 102),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1808,Z5828,Z1808,Z1808⟩,⟨(R u113 Z2727 113),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3465⟩,⟨⟨(R Z810 u78 78),Z5009,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z2104,(R (R (R Z6381 u44 44) u88 88) u108 108),Z2104,Z2104⟩,⟨(R u49 Z2927 49),(R (R Z7389 u44 44) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3764,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z973 20),Z5047,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2143,(R (R Z6583 u44 44) u108 108),Z2143,Z2143⟩,⟨(R Z2988 u26 26),(R Z7523 u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z221 65),Z4096,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1202,(R (R Z5624 u91 91) u102 102),Z1202,Z1202⟩,⟨(R u14 Z2361 14),(R (R Z6824 u44 44) u108 108),(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R u127 Z3163 127),Z7815,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u14 Z460 14),(R Z4618 u102 102),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5741,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2568 113),Z7031,(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u14 Z693 14),Z4879,(R u14 Z693 14),(R u14 Z693 14)⟩,⟨Z1917,Z5871,Z1917,Z1917⟩,⟨Z2790,(R Z7253 u82 82),Z2790,Z2790⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3842,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z989 20),(R Z5455 u102 102),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2182,(R (R Z6679 u44 44) u108 108),Z2182,Z2182⟩,⟨(R u90 Z3010 90),(R (R (R Z7558 u44 44) u88 88) u108 108),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4440 u91 91),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),Z5655,(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R (R Z2398 u78 78) u102 102),Z6873,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,Z3211⟩,⟨⟨(R u15 Z517 15),Z4740,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5795 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),(R Z7094 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3325⟩,⟨⟨(R u79 Z743 79),(R Z4957 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1946 u40 40),(R (R Z6084 u44 44) u108 108),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u127 Z2841 127),(R Z7288 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3617⟩⟩,⟨⟨⟨Z88,Z3876,Z88,Z88⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),Z5481,(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨(R Z2240 u108 108),Z6742,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3071,(R (R Z7673 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z349,Z4524,Z349,Z349⟩,⟨Z1413,Z5690,Z1413,Z1413⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6909 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,(R u63 Z3238 63)⟩,⟨⟨(R Z590 u44 44),Z4809,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1782,(R Z5814 u102 102),Z1782,Z1782⟩,⟨(R u100 Z2685 100),(R Z7178 u82 82),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3434⟩,⟨⟨(R u15 Z763 15),(R Z4993 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2064 104),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2885 u40 40),Z7340,(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3665⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4007,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1171,(R Z5592 u91 91),Z1171,Z1171⟩,⟨Z2343,Z6771,Z2343,Z2343⟩,⟨Z3119,(R (R Z7743 u44 44) u108 108),Z3119,Z3119⟩⟩,⟨⟨Z406,Z4549,Z406,Z406⟩,⟨(R Z1495 u94 94),(R Z5722 u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2534 113),(R (R Z6977 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 (R u14 Z620 14) 15),(R Z4850 u102 102),(R u15 (R u14 Z620 14) 15),(R u15 (R u14 Z620 14) 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5840,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u113 Z2738 113),(R (R Z7214 u82 82) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3493⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5022 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2109,(R Z6386 u88 88),Z2109,Z2109⟩,⟨(R u113 Z2946 113),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z977 20),Z5053,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2153,(R (R Z6610 u44 44) u108 108),Z2153,Z2153⟩,⟨Z2992,(R Z7529 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z232 65),(R Z4334 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1260 u26 26),(R Z5630 u91 91),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2365,(R Z6836 u94 94),Z2365,Z2365⟩,⟨Z3175,Z7838,Z3175,Z3175⟩⟩,⟨⟨(R u14 Z477 14),Z4661,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1628,Z5745,Z1628,Z1628⟩,⟨(R u113 Z2573 113),(R Z7045 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u14 Z697 14),Z4888,(R u14 Z697 14),(R u14 Z697 14)⟩,⟨(R Z1922 u102 102),(R Z5974 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2800 u102 102),(R (R (R Z7260 u44 44) u82 82) u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1044 u22 22),Z5460,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2186 u108 108),(R (R Z6684 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3019 63),(R Z7562 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4470,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1363,Z5661,Z1363,Z1363⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6877 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3220⟩,⟨⟨(R u79 Z539 79),Z4745,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5799 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,(R (R Z7132 u44 44) u108 108),Z2645,Z2645⟩,Z3380⟩,⟨⟨(R u79 Z747 79),Z4964,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1999 u40 40),Z6138,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2850 127),Z7305,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5490,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2316,(R (R Z6750 u82 82) u88 88),Z2316,Z2316⟩,⟨(R Z3094 u44 44),(R (R Z7681 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z374,Z4536,Z374,Z374⟩,⟨(R u90 Z1436 90),Z5696,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2511 49),(R Z6914 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3247 63)⟩,⟨⟨Z599,(R Z4826 u91 91),Z599,Z599⟩,⟨(R Z1788 u36 36),Z5818,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,(R Z7185 u82 82),Z2700,Z2700⟩,Z3452⟩,⟨⟨(R u15 Z767 15),Z5000,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6295 u88 88),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2896,(R Z7351 u94 94),Z2896,Z2896⟩,Z3672⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4036,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1179 u88 88),(R Z5597 u91 91),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2348,Z6777,Z2348,Z2348⟩,⟨(R Z3123 u108 108),(R (R Z7760 u44 44) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4592 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u14 Z1503 14),Z5727,(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R u113 Z2538 113),(R (R Z6996 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z656 79),Z4854,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5849,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u113 Z2745 113),(R Z7228 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3517⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5026 u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2116,(R (R Z6430 u44 44) u108 108),Z2116,Z2116⟩,⟨(R u113 Z2955 113),(R (R Z7490 u88 88) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z981 20),(R Z5432 u91 91),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z2167,(R (R Z6654 u44 44) u108 108),Z2167,Z2167⟩,⟨(R u90 Z3001 90),(R Z7542 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z239 65),Z4356,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1287 u91 91),(R Z5644 u91 91),(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨Z2369,(R (R Z6843 u44 44) u108 108),Z2369,Z2369⟩,⟨Z3195,(R (R Z7846 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u90 Z495 90),Z4712,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5749,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u49 Z2597 49),(R Z7054 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3316⟩,⟨⟨(R u15 Z730 15),Z4898,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1932,Z6007,Z1932,Z1932⟩,⟨(R u63 Z2814 63),(R Z7269 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1051 86),(R Z5473 u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2211 u44 44),Z6695,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3036 63),(R Z7641 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4502,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u20 Z1399 20),(R Z5674 u102 102),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6891,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R Z3227 u94 94)⟩,⟨⟨(R u79 Z556 79),Z4749,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1734 u36 36),(R Z5804 u102 102),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u20 Z2660 20),Z7150,(R u20 Z2660 20),(R u20 Z2660 20)⟩,Z3395⟩,⟨⟨(R u79 Z752 79),(R (R Z4982 u91 91) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2006 104),Z6158,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2860,(R Z7310 u88 88),Z2860,Z2860⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1141,Z5503,Z1141,Z1141⟩,⟨Z2327,(R Z6756 u82 82),Z2327,Z2327⟩,⟨Z3099,(R (R (R Z7692 u44 44) u94 94) u108 108),Z3099,Z3099⟩⟩,⟨⟨(R Z378 u40 40),Z4540,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1452,Z5705,Z1452,Z1452⟩,⟨(R u113 Z2526 113),(R Z6949 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3251 127)⟩,⟨⟨Z608,(R Z4835 u91 91),Z608,Z608⟩,⟨(R u100 Z1798 100),Z5822,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2707 49),(R (R Z7203 u82 82) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3458⟩,⟨⟨(R u79 Z791 79),Z5005,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2084,(R Z6354 u88 88),Z2084,Z2084⟩,⟨(R Z2907 u88 88),Z7373,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3682⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4077,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u20 Z1188 20),(R Z5604 u91 91),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨(R u14 Z2352 14),(R (R Z6795 u88 88) u94 94),(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R u63 Z3128 63),Z7764,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4602 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5731,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2544 49),(R (R Z7011 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z660 79),Z4858,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1886,Z5854,Z1886,Z1886⟩,⟨Z2764,(R Z7236 u82 82),Z2764,Z2764⟩,Z3525⟩,⟨⟨Z962,Z5032,Z962,Z962⟩,⟨Z2130,(R (R Z6475 u44 44) u108 108),Z2130,Z2130⟩,⟨Z2965,(R (R (R Z7507 u44 44) u88 88) u108 108),Z2965,Z2965⟩,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3761,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z969 u91 91),Z5039,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2136,(R (R Z6551 u44 44) u108 108),Z2136,Z2136⟩,⟨Z2979,(R (R Z7518 u88 88) u94 94),Z2979,Z2979⟩⟩,⟨⟨(R u1 Z201 1),Z4093,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u20 Z1199 20),(R (R Z5621 u91 91) u102 102),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u14 Z2358 14),(R Z6803 u88 88),(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨(R u127 Z3153 127),(R (R Z7810 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4613 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5737,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),(R (R Z7028 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u14 Z690 14),(R Z4874 u102 102),(R u14 Z690 14),(R u14 Z690 14)⟩,⟨Z1897,Z5865,Z1897,Z1897⟩,⟨Z2781,(R (R Z7246 u82 82) u94 94),Z2781,Z2781⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z986 20),(R Z5441 u91 91),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2179,(R (R Z6675 u44 44) u108 108),Z2179,Z2179⟩,⟨(R u90 Z3006 90),(R Z7553 u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4428 u91 91),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z5651 u91 91),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R Z2395 u102 102),(R (R Z6858 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3201⟩,⟨⟨(R Z507 u78 78),Z4736,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1659,(R Z5790 u102 102),Z1659,Z1659⟩,⟨(R u113 Z2623 113),(R Z7089 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3322⟩,⟨⟨(R u15 Z737 15),Z4903,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1943,Z6019,Z1943,Z1943⟩,⟨(R u127 Z2834 127),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1063,(R Z5478 u102 102),Z1063,Z1063⟩,⟨(R Z2236 u108 108),(R Z6731 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3056 127),Z7649,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4519 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1404,Z5681,Z1404,Z1404⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6903 u82 82) u88 88),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z587 u44 44),Z4805,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u100 Z1753 100),(R Z5811 u102 102),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u100 Z2679 100),Z7170,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3418⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z4989 u91 91),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6186 u82 82),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R Z2882 u40 40),(R Z7321 u94 94),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3647⟩⟩,⟨⟨⟨Z141,Z3992,Z141,Z141⟩,⟨Z1155,Z5508,Z1155,Z1155⟩,⟨Z2338,(R Z6763 u82 82),Z2338,Z2338⟩,⟨Z3112,(R (R (R Z7724 u44 44) u94 94) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u104 Z394 104),Z4545,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1473,(R Z5719 u102 102),Z1473,Z1473⟩,⟨(R u113 Z2531 113),(R Z6957 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z616 u108 108),Z4845,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1817,Z5832,Z1817,Z1817⟩,⟨(R u113 Z2731 113),(R (R Z7211 u82 82) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5010,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2105,(R (R (R Z6382 u44 44) u88 88) u108 108),Z2105,Z2105⟩,⟨(R u49 Z2932 49),Z7393,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z974 20),Z5048,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2144,Z6591,Z2144,Z2144⟩,⟨(R Z2989 u26 26),(R (R (R Z7526 u44 44) u88 88) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z225 65),Z4322,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1235,(R Z5625 u91 91),Z1235,Z1235⟩,⟨Z2362,Z6826,Z2362,Z2362⟩,⟨(R u127 Z3164 127),(R (R Z7833 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u14 Z466 14),Z4628,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1606,Z5742,Z1606,Z1606⟩,⟨(R u113 Z2569 113),Z7032,(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u14 Z694 14),Z4884,(R u14 Z694 14),(R u14 Z694 14)⟩,⟨(R Z1918 u102 102),(R Z5899 u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u86 Z2792 86),(R Z7254 u82 82),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3847,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z990 20),Z5456,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z2183 u108 108),(R (R Z6680 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u90 Z3011 90),(R (R (R Z7559 u44 44) u88 88) u108 108),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4450 u91 91),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1355,Z5656,Z1355,Z1355⟩,⟨(R (R Z2399 u78 78) u102 102),(R (R Z6874 u44 44) u108 108),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,Z3214⟩,⟨⟨(R u15 Z518 15),(R Z4742 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5796 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),(R (R Z7113 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3326⟩,⟨⟨(R u79 Z744 79),Z4959,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1948 u40 40),Z6110,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2846 127),(R Z7290 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),Z5484,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨Z2241,(R (R Z6743 u44 44) u108 108),Z2241,Z2241⟩,⟨Z3086,(R (R Z7678 u44 44) u108 108),Z3086,Z3086⟩⟩,⟨⟨Z353,Z4528,Z353,Z353⟩,⟨(R u20 Z1414 20),Z5691,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u104 Z2494 104),(R Z6911 u82 82),(R u104 Z2494 104),(R u104 Z2494 104)⟩,(R u63 Z3239 63)⟩,⟨⟨(R Z591 u44 44),Z4810,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1783,(R Z5815 u102 102),Z1783,Z1783⟩,⟨(R u100 Z2687 100),(R Z7180 u82 82),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3436⟩,⟨⟨(R u15 Z764 15),Z4995,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2066 104),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2886,(R Z7345 u94 94),Z2886,Z2886⟩,Z3668⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4008,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1174,(R Z5594 u91 91),Z1174,Z1174⟩,⟨Z2344,(R (R Z6774 u44 44) u108 108),Z2344,Z2344⟩,⟨(R Z3120 u108 108),Z7745,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z414 1),Z4550,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1496 u94 94),(R Z5723 u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2535 113),Z6978,(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 (R u14 Z621 14) 15),Z4851,(R u15 (R u14 Z621 14) 15),(R u15 (R u14 Z621 14) 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5843,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2739 113),(R Z7219 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5023 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2110,(R Z6387 u88 88),Z2110,Z2110⟩,⟨(R u113 Z2947 113),(R Z7410 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z978 20),Z5054,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2154,(R (R Z6611 u44 44) u108 108),Z2154,Z2154⟩,⟨Z2994,(R Z7530 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z233 65),(R Z4336 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1267 90),(R Z5635 u91 91),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u14 Z2366 14),(R Z6837 u94 94),(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3177,(R (R Z7843 u44 44) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R Z483 u26 26),Z4663,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1629,Z5746,Z1629,Z1629⟩,⟨(R u113 Z2575 113),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u15 Z726 15),Z4890,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1929,(R Z5975 u88 88),Z1929,Z1929⟩,⟨Z2806,(R Z7266 u82 82),Z2806,Z2806⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1045 u22 22),Z5461,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2188 u108 108),(R (R Z6686 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3023 63),(R Z7564 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4472,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1364,Z5662,Z1364,Z1364⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6878,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3224⟩,⟨⟨(R u79 Z543 79),Z4746,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5800 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,Z7134,Z2647,Z2647⟩,Z3392⟩,⟨⟨(R u79 Z748 79),Z4965,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2001 u40 40),Z6139,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2852 127),(R Z7307 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3883,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),Z5491,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨Z2318,(R Z6752 u82 82),Z2318,Z2318⟩,⟨(R Z3095 u44 44),Z7683,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z375 u40 40),Z4537,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1439,Z5702,Z1439,Z1439⟩,⟨(R u49 Z2518 49),Z6929,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3248 127)⟩,⟨⟨Z602,(R Z4827 u91 91),Z602,Z602⟩,⟨(R Z1789 u36 36),Z5819,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2701 49),(R Z7186 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3454⟩,⟨⟨(R u15 Z768 15),Z5001,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2076 104),Z6327,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 Z2897 104),Z7358,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3675⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4040,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1180 u88 88),(R (R Z5599 u91 91) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2349,(R Z6779 u88 88),Z2349,Z2349⟩,⟨Z3124,(R (R Z7761 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z434 65),(R Z4594 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1504,Z5728,Z1504,Z1504⟩,⟨(R u113 Z2539 113),Z6997,(R u113 Z2539 113),(R u113 Z2539 113)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z657 79),Z4855,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1871,Z5850,Z1871,Z1871⟩,⟨Z2750,(R Z7230 u82 82),Z2750,Z2750⟩,Z3521⟩,⟨⟨Z917,(R Z5027 u102 102),Z917,Z917⟩,⟨Z2121,(R (R Z6431 u44 44) u108 108),Z2121,Z2121⟩,⟨(R u113 Z2956 113),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3826,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z982 20),(R (R Z5434 u91 91) u102 102),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2168,(R (R Z6655 u44 44) u108 108),Z2168,Z2168⟩,⟨Z3002,(R Z7543 u88 88),Z3002,Z3002⟩⟩,⟨⟨Z247,Z4358,Z247,Z247⟩,⟨(R u90 Z1317 90),(R Z5647 u91 91),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2375,Z6844,Z2375,Z2375⟩,⟨Z3196,(R (R Z7848 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u90 Z499 90),Z4718,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5750,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2606 49),Z7066,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3317⟩,⟨⟨(R u15 Z731 15),Z4899,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1933,(R (R Z6010 u44 44) u108 108),Z1933,Z1933⟩,⟨(R u63 Z2815 63),(R Z7270 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1052 86),(R Z5474 u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2212 u44 44),Z6703,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3037 63),(R Z7642 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4504,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1400,(R Z5676 u102 102),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6893,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R Z3228 u94 94)⟩,⟨⟨(R Z562 u91 91),Z4750,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R Z1735 u36 36),(R Z5806 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u20 Z2662 20),(R (R Z7158 u44 44) u108 108),(R u20 Z2662 20),(R u20 Z2662 20)⟩,Z3397⟩,⟨⟨(R u79 Z754 79),(R Z4983 u91 91),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2007 104),Z6162,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2866,(R (R (R Z7315 u44 44) u88 88) u108 108),Z2866,Z2866⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3930,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1142,Z5504,Z1142,Z1142⟩,⟨Z2328,(R (R (R Z6759 u44 44) u82 82) u108 108),Z2328,Z2328⟩,⟨Z3101,(R Z7694 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R Z379 u40 40),Z4541,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1464,Z5706,Z1464,Z1464⟩,⟨(R u113 Z2527 113),(R Z6951 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3252 127)⟩,⟨⟨Z612,(R Z4836 u91 91),Z612,Z612⟩,⟨(R u100 Z1799 100),Z5824,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2712 49),(R (R (R Z7204 u82 82) u88 88) u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3460⟩,⟨⟨(R u79 Z792 79),Z5006,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2086,(R (R Z6358 u88 88) u94 94),Z2086,Z2086⟩,⟨Z2912,Z7374,Z2912,Z2912⟩,Z3684⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4079,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z1189 20),(R Z5605 u91 91),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2353,(R Z6796 u88 88),Z2353,Z2353⟩,⟨(R u63 Z3136 63),Z7768,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4606 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1553,Z5733,Z1553,Z1553⟩,⟨(R u49 Z2545 49),Z7012,(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u63 Z3270 63)⟩,⟨⟨(R Z669 u78 78),(R Z4869 u102 102),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1892,Z5857,Z1892,Z1892⟩,⟨Z2765,(R (R Z7238 u82 82) u94 94),Z2765,Z2765⟩,Z3536⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z5034,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2131,Z6490,Z2131,Z2131⟩,⟨Z2966,(R Z7508 u88 88),Z2966,Z2966⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z971 20),Z5040,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2141,(R (R Z6552 u44 44) u108 108),Z2141,Z2141⟩,⟨Z2986,(R (R Z7519 u88 88) u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z207 1),Z4094,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u20 Z1200 20),(R (R Z5622 u91 91) u102 102),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2359,(R Z6804 u88 88),Z2359,Z2359⟩,⟨(R u127 Z3154 127),(R (R Z7811 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z455,(R Z4615 u102 102),Z455,Z455⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5739,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2550 49),(R (R Z7029 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u14 Z691 14),(R Z4875 u102 102),(R u14 Z691 14),(R u14 Z691 14)⟩,⟨Z1911,Z5869,Z1911,Z1911⟩,⟨(R u86 Z2783 86),(R Z7249 u82 82),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z987 20),(R Z5445 u102 102),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z2180,(R (R Z6676 u44 44) u108 108),Z2180,Z2180⟩,⟨(R u90 Z3007 90),(R Z7556 u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u14 Z265 14),(R (R Z4434 u91 91) u102 102),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z5652 u91 91),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R (R Z2396 u78 78) u102 102),Z6861,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,Z3208⟩,⟨⟨Z512,(R Z4738 u91 91),Z512,Z512⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5791 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2624 113),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3323⟩,⟨⟨(R u15 Z741 15),(R Z4953 u91 91),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1944,(R (R Z6082 u44 44) u108 108),Z1944,Z1944⟩,⟨(R u127 Z2837 127),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1075,(R Z5479 u102 102),Z1075,Z1075⟩,⟨(R Z2237 u108 108),(R Z6734 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3061 127),(R (R Z7662 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4520 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u20 Z1411 20),Z5683,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R Z2477 u44 44),(R Z6904 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u63 Z3235 63)⟩,⟨⟨(R Z588 u44 44),Z4806,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1763 u102 102),(R Z5812 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u100 Z2681 100),(R (R Z7174 u82 82) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3420⟩,⟨⟨(R u15 (R u14 Z761 14) 15),(R Z4990 u91 91),(R u15 (R u14 Z761 14) 15),(R u15 (R u14 Z761 14) 15)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6203 u82 82),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R Z2883 u40 40),Z7330,(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3649⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z4000 u91 91),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1167,(R Z5587 u91 91),Z1167,Z1167⟩,⟨Z2339,(R Z6768 u94 94),Z2339,Z2339⟩,⟨Z3115,(R (R (R Z7725 u44 44) u94 94) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u104 Z397 104),Z4547,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1491,(R Z5720 u102 102),Z1491,Z1491⟩,⟨(R u113 Z2532 113),Z6972,(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z617 u108 108),Z4847,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5833,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u113 Z2732 113),(R (R Z7212 u82 82) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5011,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2107,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2107,Z2107⟩,⟨(R u113 Z2940 113),Z7395,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z975 20),Z5051,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z2145,Z6595,Z2145,Z2145⟩,⟨(R Z2990 u26 26),(R Z7527 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z226 65),Z4326,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1248,(R Z5628 u91 91),Z1248,Z1248⟩,⟨(R u14 Z2363 14),(R Z6829 u94 94),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R u127 Z3165 127),(R (R Z7835 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u14 Z470 14),Z4634,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1617,Z5743,Z1617,Z1617⟩,⟨(R u113 Z2570 113),(R (R Z7039 u82 82) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u14 Z695 14),Z4885,(R u14 Z695 14),(R u14 Z695 14)⟩,⟨(R Z1919 u102 102),Z5959,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u86 Z2794 86),(R Z7255 u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3848,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z992 20),Z5457,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z2184 u108 108),(R (R Z6682 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3012,(R (R (R Z7560 u44 44) u88 88) u108 108),Z3012,Z3012⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4458 u91 91),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1356,Z5659,Z1356,Z1356⟩,⟨(R (R Z2400 u78 78) u102 102),(R (R Z6875 u44 44) u108 108),(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,Z3215⟩,⟨⟨(R u15 Z519 15),Z4743,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5797 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),(R (R (R Z7123 u44 44) u94 94) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3327⟩,⟨⟨(R u79 Z745 79),Z4962,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1950 u40 40),(R Z6114 u88 88),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z2847 127),(R Z7292 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z5486,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2295,Z6747,Z2295,Z2295⟩,⟨(R Z3092 u44 44),(R (R Z7679 u44 44) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z354,Z4532,Z354,Z354⟩,⟨(R u90 Z1432 90),Z5692,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u104 Z2495 104),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,(R u63 Z3241 63)⟩,⟨⟨Z593,Z4811,Z593,Z593⟩,⟨(R Z1786 u36 36),(R Z5816 u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2690 100),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3437⟩,⟨⟨(R u15 Z765 15),Z4998,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6218 u82 82),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u104 Z2888 104),(R Z7349 u94 94),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3670⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4016 u102 102),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1176 u88 88),(R Z5595 u91 91),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2345,Z6775,Z2345,Z2345⟩,⟨(R Z3121 u108 108),(R (R Z7754 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u1 Z415 1),Z4551,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1497 u94 94),(R Z5724 u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2536 113),(R (R (R Z6987 u44 44) u94 94) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 (R u14 Z622 14) 15),Z4852,(R u15 (R u14 Z622 14) 15),(R u15 (R u14 Z622 14) 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5844,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2743 113),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5024 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2112,(R Z6398 u88 88),Z2112,Z2112⟩,⟨(R u113 Z2952 113),(R Z7412 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z979 20),Z5055,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2155,(R (R Z6612 u44 44) u108 108),Z2155,Z2155⟩,⟨(R u90 Z2995 90),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z237 65),Z4350,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1268 90),(R Z5636 u91 91),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u14 Z2367 14),Z6840,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨Z3182,(R (R Z7844 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u90 Z488 90),Z4706,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1630,Z5747,Z1630,Z1630⟩,⟨(R Z2593 u82 82),(R Z7049 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z727 15),Z4891,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1930,Z5982,Z1930,Z1930⟩,⟨(R u63 Z2808 63),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1046 u22 22),Z5462,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2189,(R (R Z6687 u44 44) u108 108),Z2189,Z2189⟩,⟨(R u63 Z3024 63),(R (R (R Z7638 u44 44) u94 94) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4478 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1366,(R Z5672 u102 102),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6881,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R Z3225 u94 94)⟩,⟨⟨(R u79 Z545 79),Z4747,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1712,(R Z5801 u102 102),Z1712,Z1712⟩,⟨(R u20 Z2654 20),Z7135,(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3393⟩,⟨⟨(R u79 Z749 79),(R Z4979 u91 91),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2002 u40 40),(R (R Z6151 u44 44) u108 108),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2855,(R Z7308 u88 88),Z2855,Z2855⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3884,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1129,Z5492,Z1129,Z1129⟩,⟨Z2319,(R (R Z6753 u82 82) u94 94),Z2319,Z2319⟩,⟨(R Z3096 u44 44),Z7684,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z376 u40 40),Z4538,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R (R Z1445 u84 84) u91 91),Z5703,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u49 Z2524 49),(R Z6947 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3249 127)⟩,⟨⟨Z603,(R (R Z4829 u91 91) u102 102),Z603,Z603⟩,⟨(R u100 Z1796 100),Z5820,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2705 49),(R (R Z7188 u82 82) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3455⟩,⟨⟨(R u79 Z789 79),(R Z5003 u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z6330 u44 44) u108 108),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 Z2899 104),Z7359,(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3677⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4044,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1181,(R Z5600 u91 91),Z1181,Z1181⟩,⟨Z2350,Z6783,Z2350,Z2350⟩,⟨(R u63 Z3126 63),(R (R Z7762 u44 44) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4596 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u14 Z1510 14),Z5729,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u113 Z2540 113),Z6998,(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z658 79),Z4856,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1873,Z5851,Z1873,Z1873⟩,⟨Z2753,(R (R (R Z7233 u44 44) u82 82) u108 108),Z2753,Z2753⟩,Z3522⟩,⟨⟨(R u20 Z922 20),(R Z5028 u102 102),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2122,(R Z6451 u94 94),Z2122,Z2122⟩,⟨(R u113 Z2958 113),(R (R Z7501 u88 88) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3827,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z983 20),(R Z5436 u91 91),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2169,Z6659,Z2169,Z2169⟩,⟨Z3003,(R Z7544 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u14 Z256 14),Z4360,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u90 Z1318 90),(R Z5648 u91 91),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2377,Z6845,Z2377,Z2377⟩,⟨Z3197,Z7849,Z3197,Z3197⟩⟩,⟨⟨Z500,Z4722,Z500,Z500⟩,⟨(R Z1655 u94 94),Z5751,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2610 49),(R (R Z7084 u88 88) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3318⟩,⟨⟨(R u15 Z732 15),Z4900,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1934,(R (R Z6011 u44 44) u108 108),Z1934,Z1934⟩,⟨(R u63 Z2820 63),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1053 86),(R Z5475 u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2214 u44 44),Z6721,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3045 127),Z7644,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4510,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1401,(R Z5677 u102 102),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6896 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R Z3229 u94 94)⟩,⟨⟨Z565,(R Z4800 u91 91),Z565,Z565⟩,⟨(R Z1736 u36 36),(R Z5807 u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u20 Z2665 20),(R (R Z7163 u44 44) u108 108),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3399⟩,⟨⟨(R u79 Z757 79),(R Z4984 u91 91),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2009 104),Z6163,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2872,(R Z7316 u88 88),Z2872,Z2872⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3938 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1151,Z5505,Z1151,Z1151⟩,⟨Z2329,(R Z6760 u82 82),Z2329,Z2329⟩,⟨Z3106,(R (R (R Z7707 u44 44) u94 94) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u104 Z383 104),Z4542,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1465,Z5707,Z1465,Z1465⟩,⟨(R u113 Z2528 113),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z613 u108 108),(R Z4837 u91 91),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u100 Z1800 100),Z5825,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2713 49),(R (R Z7205 u82 82) u88 88),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3463⟩,⟨⟨(R u79 Z793 79),Z5007,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2095,(R Z6371 u88 88),Z2095,Z2095⟩,⟨(R u49 Z2920 49),Z7375,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4080,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1190,(R Z5606 u91 91),Z1190,Z1190⟩,⟨(R u14 Z2355 14),(R Z6798 u88 88),(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R u63 Z3140 63),(R (R Z7803 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4608 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5734,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),Z7014,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u14 Z679 14),(R Z4870 u102 102),(R u14 Z679 14),(R u14 Z679 14)⟩,⟨Z1893,Z5862,Z1893,Z1893⟩,⟨Z2767,(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),Z2767,Z2767⟩,Z3539⟩,⟨⟨(R (R Z965 u84 84) u91 91),Z5035,(R (R Z965 u84 84) u91 91),(R (R Z965 u84 84) u91 91)⟩,⟨Z2133,(R (R (R Z6514 u44 44) u94 94) u108 108),Z2133,Z2133⟩,⟨Z2968,(R Z7509 u88 88),Z2968,Z2968⟩,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26425 ok26425)
