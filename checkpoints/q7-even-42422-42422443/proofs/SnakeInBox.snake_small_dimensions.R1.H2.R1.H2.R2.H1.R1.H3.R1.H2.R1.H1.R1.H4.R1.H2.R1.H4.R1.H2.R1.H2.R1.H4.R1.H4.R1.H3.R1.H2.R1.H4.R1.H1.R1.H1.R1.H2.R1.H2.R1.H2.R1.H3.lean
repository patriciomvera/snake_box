import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s22519 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117658683621416) (lf 57349) (lf 57349)) (node (lf 1826967) (lf 117661569302606) (lf 1826967) (lf 1826967)) (node (lf 59929625468941) (lf 747674509326467084) (lf 59929625468941) (lf 59929625468941)) (lf 16712130803)) (node (node (lf 900803497552822404) (lf 9298059812248247402512) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1974447) (lf 9150593976835685220424) (lf 1974447) (lf 1974447)) (node (lf 2007261) (lf 828753598149492774) (lf 2007261) (lf 2007261)) (lf 2105583)) (node (node (lf 720655664502898824) (lf 7896134288639582126104) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1107986125593821334) (lf 1004400583371014164) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709890863261) (lf 103361341423676) (lf 123709890863261) (lf 123709890863261)) (lf 3490079)) (node (node (lf 6789122479188201341064) (lf 16643981352) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 140750106329248) (lf 1099000918181838922) (lf 140750106329248) (lf 140750106329248)) (lf 16846250187) (lf 3293529))) (node (node (node (lf 1335443) (lf 927853684363739212) (lf 1335443) (lf 1335443)) (node (lf 1319057) (lf 136355548954736) (lf 1319057) (lf 1319057)) (node (lf 1071978770998018190) (lf 990868890010124300) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 17249018101)) (node (node (lf 13624500363) (lf 9150593946049359642640) (lf 13624500363) (lf 13624500363)) (node (lf 8929061900174174208146) (lf 9150593979034708475980) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510272537) (lf 1098969576328790054) (lf 6510272537) (lf 6510272537)) (lf 17249050865)) (node (node (lf 1220629) (lf 95667980976156) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 122606687223846) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 1098989367538090058) (lf 1843297) (lf 1843297)) (lf 3522863)) (node (node (lf 14698111123) (lf 1008919572671741992) (lf 14698111123) (lf 14698111123)) (node (lf 113812943986823) (lf 1098999263142862940) (lf 113812943986823) (lf 113812943986823)) (lf 16175194287) (lf 3490145))) (node (node (node (lf 4764803079) (lf 8855121781696298680336) (lf 4764803079) (lf 4764803079)) (node (lf 1035927981531652258) (lf 8265069185507607035956) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 53331750395921) (lf 828743700665794580) (lf 53331750395921) (lf 53331750395921)) (lf 16846119099)) (node (node (lf 918813498284261508) (lf 100065759117336) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7852171285) (lf 9298167937122211463254) (lf 7852171285) (lf 7852171285)) (node (lf 138003542139083) (lf 8117396152626348228658) (lf 138003542139083) (lf 138003542139083)) (lf 3318163)) (node (node (lf 99516339626117) (lf 9297969746852769595420) (lf 99516339626117) (lf 99516339626117)) (node (lf 138001394393243) (lf 990889780932476978) (lf 138001394393243) (lf 138001394393243)) (lf 1990819) (lf 3162439)) (node (node (lf 86322065875085) (lf 112162266251316) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490512009) (lf 747672312182259720) (lf 13490512009) (lf 13490512009)) (lf 7852679251) (lf 3539313))) (node (node (node (lf 40134926082057) (lf 117657408552976) (lf 40134926082057) (lf 40134926082057)) (node (lf 837765199679471754) (lf 8855355999663247949896) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12470512453668770955282) (lf 9002920916466635718676) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 141304224719069)) (node (node (lf 13892706439) (lf 8855247886883911794712) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 74773166686216) (lf 1499191) (lf 1499191)) (node (lf 68725987057741) (lf 8117414170323392626744) (lf 68725987057741) (lf 68725987057741)) (lf 3424531)) (node (node (lf 14429642887) (lf 8265123215508996046876) (lf 14429642887) (lf 14429642887)) (node (lf 12685107357) (lf 1099000917242314812) (lf 12685107357) (lf 12685107357)) (lf 15503777959) (lf 3178833)) (node (node (lf 8117414155484147122316) (lf 131953878499386) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 129207314768011) (lf 74774039101448) (lf 129207314768011) (lf 129207314768011)) (lf 13724918087124272316468) (lf 3359103)))) (node (node (node (node (lf 155655) (lf 12215148598) (lf 155655) (lf 155655)) (node (lf 2214830097) (lf 136353267253326) (lf 2214830097) (lf 2214830097)) (node (lf 14832738445) (lf 9002812825677532119052) (lf 14832738445) (lf 14832738445)) (lf 16577880279)) (node (node (lf 2885787659) (lf 8855355968876922372112) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 8043708269816829296716) (lf 1466419) (lf 1466419)) (node (lf 134155184259220) (lf 8117414160427787976742) (lf 134155184259220) (lf 134155184259220)) (lf 2056415)) (node (node (lf 5570453523) (lf 8043744270026546003992) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136309) (lf 81370236452884) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353181) (lf 1098981670956924988) (lf 16980353181) (lf 16980353181)) (lf 3260709)) (node (node (lf 828750302635278472) (lf 918833285130780712) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1679561) (lf 122610311200848) (lf 1679561) (lf 1679561)) (lf 68727060930637) (lf 3473755))) (node (node (node (lf 73733) (lf 1080977171206242382) (lf 73733) (lf 73733)) (node (lf 1400995) (lf 8265042160611307880494) (lf 1400995) (lf 1400995)) (node (lf 62127843434573) (lf 6789149498030877360148) (lf 62127843434573) (lf 62127843434573)) (lf 2056315)) (node (node (lf 9887797112474236461066) (lf 7526974227183351070744) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 4094074931) (lf 8855401038958056620110) (lf 4094074931) (lf 4094074931)) (node (lf 8120967241) (lf 9002812842170206535722) (lf 8120967241) (lf 8120967241)) (lf 17249018081)) (node (node (lf 10182836931263069331474) (lf 109961632350236) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 136901614280857) (lf 1098969576328912934) (lf 136901614280857) (lf 136901614280857)) (node (lf 123709958095008) (lf 1098989367538319434) (lf 123709958095008) (lf 123709958095008)) (lf 3424565)) (node (node (lf 8043618171440365453450) (lf 1080987063388209192) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035945575865450695) (lf 5460866824533992112136) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 16040911023) (lf 3342691))) (node (node (node (lf 11208302727) (lf 7600761199080276983824) (lf 11208302727) (lf 11208302727)) (node (lf 3825541159) (lf 8855401024664405458996) (lf 3825541159) (lf 3825541159)) (node (lf 62127843385361) (lf 846758099175309332) (lf 62127843385361) (lf 62127843385361)) (lf 70926889558125)) (node (node (lf 1140973579) (lf 113259898847256) (lf 1140973579) (lf 1140973579)) (node (lf 134702591025331) (lf 9298167939321234718810) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029675210) (lf 9002857882564526833714) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260681)) (node (node (lf 1237015) (lf 9298059818845317169180) (lf 1237015) (lf 1237015)) (node (lf 138001260044443) (lf 1099000916571226162) (lf 138001260044443) (lf 138001260044443)) (lf 958565) (lf 3293511)) (node (node (lf 121506572230797) (lf 123157382692916) (lf 121506572230797) (lf 121506572230797)) (node (lf 99740291233317385855918146) (lf 9002812823478508863496) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 16846332147) (lf 3309941))) (node (node (node (lf 79791760605869319544422404) (lf 138548129792016) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8633913991695749628042) (lf 8855365006862502707272) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14430134419) (lf 1098959680724140052) (lf 14430134419) (lf 14430134419)) (lf 9445872513900345000124)) (node (node (lf 44531361882121) (lf 7600959361861928157208) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407855638) (lf 1004423672310235144) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839492374438441861196) (lf 9002920936257845018680) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 3293461)) (node (node (lf 31337759285257) (lf 9298167905236374257692) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091061) (lf 945864779774967878) (lf 16980091061) (lf 16980091061)) (lf 16712081609) (lf 3293521)) (node (node (lf 221207) (lf 119860189937736) (lf 221207) (lf 221207)) (node (lf 1053962173263995018) (lf 1098953083654602760) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 136905641320629) (lf 10939924496)))) (node (node (node (node (lf 1138821) (lf 13825761358) (lf 1138821) (lf 1138821)) (node (lf 6509830161) (lf 136353804124246) (lf 6509830161) (lf 6509830161)) (node (lf 100949364644900102929465358) (lf 7453376395475658784780) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9150697582724241866934)) (node (node (lf 9597722763) (lf 8855364976076177129488) (lf 9597722763) (lf 9597722763)) (node (lf 11289920815357093109778) (lf 8265105227498765598796) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 135804116066455) (lf 891803992932794406) (lf 135804116066455) (lf 135804116066455)) (lf 2105473)) (node (node (lf 12013707411) (lf 9298122867041077215256) (lf 12013707411) (lf 12013707411)) (node (lf 31339638497305) (lf 1004423673115541524) (lf 31339638497305) (lf 31339638497305)) (node (lf 794719) (lf 990900775847329862) (lf 794719) (lf 794719)) (lf 3457321)) (node (node (lf 6107144219) (lf 927851479636181032) (lf 6107144219) (lf 6107144219)) (node (lf 1630279) (lf 134155384815696) (lf 1630279) (lf 1630279)) (lf 1957999) (lf 3277149))) (node (node (node (lf 9463472261) (lf 1080987066810892384) (lf 9463472261) (lf 9463472261)) (node (lf 1315106070263562244) (lf 8043681235024925491252) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 44535523123217) (lf 6936741465019331723284) (lf 44535523123217) (lf 44535523123217)) (lf 16980599027)) (node (node (lf 112709673787531) (lf 10200875032) (lf 112709673787531) (lf 112709673787531)) (node (lf 7852171315) (lf 9150593980134220103758) (lf 7852171315) (lf 7852171315)) (node (lf 1549304248956272712) (lf 7748542331546732412970) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 2105569)) (node (node (lf 99516071190675) (lf 119857237147676) (lf 99516071190675) (lf 99516071190675)) (node (lf 33539064487979) (lf 122606955659306) (lf 33539064487979) (lf 33539064487979)) (node (lf 942181) (lf 120953527566416) (lf 942181) (lf 942181)) (lf 3506487)) (node (node (lf 51129237020685) (lf 117659421818926) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035945575865442438) (lf 6936642379230459625480) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1657395039200723052) (lf 3309933))) (node (node (node (lf 11208417415) (lf 900799095143464976) (lf 11208417415) (lf 11208417415)) (node (lf 1333096278779019272) (lf 8855446060660679245876) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 101553901283135817486237712) (lf 9002857866071852417044) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 68726792364093)) (node (node (lf 5301985295) (lf 131951596797976) (lf 5301985295) (lf 5301985295)) (node (lf 134702859493557) (lf 122610311200831) (lf 134702859493557) (lf 134702859493557)) (node (lf 9224371956382669815962) (lf 945853783786258482) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3195149)) (node (node (lf 5838921751) (lf 8265060165114212745244) (lf 5838921751) (lf 5838921751)) (node (lf 1126003273486385306) (lf 1004423675531460664) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 1958119) (lf 3244363)) (node (node (lf 103914386137229) (lf 109963377180726) (lf 103914386137229) (lf 103914386137229)) (node (lf 99740291233317385788735498) (lf 9002839845076273135624) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16577880243) (lf 3424633))) (node (node (node (lf 110510650499207) (lf 8855247882485865283600) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745452199) (lf 8855401035659521736776) (lf 11745452199) (lf 11745452199)) (node (lf 133605361377491) (lf 6789203551122010554406) (lf 133605361377491) (lf 133605361377491)) (lf 1056891)) (node (node (lf 10035389081661512728584) (lf 9150485864056349065240) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 135802102669491) (lf 1004403881369075724) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832853197) (lf 1098979471933440056) (lf 14832853197) (lf 14832853197)) (lf 3391773)) (node (node (lf 84626873552489231146975240) (lf 12482723880) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 516151) (lf 1098987168514957382) (lf 516151) (lf 516151)) (lf 16644882632) (lf 3227987)) (node (node (lf 1319067) (lf 138551887888456) (lf 1319067) (lf 1319067)) (node (lf 59928820162635) (lf 666609716033650700) (lf 59928820162635) (lf 59928820162635)) (lf 139104933028021) (lf 963859940656201752)))) (node (node (node (node (lf 1204359) (lf 16107462768) (lf 1204359) (lf 1204359)) (node (lf 15100813469) (lf 138553095848026) (lf 15100813469) (lf 15100813469)) (node (lf 131405532717199) (lf 9002902897670079692812) (lf 131405532717199) (lf 131405532717199)) (lf 13872528070710259515448)) (node (node (lf 11476787339) (lf 8855401004873196158992) (lf 11476787339) (lf 11476787339)) (node (lf 133602810945683) (lf 8855419052257054507084) (lf 133602810945683) (lf 133602810945683)) (node (lf 1108007568553853078) (lf 9002920926362240368678) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8658034801)) (node (node (lf 12013756563) (lf 9150593950447406153752) (lf 12013756563) (lf 12013756563)) (node (lf 12416639157) (lf 1004400584578973734) (lf 12416639157) (lf 12416639157)) (node (lf 1843423) (lf 9003002008747719229510) (lf 1843423) (lf 1843423)) (lf 3309867)) (node (node (lf 10537361547) (lf 1117002666804314152) (lf 10537361547) (lf 10537361547)) (node (lf 98531217785703672605851654) (lf 122609640243282) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7449731119) (lf 3375457))) (node (node (node (lf 1155205) (lf 6715299469142098378768) (lf 1155205) (lf 1155205)) (node (lf 10847144907794660253702) (lf 8043699249423435006004) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 53331750395977) (lf 7305712375291212873748) (lf 53331750395977) (lf 53331750395977)) (lf 16846315739)) (node (node (lf 112710479126669) (lf 1008889885857480728) (lf 112710479126669) (lf 112710479126669)) (node (lf 7852204085) (lf 9150566962934502342742) (lf 7852204085) (lf 7852204085)) (node (lf 51133398212635) (lf 1098971775352045610) (lf 51133398212635) (lf 51133398212635)) (lf 3219847)) (node (node (lf 99516339658901) (lf 138548935098396) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916399648923) (lf 1004413779524010034) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990887) (lf 1098999263142969436) (lf 1990887) (lf 1990887)) (lf 3440955)) (node (node (lf 85837127663781805736280084) (lf 138550143057966) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4899528713) (lf 6567788562548890320904) (lf 4899528713) (lf 4899528713)) (lf 1657395039200706640) (lf 3408241))) (node (node (node (lf 1122313) (lf 98965710602256) (lf 1122313) (lf 1122313)) (node (lf 1342130966965346314) (lf 8265105215404137693238) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 63227757748243) (lf 9002902902068126203924) (lf 63227757748243) (lf 63227757748243)) (lf 114852565098911132447113276)) (node (node (lf 13892722831) (lf 7600869289869380583448) (lf 13892722831) (lf 13892722831)) (node (lf 1098981675520925874) (lf 1004403881100640264) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 53332555816989) (lf 9002956961756329164850) (lf 53332555816989) (lf 53332555816989)) (lf 3375377)) (node (node (lf 14429659287) (lf 8855364982673246896156) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860085) (lf 103360469008444) (lf 68723570860085) (lf 68723570860085)) (lf 16040911047) (lf 3359055)) (node (node (lf 6936696433977169445004) (lf 136351656640566) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 129207314784459) (lf 909801896888844296) (lf 129207314784459) (lf 129207314784459)) (lf 9224480056519836713138) (lf 3375485))) (node (node (node (lf 110511187435657) (lf 7896107262643771342864) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040452263) (lf 8855419050058031251528) (lf 16040452263) (lf 16040452263)) (node (lf 14832787605) (lf 9002812839971183280166) (lf 14832787605) (lf 14832787605)) (lf 974959)) (node (node (lf 88520417976457) (lf 8265060162915189489688) (lf 88520417976457) (lf 88520417976457)) (node (lf 828762948696850582) (lf 1004418175020449804) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101305037) (lf 1098979471933669432) (lf 15101305037) (lf 15101305037)) (lf 3522845)) (node (node (lf 88520954912905) (lf 14362001448) (lf 88520954912905) (lf 88520954912905)) (node (lf 1548449) (lf 1004418179181199434) (lf 1548449) (lf 1548449)) (lf 7315742763) (lf 3178841)) (node (node (lf 1269911) (lf 123158993305676) (lf 1269911) (lf 1269911)) (node (lf 59928551710733) (lf 6789149493632830849036) (lf 59928551710733) (lf 59928551710733)) (lf 2023543) (lf 1335336))))) (node (node (node (node (node (lf 90117) (lf 123156241842216) (lf 90117) (lf 90117)) (node (lf 1826959) (lf 119860592590926) (lf 1826959) (lf 1826959)) (node (lf 100344827939109294114947084) (lf 7748380185467472363532) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16712130791)) (node (node (lf 900803498022609030) (lf 7600977371862391160848) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16174669969) (lf 9298167929425630068808) (lf 16174669969) (lf 16174669969)) (node (lf 1810581) (lf 9002839861568947552294) (lf 1810581) (lf 1810581)) (lf 2105567)) (node (node (lf 1204243) (lf 8265069170114444247064) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 1004403881905946644) (lf 1515577) (lf 1515577)) (node (lf 139103322218653) (lf 1098981670956695612) (lf 139103322218653) (lf 139103322218653)) (lf 3178789)) (node (node (lf 720660063086346376) (lf 16912449576) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 581699) (lf 115455096930384) (lf 581699) (lf 581699)) (lf 16846250155) (lf 3359067))) (node (node (node (lf 729663413244969092) (lf 1008918477656555596) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 15100813457) (lf 138554572243056) (lf 15100813457) (lf 15100813457)) (node (lf 8781650092016033906830) (lf 76973062357004) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16712114361)) (node (node (lf 1155085) (lf 9298167898639304491024) (lf 1155085) (lf 1155085)) (node (lf 8929061901273685835922) (lf 9298167931624653324364) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120885321) (lf 9003001991155533185062) (lf 8120885321) (lf 8120885321)) (lf 17249050849)) (node (node (lf 15944596496403) (lf 98966515908636) (lf 15944596496403) (lf 15944596496403)) (node (lf 136901614297241) (lf 1004418176765280294) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510321745) (lf 945866979670638666) (lf 6510321745) (lf 6510321745)) (lf 3162419)) (node (node (lf 12550627467) (lf 1080977167783411752) (lf 12550627467) (lf 12550627467)) (node (lf 127008023060679) (lf 1099000919389798492) (lf 127008023060679) (lf 127008023060679)) (lf 16040943823) (lf 3514795))) (node (node (node (lf 4765048839) (lf 9150269686876188377104) (lf 4765048839) (lf 4765048839)) (node (lf 1035923583015338118) (lf 8855364995867386429492) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843418129) (lf 9002839851673342902292) (lf 62127843418129) (lf 62127843418129)) (lf 9298289549712696230074)) (node (node (lf 918820095555379338) (lf 102264782405656) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 93091568025198314593337364) (lf 9150666042126304673878) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138003407855819) (lf 9002839868166017318962) (lf 138003407855819) (lf 138003407855819)) (lf 3326211)) (node (node (lf 10537312389) (lf 7600959364060951412764) (lf 10537312389) (lf 10537312389)) (node (lf 102816351084699) (lf 1004423675128807474) (lf 102816351084699) (lf 102816351084699)) (lf 133056612319394) (lf 3211591)) (node (node (lf 103914386186389) (lf 113261777895476) (lf 103914386186389) (lf 103914386186389)) (node (lf 1646729) (lf 765686708812726280) (lf 1646729) (lf 1646729)) (lf 7852679219) (lf 3178869))) (node (node (node (lf 79790579942186610048679940) (lf 123154966773776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053944579064422562) (lf 7896134315027861192776) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102158438020456222074355730) (lf 945837291111841812) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 141304224719037)) (node (node (lf 13892968591) (lf 9297969744653746339864) (lf 13892968591) (lf 13892968591)) (node (lf 30239992635415) (lf 122604673957896) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555702301) (lf 846777892263657528) (lf 53332555702301) (lf 53332555702301)) (lf 3178773)) (node (node (lf 14429905047) (lf 9150566931048665137180) (lf 14429905047) (lf 14429905047)) (node (lf 16980091067) (lf 1004413780866187334) (lf 16980091067) (lf 16980091067)) (lf 16712081639) (lf 3211601)) (node (node (lf 8117414157133615890572) (lf 112163608428616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1053962173398221003) (lf 1098953083654373384) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 13724936101522781798452) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 12483584058) (lf 155659) (lf 155659)) (node (lf 6509830173) (lf 138552290541646) (lf 6509830173) (lf 6509830173)) (node (lf 120960038027404) (lf 7305739392490930634764) (lf 120960038027404) (lf 120960038027404)) (lf 16577781975)) (node (node (lf 5033271307) (lf 7896134284241535614992) (lf 5033271307) (lf 5033271307)) (node (lf 32439284441139) (lf 8265069198701746569292) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 846767996659007526) (lf 1761367) (lf 1761367)) (lf 2023663)) (node (node (lf 82814444134824463330082835) (lf 8265105198911463276568) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339772715033) (lf 122605479264276) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103053652125) (lf 909835981749305414) (lf 139103053652125) (lf 139103053652125)) (lf 3309861)) (node (node (lf 828750302635262088) (lf 927840484519739432) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1646725) (lf 7248535632) (lf 1646725) (lf 1646725)) (lf 110016824881924623630630988) (lf 3539291))) (node (node (node (lf 1409392645) (lf 1008923975214694486) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 8265069182209072152622) (lf 1466531) (lf 1466531)) (node (lf 44535523155985) (lf 6936723450620822208532) (lf 44535523155985) (lf 44535523155985)) (lf 8389615707)) (node (node (lf 9887797112474035109892) (lf 8043483061248158040088) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 33538661834773) (lf 9150548944137946316878) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510157849) (lf 7305739408983605051434) (lf 6510157849) (lf 6510157849)) (lf 2105593)) (node (node (lf 10182836929063844724740) (lf 112160655638556) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16711622809) (lf 1099000915765919782) (lf 16711622809) (lf 16711622809)) (node (lf 1153045214564941984) (lf 990907372917112912) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3359031)) (node (node (lf 1286173) (lf 1117015860944044072) (lf 1286173) (lf 1286173)) (node (lf 963883583378350214) (lf 6789032397843495747592) (lf 963883583378350214) (lf 963883583378350214)) (lf 16040714415) (lf 3178861))) (node (node (node (lf 13355786375) (lf 8264843985735028801552) (lf 13355786375) (lf 13355786375)) (node (lf 2751782921) (lf 9298122882434240004148) (lf 2751782921) (lf 2751782921)) (node (lf 62128917192721) (lf 7748479269057321205780) (lf 62128917192721) (lf 62128917192721)) (lf 68727329366109)) (node (node (lf 1140973575) (lf 117657945423896) (lf 1140973575) (lf 1140973575)) (node (lf 103915996995733) (lf 9150666047623862812768) (lf 103915996995733) (lf 103915996995733)) (node (lf 8191345281055680184474) (lf 9002902918560800620594) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3293449)) (node (node (lf 3691192343) (lf 7600977378459460927516) (lf 3691192343) (lf 3691192343)) (node (lf 846779546229620890) (lf 1004411580903374904) (lf 846779546229620890) (lf 846779546229620890)) (lf 1892455) (lf 3342663)) (node (node (lf 88521223348365) (lf 131953475846196) (lf 88521223348365) (lf 88521223348365)) (node (lf 99739700883462732043010058) (lf 828737103596027912) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16443662547) (lf 3342709))) (node (node (node (lf 79791760605869320014209030) (lf 8264925050528321617936) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1433647) (lf 9298086864632337252424) (lf 1433647) (lf 1433647)) (node (lf 16309248211) (lf 9002956945263654748180) (lf 16309248211) (lf 16309248211)) (lf 1153060609606779068)) (node (node (lf 82209907356971112272592904) (lf 7896107267041817853976) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 93696104730989123407757334) (lf 122604674187272) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839366271999406604316) (lf 945857082321141816) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 3326229)) (node (node (lf 1677893641) (lf 11677319208) (lf 1677893641) (lf 1677893641)) (node (lf 16980091037) (lf 1004418178912763974) (lf 16980091037) (lf 16980091037)) (lf 136355549855944) (lf 3342673)) (node (node (lf 221199) (lf 123158724870216) (lf 221199) (lf 221199)) (node (lf 1053962173398212746) (lf 6936642381429482881036) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16980549875) (lf 927831143100301328)))) (node (node (node (node (lf 1204357) (lf 14362632278) (lf 1204357) (lf 1204357)) (node (lf 10805813401) (lf 138552827412566) (lf 10805813401) (lf 10805813401)) (node (lf 100949364644900102929432590) (lf 891789697402585100) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2039929)) (node (node (lf 10403029131) (lf 9150512881256066826256) (lf 10403029131) (lf 10403029131)) (node (lf 11289920815357227327506) (lf 9150548943038434689100) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 1108007568553951430) (lf 9002902911963730853926) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8658067577)) (node (node (lf 14161191059) (lf 8265123213309972791320) (lf 14161191059) (lf 14161191059)) (node (lf 66524279119913) (lf 122605479493652) (lf 66524279119913) (lf 66524279119913)) (node (lf 778331) (lf 108858899562566) (lf 778331) (lf 778331)) (lf 3162411)) (node (node (lf 3959644179) (lf 963880277192015912) (lf 3959644179) (lf 3959644179)) (node (lf 47834058006599) (lf 990907373118521426) (lf 47834058006599) (lf 47834058006599)) (lf 7584211023) (lf 3293533))) (node (node (node (lf 10000343173) (lf 1117015863829921888) (lf 10000343173) (lf 10000343173)) (node (lf 160535408967684) (lf 8265042163909842763828) (lf 160535408967684) (lf 160535408967684)) (node (lf 62128917192783) (lf 7305676346494193844244) (lf 62128917192783) (lf 62128917192783)) (lf 16980599019)) (node (node (lf 112710479093899) (lf 810731499300388888) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987412501) (lf 9298167932724164952142) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549291054145536024) (lf 9002920928561263624234) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 3162371)) (node (node (lf 10268876947) (lf 123155772080156) (lf 10268876947) (lf 10268876947)) (node (lf 94905178124558541550665754) (lf 1004423674591936554) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 1098999263142838352) (lf 942187) (lf 942187)) (lf 3522871)) (node (node (lf 51131384569877) (lf 123156980039726) (lf 51131384569877) (lf 51131384569877)) (node (lf 1646665) (lf 666607517010395144) (lf 1646665) (lf 1646665)) (lf 1657386792662171728) (lf 3342701))) (node (node (node (lf 13355901063) (lf 927820693310341136) (lf 13355901063) (lf 13355901063)) (node (lf 1400875) (lf 9298167918430513791028) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461298487312) (lf 7453376399873705295892) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 114852675792889672658419804)) (node (node (lf 9731956875) (lf 136349643374616) (lf 9731956875) (lf 9731956875)) (node (lf 134702591025301) (lf 1004384089891045384) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810525) (lf 990889780731052082) (lf 1810525) (lf 1810525)) (lf 3244301)) (node (node (lf 10268893331) (lf 9150503880653881835548) (lf 10268893331) (lf 10268893331)) (node (lf 1126002723126591642) (lf 1098979471933562936) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 2023655) (lf 3260747)) (node (node (lf 121506572181645) (lf 117659958689846) (lf 121506572181645) (lf 121506572181645)) (node (lf 120410416455883) (lf 846751502105542664) (lf 120410416455883) (lf 120410416455883)) (lf 16846315731) (lf 3449251))) (node (node (node (lf 110511187370119) (lf 8264961079325340647440) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745452175) (lf 9150548940839411433544) (lf 11745452175) (lf 11745452175)) (node (lf 1089990970954113170) (lf 6936777503711955402790) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 1056879)) (node (node (lf 10035389081661512712200) (lf 9298059816646293913624) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 101717107859607) (lf 1004411577950584844) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353243) (lf 9002956965054864048184) (lf 16980353243) (lf 16980353243)) (lf 3440925)) (node (node (lf 84122774184073) (lf 13422362664) (lf 84122774184073) (lf 84122774184073)) (node (lf 516143) (lf 1099000917913403462) (lf 516143) (lf 516143)) (lf 16644964552) (lf 3277139)) (node (node (lf 1319063) (lf 113263388508236) (lf 1319063) (lf 1319063)) (node (lf 44535388921869) (lf 7748299120674179547148) (lf 44535388921869) (lf 44535388921869)) (lf 16712114357) (lf 1008895936929988632)))) (node (node (node (node (lf 1335431) (lf 16644333688) (lf 1335431) (lf 1335431)) (node (lf 10805780625) (lf 131956428636256) (lf 10805780625) (lf 10805780625)) (node (lf 1071978770998051014) (lf 909804095912099852) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16712130805)) (node (node (lf 13624270987) (lf 9150548910053085855760) (lf 13624270987) (lf 13624270987)) (node (lf 6863008549520194945170) (lf 9150566957436944203852) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798001593970114710) (lf 945847186716491814) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658034785)) (node (node (lf 14161240211) (lf 9298167903037351002136) (lf 14161240211) (lf 14161240211)) (node (lf 101717107974297) (lf 1004403883113906214) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827035) (lf 1098987168515063878) (lf 1827035) (lf 1827035)) (lf 3359023)) (node (node (lf 12550643867) (lf 927853678659469352) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821732469624815622) (lf 1098993765584724050) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175194347) (lf 3408225))) (node (node (node (lf 1220741) (lf 7600743184681767469072) (lf 1220741) (lf 1220741)) (node (lf 127005875364007) (lf 8265060178308352278580) (lf 127005875364007) (lf 127005875364007)) (node (lf 62127843418185) (lf 801722102901522452) (lf 62127843418185) (lf 62127843418185)) (lf 16846315707)) (node (node (lf 112710479093893) (lf 1116976278524985368) (lf 112710479093893) (lf 112710479093893)) (node (lf 4094074901) (lf 9298140915524447191126) (lf 4094074901) (lf 4094074901)) (node (lf 104575551798932480008470554) (lf 1098971775352274986) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3227907)) (node (node (lf 10537345173) (lf 7527082315773431414812) (lf 10537345173) (lf 10537345173)) (node (lf 138001394393267) (lf 97862910869554) (lf 138001394393267) (lf 138001394393267)) (lf 1892515) (lf 3506491)) (node (node (lf 85837127663781805736280076) (lf 100067638165556) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5436416009) (lf 6789149491433807593480) (lf 5436416009) (lf 5436416009)) (lf 1974511) (lf 3457393))) (node (node (node (lf 22541666230281) (lf 109960827043856) (lf 22541666230281) (lf 22541666230281)) (node (lf 102816082649227) (lf 8265105217603160948794) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668972421186) (lf 909808493958610964) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 114852675792886373586534460)) (node (node (lf 11745222795) (lf 7896017195049270280216) (lf 11745222795) (lf 11745222795)) (node (lf 1098979476296319124) (lf 891787499385962504) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725718605901) (lf 9003001997752602951730) (lf 68725718605901) (lf 68725718605901)) (lf 3457297)) (node (node (lf 12282159251) (lf 8043744272225569259548) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860061) (lf 990895278490615868) (lf 68723570860061) (lf 68723570860061)) (lf 16040911015) (lf 3408207)) (node (node (lf 8117288054694580748428) (lf 138550679928886) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 120410282221707) (lf 9002920909869565952008) (lf 120410282221707) (lf 120410282221707)) (lf 2007157) (lf 3391869))) (node (node (node (lf 684626317392527492) (lf 8043681215233716191248) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 131403384971407) (lf 9150566955237920948296) (lf 131403384971407) (lf 131403384971407)) (node (lf 2007251) (lf 7305739406784581795878) (lf 2007251) (lf 2007251)) (lf 115457138689183988937637950)) (node (node (lf 9731940489) (lf 8855355973274968883224) (lf 9731940489) (lf 9731940489)) (node (lf 1107986675685277862) (lf 1004423672578670604) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16980386013) (lf 7453376421863937851452) (lf 16980386013) (lf 16980386013)) (lf 3359007)) (node (node (lf 101715631349909) (lf 14630469672) (lf 101715631349909) (lf 101715631349909)) (node (lf 2105533) (lf 1004423676739420234) (lf 2105533) (lf 2105533)) (lf 7181262891) (lf 3211609)) (node (node (lf 1269903) (lf 131955086458956) (lf 1269903) (lf 1269903)) (node (lf 59929625501773) (lf 6936723446222775697420) (lf 59929625501773) (lf 59929625501773)) (lf 8121147447) (lf 548904))))) (node (node (node (node (node (lf 155653) (lf 11678277678) (lf 155653) (lf 155653)) (node (lf 999887088542466190) (lf 123159127523406) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 14832738507) (lf 765688907835981836) (lf 14832738507) (lf 14832738507)) (lf 16712130775)) (node (node (lf 900803498022609028) (lf 7896125277042280857616) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1974417) (lf 9298276015816687157320) (lf 1974417) (lf 1974417)) (node (lf 16443482261) (lf 7453331373773036159014) (lf 16443482261) (lf 16443482261)) (lf 2056439)) (node (node (lf 3422724115) (lf 8855364980474223640600) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813353) (lf 1004406080929234964) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980353229) (lf 9002956967253887303740) (lf 16980353229) (lf 16980353229)) (lf 3195173)) (node (node (lf 828750302635278484) (lf 810743593928343592) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 614467) (lf 122609640030288) (lf 614467) (lf 614467)) (lf 15772246187) (lf 3391835))) (node (node (node (lf 872488965) (lf 1080976071694614604) (lf 872488965) (lf 872488965)) (node (lf 1843361) (lf 138555109113976) (lf 1843361) (lf 1843361)) (node (lf 44535523156041) (lf 1098955282677628940) (lf 44535523156041) (lf 44535523156041)) (lf 17249018041)) (node (node (lf 42333143965709) (lf 9298239956233342550032) (lf 42333143965709) (lf 42333143965709)) (node (lf 1482805) (lf 8043744299713359953998) (lf 1482805) (lf 1482805)) (node (lf 5839069209) (lf 1098969576329019430) (lf 5839069209) (lf 5839069209)) (lf 2105597)) (node (node (lf 29138736029715) (lf 100066027552796) (lf 29138736029715) (lf 29138736029715)) (node (lf 12416622745) (lf 1004423674323501094) (lf 12416622745) (lf 12416622745)) (node (lf 106390194929471084095471648) (lf 9002956974950468698186) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3227955)) (node (node (lf 14698111115) (lf 1008923970718318632) (lf 14698111115) (lf 14698111115)) (node (lf 127008023109831) (lf 134148204101727) (lf 127008023109831) (lf 127008023109831)) (lf 16040943791) (lf 3539297))) (node (node (node (lf 9597689991) (lf 85771570872336) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981061849222) (lf 9298086853637220974644) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62128917192777) (lf 7305757411287486660628) (lf 62128917192777) (lf 62128917192777)) (lf 2072701)) (node (node (lf 918820095354028164) (lf 109961363914776) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 103916265447603) (lf 9298276023513268551766) (lf 103916265447603) (lf 103916265447603)) (node (lf 138003407855771) (lf 846774591849726002) (lf 138003407855771) (lf 138003407855771)) (lf 3178761)) (node (node (lf 12147990677) (lf 8043681221830785957916) (lf 12147990677) (lf 12147990677)) (node (lf 138001260109995) (lf 122607492759602) (lf 138001260109995) (lf 138001260109995)) (lf 7852630117) (lf 3227975)) (node (node (lf 121506572230805) (lf 117659824472116) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663051) (lf 6789203534629336137736) (lf 1663051) (lf 1663051)) (lf 7718199347) (lf 3228021))) (node (node (node (lf 79791760533807327459983364) (lf 131951059927056) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1053937981793255562) (lf 8043708267617806041160) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698602707) (lf 990873288056635412) (lf 14698602707) (lf 14698602707)) (lf 1153060609606975708)) (node (node (lf 7600842263877932630150) (lf 7600878297068635340824) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93694038668630720082395158) (lf 945830694914506760) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725987057693) (lf 9002857885863061717048) (lf 68725987057693) (lf 68725987057693)) (lf 3195157)) (node (node (lf 7896026202252887867526) (lf 9298140883638609985564) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916399665309) (lf 108858027147334) (lf 103916399665309) (lf 103916399665309)) (lf 16175128777) (lf 3244369)) (node (node (lf 270363) (lf 113263120072776) (lf 270363) (lf 270363)) (node (lf 981897982156300426) (lf 9002956938666584981512) (lf 981897982156300426) (lf 981897982156300426)) (lf 13724936103172250566708) (lf 3408255)))) (node (node (node (node (lf 9518817189505810874372) (lf 13423108168) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 2214797329) (lf 123159664394326) (lf 2214797329) (lf 2214797329)) (node (lf 1695823) (lf 828739302619283468) (lf 1695823) (lf 1695823)) (lf 16577781943)) (node (node (lf 2885902347) (lf 8043708236831480463376) (lf 2885902347) (lf 2885902347)) (node (lf 32439150206995) (lf 8855365009061525962828) (lf 32439150206995) (lf 32439150206995)) (node (lf 5839151175) (lf 9002857875967457067046) (lf 5839151175) (lf 5839151175)) (lf 2023647)) (node (node (lf 10134659219) (lf 8855401009271242670104) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136297) (lf 945837291984273428) (lf 66524279136297) (lf 66524279136297)) (node (lf 9298167940976811278492) (lf 909835983628353606) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3326245)) (node (node (lf 1269787) (lf 981883680853491752) (lf 1269787) (lf 1269787)) (node (lf 1679493) (lf 14966161488) (lf 1679493) (lf 1679493)) (lf 13429734148749317144652) (lf 3178845))) (node (node (node (lf 106501) (lf 1117010366271782998) (lf 106501) (lf 106501)) (node (lf 160532187643908) (lf 7600959377255090946100) (lf 160532187643908) (lf 160532187643908)) (node (lf 53331750412361) (lf 747678907372978196) (lf 53331750412361) (lf 53331750412361)) (lf 8389615675)) (node (node (lf 9887797112474236461060) (lf 8264843990133075312664) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 64325524299827) (lf 8265123242996786741326) (lf 64325524299827) (lf 64325524299827)) (node (lf 8120967193) (lf 828755795293700138) (lf 8120967193) (lf 8120967193)) (lf 17248952545)) (node (node (lf 10182836931262867980292) (lf 113260167282716) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1116994424628740248) (lf 1004411579963850794) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1153045214564941984) (lf 115455969345616) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3424567)) (node (node (lf 51129505521685) (lf 98967723868206) (lf 51129505521685) (lf 51129505521685)) (node (lf 1035941177416278150) (lf 630578719991365640) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 8855513644349823500462) (lf 3244397))) (node (node (node (lf 11208351879) (lf 8855139796094808195088) (lf 11208351879) (lf 11208351879)) (node (lf 31338833174537) (lf 8265123228703135580212) (lf 31338833174537) (lf 31338833174537)) (node (lf 101553901350691461298487368) (lf 8117414150532183326740) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 68727329366077)) (node (node (lf 3154255887) (lf 119856968712216) (lf 3154255887) (lf 3154255887)) (node (lf 134702322573461) (lf 9298240000213807661152) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956933029675162) (lf 7748542335944778924082) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326217)) (node (node (lf 5838675991) (lf 7896125283639350624284) (lf 5838675991) (lf 5838675991)) (node (lf 1126003273486450858) (lf 122607895183416) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 7986798663) (lf 3162443)) (node (node (lf 103914654638221) (lf 136351522422836) (lf 103914654638221) (lf 103914654638221)) (node (lf 99740291179273090748661770) (lf 8117396129536604045320) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16443662515) (lf 3252619))) (node (node (node (lf 79791760605869320014209028) (lf 7600869285471334072336) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11142112669538808283150) (lf 8043744296414825070664) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14698569875) (lf 1098959680724369428) (lf 14698569875) (lf 14698569875)) (lf 1139548161054572732)) (node (node (lf 10035389073414974177288) (lf 8043681219631762702360) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101717107957927) (lf 1098953083654496264) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839492374438441861148) (lf 990893079265935416) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3424537)) (node (node (lf 3825410069) (lf 12080021544) (lf 3825410069) (lf 3825410069)) (node (lf 1135011022429913244) (lf 1004423676470984774) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 16644964582) (lf 3162451)) (node (node (lf 188431) (lf 131954818023496) (lf 188431) (lf 188431)) (node (lf 1679437) (lf 7305577262904345001996) (lf 1679437) (lf 1679437)) (lf 16443662517) (lf 1008895936393117712)))) (node (node (node (node (lf 1335429) (lf 14631067738) (lf 1335429) (lf 1335429)) (node (lf 10805813393) (lf 123159932829786) (lf 10805813393) (lf 10805813393)) (node (lf 131405532717255) (lf 7748524300655548481548) (lf 131405532717255) (lf 131405532717255)) (lf 8121147509)) (node (node (lf 11476770955) (lf 9298086833846011674640) (lf 11476770955) (lf 11476770955)) (node (lf 102816619602099) (lf 9298122895628379537484) (lf 102816619602099) (lf 102816619602099)) (node (lf 999917328870719638) (lf 909818389563260966) (lf 999917328870719638) (lf 999917328870719638)) (lf 8658067569)) (node (node (lf 12013723795) (lf 9298140881439586730008) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119897) (lf 1098959680724262932) (lf 66524279119897) (lf 66524279119897)) (node (lf 778327) (lf 1098987168514834502) (lf 778327) (lf 778327)) (lf 3244331)) (node (node (lf 6107389979) (lf 1008916274136809512) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768226848834) (lf 1004423677276291154) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 7584210991) (lf 3342685))) (node (node (node (lf 1122437) (lf 684626310882066448) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 9298059832039456702516) (lf 1368103) (lf 1368103)) (node (lf 53331750412305) (lf 9002776801278559600660) (lf 53331750412305) (lf 53331750412305)) (lf 16980599003)) (node (node (lf 86321394720901) (lf 900803493189976088) (lf 86321394720901) (lf 86321394720901)) (node (lf 4094107701) (lf 9298239990318203011150) (lf 4094107701) (lf 4094107701)) (node (lf 12691900407449786056728) (lf 990885382684540970) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 3187075)) (node (node (lf 10537312403) (lf 131951865233436) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550600218) (lf 1004403883919212594) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13060808272824844976194) (lf 134148204101712) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3359035)) (node (node (lf 51131384569869) (lf 131953073193006) (lf 51131384569869) (lf 51131384569869)) (node (lf 5436416071) (lf 9002677715489687502856) (lf 5436416071) (lf 5436416071)) (lf 13577380161132323242064) (lf 3285391))) (node (node (node (lf 13356032135) (lf 1008885487810969616) (lf 13356032135) (lf 13356032135)) (node (lf 1342130966965370923) (lf 8265042165009354391606) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1728595) (lf 891794095449096212) (lf 1728595) (lf 1728595)) (lf 114852675792889672658288700)) (node (node (lf 9731956871) (lf 138548666662936) (lf 9731956871) (lf 9731956871)) (node (lf 134702859460757) (lf 1004393985495842824) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332555817037) (lf 97863783284786) (lf 53332555817037) (lf 53332555817037)) (lf 3293453)) (node (node (lf 10268893319) (lf 9298077833243826683932) (lf 10268893319) (lf 10268893319)) (node (lf 1548349) (lf 1099000916973879352) (lf 1548349) (lf 1548349)) (lf 1892551) (lf 3293515)) (node (node (lf 121508719730837) (lf 123157516910646) (lf 121508719730837) (lf 121508719730837)) (node (lf 129206509478091) (lf 9002857859474782650376) (lf 129206509478091) (lf 129206509478091)) (lf 16846315699) (lf 3187075))) (node (node (node (lf 84122371432581) (lf 7527172381168909221904) (lf 84122371432581) (lf 84122371432581)) (node (lf 16040452267) (lf 9298122893429356281928) (lf 16040452267) (lf 16040452267)) (node (lf 1810643) (lf 801731998506172454) (lf 1810643) (lf 1810643)) (lf 1056831)) (node (node (lf 9731956877) (lf 7600977376260437671960) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669479) (lf 76972189941772) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853149) (lf 990893080339775544) (lf 14832853149) (lf 14832853149)) (lf 3473693)) (node (node (lf 101715094462613) (lf 13690830888) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548473) (lf 111057050402890) (lf 1548473) (lf 1548473)) (lf 1925227) (lf 3293523)) (node (node (lf 1319055) (lf 117661435084876) (lf 1319055) (lf 1319055)) (node (lf 59929625469003) (lf 9002677717688710758412) (lf 59929625469003) (lf 59929625469003)) (lf 16980549813) (lf 1116982327987077144)))) (node (node (node (node (lf 1204363) (lf 16912769148) (lf 1204363) (lf 1204363)) (node (lf 1319065) (lf 136354475212896) (lf 1319065) (lf 1319065)) (node (lf 999912930287337614) (lf 7748542315054057996300) (lf 999912930287337614) (lf 999912930287337614)) (lf 136905775554745)) (node (node (lf 11476885643) (lf 8265123208911926280208) (lf 11476885643) (lf 11476885643)) (node (lf 8929061901273753084066) (lf 9298140910026889052236) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6510272585) (lf 990883183661285414) (lf 6510272585) (lf 6510272585)) (lf 8657969249)) (node (node (lf 14161436819) (lf 9150666008041444212760) (lf 14161436819) (lf 14161436819)) (node (lf 136901614297269) (lf 1004406082137194534) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827031) (lf 945866977925791818) (lf 1827031) (lf 1827031)) (lf 3440943)) (node (node (lf 14698127515) (lf 1008918473160097832) (lf 14698127515) (lf 14698127515)) (node (lf 118211393167559) (lf 1099000918718709842) (lf 118211393167559) (lf 118211393167559)) (lf 16175194343) (lf 3440993))) (node (node (node (lf 1105927) (lf 7895891089861657165840) (lf 1105927) (lf 1105927)) (node (lf 127005875298439) (lf 8855355988668131672116) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535388905489) (lf 9002812830075578630164) (lf 44535388905489) (lf 44535388905489)) (lf 16846250203)) (node (node (lf 702640716170477700) (lf 95667712540696) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7852236853) (lf 8855446079352376918102) (lf 7852236853) (lf 7852236853)) (node (lf 104576584825608357357961242) (lf 6936804531906789441586) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3285391)) (node (node (lf 10268876933) (lf 8043591149838238384156) (lf 10268876933) (lf 10268876933)) (node (lf 103916399583387) (lf 122607492530226) (lf 103916399583387) (lf 103916399583387)) (lf 1990891) (lf 3350935)) (node (node (lf 85837127663780156267462668) (lf 102266661453876) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1646791) (lf 6936723444023752441864) (lf 1646791) (lf 1646791)) (lf 2105585) (lf 3482023))) (node (node (node (lf 40133852274697) (lf 112159850332176) (lf 40133852274697) (lf 40133852274697)) (node (lf 129205167055019) (lf 7600977402648716738632) (lf 129205167055019) (lf 129205167055019)) (node (lf 12470404365078690807826) (lf 7748542319452104507412) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 139105067245789)) (node (node (lf 13892706443) (lf 8043591147639215128600) (lf 13892706443) (lf 13892706443)) (node (lf 1098981675319574676) (lf 1004411577682149384) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 51133398229021) (lf 1098976173398786098) (lf 51133398229021) (lf 51133398229021)) (lf 3490065)) (node (node (lf 14429642899) (lf 8265105201110486532124) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810909) (lf 122608163848252) (lf 68723570810909) (lf 68723570810909)) (lf 16577781959) (lf 3457359)) (node (node (lf 8117414157133615939732) (lf 112162668904506) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 129207314800843) (lf 945830694042075144) (lf 129207314800843) (lf 129207314800843)) (lf 68727597867061) (lf 3416479))) (node (node (node (lf 7379382255801213173892) (lf 8265042144118633463824) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1071952929991475342) (lf 9298140907827865796680) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1728661) (lf 828753596270444582) (lf 1728661) (lf 1728661)) (lf 2105595)) (node (node (lf 10805715085) (lf 9150503878454858579992) (lf 10805715085) (lf 10805715085)) (node (lf 1107986675685277846) (lf 122604942622732) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15101304989) (lf 9002920938456868274236) (lf 15101304989) (lf 15101304989)) (lf 3440927)) (node (node (lf 101715094446217) (lf 15033172008) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515681) (lf 122609103372362) (lf 1515681) (lf 1515681)) (lf 16040943819) (lf 3227993)) (node (node (lf 1826971) (lf 136353133035596) (lf 1826971) (lf 1826971)) (node (lf 51132727140365) (lf 7305658327697637818380) (lf 51132727140365) (lf 51132727140365)) (lf 7986798647) (lf 109962102112296))))) (node (node (node (node (node (lf 90119) (lf 12080930868) (lf 90119) (lf 90119)) (node (lf 2214830105) (lf 131955220676686) (lf 2214830105) (lf 2214830105)) (node (lf 13758980237) (lf 801717704855011340) (lf 13758980237) (lf 13758980237)) (lf 16712130743)) (node (node (lf 1138699) (lf 8265060158517142978576) (lf 1138699) (lf 1138699)) (node (lf 16107552912) (lf 7896134317226884448332) (lf 16107552912) (lf 16107552912)) (node (lf 2007189) (lf 846767994779959334) (lf 2007189) (lf 2007189)) (lf 2056431)) (node (node (lf 5570207763) (lf 9150512885654113337368) (lf 5570207763) (lf 5570207763)) (node (lf 31339772813337) (lf 1004411578487455764) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832738461) (lf 9003002003250161090620) (lf 14832738461) (lf 14832738461)) (lf 3227941)) (node (node (lf 828746454143238280) (lf 837768490630152232) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 680003) (lf 120952655151184) (lf 680003) (lf 680003)) (lf 1126030764498567338) (lf 3440987))) (node (node (node (lf 1409359877) (lf 1008919577168183374) (lf 1409359877) (lf 1409359877)) (node (lf 1368227) (lf 9297969756748374245422) (lf 1368227) (lf 1368227)) (node (lf 53331750412365) (lf 6567788569145960087572) (lf 53331750412365) (lf 53331750412365)) (lf 1153058410315284664)) (node (node (lf 9887797105876965343236) (lf 85772107743256) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3825639475) (lf 8265105228598277226574) (lf 3825639475) (lf 3825639475)) (node (lf 8120885273) (lf 801734197529428010) (lf 8120885273) (lf 8120885273)) (lf 17249018097)) (node (node (lf 29139004497941) (lf 102265050841116) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622837) (lf 122606687453222) (lf 16711622837) (lf 16711622837)) (node (lf 140752589668572) (lf 9003002010946742485066) (lf 140752589668572) (lf 140752589668572)) (lf 3277107)) (node (node (lf 14698373275) (lf 1117010363385823272) (lf 14698373275) (lf 14698373275)) (node (lf 118211393151111) (lf 134155384815724) (lf 118211393151111) (lf 118211393151111)) (lf 16040911055) (lf 3162467))) (node (node (node (lf 10134560903) (lf 7379400270195359711248) (lf 10134560903) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 8265105214304626065460) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750363153) (lf 7453331363877431509012) (lf 53331750363153) (lf 53331750363153)) (lf 68727732084845)) (node (node (lf 918820095555379332) (lf 112160387203096) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101716973740181) (lf 9150593986731289870426) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003407790235) (lf 8117414167024857743410) (lf 138003407790235) (lf 138003407790235)) (lf 3211529)) (node (node (lf 6641530511650192507012) (lf 8265042150715703230492) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 138001260109979) (lf 1098976173398679602) (lf 138001260109979) (lf 138001260109979)) (lf 893029) (lf 3260743)) (node (node (lf 103914386186381) (lf 119858847760436) (lf 103914386186381) (lf 103914386186381)) (node (lf 50033081294923) (lf 801715505831755784) (lf 50033081294923) (lf 50033081294923)) (lf 16577896691) (lf 3277173))) (node (node (node (lf 79791760605864921497911300) (lf 136349106503696) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053944578863022218) (lf 8265069196502723313736) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16309215443) (lf 81371108868116) (lf 16309215443) (lf 16309215443)) (lf 1153060609606975676)) (node (node (lf 1187857) (lf 8264961083723387158552) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 1004418174752014344) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718491165) (lf 891813888537444408) (lf 68725718491165) (lf 68725718491165)) (lf 3277077)) (node (node (lf 1253401) (lf 8855446047466539712540) (lf 1253401) (lf 1253401)) (node (lf 12685058205) (lf 122608834707526) (lf 12685058205) (lf 12685058205)) (lf 16711999689) (lf 3260753)) (node (node (lf 270351) (lf 117661166649416) (lf 270351) (lf 270351)) (node (lf 1053955576194228362) (lf 9003001974662858768392) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 16712114419) (lf 3539327)))) (node (node (node (node (lf 1106053) (lf 13691543628) (lf 1106053) (lf 1106053)) (node (lf 6509830169) (lf 131955757547606) (lf 6509830169) (lf 6509830169)) (node (lf 44535523139655) (lf 846753701128798220) (lf 44535523139655) (lf 44535523139655)) (lf 16577650871)) (node (node (lf 5033517067) (lf 8265069165716397735952) (lf 5033517067) (lf 5033517067)) (node (lf 11289920813158069854226) (lf 8043744298613848326220) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 135804116164807) (lf 891803991053746214) (lf 135804116164807) (lf 135804116164807)) (lf 1153058960071049438)) (node (node (lf 10403094675) (lf 9150548914451132366872) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136281) (lf 1004418175557320724) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826911) (lf 9002920943954426413126) (lf 1826911) (lf 1826911)) (lf 3211559)) (node (node (lf 3959660571) (lf 1008905279020367912) (lf 3959660571) (lf 3959660571)) (node (lf 13691846788) (lf 134148203995216) (lf 13691846788) (lf 13691846788)) (lf 13429788191944845590604) (lf 3244381))) (node (node (node (lf 172037) (lf 1008926174237950042) (lf 172037) (lf 172037)) (node (lf 160535408869380) (lf 7896107282434980642868) (lf 160535408869380) (lf 160535408869380)) (node (lf 62127843434569) (lf 9002758786880050085908) (lf 62127843434569) (lf 62127843434569)) (lf 8255135803)) (node (node (lf 86321394720907) (lf 9297861658262689251352) (lf 86321394720907) (lf 86321394720907)) (node (lf 3557187605) (lf 8855446074954330406990) (lf 3557187605) (lf 3557187605)) (node (lf 8120770585) (lf 7453376411968333201450) (lf 8120770585) (lf 8120770585)) (lf 2105585)) (node (node (lf 10182836931263069331460) (lf 117658213859356) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1531963) (lf 93464864358442) (lf 1531963) (lf 1531963)) (node (lf 140752589668512) (lf 1098993765584617552) (lf 140752589668512) (lf 140752589668512)) (lf 3473719)) (node (node (lf 33537050976269) (lf 109962840309806) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035945575462789254) (lf 6789068426640514777096) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1974385) (lf 3260781))) (node (node (node (lf 13355835527) (lf 9664004112) (lf 13355835527) (lf 13355835527)) (node (lf 3825541129) (lf 9298140896832749518900) (lf 3825541129) (lf 3825541129)) (node (lf 101553310987325458780586000) (lf 846758101054357524) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 68727329235005)) (node (node (lf 5301739535) (lf 123155503644696) (lf 5301739535) (lf 5301739535)) (node (lf 103916265447573) (lf 9298276029010826690656) (lf 103916265447573) (lf 103916265447573)) (node (lf 9224371956933029609626) (lf 9002920932959310135346) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178765)) (node (node (lf 5838659603) (lf 8043699236229295472668) (lf 5838659603) (lf 5838659603)) (node (lf 1126003273486450842) (lf 1004418177973239864) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 6912794663) (lf 3195211)) (node (node (lf 121506840682637) (lf 138550545711156) (lf 121506840682637) (lf 121506840682637)) (node (lf 99740291233316286277107722) (lf 828737105475076104) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16577880275) (lf 3375481))) (node (node (node (lf 84122371432583) (lf 8264952072126085890064) (lf 84122371432583) (lf 84122371432583)) (node (lf 11142328850567594819598) (lf 8265105225299742343240) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16309182611) (lf 765703201487142950) (lf 16309182611) (lf 16309182611)) (lf 1153060609204125884)) (node (node (lf 10035389081661512728588) (lf 8265042148516679974936) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 101717107957911) (lf 1099000913752653832) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305051) (lf 101162318168120) (lf 15101305051) (lf 15101305051)) (lf 3375389)) (node (node (lf 3825410057) (lf 12214255656) (lf 3825410057) (lf 3825410057)) (node (lf 516155) (lf 122608834936902) (lf 516155) (lf 516155)) (lf 16108011720) (lf 3195219)) (node (node (lf 86441664369572614215221262) (lf 136352864600136) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 51132727140427) (lf 7453151215494289850380) (lf 51132727140427) (lf 51132727140427)) (lf 16980582645) (lf 10939990040)))) (node (node (node (node (lf 1138823) (lf 15033720928) (lf 1138823) (lf 1138823)) (node (lf 1319069) (lf 131956025983066) (lf 1319069) (lf 1319069)) (node (lf 113813078204559) (lf 891789699281633292) (lf 113813078204559) (lf 113813078204559)) (lf 8658034805)) (node (node (lf 13624254603) (lf 8265105194513416765456) (lf 13624254603) (lf 13624254603)) (node (lf 100617462112403) (lf 8265123241897275113548) (lf 100617462112403) (lf 100617462112403)) (node (lf 1108007568553951382) (lf 909818391442309158) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8658067553)) (node (node (lf 14161207443) (lf 8855446045267516456984) (lf 14161207443) (lf 14161207443)) (node (lf 66524279021593) (lf 1099000914557960212) (lf 66524279021593) (lf 66524279021593)) (node (lf 778319) (lf 945864780647383110) (lf 778319) (lf 778319)) (lf 3260715)) (node (node (lf 10537361555) (lf 1080973869248479272) (lf 10537361555) (lf 10537361555)) (node (lf 98530627489893313900199942) (lf 115455969452114) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7449927727) (lf 3318163))) (node (node (node (lf 10000375941) (lf 83572547584016) (lf 10000375941) (lf 10000375941)) (node (lf 30239724216359) (lf 7600977391653600460852) (lf 30239724216359) (lf 30239724216359)) (node (lf 62127843434513) (lf 6936777493816350752788) (lf 62127843434513) (lf 62127843434513)) (lf 16980598971)) (node (node (lf 112709673787525) (lf 963853888912687128) (lf 112709673787525) (lf 112709673787525)) (node (lf 3825639445) (lf 8265123247394833252438) (lf 3825639445) (lf 3825639445)) (node (lf 51133398278219) (lf 93465736773674) (lf 51133398278219) (lf 51133398278219)) (lf 3195139)) (node (node (lf 12147925139) (lf 136349911810076) (lf 12147925139) (lf 12147925139)) (node (lf 103916399648939) (lf 1004411580500721714) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 1098993765584830546) (lf 1925351) (lf 1925351)) (lf 3391803)) (node (node (lf 85837127537679366701088780) (lf 136351119769646) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 44535120453641) (lf 6272640657369000624136) (lf 44535120453641) (lf 44535120453641)) (lf 1657395039200723024) (lf 3375473))) (node (node (node (lf 7305658333200028598407) (lf 1080943082922639376) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1342130966160039946) (lf 8265069186607118663734) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 50033618214931) (lf 891794097328144404) (lf 50033618214931) (lf 50033618214931)) (lf 114852675792889672121417788)) (node (node (lf 11745239183) (lf 7379508360984463310872) (lf 11745239183) (lf 11745239183)) (node (lf 846777897163571348) (lf 1004400582565707784) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 68725987057755) (lf 1098976173398556722) (lf 68725987057755) (lf 68725987057755)) (lf 3326221)) (node (node (lf 12282175639) (lf 8265069172313467502620) (lf 12282175639) (lf 12282175639)) (node (lf 33539064504349) (lf 1004411581171810364) (lf 33539064504349) (lf 33539064504349)) (lf 1892519) (lf 3391821)) (node (node (lf 121508719730829) (lf 131953610063926) (lf 121508719730829) (lf 121508719730829)) (node (lf 113813212455051) (lf 9002902895471056437256) (lf 113813212455051) (lf 113813212455051)) (lf 16309182643) (lf 3219847))) (node (node (node (lf 110511187370117) (lf 7600959357463881646096) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745419407) (lf 8265123239698251857992) (lf 11745419407) (lf 11745419407)) (node (lf 16443482323) (lf 801732000385220646) (lf 16443482323) (lf 16443482323)) (lf 1007727)) (node (node (lf 9731956873) (lf 7896125281440327368728) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669463) (lf 122604942393356) (lf 135802102669463) (lf 135802102669463)) (node (lf 139103053766813) (lf 9003002001051137835064) (lf 139103053766813) (lf 139103053766813)) (lf 3490077)) (node (node (lf 101715094462601) (lf 13825065000) (lf 101715094462601) (lf 101715094462601)) (node (lf 17248526521) (lf 122609103142986) (lf 17248526521) (lf 17248526521)) (lf 7315742795) (lf 3342675)) (node (node (lf 1826977) (lf 119860458373196) (lf 1826977) (lf 1826977)) (node (lf 51132458688525) (lf 6567788564747913576460) (lf 51132458688525) (lf 51132458688525)) (lf 1135043461982863540) (lf 10940022812)))) (node (node (node (node (lf 1335435) (lf 1008916278633300040) (lf 1335435) (lf 1335435)) (node (lf 15100813465) (lf 138553498501216) (lf 15100813465) (lf 15100813465)) (node (lf 1071978770998050958) (lf 945832893065330700) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16712130745)) (node (node (lf 13624369291) (lf 8855446040869469945872) (lf 13624369291) (lf 13624369291)) (node (lf 8929043885775664726162) (lf 8855446073854818779212) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8120967255) (lf 91266713518118) (lf 8120967255) (lf 8120967255)) (lf 17249050873)) (node (node (lf 7748434236364146507923) (lf 10469310492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639129) (lf 1004411579695415334) (lf 12416639129) (lf 12416639129)) (node (lf 1827023) (lf 111057922818122) (lf 1827023) (lf 1827023)) (lf 3506479)) (node (node (lf 12550627475) (lf 1080976068271767592) (lf 12550627475) (lf 12550627475)) (node (lf 127007486189767) (lf 122610311331932) (lf 127007486189767) (lf 127007486189767)) (lf 16175194319) (lf 3473761))) (node (node (node (lf 2617319431) (lf 8264825971336519286800) (lf 2617319431) (lf 2617319431)) (node (lf 819750800901554310) (lf 9298077846437966217268) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62128917192781) (lf 6936804515414115024916) (lf 62128917192781) (lf 62128917192781)) (lf 16846250171)) (node (node (lf 7526974222789667537028) (lf 98966247473176) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64325524299797) (lf 9150593984532266614870) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357895706) (lf 828760193340211250) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293443)) (node (node (lf 12147957909) (lf 8264952078723155656732) (lf 12147957909) (lf 12147957909)) (node (lf 138001394393259) (lf 1004418177570586674) (lf 138001394393259) (lf 138001394393259)) (lf 1925283) (lf 3547567)) (node (node (lf 85837127663781805736230924) (lf 109963242962996) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13490512009) (lf 747672310303211528) (lf 13490512009) (lf 13490512009)) (lf 1990771) (lf 3506545))) (node (node (node (lf 40134926016521) (lf 113259361976336) (lf 40134926016521) (lf 40134926016521)) (node (lf 129204361715851) (lf 8265060189303468556360) (lf 129204361715851) (lf 129204361715851)) (node (lf 12470512451469747699730) (lf 909808495837659156) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 139105067245757)) (node (node (lf 11745222791) (lf 8264952076524132401176) (lf 11745222791) (lf 11745222791)) (node (lf 1098981675520925844) (lf 1004413776705437704) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 68725718605853) (lf 846777890384609336) (lf 68725718605853) (lf 68725718605853)) (lf 3522833)) (node (node (lf 12282159239) (lf 9298122869240100470812) (lf 12282159239) (lf 12282159239)) (node (lf 12685107381) (lf 1098981670956818492) (lf 12685107381) (lf 12685107381)) (lf 16577781927) (lf 3490127)) (node (node (lf 8117414157133615939724) (lf 123157785346106) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 120410416439435) (lf 990866690986868744) (lf 120410416439435) (lf 120410416439435)) (lf 13724936103172250681444) (lf 3539325))) (node (node (node (lf 900799099506311300) (lf 8855337954478412857360) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433745) (lf 8855446071655795523656) (lf 1433745) (lf 1433745)) (node (lf 16443400341) (lf 8117396146029278461990) (lf 16443400341) (lf 16443400341)) (lf 2105591)) (node (node (lf 10805715081) (lf 9298077831044803428376) (lf 10805715081) (lf 10805715081)) (node (lf 1107986675685179542) (lf 1098955282677751820) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 139103322218701) (lf 990895278289190972) (lf 139103322218701) (lf 139103322218701)) (lf 3473695)) (node (node (lf 101715631349897) (lf 16107044904) (lf 101715631349897) (lf 101715631349897)) (node (lf 2105529) (lf 1098989367538212938) (lf 2105529) (lf 2105529)) (lf 16040943787) (lf 3277145)) (node (node (lf 1237135) (lf 138552156323916) (lf 1237135) (lf 1237135)) (node (lf 59928820162573) (lf 7453232280287582666764) (lf 59928820162573) (lf 59928820162573)) (lf 7986667575) (lf 112161125400616))))))
set_option maxRecDepth 524288 in
private def p22519 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f1a3c8c7b50f211dfe3da877e8f1f1f343c747658f9a1d923a8c7cd0ea11b4e3e686d28ef71f5c3bd47638fae1d8a29ac7d50a691ace3ea86b28edb1f543b6467b8fce19ea380c7e50cf51bfe3f0867a8a6b1e9c29a46fd8f5214d20f7c70103dd1bee37f81ee8dc31bf40f746c38df607ba085c6e102150036361800c8d7f1afc00646bb8d76003235bc6b700191ace359800c8de3082c28885250f361f74378818f03721f6c31686550f321f8c39a82b3066539162a28d7886670dbc199433586de0cd225ec5130979104e28b84129a7f10ec69f43cb870a0f2a1e7c385079d0f261c283c888c30e1c2304e3d845238f26adc51b1ab514be28c852e9c5714647154e278d0e389a712c2271c4937ee28e8dfa9c5b08a47164e17864a385a6f4c2111bd137de2bd8df69b9f175c6e74d818a8e36026d0c36f1b410e6e1c1839a9b4f146c6d3426184520982132c22904c9098e11482628993146c2644d458456351220ec51f0839106e28f841a8843147c2104245844e0912120c2270481091e113824684cf08a4133429b84560a6a14fc22b053d08fe113823e8937147424d44998a3a126224bc51d092d0a8e11582a2853b08ac14e42a184560a82134c22904d1124e28e8492892b147424a44d18a361342266c51b0999132e28d84ca899f146c26745298a3214a2293c5190a4d14b628c852c9c730c8c71c4e0d845238326b3c51d1acd078e11581e29aaf089c6ab46ed8fa61bb2721c13b030539062b68e3f8a7217da396c7d30e5938f6139809904c938ee37487c88763013406d824281bf01542b083b081b7037c06d80229c73181c0ab82fc8a5713ec2954dc7887e371a71bc1a501a608123d2c20b0f4a06e437cc73f0df138d631b834c84bb09741a64e338aae15c22cec59d0b36150a17cc15705f11f463e987d09c63155c2b64e2f8cfe1a143324e2d8b0a150a0c0c1f103f20602715c21f0a5538a67118e249c4f1a043354e2580920912711c55f0ab61a3a710c637069d36763508d9c9c3f1a941c046cb8f2e1b2a70ec21b0311386e17f815702be020270cc2270aae090270bc21d1c2b0da41c04e13819a0dc42ca869d089636ac6a8c5b70e37354438d4e11819a09ba707c19b03bd38362c280a104cd382e34985dd0ca938266ff8e049c0f16a42d285429c0b022412c452f8d5a14ba701c4af14dd2a0625384a1094a2a02700c5790112379c12c8dff8e261b3a6fec6950ca937ee0ac84969bf307c40fc81829bef023c12c4df583e207e40c44df39ac604aa374c7970dd137c62de85bb0d1d1bae39e86ea9bdf14dc29c86429a9315846a44ded8d6208941c04deb8d4a19aa6f4c5110d3a112c2924de7811200926f2c5470af202246c082571bc71c4c3814de18b860414095828f0e461b8a6efc6310d3e1a3a6eec6b11ba5376e30f86250d1d37660b5812a9baf023c12b47238faa1c8a6eac9f90b12287a6e9c519044a14ba6e8c21b031703640804187830e07cc0c54dcf823a11ca174c37105d1373604b83e49b9706740cc83e49b9314746a68023032e08126e3c44b0866220a6e2c7e30e35370e2888525036e37063cd8dbf8fba1bc26dec21d1b7705640c44db98d3a14442c984130b6e35443ac46318c6618c42a140c789b227da061c0c30022031a121c227048536de04b83e69a93089c6a44db58b020f9c1f1801f0c72150a6d9c6230ad913de31a84f70cd536c6430827f136136be0c884be9b5b16542db4dab8b2a08dc137441f8a3e038c20f4da9812e0fa26d3c63908d613323d0c7a30f41369601b866f0045368e0ab821d063e06226d0c62f032a0cca6cfc63f1b3b166c3474d9b8a3213f42954d998a3619043474d9780760e3a0f1c5d7023a0a7a0f0c1e103e2078a1cdc54f00860e6a6cac19f0045364e1258d91845e363e0338d8d8e0a1b1e3eb86c69b17039c1434d8983ae03126c3c7ad0e0d361632584010b1d009601283ff01d2029a6c1c64b0bc5360601682329aff15dc2c64d7d8222008a6bdc03101f603026bcc2bd046535de2bc858c9aeb084c0c24d73817a07040e582048f5b1f343d640f9839a03e405e4d718c9a178a6b7c21d030935b6307816305f905ce0bc8173040935ae083812c9ad3152416082329acf183c0b184969acb08cc0968d638e121b9e3da86e68e9b1d343ea86ce9ac3186c310868e9abf00e41c74d5d8e561f8c3e74d5b8c6a1332042c0950179020e042800f0105356628c852e9aaf155c1798051048935562bb83f50b1d350e0a3801d0cde03f405e466f821e0434102441f8b56107a211c51f0b56108a336c66d0cfa19ba166c22b059a350a6a9c51f083d1d263cb87489aa31f8c3db47418faa1d3235ac6b50e811c4e3ea87128ee71ae43a747438af2095a35ec6bd0ee51c9e35e87268d731ae43a147558ea21f343b8470f8fae1c3a360c6c10ea91c9639287158f9a1c526a7c79f0db71ef436d4d4d82ba0584011415b82be056c0114d4b82aa054c0114d4980aa09126a3c51b07a6107a6a2c2c702220a7a6a1c1110b9a0a7a549c1f303f2077a47ec8fd154212845494d41833206741f44cbd83ea07ec0ef42b5856a32f415c82a719910ad615a8d40997b32f46a0c2bd0552330a65eccbd0562339269fc445085e2a2a69ec439087a10944474d3b887610fc2148a66975300a4017802d1751) (ReplayFast.packedGroup 6 0x175c1514f1f87863c7601a838e9e373c4c0534f198006001412c872505213c5e390867a9c7704ac71d85e09e2b02240554e058af23812789c6d30e0d3c4604a82609ac700bc0958d6304613c3e24386269e1b1714084845e91bb237c46e84d711c521fe11985e10f4e1c2237fc329027e06121b7c36f0c5a1bfa43bc87f10ee299c21b887c90ef112c219887690ff21fc534843514fd3c2e7858447085a222a785c89708622a9a2e8c5d50ba10b9e2fd828b06120b9a32bc62d0cad3c2662082c119e108b6017822c9e0f029410481ba9e0b1ab47284f03843e0564296867f09313c060fc84d09d2303447484eff82b2060a768c4d70c561a5c1058e8506ba3b4277ec029049e152415c8efb80d236341184ef9834e19042664ef78d3e17bc3134ef581a603540114ef380ea01bc01144ff8d4613fa778c18f0c5a0cca777c2250a51183630683009ddb1a5c26b85249dd71aa46ac4ea1842210d47504ee98bfe054417546fd8e1a1bf2701c4331191369604a82291b492afe6ea8a1a92332a0448c88ef0946242a540ca811c062afa487ca1d13d612bc46748eb921e23aa50cca731432136449c4a7389ae1394498490f8956243a478c163093522be26b88ae91d723c453984ad11d523c624f84a111e1243e254849d121d05360a5814d13a53b9e0cb81d8823712b447e41178236045c102496589c2138c26a896491ff119424948a991fe138427288a891ff23fc27188ae86cb066c1b281d891273b9c450842711253b9e220842b15613b960cd82049d5303842cf8ea89dc7066c1a84ed78a0e39f476b80229dc316ac07184209d9705447654e758c5e39d276fc427088210e443b4d4389ce162434a820b087e3a146a18dc29a9f029410484411d0a353c0774edd826604f401146fb8df603ba76dc03101793b662328496840f049c10381b88def1bdc0dc475d8eba1e7a76bc197026a076a6fec28b1b4136e66dc8dfc9dab058c24c4ed382b21262768cdb90ca93b3e399867a9b871a5c6e14ecd88ca1a142664ecb8bfe0ba2764c3d31d893b1e0d082049d8b19f434084cf1d8707ec6a9473b8fbe06ea37bc6f70e75350e3cf86771a853b0601b80bc8de313943784ebf82b235ca75ec1fb099d3aee2328d668d7f1afc38c4e8181723a8a038c1e1197a077c0388100843308647404071806601c474f4eb98066364c0114eb782fa00cc75acd9300f515762ae83ae9d671ab42934eb18d62393a757c2251cb31ac472c4ead82ae0612755c2230a513aa61d084209d4f1a8433544ff89fe14b2752c2251cb13a8e0f084870cd91e163c2879a9b3708643568d9a8a0308642808e809d43033c0774dc9816a372274fc1970332008a74ec19d03bd1bee36d86fa8eb71e143ad4e9b842604ec6fc81d89d33065c09a81dc9d2f19fc342866a9d2b163c36bc6d70f653a4e1e38e918b321042747c63b069e17462e8868e9d1b160c1344e8b8d663a2638182329d0f1a8c295433584123a141ad83349d0b1394741c6970a493a06356852c8a071a8c2814e7f8276061a73ec0bb0286076a73dc62f078e12fa73cc0d108251f9632084d0866b18b40c7836f09ca1a5c10585110f321e6c39a8dbf0f520cd419981b90376195c32a87e5011215e42e18105014a16343d587130e4614d412b828f0bfa165c37f4e77806e02fa377c7830ddd1f7e37c87de9bb306ec6ec80ee9ceb065425f4e7383ea07fc0c14e7182ae0bfa737c5571cdb01241214dc39b861492735c5570485374e3568dd29cd315841d74e678a02399610c85289cc707ec0804e618c5612fa72fc21909fa14a272ec3d3083d396e1118e5989f214b2339c1a70c82133a2dcc39d08421a2c24c45b38b7219cc2d94e5784161492727c2231ab1140e2818e4e9cab1b6c0784e53812e03126e0c1bb1b821492728c2230a59393e10c852c9c9b364c03f4e4b8b2616da724c5251c8f1e843df46df8dbe03c2721c59904dd38de2ab8e249c5303c4708c6df0b6d376636d86f49baf07fc0c44dc38cae36e63d4879a9b5f37a46a780f09b3b087c6ac4d93808a011c10246df8dbe1f026c2c59f0841360e00b807a9af3084c7214d73873a12626b4c0cf01e1350e3da85b48fcf04742eb82a08fcb19542a286568fc700dc6a147e1806e35ca3eec2271c511f6e1058dc28faf00a46c943b1844e0ec23eac0271bb11f4e2a28d828f9b15146c247c7886636e2295c5190a551ef628d8e368c6718cc6ce47bb86e638423d1c57b1bad1e5e2898dae8ebf00bc6b4473f8a9235e207cc03101f10f461c283d08a4b1444292439587060e52175c37105d509be1b9826e84db0dcc13643cd870a0f32173c37105cd0b961b882e488bf0e1c22f439787060e5a1ccc3830731116e1c3845a88c70e1c231445d870e117225dc513097512fe28984be8823145c20847338e7e1cca390c73f0e411b7e39f86de83df1e8c0f746f78f461bda39ec7a30ebd1b763d186dc801b1cf4006470d8e7a1c3236bc73d0dad1b3639e86cc8d7f1e5c35f47938f2e1e4a3c0c7970f011da63cb87688dab1e5c36a47758f2e1dd23dac7bd0f751d763de875c8e231ef4388410b8fa6042a394c7d30e511ea63ee87da8f0b1f743c247578fba1d5a39bc7dd0e6d1bfe3f186fe8d871f8c36147838fc61e0a3acc7e30eb11cd63f187348e571f8c39547a78f6a)) (q (ReplayFast.packedGroup 6 0x3fae0498fea9ff71f9c1804ff9834e0d4a44fc05504852246448889f084e22227fbc33905413fd62568a1a9fe7004400b80809ed7003c7b54ff1919e127c4654315862a25b27f7c4ad094e28327f6c8d3143a12845084feb838e02f27eec0371fb93fa64bb8973072625e27f3c4a911893f964e7858913813f8e088829e9fc3075c0614fdf8cde051a7eec1d1028e007405e4fdb822e11ca7ecc13f05bd3f5e2568932815b25f445884a112f102a6056800301513d6e1e0804b1eb53f5621a8a069fa712ac4584f2d812a0302794c01704c91c9e0148f2c8a6300b439342ab855614c2740c3f11e5137ce2858e809ae30afc6b84de18a8a37ca378c3590de10ace1598de09fa303ec76d4fcf805a08ba0f7c37303dd3a4e0688e929cf7065473d4e7d8a0e39f26d5c3731b553bc61ad8ef09d0b082c742425d8c7e09727e6c0d91b09385e3528e169ca700e42038e528e8702243a14071842a01c276ac60f1da93f2e2a885530d1d1cde2ab8736955b17ec174488d911a29dc43d843514c921de7e58876913b0674266488d911a111c2188aac911b2274216888c9f973f2c7e6843108922aba7e6cfcb111e10bc44f4fcb888e111421688909f9315641d64fc7809e081269ecd3d1f8e221c2188a8a9f8f111c21688829f8b3f142238445087222227e2cfc5113e10ec4434fc5889210f454f4a5794ae10c452a4fc3842a03541024fc1863a09026a8c5791aa13efe5e18bad1bca2f827decfbd055e0b0466b4fbd98d20ac461d4c3998720ac41578c58987330e41608cca9e5b092c79680629f7717441504fb98a3e036410247f18fe2150a419c78f0ee120b641684a110650b0e14582c29de7168c2a14ec7819e10dc2c984128f7b086c3de8ef30a363b1a7dbc21707013ed62c98f649f670ca40c24fb1841606e27d7c211086a3bb27d6c3f1081e2a324a2c5190a3629dc4a284e514f93eae5cf83ff1711256e28e851b09c61364547494d8a32147428d894d12b613544ae4fa985920a7a7d3c43313c9252e15b896c9287252c1c489429f4b007400980bc9bc71d7c6f187a29f470e240604fa18852268279cc0271e7135960178d649f3f00c407d807e95ab147428f8add01be2b525abc37516ad3e761c480c49f37147428f8b4b01be2c6a77dc09504c9398e01f8efa91b7236c73188de91b7127c25688da9573123455c4f99974e2e8c3288b609f2f05140614f9183563e427cac5c10bc13e4e00e81468faf00fc3eb4f918a32146c26f8a7314293e3e08881469f1b103c7be4f8b871229a2550c475161d254e4a984d9154129ee28c851d0a362b1c55c8a9b093a0e2453d4adf95be0eac5b14f89881e2e427c3c03302fa3e1602480809657147428f8b2b01be2dca7c1c11105413e0659280df16d93dfe25b8f5294e3146428e8a6f086629c27bec0430a9e0e62555c4ad15553dee1c488829ef315dc1fa84b707910eae28e851f07553dde51d893b09b228e21d5c04b077e0eaa7bac53d08e53dce28d851f080e37327b8c51b0a3e3dbe050858507d53db62e682a09ed7005c05e48fb884e10cc47d4f6991ea10fc48248dd8a32146c46e4f678a3a146c6e74f63890e3d8634486830cc93d7e2fa8668922b0d9c0ee48ab91563d7c48984e512293d7e26c84df1235226628e851f1ec23d7c5548f67086a2262785c5190a3a147c480890b08662432543c20b1ec61492445c51d0a36135c272895a90f3146428f851d1e1621e4537843514c5221628c851d0a3e2a1c44b8885084e222a543c51d0a3e3da421a8441150d3da628c851d0a3e2a9c2158a909ecf147c28e8aa90a322af410181f7085a040403c8a709ecb1a742258de91ec7391c2db4f5f840614740fb851f0866112c2228a631ebe222a7b0c2030a3214740fb851f154e2af4217843714de225c7afc079020139a625184a913492a0630985190a3a12b45404e63894e291a457c641034e0d42456c0551cd122ae45588af115939460f88e6291431aa4728489b9142226a111c2231dd51dd637487750256129c22f4f5d8aae23c239bc27104851c06380873706653ca604585771e513d6e2aa83ac9eb314f41334d65857606bc6b24f578b0a0fa27aac08b07f2029a1e6c08b0aee0f326f9c2bf1ae206bc3e486e91ad523c617682448e1f18dc33346b78e1e1ada1e6c3f907991c9e6f98d808e2f183c4784531805e0cc408282590e2e1c4c3938703052214c41194f53821217142304f5182d601a27a7c00b05213d360d580c49e97004c00e80c09e93005c0604f47802600740624d718b8235c23e6c5790f99361e6c3858c9aa30224381870b0e0e1c4c36a87ad04ae029c012858d0b1e165434a8d510f753c661988f188ee71dcc1e64f45820e04aa79fc5771e7d3d0e3288d549e8307440624f3f8b5e1632370c72d0dc13cf602080689e7714f42fb4f39808205a40344247853a0a6c29c8019048d3cde04480a691fb1614050826891ef0fc42c6411b91fa2a4408d88f69e6b003c1c74f338af60f3247ec48b11fa127c25388f89e63117c797c6bd0e8d228625384ad112d226e44d884309422282796cd8d045d07be28b80d103dd3b7e76f8d3d14ce10ac43e4d558a8e08cc6c38d549e57005c05f4f298e061c2c38387410daa1eb41e680a7086e1632793c16f00d13c9602583ae9e47127c53d4f21823a) (q (ReplayFast.packedGroup 6 0x17141474f5780de38721e7c577079d3b7e3548e2a94bb1a74292426f81a209ba37ac44b086e2902379c8751dbe297c21a8a5c8ddb181c347456181423d5a02ac0550ac114b610f8528837b158c2a141718d5a167c29681f5084103ae1068127014a06f437986f50dda1b6c0b881ed01d515862b083ac90ff182c24c45d38a6e15c22e7c5d1053908b62a4887e824b174c2e7868e80c7018c092822ca16b155c12245c78b92171c3474e4381a2390a859c599046e1eea858c6030c02150a857c6ab064e42aa856c3290ae539c61918e709eab0e746b9874d83fe10821e6cf550e9a0f32855c3671f6d18c62b38630a1531a7c33250a7873a3b82852c699019a36b438d8daa8cf319e42db50a3803e0fa2036c605093101ae036800100d5050635485268177050405d81e09dd7089c13e4e918d3216da137c5991d223bac1374f178a2e0dcc2cc8f1704dd428609d81dca13f01fc022804b084142761d7804f1aa540fe025807ea04f126444d502586ce0c947db50118a1219b2802c5650c613fee0b18ed51ace227c7fd44fb89f63bba7f8c5630c613bae39e871e825f087c7754129825e00140944fed8aaa0f042b74a878d3a2a1a3decd4b0f7935c62a28d709bc300ac6f044678c12119a187c30f20213f3e30490248a57087c2954e798b3239e2789c5471f9d2b0e31c903e934f182481349998c1e401244fc561113d1dd608387748ab7156c5614953934e2662416c2491fd11fd67f68f131fe11fce4a98a9a8027004c00c80808fe31fc441687f48fe31fc43f984a710551fc6256849f0fe140c62a19035206212844094d3f887e10a44134aaf93e627e421989fa884b2abc69f8425085a2a327e4c04b1f9126ae4d589a5094e22e2844c39d1da92ac62538ab0955f34fc54f84259a7e10e42128aae9f431a1c345849b133b07e426641e583ca25fa0dfc1bf133a10fc7d05087a10e422284dc97d1162405e25689809f4f086c0c14e498ab609022dac69d1c9216d245dcfa71176127c45b4fa7895a405a640c9ed1f4e27aa5e0cc81049e09245e04c81979e092c640507b993e092c5f041bf934606fc4d441e583ca25da4cec99d0866266a6ffcde71bfe1d0a530d07b14c13cce0478f32a13308841b48e1e95531284554509785be0bb416e46bf820e1afa6c6c02900ca363411950958ab6090a849c5c30bc542462e085e2a11f04fc0c14d3b9a76297a734ce69087211144124e69904610ec41849999332265424f8992934f39a44d3508ba11e093c845508f98fa092c5e5508d8b4636a4833508b84922efa534c42714d142264cc8995095a22d2843d087095212ac45d5087917212bc4d54d8f8052363c11850859a960622841c54704613a562bc80891d2a029a647c041007e323a155c08f05551d763ae8e90a10327f425688c6a0ff005400f80c49a7734ec53f507d832213647d8507b88662972806c8d3095627ba05bc0b1016e056a7f3c1f303fe0402556c4e3151d1ca648784ad1fcd12f6315819109be12f22acc21f0d023562199c55920190b0e39482c283d32ab40f48332a0f313cc3324dc1842202942718dc0a0ef05140f044ef89de3bba0dcc35d037141d62158aaea0e70aec63448759dbe34f443a5055852a41541a75071874e015a837c42d1129410634590411de5226e0b3889a9e57003c795506d85820af462446f785161bda835c2a919ad247666282b11a050b960a582e4921b2474835890d122d41ae25684a71579243624f890ca0d3173414f506781b21072832c0d500ad36460148d90a0c711a424b4a31946a28cc26b8a30815306c405449199b9e1222475c8eb1231418627384df152d11be343868b0bb211bc011505f8afa0f9a82ec09301220812429c855085a214a82dc57f04c941661458eca934f26ac24e89a6a0af0274102505583f20bf2829c00f002e0312828c4f1099106e631584df032206e251cc4e109ae28e2827c4e30fb540fe27a903ea09b20342a1504b846e3ba2705c5510add1f7e2238e928b5b14e429e85ac837306e43ef8e0aa09313cc6d350479386109c4e0504585fa0bec0af824288cf119c24b504383f2356a3ecc037028d0dbe1b7862d06b61f6432a4ef18aa215b237bcef106b6063c37b5041873a4092779c5a71de540fe235889ca07b13e4755503b8bce189a81cc497092605841d650378456175c2a150358fde150a819c81b0a8540c640b8542a05f0724062502d82ae0c8c70e502ba056287424e8a10a05712a42518a0ca053353424c502788ce37ea812c4670925408e10f852e81cb0394102502182b23b62749c85f085a216a73dc09904c91d6e73d875b1d25407e31581910caa1f7c0dc501da03a407c502842513f1407e21c842d13e540764f589e5084e278a80dc33704c513fe0b18300844b089427f47a58f4a149280cc44b0866217a80bc4a1134d4056025841ca0270dc42ff8ecf1dd140460a58aaca01f19bc0b2500d873a16b2805c4a51421402621784451409401e328864d19ed40160b182fe9fef11144314fef8576340a789cfef1fd9267e08c8ff683cb10cc4be40a9805a02a4789822e837f109c4cf41bd837a07940df4acb88ee359a378c6970de12b0e44f80550b563f2248ecacb123a12845614871948621c421a8a50a007215c4299001886621527ffc05104893ff62b9832b0105) (ReplayFast.packedGroup 6 0x20ac1de83dd07be150c08f8ea90ad9047e28a85111056008c0d08da72092120c56085dd148e0a64237874d023d15ae28b8511104e145455383ad16520e2c1de83e088e3068401143e188ca3f3c47f84950d0a182c0fc8d4d0a860f8426843ad9652145c28a85110ad62a9c4138a67075a1dac56d8f1d09e21194305863908e2150c1ec84c895b70ed41dd8ada8ed7144428b856b075a145455388ff165111c62388b9a875b144428b856b0a2a2a9c2aa876b075a2e6e3049038875b144428b856b104e14545538b29075a18e42a1800f0ed60e3c5afc3d920a11dae2328b288ad72ca42b584650ed529e6779841b08420f740ff887f0a8520ce2cf8e0a8ed72ca43b583d30ad620cc23a8aa490672ca43b583d30a2a14445378555075e013c53c476b8a2a1444537882b0ed62a445af843b087a14dc29c8abd1736225a2b5cb290a2a14442b5882b14de20cc1e983dd0ed62a4421d843d157a225c5af8539173706f44758d5f1e3a37425afcf35075d20ce28a85110ad629bc594883309a207ec53cca791aa520ce5948a990a2a14442b58a6f0d0e354c06c8897087a20ca2b5cb2916a615ac3458687082a3c0424b456b96a60e945948b9b03fe354c1e9856b16be18e22b5cb53173612441d2850f0d1e1aac357856a97372d4c1d28b29092e1a1430484171aa62dfe1ee83d316e3150c5afc015071d105e0fd841709a12d4e24a849303fe1a2c2104b47a146150a594cddd162b144c2888a1495ff106c20e868b15db07fc24d4aa5883610743438ebc9533132426586871d852a3e7408d808fcb069c3f24a8989a207ec20e4a798a2a14444158517154e144c55b86870b3e3bcc55e846b08761324419c4f1152118e631c863d0a851df62cf8d528ef30364210476b8a2e14542888a91154e29bc21d843d157a3f3444b47678d16105424d47619cd2207a3aac5530c12150a231c0e100450f4628b8513011e15ec1e8417188c605c4081474b80960efc04046cd806a0efc81f44e9812e0302229c26b050d0f2e2e085130a2a116a0c9c5130a2a1704081883308b5040e28985110c9613a2035c103076601ac1f68f1d0ea9040e03583ed02062c5478f8aed08a62bfc0c983ca88a73c7c57685170a2a14446af83bd02d62dc4227c4b300821de435a839687972e6c1cac5150a2205ac259887b0eda1de20c9c06b07fa11d45d0406b80d62bb40c98b5308a6040c58a85170a2a14441e1816d09661de43be86b50eca11342d790bf072a2dc2035c19316a6114c0818b150a2e1444013806b089a16bc15b824f14f21d2c1e586c70e0a1d9a1e5cf3916e20ef4227406b83262d4c127876b0d9a1d843a0819316a6040c58a8169004e114c28b85131e7201ac0348b7101d2001c1de8aff0796357c2038b7e94f31c3401382b7049e1d9e8418ba4896b024404b8d5288c7145c28985770791064e0818b1503262bb401384530a2e1444231874b0e8e1d14366877f0eca12d422685af0ae638c41de8b2916e205ac1258f3c88c7064c57684530a2e1454231819315da114c0818b150a2e1454288844f0b5e11343b3877f096a38cc2b88b290aaa0e6c5b844b58a2a1444309816b0969113e1ca856f0aaa2dc20c9c4530a2a144401a844f0ec21d9c35a877f03260f0c85b808094cb00d41e1807e889f00d422985170a2a1444226844f0b5e039c1e180830ade15cc7058fed02ee04bc43f909f154d1d8e3bf84b2872b145c28a83950a9615ba229c4530eab0eec576474f8eaa21ea229ca6515fe0ecc01a8ba50a2e144c28883b516e23c7c85f840716fe15dc1e4874f0ec6114a532c103162a29943b383b3006a145c28883b521822dc2532c5130a221af43c8887b173611d45d081b109d521ee2898515020e11720b8c7410f19040e5d2817116fe42e443d810288c70ef485e41038a2e144c2bb83c90ea61af4231878d0ef200ec28a8511090611f42598ba11736059c27584e91efe11740d58651168e040c5af82cb028d21ee01d83b307760ed45768b7108fa42ea231c5170a2614543a0876d07920f2c299800b08c611f45cd4171890605c235cc113004505c685c85130a2211f435c8ef902e216bc43d838914ca29dc1da83bb16e242fc5764a658a2e144c28a85270a5219fc34086a903e607d42b584970aaa1084552487b8a2e144c28a8511152e2a245478d970a520e740f9849482e311f435c8ef92172144c2888171152e3acc54c417188fa1ae477c8389080e2bfc0b8887b14ca2bb243dc5130a220eec0748a7714f23c1443d4a6588fa00ec85d41718a2e144c2888b71076a29dc532817114f142ee2aa8f25009615c40408a958c0a37ea35cc47d17362e9485c803b0a2e144435c8389080e2bfc54a90bb076a0eec5b88aed218342fc229c45301ce40fa85fc5af1fd942ee23e90b90076145c28a8511089e113407380e90b5e2bb42b78e0b0106154c84f8dfb14c52a563b0876b0eda1c3485d82a51b011ae601d838f08fa2e6c85c85130a2a1ae43b7845b0b7e2a5235cc3b30a2e145435c8f1f077a2bb485ecb711ea701041cb4a9597362e945d085130a2a11747a990bb02062d1c16582a316be19b46b38651152942ee289851508ba116c7a981030b7e0a845a350b989062e841fd8ba4a16f059c25941938a2e145401e804b072e2dc2046c713011a09640c986b2851f)))) (q (q (ReplayFast.packedGroup 6 0x4112147c109051d16a680782048b2f00b4547454d8a6e15b229ac53b0ad914a61148eea8a4f3b5444f89988a1f181c17e44718aaa0ef42b8446b9d3e076211cc6b7047111662bc858e88a30224359414f887e2812046c14f011a146428f8b8908ae2db42288ae9078603ec43b44578a3a147c1de83a888a302347b98b7b1712103c1db8b9f029e147c2288f8b1f5911460468f7316f62e2420783b70a32147c22b84510712299a228c45717120edc228814f08961f5c5928557071215ba22bc08d17122e7c7b98b7b07e2053c28c851f155d053e0a784518a8e2e7a0a7c5af011a3dcc5bd814f171211445748029045e1c1c3d68b9f0aee23da228c08d029e11445c48f7316f6147c1d583c316da103c4c84451811a3dcc5bd83b3173e15dc0a785af1abe2e241f6858d0f6611443868ae9005208ba0a7c51d0a3e053c5c4845115d2092c1db8f8088a30eac1da8b6c829f02345c485af1ee62dec01c8b9f07e215dc2c687ab0f621ad43a08769029e2ba41d583c301f62db403f840f00923df4592414f811a2e247b98b7b0a3a147c125824f164a2d4406f8b6d081e1144799805b166609c470c831f1191042e21b8a04811b02345748f1f081602345748afb005a3c7c1f683c3006a147c7ad8b6d0706146428d83c51ee22ccc5cf8b890112151c2bc84711b0211642d78d770f561ec438986d504b2029c05580e7031e21e403f888d007a18bc35984bf08d60a340a7845702161e1a22ccf7116662e7c2bc854715f602240468ae9005a3c7c5c483ed0786147c7ad8b6d0706146428e851b0ade21dc29b85390a96155c07383eb164a029c00e8ff300861b3c23988990d6614d422c8b9488e3022428c851f0e161c1c36a87ad014e35dc07385af10ed11be22589a08407103c1da848d14c5023657d8471174615241018b7b011a00b4117870b0daa3dc45998b9f1bce2e22046cf711666022423785490b5200b4568851d0a1e147c1258b2501be2db41c185270b920fb429480a7173e2e2436785791d2a35447008dff011a14d432686490c8e360414685970a9a1c022e4c5571ee22ccc28d851f07ca2e7c00b824304d637fc5c4420388e22e8c2a48afb0a3a147c2e4824b164a037c5b683c500b22bec10181f70a3e149c2e58b8902020fcc2078f7a8b97080c28c81f70a3e2e24080840b10e9172604583850b5200b411787030e161acc36586d508d62c442938067014e0ecc1f68d9688e311c42d4c51d0a3e00fc0208f8088e32bec7d58afb0b522dec7b88b33011211ec5ca838708e116a657d8385011611c6294846b08e114a601686bb0da6029c293c0e9171111c62438b1088d7041c082846a88df170c2e0846b96863d9c5ca4461887e2972184c5c108c102fe2038039017d07a6184828b0bf618b434985dd03d21f3c30c41e98e561cd40f442c385861ce2233c3631c4110663028492882f0c9c70a44158bce150a1efc5a90d1d0ea62aa83a880d7377403543dd8cfa149a1d6c21d03050e960d2847086ef084c0c1406b80d6145c2888a04823f1cec32a406b874a0f7c1d68377082a01ac3408511023e106420b87610a860f746a980d91f8a11ba20cc3a5083210521efc06b074a0ddc28a851107be20ac20a8ec507ba150c3bd8417157910662788ec8882f1abc1d24415962a0dde35883a480d70e94358837700d6172c1d286810cfe144c28a8511156e10541ce8a771bf6244c2f384af158d0dde03585cb074a1a0433e841707a60f7c77c84cd113a07c40fc852900d617ac2f685cd0cfe1454288846715822a444ae8a4714b6139c1ae8b4116b60a2c52c837705f9105e20d84171aa510565768420874b0e941efc48100d50e963a68ddd00d6144c287851107be20bc20c846b073a0e9420a85c70a8616046b085d288d71d34035847b16a510666ee85110a260f7c417874d00d6106457f841b0b963bca20ccddd07be144c288874d00d60e7453b84190bce269c56384af122510666ee83df0a22144c4178ef30a220f7c6ee85130e9a0e741d28419105e143c34786050ba6150a20cc74d00d61a143438d5303fe11ec24b43df8e9a0f7c2328a9887bf1d346ee83d307be07ec20c8ecd08d50f7e1e983dd0e9a01ac1ef87670d0e1724210839d16e11d9e3a68767073a10842328fa08ecf143c035874d0ece0f7c5bf47678b9613340fc87670b8d1dee28985110a2a2adc2d3877b07a62a4421d844314de225c1cf87788ef7144c2888515156e01ac23d8a988edf0c847db476b8c72150c1ee84ce8e9b37742888515141915ae0d38641069d130e195821d070112ce2aa8f24893718146b9446f94be21f42218a7e88d703640ff850f0d1e11bc1d2839d0a2211ac31c446f8936130c20d446b9046207c21e87ec87bf169c1d28420875b1a0433f8f54823f14e429d83a514f101ae6ee856b075a2ca428a851100d6047c1ce83a1105611b4235838b00463bcc1ef80dd1aa5047e28a851108ca20ac236846b071611d47798aa508420f7c231406b8a2a14442b583ad00d60f0c1de8b5307122a441d98517023e1dbc1e58ae516d201041cb87470efe12cc0b58b0d09062e4c1fd8b96823f1454288856b075a2ca403583bd16a60e2454883b30ef612c42598613023e169c2a9856508422af40ff80d90886409a08fc5150a2220ac1de86391512184c1c585150a22) (q (ReplayFast.packedGroup 6 0x8ac113881b102a144c0ca830f204a201c14582bb0276309a187c529019a0dcc00d801500f60c3c3f74b478456089c40d880909fe296c40984a70fdd1fb61fc8b3b0036005426187ed0bd601ec40485290456089c11b88070fde0a2c02d8bb8967708ac11488211c6a202a187c20d061e0cc459d43f99bba0fe259dc529044e08a411b805b176d20960358b3a87f3205c1fc822b0452208471a88251c2e1fb465587ee87f3205c3fb88210a8214fc113853b104e32346448d730a0a41fc4078b4717f6322c1fc8c849ae713cc4104c8d9042134c26c8d731029209e2948c8d104e2022229c4530a5131464098c510fdd35ce31a8dea9aa30ac42e1822c96b301ac5ac4d3f844e321c1258f1f17a5341e10990a08d5b1ab47524b258a5e1432413c2370ff12086294822b0042089c1148015164a0a1466387f9103a08dc4108b43069a1fdc33e8cd1104e201c0b3835d024e051c6154821964a14a466387f9046e0a141158227101633444108807051631ca668c7ed0a69331e4048c8d8456089c27f8a5b0fde204c6078c51894e206a607c22b044e31425dec285103107ce0f98380974b085c74e4b258a5209ac1438b25102e14a4115801b044e00543578ba5181e1fe4413816700f62ef46468809046e2ee415488070fda32ae256881a991b059c2a0822b0a7e089c29d84ff2061314619082fa977b14a41158227177a08dc2b48809103613fc253881294b708ac1138a5a981f1fa43fc86af00b6209e2948541045614fc113853b103a40d410e84c3104e0e0440d85f7100e0c7c2ee8809046e31e41548c8c974b2c9440b85410a7e14ec82684ab206a12a42619032964b14a41358dd3050d20c6190856c9053087470f482784562c923f6c22b064e1fb2412c80710160d5c3fb4821900e20741ac880a8fe308ac11384ff0a8214fc29d82f905f61fc2402c15900d91fae34e85931c223a82294c7f9100a0a043f588210a52089c1ba8f1f2115208e1fa8401183520866ee8805174a209c411882108662092413cddd100a2e944138829084e20c2413cddd100a2e9469f4529900a09fc00d8227002a14a4845807b098614d23f6c5f305b114a629483210a6914a6294832b0a6914a640285290a6a0c9c62847eb900a303c40c87eb0fda14a44138535064e130c1908c518036005403d822b0fd2202c40388090fde0a2c02d8bc6904f006c113853b002a422c03d84c30ad91fb660788190fd60dd462847eb9bba20145d288270fd61fb2413cddd100a2e942258437104d314600d8227002a422c619c38900fd1fae21987ea981f09fc4024529845608a41a5834d03f61a1c2944bab97f2092c5d54ba581c616ac29442d79a0e0ac46634139845604e41b382d6974708ac5d0c13f05b52d6e0d38b5a973f169413e465b9dea02bc08046598cb619c432c4b9b863242aa563c6850cfe0d7c563834e972f394405a8e9e972b0dac6f54b93869e0d2c2c18efa97132a0c4a384df14ed2dfe225843f10b92dee01a807e96e318ec31f81bc96db302466b8e0119512da66078cff036231225adc22b045219041a94b518c0e0bfa334c6850cd11d36213874c96870d8457d4b4186ea3142599c311062e2732594c3052095171626c820b0d2e407a084c5c502112c9609f832505ad2c561928dec962332ac15b8c32961b00b43b44283850601fa57fc1fd0d1d1c9607d8edb0fc235d217dc60705f50426084829186620a443928df695f7066c1a54aed805a022c74546fd8a8e15dc37e823295d300a42a38d87045d2b96342867d0c4d2b6e34286668e9b13543ad473b8e9a1cea568c699019e10dc2c98e288b6b08442da4ac783e20e02552c21706d6387a0ddc0a503751a8e0ac84948a571a8c2954a9983f207cc0ee4a918b3e106a211c0e30845245610b8914951f0c8c7564a89887e16242da4a7f82b23eca53cc8bf095626fa52dc31f05f1296621989908f4b082c26c87a48f7b01d43de40e5a0ba03924d5c6071ded257621f84430852223a489c1d31cc924164328fd5143523ee84089f891f3268c21a89a891ef04746b348bb82ba1e1a43ec60520c521d67fa88d0905f22ec4d5482b82ba125a40fc6050c1e0cb2387c6a50e1d1f3e13282610b060d3a3e0c08b014d09661988f4f04b11ec621a89048f0f181424b478584161364292477f849e2b8a3bdc24f17a501863bd877f109e018441b477f80be0174458477b92e6216c02d88c489ff183c27f476f82de3cf2126c03f049a3c9a260c58109820fa23b1c0a10b0a09923a3c7630e8d1d861ff84010ec2334c2418c3a8ed31704116476187fe10043b0847519a51d863b083ff0802334c6688481020e335c0b585308ecf00343bb845e8ec30ffc1f68f1f178d14c616085308e9b0ac415e82c1186d1cee39d82af0576332239dcc51055230f2370c6071ce10c3e0a586e1061d1ce621f8a868377063c1ad81ba89871aac261473389020772395c5390ae11c062e882a28d7717040838e3a8343068423684ca8d7309dc12145b9842a07722c7c0d90b720e747f3840720cd079e01986b881e715dc1f8858e81db03b40f380f28d6f1adc48b88f90852240a35bc8fb1ed112fe2928785097d19562208dc08c93090411f85371e5118be39987c083d30d640f445eb8d561dba2e5c2610132415a2cbc5470b2d172629b853d0542) (ReplayFast.packedGroup 6 0xbc3e586e38e1a08ca09cc2c1005e04845cc8b451ece04142e1813907de134c28e851b0a3e184c540872b0ba604ac23986e3003a1ad41f5840b08ae2dbc2038b7d171a2d1e1da8f8c968b147428d8b451b9e2e6259fc4d309112cf625084ab14e92ce60b5816d15b12b1e59c8b3d081e2cda54dc6e90f9215242f049f78c96193c5ae494d8d121a0c7af43ef87de25345634955973a0ac459f494d87de134c34486830a3627dc4aa894d168e19942f7849f15352d1e1f789f709b224aa55cc145122927de28d83ef157227da5a1c01700fd2bf62698f60952f0cac77b495587de146428d894f15462a5c26f8950929f2a744aa84d7129d2b1e28c89f895731a242698b94953b13642728a9c9563205c51f49f793ee135c4ff4aab85822e72544ca89162e0ac45804a8985820abc5a442b382d60aca53fc51d0a3612dc55c495b840214640fb851f024205ac0c186b687fb003c7a443ef87fa0fbc1fd83f516ed0fbe5be83ef17190ff628d851f1b9a256c57e83fd1719256e1fd840115ed25364ad894c949b14142f78e2e88c3135423045e98d161a042d385a30bd2189a0f9c319158e415417e867d03e528e60188eb48bd317a42a1481d903a22742b489079472241c24f890094731284555489d94c61284474481d954e299c48185691561206e1c48a828bc7170c2a2864d0af2178c3e187130e46096240cc0dd01c23b723f2c2a3053e0b144574417882e057424a434f834e1904457834f0ec6078c3f24817947228ec26d8a4c902b16541b948138c0a189a408c69d0b6d203e65f82af188106ee10484e703751ffe00a87fe901b00543fc480b9a96060a404c0531f8d201e2b385428fdf1a7472b47e989c21182390cca7054e0dd465642c3858637f218dc31b1d591c6e282866c8dbf084c0fc81d90d8702bc05a8d4a8cf713d40ce8d068c5b119476c84f32085015644f841f00a918260c8820b097d150622582111b5d14d621b9000890b00e420383bd071d105e2498ed50c120a7a1bdc4071b6e373431e80970072394c0608dcb09ea16e423e889c80030004004812a86f314ec2ab855500ae008a1b9c4e115110dbe106805d0dbe3a42199c0271ea10be646d89cc827308b46a882c1160102f66b08583082900860178d50803f1c6c6d6401596ca052400d8227002a0be401087e906ea007c40d81390fde01ec1858b8a803f00843f4848502920d9c3fb801f002a02f41ba82f916ca006c113830d17f202944078c7d01d230cc5dd413980421fa424281490a5209ac1b387f704120d7c405818f06d22074066837906ea0dec14382f906e60ccc409851502a21b0c3cc852f102e3a1422385691019008624282f916ca05241aa852906e6150429f853b170e202c29a830306160c3481a881b043604e420b837b050a1fdc40e88190c5a165434a80210666204c28a85ff0cf61c8472188111c9e0dbc40b868b1a86203c1e9850086df052429d86270ade0b5403c81868667181453f82d50c4d008640e88190d2a14a42ca87f70436202c13585410042007c29f88150c8606a41b788130a3a18140ac88050d1e38747dc83331f910dbe26f85130bfe0dbc2ed8ba28a6b2d942428b8710160be4294814906f60da41ba8285103a206429a862d0b2a1a5418788130c0a17cc313448585f2201c1828b65029208ac113822906ea31c4157828b056230a44058c8316b62d0c1b188150fee207424282fb89be31fa17ccb650456006c113801510122d1c4038b0905f20bec3f783110a6a0a143f4807b17152d1e113880916ca052400d801517062d1c5ba881b062e14d414287e900f60dd45c5c05b17752e1e1af81489707150429f853b10122d1c81a4b758456089c18e82fa96cb14a411b8cc6968f08ac113831b05f12cee142856e965f0e242864b0986ea0522394c6130e51208e1fd882295eb18d483c46f39a7a1bca354c6a91d4904e6192813895c300b439f4a5b82aa3d5a20bc6ab082d02fe04b80be80d701ac584482780d62b82410c06b170d1fb60358b2e8fbf01ac57a47bb80d62e2a393c06b16e919ae0358b828b3301ac5c7450b80d62d9206dc26b0a52036a281c4371c9513de2128d3a88a742343bc43f987661f7a187c51520250b8e637824b178506560a4854105a2188c2fb41498ff2208452d83f9050a1fa428188170292203c220830f1a7d052652d8b3b061e0fe4410852906e608ac113850b09ee114c74b8513032a1c9c3f480cd04221fb4051866b1022166421a8ea10df61b640a48dc50e6a0c043dd8da105c62022335c7ed07f2296c39387e91042142c350866b0d0e114c2a0853f0a76209c223904d080e0ef420d4827861e089c4138c868fdb20843f683f894b7296c59d830f0a5208ac11387f9046e31cc1458cd1100d296e1fc822b044e202427f85eb14b63142393c3f91be62082187c30f168e203a187c3f910421c9c2818817061e10fc5de4b4787f220846f9830e8e4f0c3c1fc88211be61c9a3f6c50b1d451c9e407822b0452208471a880b061e039c1fc801f044e140c40b87ed066231d466a85470ec2301c6bd8bc7007e1c9c25587d68fdb0fe441087ed0452089c637801f1af62f0c12587f88fdb1424751450181b2354a27bc8210d420fe427b881488a70fe42808816861f1fa43fc83f91042114c35084f716761fb45a38529046e))) (q (ReplayFast.packedGroup 6 0x4b424082b705722c5a0b6c7131c0904b60068483011901f628c851d071223aa006c3ef071200343d9807d169605b4346800d0d06147428c81fd040207dc03e812d030a23ac31385f31dee2c0c3d98b4b07de134c28d89451462076c1578b351b9e101c1848b4c825b00343d9807d169608040968b1b0d1a0bfc341845b0506189c23f82cd169e2cd4246839b1e5e3c32141c45b0a32147447581670505116e00687b300fa2d2c0b6c3b5169901f60b6807d02421792141c5df0a32146c4a2813b11da23bc26b88f282db01f409687b3163e09242c685190a3a254a03ec7b3001a134c10085190a3a07dc0fe868d030a23ac77b807d02da0a0c0b78ad3010603ec0ed8533161501f6346800d040204b417f87b309a607f40fb85190d1a003428e8201030a23ac77b851b1156076c1f780b91cfa1a0c31385f311ba116c15b82a7160e2c046e7829f0032101c03e894d06122c2a2f2c4870dc5177e2698f628a670ed44a2428382da2c1a096c5570ade08d43d98533050625340964283809239b401a82828a6738cc346800d1dee08d43d983ef040207dc0fe89451cfa177c0c28f850a6604b22efce330b1b0034341868d1e1d14ce4a6800d040207dc0c486830a321474346851b11d6189c77b85f3146214cc29188ef14de265459c848d06222c0c23f8b4e8a672d34571816f0efe22d222dc00d0d061a3481d412d801a08040fb81890a322d2c5b38ad50a4605bc1dd88ee801b04b428e851f001a037c4af853316e615242c686130a362dbc325845b0f5e1e9c2ef888b0b822cdc6e78b6a88b704b428e851f001a037c4af853316e62dbc32585570ade16bc2a483ef07da162c484857716c504b61f7838902590e36019814682732734517849f146504b60068533071a3e1c09685190a362bf422d8a31077204e222dc00d0a660e347c3845b0cca2534344445b871a11f400685570a66146c28f85e505da23c46a280170a7a0fac34483b708b51a2628f851b001a0bb41c68d450a7a155c478801707d611f4299830908b517961c6847d001a14cc57e81210a32147428d89550bca0ee42468a6d09ae29ba332caef05622b5a2c6ce3300190e36096820103ee0e340c1800d09a6146428e851b1c66188c24484550f8a2bf451888dd094a12ac523438d801a0fbc0fb838c8a67188c719438d9c6e0e347c28a8f1c6504b6006812d12be38ca096c3ef071217cc299812d059e1632096c5330be6003418e8e370cca155c12280190a361474269848908e616fc0968919058a15bc10081f70dfe184c152851f01be14641dc881d158e1a247c48b808d13192c589810515361f52332caef0c962baa299c4d30d121a0c4a382d10cca14ca53ac5570add14ce1f783890a660fbc1c68389001a080428c851d03ee1bfc7c2894d13ef2a0c59e88f2929b0ee41da8ae2928f134c4a68947024217924a3c00d07de24642f983891c652466269851d0a36246416e458d89a627dc7cc412d8a3a146c28f801700323dd41f5400d8b1a257c3d9812d0c46146428e851b11d629ec0be85d30ae611ec0068a7516d612dc53b8f2314d90036269851903ee07f40068b0f170a148c1848f7303b62be40d88946801b16bc1f783ed0a32147428d848d14da29bc25b8523001929ee10081f7090e060a3d9c51d0a3e0ea22c6c457025a11ec243862312be0fbc1f682010a3214740fb851b11d6060c2e985730b1a29f45b584b714f6128c3d94a7d876a2e1428c851d0a36123425b8a7f0f6712a455b458d8b5e115c1f783ed14ea0ed4006cb0b005e0e0c28d851f170a2ddc59081071ee20fac0218b31171a021c00685470af21ecc2c64a7580b2134c28c81f703fa2c1c56f8f7303b62bcc5b381b10a4624ca4afc38907dd0e6e246839a9293146428e87f4928b146428d8b89128a136426b89488f971f2c4e347d382fa020a3e5c9c909ae273a3e2c51b0a3a2a246e78aab161d116e28c851d0a362e445c28b770a92170424684b70f962adc22d8a6d0eda12a43e185de8613146428e8309081e2de4291848d14dd0c2628c851f0a46299a09cc51915c60ed42918a32825b1f4c096845716e504b63e9812d0d061a24269866507de0fb42a4838908ae2c1c5b7847d0c962dac2e081390bbe1f0c3e287410eda1eb44848b63096e0f3c005830892133dc47b98b2d0f9a2bca445c5490562424a3e9c12d0dc71a0c34484d30cca0fbc28c851d07121b8c589847d173212342f287cb09ae29bc1da8b8c8dc70fbc1c486830d12134c33285190a3a1b8c58b847d0bca2e7424687cb09ae29bc1da8b908f97146428e851b14da2adc255888b02762422371c64b0bcb0fbc1c485190a3a146c2f28abb158213642918b3d12be1b8c48845e587de0e2428c851b0bca206c53e85230942136447989490dc704ec58545e58a32147c24e8393156514ce09c85190a3a2a14562849d159d04e628e81390952127c53a41398a32147456084a3150504b609685470a922e9a096c1210d061a242698665027214cc7b38a891ece2d24082802f07de08cc385838908ae1ba45b9812d17223e441da89f08a67048459f41398242134c09c8455091104e6160802f02722c8c5938f671632170c3e987cb0e1a39141ba8b1c82730fbc1c482c1005e0fbc1f681390c962d143e985e50a66184c2b985af0b161b8c3d94b458582) (q (ReplayFast.packedGroup 6 0x130c04143498786020c0b680470ae615bc2a98ffd043a14ec243818484d30d24134489d8c6a06a244cc6450ae120fe41f89be90ab2dc40fe4853811601f2390c3b5091a041c2e08f3107350f3620783cc82db0f0c5bd8285006a0f0c04088530ae605b42a9853b865621e21edc6af0c8905b642a88530aa6155c2a8853b07862dec01a808104363d6c78f848709023b4c14285730dc2188c2f7818503f2054c6a5816d0611092640782b7054e30ea0d3c3db099505b629c829f114202c4043853b01ce0fb420581a707b637bc197834b113a22647f4872102da327c1248cee8e4330041248c0c82db00b403e80a702da1c8244ccc131132344a44ec7d519020ed444e889919ce0924648489d97fa0924605489980fa00b40538b1102db05b4367485587862dec42a85f3110b0a142b94855878600d442980810aa621542b990ad10f31aac3134855878600d4040832510a9215e81589ef13ce127c4f541a38346365242ac3c316f600d44298081027e154c2ab85390436386c0c281530c660b6c16f833b0545214e1e18b3b16f5210e3138601053d20fe4e4849d138920f661c83b51f791ef61e18833006a1ef23d2c87f00da1e92404c8530862111c4d0455d8a0a3c7a248c4910ab91d763ae8e848fc7272425489be8fc33bd408047dd82ae07da3dec779213d069e07f80f701423dbc3de80810a36069c70647d58faa1f7442889950ef229623eec445085e21543bc89a08fab265c4d48857085a1de44d145858b0a08a42a990b10e5638b214ac755205107ce14a835f03e51f162328b5e8f6711942788ef88f4b0f0c2b84337866e1f9a3c0c15903091dfe06d827c8eef09c43b1472580a201340fb45a383f6372c6a085a308411c06219883e829f10a40a746ed8d320c347658d5d0c311bae04e81f687cf0f9c1f2858109991b9e0fb8e9f0dc5000600088088dcb000451c45cf8002173a371c0011fbd1b26000872481cb000407245a9800216a22e5c0010b951aee000870087bf00041ef468f80023eea346c00120b9049600081248b8f00042e3468980023932341c0010dd905ce00081728cdf00047e1464580023f2a319c0011be1174600085d08bc3000477245df8002369208bc001022d14ce0008eb88a3f000475b451d80023a3a28dc0011b25146600087e088bf0004319445b8002388a22bc0010fb90eae0008dda872f00046ef430980023582137c0011b3d0816000866e840300043f141fd80021a3a0fbc0010409076e00081251fb506ae8588626827300040e08fde817b00042bf80bc825b002c00280a6811b25944a7402b881e0e5a006c23704dd0006015800d011a04b420480010402146428e81f7027206ac1e18483061207f447581db030907f60008683061204b4006808d09060f0c0d58139005610240fe868d0c4e076e0ed828510f10c26096800d011a000424183c3035604e4015840903fa1a0c28c851d0d1a147c2b9862703b62264785830909562af42178aa6861329c42ef41db80020eac2468b6f15e62c1c6f08b56835704e4015800d011a04b42028001075607f428e851f16e62e041da848d081e0f0c5314139801a023423a802b001a023409684050812076c5cc8b790b2e2be2015c12d03fa2e445c68545005614cc5c2402b83fa2e442e0800d011a102457b800107562d9c24684831616041c01581ab08bd04b678f800080fb36040168f1a80d314e42b74009864e189a000c00d011a1204000830915dd0006004868d00020c0c34181fd0c4e08040fb818900f90026346800106061a0c0fe8627040207dc0c4800d011a146428e851f02de116c08d8009090601a4485812d12010026000824f03b6003404685491dfa00240208d6308ae120c5834001800204e4184c549001a0234241847515a62b9c01785c1020e06ac22f848d08ae2b720d5c1070b82076c006808d0a32146c3bb876d0dd61f0c0958d6b0bc242440d58a810c8a2cba09cc00d011a1204577406983b60034046847509022e7458b8107091a00a40b5812b16561b94363806880030c240008138825b109c5c84001800204b44a4820103ee423a096c1db001a023410085190a3a07dc09644b183221e92096c9cd11b6120c0c1406585023862000c3270c26188c2b4845700022e440968b170712256a000c00d011a00042e0812d08ea0e245c2895b161d00062a4802908b6076c006808d040207dc2f087c30f921ad437486cb0f0204b40c184b11542076c00685190a3e05ac00088d911be23847da80648963076c258866582d61aea258c1db0a3a2c1c5858041091a0e5c25884331491177e0ed85190a3a147c5168a670652227209cc45b061204e419585df064e076c28c851d145e1284519413983b6080428c851d03ee23ac0c1813f0271179624f89cc8bbf076c19388d68b1b10246af445b87660ee41dd87b316cd0c2656c830907660ee43d98b4a86130c2456c8b390052076c22d86c90dce14cc7a28b4e8a67003423a808c88b700a4006808d00d23e6c020806501ce2d340748af10812221423a848d169d0fbe014824b1cc5076e1f7837503b50fbe0fe83ef16c20aec0968b1687df0af41f74069805200fc125806887df0b040968b0483b7076c0fe8b5505820c26006808d09062c0a17fc01d04cd0a0e41f883d093e210a0fec00d090202320edc00d011a) (ReplayFast.packedGroup 6 0x167447046679fe2199a514c80502b23d6c0c44989931228724d8cff1075526a6643824b17a5268e01b8f4093271e94151498f8e4a090a05ac0af016a008a4c6d0471391261653c89c892f3275411b89b292bf257c4bc8985119d262e0e08e509313282421389fc930f18d40fe498592f21294506497992be127425588ca92cb2ec41258c2a91031a1444048a99152233a4afc8c513d612844f3495b9b76215a4aac49f12f1243e256897c8e531ca4806890e8bcb27242f289c48e2f034c06a8edc89ff13fc44f871692a71a9c2dd861f10a9253e46389f5094227e20bfc243002e05fa4a6c14903be07840198e9e874b0e94265494982922e5c0ee4301815e02d4180419f86a2067c1a4834c8603056c01181f702320c024a3c0d11e2d0d9616e83650545228605c82151fce3944080866f114102de05b8fe68e9b26244c3898b131e26143a6898c8e9700d43a548df82ba237a4a2d0b110a9250e2038db691b32364842481d880e357a3b9c0391f3915ee207881c811f15ec047840f0ee63e3249dcfe71f4d246600d84710f79242e1278be09213265445a84a1132524062a9861080af015c74f46678d42199a47bc5c70ba20b7245cc2b7057231a245bc1ff03ea061207fc8b901fe22da479c2cf1fb923862c3854291bf11a424a48078c7e18ec40348dd8c8a36ca46cc037030d235e2e385f69157025c2c348a181a63b5a44dc68b0d02189a44bc8f71ad922362aa887e8f4b07f413787a49103161c3aa4873815e3722435c115069119063208ff890a70bf434148478d1a031237ec0170df920fe1eb8d52907b00041d7482d8e4a08fa19dc68506760c0217ec68506760bf2358c6b11b391f4e34f86828f83116c122441783c6105a3d2c63b0a8514a6272893a84b709ac294825b067a352c0fb428391360a0a3b4c0391f451d9e133853d05451c866e387208ebb16040fe47218882224237ec01d02c91bbe2e88d448923014c24846c9812a2e4c130459782921a8480286668b0b024c817455d8d3e199a298c1cf039207da27cc11106910d1e1a38d02898f42c41cb44c58d1a0302228c0fd01ea07da08fc1910c56047a022c04520290e4e7048f3682ff18e40bf4387870e0e4a04fc09f03ed0fe6769885687d718e426443d98eda3dfa1dac6510c9e34d21c3c3b5070e27921dac3f9086228121c9ce9310c50e1e21a89ea845b25f44b9849d12f1080e2a3854918d906ae6a6849482f300b43e0416d882a06aa083c09f013605ca07fc49d094222d2010cf3708a21b3a00dcf1f02f213c40b68019002e141c07f81a91eb6011c3d2840509f2120c23a855d09020f0c0ed8049008a006c010810704060e1c697822d1a490e1e1c382c1045a318a1c3c2c118b9080e1c98203070e3ef463483391fdd0e4e2468393107a279a1c9c48d068609f44d883eb140224bc509875d14190e1e1018fbd067241b21a3c2c11891041e0ed8c3906860d1c2c3885721621aac0fe402187863d6c0b6803d009205e4240847509063c7c20484f9080a011c3d280ff09e2006400b850703520fb40108393070e041c60b820318450e1e62f8c971a3e34a43908d0c820f0e1c1da8d1b18ae15240838aec876b022c1c38203091a319c69a802d020e17043b343939eb60f0c6918d2d1a2e08b61da840f13c90086010822d070e0e4c62d8c55185a2fc4634854f005a170437e439387262fbc1018bec8727165c1f58c52845b318c5f9859718b900860f8822d072600bc2a3832f10ae08cc30987030e261ad41ec8d25183a00847028ccd068632c21ecc597182a2d1c60143939a3a307c4298857107e039c37f8082845b00bc083839307b234846858c1b0b821234298822d095e279a1ecc547020e0e1c01782330e061ad41ec8d6508a20fac67d833d195d0fae1da848d13cd0f665ff8c11076a0e6a1c9c3930b2e080c60c85c110ae184c11643938a8e0e1c42b8aed0c261da461240ff82da0f0c28d80ff043a020a1a4c5d1053d05e60b6817901fe146c1e183490ade14dc2b9817902da03ec00b8f1f08160fac26386ab0c890d26142817885f7129456041db8b76382a0bfc58107d505e60b68047008a3d6c1e18083069216f42dd81790fa605fc3d282fb09120f6430f84c50726076a262c3c3010605e40bf80350d110f661e1816d01060d242de85bb02f205fc3e982fb09123d6c02387a5003200d42b8872b0aa611cc3448393898a2bfa17dcf5b02da011c1e1808302f21e94311852d10ad05e61e1816d006a05e42b885d30e560d242de8047008a005c78f864501061b2420583eb0c6a020c10e83810d123fac1a0840b098e190a0bcc3c3010605b402381791add06364288435132105e61e1808302da01243708f5b100a0d242dd85bd0a5a011400c801b002e3c7c1f68121090e04fc09d81790c4e38bc8588533031a22841aa8fd108160f142c283d904fa20b4446881b05f60e4c4ca8a3314aa28a45c48305046e31fa1c9c4d71cc21e2c37c907d128610d442342fb8c56202417d8447085a135c42487970dde3ec217dc2fb111e21cc437889710d60e4c11b830518f50bee2188a57145629044ab8237060a0bea40dc81b11022acc21888a29103111c837481b910229ac21a881a905b22ac46b8a731a2232744168cec91af27544be8a05001a26ca455ca1313e2127450f48a18786))))) (q (q (q (ReplayFast.packedGroup 6 0x25ea05bc3bd1da9007e00f80b7060e0c2c45f40b7803e053430d85db0d5608ec2b38569181e149c3b785e70bde1054188875d04ba233a00fc14d0bde08ec2b380b7029a09442458a61101a15a45e0801f11a223542c488c7017a036e2c78e032115007e2b38a61101a15a400f80bd850e159c0ae8415017a2e7c1c580da803f15a43558a5104fe0d5400f89d7136a08dc5dd816b090e30a200fc61b0ad22f042ed85670bce10543ae8501003e140c27c89c2803f1a744ed89b9141608dc219801f1c85140e2c4908b155e10cc3de88a1140624b409385c489f310cc845448b8c36176c35585670ad21dbc2f385ef206214fc3ae848b11a2230446a88cb09f220dc1088e130896140c45e8e07061113e613f8501117a23242ca8b29086618bc408448b8ace40c429f85690942046427c89d301ce09fc2808db11c32280411b843318f9094605b814d047609442f78567091615a453742518ad209442f78a6c861f049c61440b7829a186c2ed86ab0476159c2b48c0f0a4e1dbc2f385ef082a1d7405b830f04bb234446a825d106e084422585030612381c14345038ad223442b38629100e18e446188cd06b2135c6dc8eec84bb15a44688c0f0ace0884528827f0a02411412e88c8861f15a42508119061e13e65318860861f303c2b3822114a209fc2809045140209764cf8433112e422a05bc569181e159c50d830f0442294413f825d208a0ce444b80b6861f233c431805b148e2f3a12ecc0f04fe1fc42e48dd517810536355823b0ace15a4572889b0c4e26ec34185f90c0218143b7903109f205345528a4d129e0c3c1b888d11182232c453843f0416138c52e879d0e5a41645948ecb118622f4144836304b90dc6250811900b624bc6d885950e710c3e3b786ab119e2754128805b10c6294413f83631366277c175c5cf046e05461458c70829b15a4388814d11a2230446a88cb02a220dc2258a6b1c2622f422582110d3a3ba4398872f0f421ed43f48eed0a06231c4668e5d11910546460815104fe22f470c830e829b1444250814d0232016c50989d30d3a21841b8827f1b6238642ca82370b62320c17586471d9d1c464678a1b13aa287c5068251029a016c431827f061e26ca27ccbd105620b045e284f9175d0c3e34a8595046e16c418786471905094650689d5119e08d470c8ee904fe1cbc431871100b60942537ca0d14c229b65e08a4787122afa08cc119143514067798500816f2d445e080b7157d225e3928e6a8fe32944450836c8b9339ac00c85c88a4f1fc44cc85271ada225c6b38a471eda1694403830894d708d48454a678e621e846f484d32151298e02d844b179516c62ca82370b6218bc1754a619a923ffc0364a5592fa22c4310c4ab12e5157e52f8418847708ec39442af9ace352424984950abe3ffa137cbcd049631fa11dc23b14aa188430d8a61050a158c406806112be261420a815d04de3db45e282af090e2eba530ca550ade15544af847b083108ee52a880d0c42186c4af8985060e179c0ae85271ada266411d8e071eda1e942b7487f8a4e08fc44f824102c221fa52aca550e510c5618a8b3311a60c4c45f4a5f8aaa15ba52cc4ab14a526ee355868313760c1e1838311060a2302183c8b1060e25ba52aca5912bd26ee45f896d06170c2c4dd42a1822a0a82528c2210d560e02521cef308352906403834c88af115c13e4a3d998a0abc62448a5857a41ca451c44320e9224e4498282912b229444a88a3086e2aca44ac4330896225251bc69f0c6207f2503c43f085229024f7c5371c4a2e7a047cc31185631140478c4693bb158420f44bb832212ea216ca1b085a281a3d8c70108961ec24aec0c50dfa211a0e6c95d10e1071e0e681c703ed22964528acd086a2ad24c3c427140d22264f788892016234a444c4a3095e232a08cc4a1141d045608c811503ed16063ae83e8862b260418a88b08afb15f42c083ab0a99221e35289868ebb15f43ae487190e2221a43ed05f14a921c66e38889086a2a32437c42510f921b651b8a3d086628ea37ac8710dea21b4219886e908329442138a428e971d2c2e647c18d061f0241dc9dd12bd1c06420870110752966355881293df279c46284a713dd25761f686b712ba0fb44489075084e2aa252bcbf70ec231da0d7ccff184206bc6324a559b6a07f24ffc5370add221e4438a8b086e2a7a4eec389129d259e4fd8b7f13f11766210868b0d0e17647794959871223ea47cc8df0fe921f65308a5e909b14e42b6453592b2213421a896688df400c47c90030a6a11ba43acef30841215643a8a208edf27244e284a1117d1bc64ff89f9138224ac37889dc8ddb1a9c42a45ff8bfe1bb2304c3b90edd178e26c8608855b0ab42f147eb88661faa235c14908d51f162718a9c8dbf052436f47bd8c7a1f122e6c7bd0035069e2e68fa8834b06940d344b3878212ca0aec15d10f91a6634c8e4a8e73138c39c4a498c1e3fea038c14900e1243e4878980912710ac22088931206129c5534a479ada08ec81b4a398022360a4aac955130128ce4fe89f593f2127c4fa4a319f9e1fd2457c8af1b9d238640688e0945f026404e8172917322e478444d180222d0a267c4d108ea133a121c537002e090a401c125092d200646c8dbb100104c609881849003200c3fe849d100128b634985dd0c3128ae6a6849691c3) (q (ReplayFast.packedGroup 6 0x10822efc02301ba20fa000c1cb0001175619585728b9f2a8c26e8ac88b930a6c2ea83508b8b141c54945b1836606d45f842a9947a0aec1548c3a89ef13dc437843f14d1091e176824681c3107420d80e12129118e438872108c516960fd81f503b1163e4288997089626522c3c701120610dc48b44639146223c214889081bb0374231453f97c6092c650453b9fce086c08087170305149e45787e6847b05240f08a93197a050c306823d0dcd140e33f8668886710cc42442bd857a2472280c5d51dc513e640b8a52896b351414f8153030512467f1886b03050b5e24882d6894b029407642bd857a41aa248c2bd0552336a23fc535109610dc4ab43479dc2352418741c9914a0d1a072c1cf03921c94072423f83961312072c1cf039203920e1c24108b618dc120823f105a116c00b8019113906060e1818088730d7c26142ff8b060d1417f86ba886b026437543e5887210f443143df8d1a3b021eac1110d1d0ea66cd80c286e3401c67c864f19e906261a2818884bb180c12e434d9266211421a892c82c305840709070867f167c25a411990120462186c0e9109d0c1e4fc89f3086a2172000c1350382000401142a385463c8441542d58d520e3a128c88d0a861d54401423b8a8e361c119404f875e0ea402783d51aa5080684e83a8839b20343d2868511c217441a641a9803206a20c6c4811ddd06262c1864282ab116c4c7401f9bba007a0a8c115053d02de05b8cbe829b08743578380823306344ca40c59a221234695401f829a007c11d821b0202007c0a68e1d030e03140e881490d8503160a6801f0436046406288010162357a062c14d003e061c01b8a5b1c3a080481690b504360c1c1c4907f018a121c3558150829b05341838201003e08ec4068287043a368c0c48155216a2e7c13e889b0aa210520a6c14d04a2007a0a6c3070402007c0c38df5050e073403489ff0d56130c114856f21620f7c29d833f0cbe11fc16a8e0d0299073600f8307043a0624100828704e21aac11481cd030d0c1e00f8119040215a46de822c84bb1a1430088e084a3086c52d81870476177c080423b83ea375a100c119003e36f44aa897c83ab24043ae4119803e061c09d801f023208740c481551b4642d40ff81d5050a382c080801511b202c425a901d2115075608c81d5003e061c6d1821d0312055485a81ff1b7a37d411d82871c16080413e42438d3a12c2100c1ff0986087409f813d04b60db454b8491040108ee2dd8563107a422c21083868403422c770887683ab046400f821d12b5046600f8119002a1aac10e818902aa368c0c38569216a00ec842848702a307fc572889b0c4e42c40a882871fce177c45541cd8ace05540ff816d1dba16940a8c25f04f9046600f8da31b7a061c09f85e502a208740c4815503fe42d408c83bd0712097477884212116286c0a789f88233061c10e8dbd050a1abc1c08389023213e4519415186260c144ec414d8c860db40ea84ca8233074413140db81b6218a00fc01f0232257c11d87288233007c1de814d0ad208ec056883b0be60e24572889b0232422c0a886ab04fe1a0c70c4151803e20340a6823b015a0ef42b4883b0712046484582430be6226c5728567054a0a1c1358ee10d5642bc1838fbf02da1f040a88587002e0dc41f284a515ea22a208cc80d039a08040a781190d6d07361438ee1039905361de880d0fea426c1c488fb029a153471888550eaa422c5e08493087e11ec1288abe829b3b542de814d061913e68458bc107fe2eaa186c285003e0a04855887f0186422c5e083ff13120c345d544a5919e23444648fb5106d11be770846e891719142a1439d84420402187c5ab061d0c5e0748850861f038c13e42638712030a121c271061e07cc131824304c10c5629188ee861b0c5c18688e7107210d4472411b9126046a07fc90901fe12ac25289a4861f09c432441a9802e06a4392430b8fd6241a183c0c320a609fc73542c39daa298212ec4831c620972137c09501890976845852304dd094600f83690cda120c16f423b8c0a17cc43c42018bd21de20a8c8cf00b6218a06dc867095a20da00fc0db050a054441b88cf0476007c84d87f5029a232421a908b050221fa0a8c01f21360544256831501b60a14431805b04761fd40a68bcb140a10ac4ac4151803e426c3fa831501b60a1411d88d3143a219c02d828510ce05345e58435141105364068ea90b3e0e7421088df01ba0e2c01140db803e054446888b10476053471887f5119e036c47d843f2115053600f8e3102a222c44688837029a233a0a8c01f10aa007c0a889cd095a27220a8c01f0476243c0a884ad071227f421f8e312115054600f87f504760c54487820104a238c44cc89d502a209fc55289b3126608dc187415193322754426822104fe387c4d98363046e3e0c0a889de84a328747208a1f0bba33e41c48dd48403007c50e87f50476243c431805b041a2b4414390a714090536225908a817b03d410040b7856233c200fc23b003e25b405b83070d56181c3138527015902de00f897d1162083c11d856912fe25b43fc8567015a181477b815d130602dc4b786ab0c4e05b42ed9069029a213c12883090b220dcc7b2897509ae02f2128c7f90ace201c31c897112f60d6414582c302d62f120a6c56912fe09fc4b5859506e60e244ba40bd8f7a) (ReplayFast.packedGroup 6 0x257a009c03b044201bc00986e31dde04d2009c0f700760354069873102923bd40898cbd01ae004c1d280d903f601c41108eef00ea1f3c1a5875b090e0af2009c1490076004c0fd80d301b2043a009c03b029201c41ce822100de03dc0098ff301021b8c299804b0b4501c601d813900e1043e77a811307cd01c6037803b00e2051c13f8f8f0e02043c3e7834b04421b8c06c81a11dde0a1424385f7057a1d6a09cc22100de01c40a386e30e02043c08980d907cd04d61ba8053090601bc038895e80a7051409a80fb06ea0524110813900a6253209cc13504fe088428d80470096066c0368138826b00ec1ba8149026a088432d803b06ea052409a8ef5044235344c581f6827301bc524832c81730dd405c40ff82ba13fc19640b981fe25cc0a4855f0a421474241803b044201bc12182050dc601c413f837f016a02bc05c813908a200040af8261065a1b0c1a58567037e1dac22941bf80de088410286e300e202bc23e8139017209fc0df84cb0e99090e01d81491dea044c06980d50e62036406b81fb0abe148428e848302420a141c484cb01ea32f43e7834b0686090a2afc4831dde25f20dfc06f04420814371814904fe0a1403880b5017204e40df866f090e0af40af83508a3b120c777832700de426a029c06f007611e41108d67065a22ec3c38419028e3bd402980b50d92040207fc3b3090611f4777806f050a421c2af80fe84c307e4130905b0f9e147416382ef02a11d9e31e81fc8e9701bc72787f48e2301bc4c246df9bba23ea364c06f0e9519e6318855c848725fc4bd891f03ca090c4be40b9806e01bc05c81468c932d0462142f593da216c22589ea84130bd412041b7841202940db40bd80de02f22d2c69b0b4918f62c182648b972a4c70785ca8b4b1a7451044459252111449a43518c8e05440cd863b0b4a0d42305c2151ca20762150c2ef054207da2eac4e3096909a605788731a9a41920c4c5d1031207f20a9c31f048104c60a98130813b027457f858304d1169677d86c90a7a05421a1c96d0e22247a08ac09d022a0d0c3b3453b835e072449142a1813a0d0c7ac82a080f3045403c452982020dd42d244dd9ae22f7210dc21b084b182c26e421b947e14a451d418d86ea007a03cc1510b5a0d22006c9d1135e00344f24075850a062c212406f850a01e400f853b01f614ec03a818d00de086c09d85c986ea11aa29dc18d0276086c0c183750dbd13764a084e314a5119e4368a07108106360c6817d06ea052409e8467071214ec0ba821b108d12d650a84dd13f1119e14285d484cf3be470682670c7a13220c6c375031a086c2338df91ce61f740c181530c92052401c880b012a0c9425a873b1dfe3ac419585e4896b172425a464988ce24ea2ffc3f11e6517de557814f130e286a233c32b123106361428487031a061c03cc07914be17320c6c32b0319069e67f82bb18c9063619284670bee269c0d3818d10ad119e240847b08ce069c2f7821b1d0e215a233cdfb06ea3a5a0d3c325034e0a141958e40834f1924243821b0bde17d474380791ce6086c6fc87dd0306054c0d38eff0bb60a1423389c9143628744be89d5141a277c14585fe8c93192419583250fcd192624380791bf212043f486790bea17bc4e68481090e01e46fc847b1ab6086c73987dd1dfe0e241428649144227f449b843f0fde1e74396898113b22844594827f136d192629086490fe519e619286790c261f9e1428e408cf3121c1c4848108f601e410d8eff0bb60a1433c849f141d19e603c8df91ab6127c03c8df90fd21a6c10d8eff06061f9c3c286190cf11fa61b585b88f0b127c49746798fde1e1455646198f3a1e7c3e887b50cf218623f3c521087e27d22e7c98d0b9d096e139825a8fb33664178856a8f8b16f43ae47c192f225f23b5cac30ed50fae1f584da8f4b33fc6998d3119a60ab465a476f828a39da20bced5082d073e06181cf09891d6e2e7862f8c5e27222e7c9c3138226b44e3875b137908fe0618037047d132e1f384ca88ff003c00c847e89f3173c27c473985a2188c72045cf9562205c26a8a4e89b7173c046895112d2136c4b0460b89c2139c49f44f7945e3b720b6c56702d90e7e1cf88748137026c43a4425884a13da2e7c7c50b9d0e8e30583a28e1f0d8c387427b8afe09ea398c22b1af90c0610a83008de7206c379472f84123762390c68b11011a9e353894489bf08544a443f987f21ca20bfc22702fd047e26f811e827307c409c436f88920dba38bca43083a0a6406e45358bbe11fe1d085e68217241480c810b10c510ce29a847f089614d4219847e8e230d5c4b8470180223e4a375c143026a008a2d8cfa50fb106be2d881ae8dcf07740cb819d08e51b0e0888fe30a020a6a26ec4dd12651ade052897486cb3b9c1b242ff85fe07f2221c9dd061d077e4b381df088210fc432427b84f639ea0efc8630886286a02bccbd1526015c0ef466980e6008a327cd3318422c34695464989c613544b14647822a0a6a2e7d0610b9d0e8e1d184928c87292c25388e28c0331245e9816b039218022d3c39f0b4e106a317c62f1eed18065e98d030c02321a317c4d509c624f22ebc5d7023a18ba070c41f113e0382317c0dd1de6354a2d8c5b116d1189e10f81828c3720646a9460390321082300c54907dd17e608981aa8bd300543fe45e781ba))) (q (ReplayFast.packedGroup 6 0x229c03a89370656017407b81bf12461aac10e8185151e21ac12440f78d560cac10e84390be604fc098831b0d762e82038c93901fe229c03a8937098601c4495806f0b5e0a1c34b832b003e06fc422821101aa3d942db8a190f7e1b746b4892d07a61b34211407581fe229c03a8929095224cc2958eef09de3abc07b893909a624c449586930c5604e449a85890b661ee43d48653021e177458a8922827303fc81188a680eb03fc4538075127214ac14e893280eb035407f88a700de211402e87f70386408c03a86af1266127c1088139125e24ac0ac82811242094406687bd01e224c436d879f1dd9070e48f80ff114e087406a806f108a24d40e1892b1cb224cc10881bf15a2127c496892f2112429c49290a51241070e07f88a70272070a06ac0ff114e03540e1c6b11265035607f88a700b2070c0c380d5040a24ba0e1c0d5125e03fc4538113038624cc102c49f0409070e24181c2840b0cac49b41c381fe14b445341bf8a4201d206ac0ff114e035449481c3126a408c49981bf053a24da0e1c1bf126e035449480ff114e01640378845038619fc1028eff041a24b421b823707223b1c3ac87b70d3108de10280ff114e016477f847d0d45083607f88a7027a04cc02e87f71b3a14d41458932840b03fc10e88a6838703fc453815900b20eb407f88a708fa37ea0dfc0d5125203fc453815900b201bc422806d037e181454a849b072224e476c892d1262070c49a8ec70eb21e647d789331dbe11e431341c381aa15a449440d581fe229c03780d5108906fe302805d0fee28da0cfc0ff114e087448f892512460c14350805d0656130c14083631242070c175892681ff247c10689351bba24cc0df89390d2e083c02e8205126e067c11b884501fe112c02d892b04a624b40718d531a8e0f144988a190c5612fc0f5854084a73774499820d126a112c0df820f019e164c6b4854109421b6450c892f0eb2119430284130722124a11bc27f033f24841068935037e24e46ee8933041e16541b9892b046e067a121c319003d08de6ee84ab126508366ee8342840b37747eb41fd9fe21f4a0dfcddd126601743fb84ad094212ac49b892f12521a7c318860503f901d6499820500e903de07b8935050a1ab4422843d125503de224843b108a40f4495405d837e24a407b893704a603dc49b81bf125212a4499805d204624d206ac05f123d017606a80f7126e06fc49485910d163a443df873d04c2211402e88a704da128c11b8ec680bb098442280d501ee24dc2c881bf12523a443df86dd00ba08341b78d69019a090a130c0f7126e06fc494806f04a712bc45340d5837e24a4340807501aa24cc496859f126a112421d88451cb624aa06ac431085e035207bc0f7037b377449940f7837e24a43fb852101ee229c12989350b36127449789a70379094e34582611dee094a130c52101ee0cac45342538a4203dc45382530b2201bc422821112720dcc4958a19037e24a43fb889b0aa2105424e87bd125d094e29080f7114e01bc42285910b763d9449a4237925e0e4476941bf837e24d411b8569126d08de12982e700de06fc49a9023069a24cc4968237108906fe2d78253126a1a04037884505ce24b421b8d9d037d094e4538ddd01ed06fe07b88a700de21140678933126a1a742c882530b6e1fac3df873d08220fdc0df425381ee229c499806f108a16447b240f792660d0c49a80f7108a112c12940f781ee0982129c935041e09842508253125d0d0e4998fd7126e15a413042e78b3e16ac6ee89331b16211403780f7114d09b645385591266229c496868b095224a475f8784846f08441368d69053a08dc453429d87120a2e09c892a84db033c2c8868b0db21d6420984ad0722127c4538ed3125d0986255892881ef03dc1078261094224ba130c285126a094e0df869d0b221a2c1b989390c5a24c42db8e4708c1090e49085ab125908de02d891e80eb24a4222844700e9081649980f781ee06fe1c4892a833f0e2449441398d3603dc037821d108a08440cf89350d5e04e449c84e1037e14941c0879d06060c7c19287d1124a248c2fd8a2c8273067c49a86af043a385c09c84d309aa24c411b8281040908de09c84d512623aec3c242059242247c49281c3046e1e14492892307da01bc06189a708ca3be4493829d0516295a0cfc06f108a247c07f89390272134c26a8931093e18d449784651d7618b477c84cd09920abc492868b03f63834709827d124104e648f8e1712460c4c34d80f700de211410885250f3237143ce872d0d4a1fdc09c8829063e24942548929040a24d41408921019a42cc11b892d04da0b9c2cf8253124e40140cf42058f3e1ed434d86990c32127c49685db125e2b6c75f41399c2e248c189869b01ee01bc42282110a4a1e7c3da87990e6a1a941aa83630272249c49a86990c32127c49685db125e12a457a8929126242246fe892482731a6c09c41bf8d3613844228139842203dc292879f0db60dd41408921019a03c4089c059003d043e1aa86590cae249c2ee835f124503fe42284e10d2e03dc10885250f3e1ed42c485b280e3162427080f700e2211410883551b8619dc2da407180de229c1078285126a09fc03840f7887e110406ac93500eb0a144224071902a2482009c01307123aac09a806f00763e3c0a382210dc6035c08980ff1d56) (q (ReplayFast.packedGroup 6 0x31a2106c285041a30d401c8f2d18da0fb4104840718c215dc0e28bb50b5e2ba2106cc69041231b42bc81c5176a0a142d78ae9109e0fc41ff844118c22fd44be8d9b017d08260e28bb50412093c6214209838a2ed4104824b185d0826104828104190826636823106ea155c12082ed00560b847358019113e08246ab8227038a2ed42dd85bd0c661cec014854704661c0c391828f18d6049431c849908e5083610c832f060609c413c8c35041a00ac198864884330864118c5571062090210cc2790432155c113856d0ade201c1d5421984f208341ba82dd0e7626f2106c2ed1eba006435d86250b7a38c2102c7c50af9071e1d5801e838b1b2410241c3854e00aa031c0e900c50146795804d00a214c20dac9f910ba111c4f140c780ba12d42ea80c6836713e43d241979d2e389c1cb409386e23394670864b19c500c6109880d03ba07846fc8093032e00c43344179860e05e4431842710bd05e621584411409026604c827b0c7a0eaa0a9c2cd108504be20d827b0839043e35280e584420e0206fc1af00b902f6142897e81571bf421a40a98d0a19fc22d8208814f19fc1788348813b07fc11f84c5006239ca045c8570a562222044c755092501fe1438ddd08dd01260d98128805701fc142802b1996010e2aa83bd0add00ae0248bc9005200ac63c824b00fe039c01f8cd700860eec045407f813a022403f8cca813b00ec0214089805631e40248bc9007e092c014804319ae0edc044808b8116019a044c04300922f2466b83b7005200ac63c808919860934045c6c50d6a0e6c23e8cd88113010c0248bc919ae03a4604848319ba336c0158c7900922f241258043038633243368651130501fe0158c7900922f24125804319ae120c1dd8cdb0a460ef423882d51329012602186c900660f0c00d8833213d010e61e8cd7005631e4021807f199e02245e4824b007e0ef40458d5f181203a41f9804881170ef40158c790496333c2aa8cd70116302401c83bb0bd211c42b781db05aa0a141008119074e05742ef408b87da00ac63c803f0496335c07480488113021c021407f808601fc5e480878d921b3203fc07f07da010c61e8cd7005631e412583bd103a10146048cdd19b603a42a380a880ff010c66b802b18f23c7c5e4824b007e0ef440e8c0901d233742a3806387763642024c385005e022c0bc86cf0da21b5435986c70e16018a021c07f199630f42e68bc90086330c16d8169056e061c459404399ae0edc0158c79008630f419986c70e0a01242a38cdc809330f40178049046101fe0158c79049617345e4404986ea1cea01ec0491f3d00ae0158bc900921b24532402b805638c4140803c805700f4138802b050a15a40308cd71c7204bc1a38386805700f403f8cdd04e232a4135802b0afa27fc66787a30e321b041de8cd71996103c2ff402b80fe00f413c83ab0c4a187c113855719ba02246048271195215e46ab826b0a8618e42b78251024a336401587190f46095c6678087013900ae1d98089181200f413c82770e92029c6678d5301be332c020848d0056335a053c097013b101c2c0407f807a09c4654826b014e302403f8bc919ba330c127809d0052151c2bc822f0e061c4c3d18257199e021c20389a3187a0b6c4a5407f814e30240248031078601fa053c0a7179238dc6b684b30b99029e66e8089811200f204ec2d9056a25b203ec0bd0b6100f62ab8e6f0482090c73580510aae090403e8e31007a3024735804d00a2006400b800f113e089c14280811ed6146410b80e5038e086439d889719b619b40ce87ca80fb0c84287403d9cde2f2403e803d0ec2337203eccdd113e332c7378bc90aae090418c82a51b021c2c36580291986093c304403d99ba151c04e8e6b113e01f401e8ccb1986093c66b80e9076e364204eccdd011309ac1388ca91bfe335a03ec3750aae082403e8cdd0a8e028c11380291992022465480ab050e054c383863300c2360466b8b6d200a03a41ac88688113155c120820906420df41bf8897013a16ec71840818b76179a03eccdd0052039c6ab85470146020403e80a70d9e1c4c0448e6b06ea0134110810f0e7607dc0e280f6811309ac13881b48103022c044820d199d01fe03f806f010108363bb8ca8836b1d0c654410f981233243b08cdb0ca206d4087805d1952085c2e542058d9a1732055c0890e2a1b4c3d68e0501560d6c22c41d98af215dc65940f980623fac26880f90d11070e47981d1037f05ec0ba83de837b1c9485a419f97662eb45f18de117c105ce0a486788273198432e85c7091504c60fd819706f1015e0a48056821f3c5436b845881ff0c7c10e815081ef01bc01d86e281c72e6c1b240d589ce138c50f404f901a16f41de8555024a150c3ae848f075e013c79a407183f2085c1ba807103b201d607d86e480e3011c0ff81f9042e16a4029851e80bb06f402e80ff114e01d449b80f71246130c195806f108a247c0388a970bde26ac1b186850c0a24940cf8927125e0c1449a8a6720b101c60df80ff114e01bc422821100ba01d449b80f709861aac06a89390d2e0db403889350502248406680f10db61e7c29284d314323be46cc867308da181c3b183490c8101c607f88a700ea24dc261805d01ee0db4195801f0d5601bc2d7828700e2164c49680e3021e05cc19c833d068238e422b410f81fe) (ReplayFast.packedGroup 6 0x1dc4393878f012e3d34276412f82e21c9a081c5990f76065c41081890cd6040c3ca87910f261c343d787c91b022b843e6812f054a2d643f683371049065e2cc87bb031211d4335418983122084241825100d5062620081928207100408141818a9209220abce5f018505561c48260826b3f944e5404f8e72198c027412f8c96222a096ce73084104960cd836103b900f6109806f06ee01cc03b84c5007903ce31182250ae211c42a983f881d3049c00340a78d4218d432240999db211944ce408f8b5a0492033c06f050d013626180670646181c026808f01323bdc1b6408f843a1aac0ab8e3906461a1c0478a8e8133087435586e106461a0c22d82791cda06040aa404d843a1aac0ab86e11c720c8c19c82fd03ee116c026408f90a60f52033c157043a1bfa031c111058e029c031862500ce09ec17f83ab07aa023c177833a80cf018c2bf82751df6406c033408f8c4a0b1c1d583d50c6e0b1c08880a70dde0f543ec818880c70b1c08880a706fa023c1bf8062811f0bbc15084351c7a09cc12c85bd0a99019e31282c704520264190837d026a191c4a9828680c7351437785bb1099013e46e865f0e7100fe74f8732807b084c23540219dc21d8c09740078292313c0338007007231240108557007e013c2c6803d189a2ec471980e1032e0b5437981190c96093c03f8623187d013e1c48007007e00846248c4f188e0fc41e18bb101c20ef4622840f0072151c033899b11063cb4127805b186230fc47a85ff1aae189c3a084630f563cfa01fc0070072019c0124021800e00e40338021004b101c2744021838a25940038c490072313c0338c4707e200841d983bd188a023c2078f2d010a04bc2048e67189a148c4d04021988e001c2c68c4d1892313c1f88577185607145d8803f005225942a3822f15d21c0c38387410f5a03cc325807f08f6312c1dd8f79086e3642003cbeb000e07145d840079892016462780071e2625941278c3f1aae008462283bd00aa11c4021855b115a013c3c3402181d2313c0038f13049e30fc02c89651b0200b40108c31004a0f3462340258aae0094716402180820e0c0748c4f07fe001c789824f187e3604152805912ca00b42bc8e011bfe0084197826b048e30da012c55704e2386447e80a905da18ec39d86331b65001e02c8c4f005a151c381870b0e461b5462483ff01d23a040128de7025a311c0038c3100c60ecc6c8896504ae155c1388e2d1c3223f42df82e105da0cbc1498c3680c71c2c36a8c4f1892379c6188025000e151c0168e81188e018c02c8149049e259461f8e3314ea187c0ed86ed1c1909ee39b8271002e02a43b3425780b2019c61f8187049e05bc41a4067989e019c1f68c4907fe0fc41fd8beb188e31341bd8e53090a13d4229406798920a4413d86c9176200a41d980e7077a3114020829d185625942a780670d8a1ad412b8f8d05190a7613d83bd00de0a14718855704460b0c41d42918d923f9c073827b0d922ec41d98c4f0a8e1f5c615806f050a0ef4718806d044620ea146c40d06f6311a13dc2850d922ec453a83bb12ca25ca13bc2f51fee2192134c03b1f1d06ce26581b284b309ec3b3420f8a8e0fba010c393051a00820f7c4170a4d079606e841c839f0c9c2b6407b8d9201ea0d7c58508a2073a07dc5610ad63832068c7130e46170c12c400d801a0dfc1428e4f041a06ba006c1e5011a09fc0378285118a27b44f289af01a203ec4f58c81041e1a741458327064226fc00689d104ee36ac0a5861d0e3a1c7c39687a10e7a07bc59485251cf212e44f3839111fe27a20f2c9e5050a27b44f18429035f0a142b983270446188c13b871081f70dfc72d40ad864e426a046c1af06fe25dc0f28ddd01f609fc07a83750442039c4be808d052225ca046c0e7047e25f4107828512fe164c4b580d1029201bc40887c70f7e0e4405684ad0f423b544c08a5d007238641c4862302e609a41f0808c835f02e41ba837f050a25dc4bf859303ca37744be86c90c1601740d784d3150d0a46255823e83cb0a144bf897703ca10a472d897484ef0dd415e81c906ea05241bf827f044201bc142811100763bd40a3813504ee01e2147c5ef0ab904d611080f7026a004c072428b80de1ca20a8c1510e7504d627e813484ef02bc0e0815b08a109b639d860b01ea0d42130c5f7050a05e212bc04107720e62129c0951b1109462a382490ebd093615f81050b860a42124c7090f4e1c2c01782c10b821dd47ca40ff864a03fa053c68b014d013602686b881071b24041423da0ee08f2115c22b0e2d000601b8000848708ac2eb42018aaa0802120c149148108fe458806f109d08de0f58654846304ec3c0421980ba1adc427409b87d2026c1f1420da01210b20d5c47b035508261428c80840700a40178bb280ff08240e28bb504320ef462c804118d20ecc10682031b22039c03f4219843207145da820d18d208c41dd82370ade382c2b988b50aaa05bc6218625047e1aa42c7423f81ce393c3ea4231841a07145da8c69077601bc11b823117ea1634296858e8463071418b8bb4843307145da8219077631a210cc1c5176a08dc1068219007e08c211bc1c5176a0834125823194ea30ba10cc1c5176a357c5fa82191752019c36387051e2631b2113c6a308ea3c0a10cc0e918d1083610481c5176a0a141068bf5061a)))) (q (q (ReplayFast.packedGroup 6 0x41ec326830b12362b042538ace80bf000c1c4815680ab000c1c4801b00aa000c1c48045101a006c1de80390ad2159402f811b1f9e0f8446f8ed50b3a373435780c31e5a07340a2825080bf0e241d4405582ae042a022c00306ce098a017c7210925006e00183bd0072006c406802f004a07941b38fa4805f006c00183bd005e000c1de80450b4e2a440e740458072000c1de801b008a203420380bf012e051416e82970532047446f8ef3091213d42608da9075614dc3088204808b20342f38081064e3bc2017c03905be0b641158407012e1dba012c0390049006e00183bd0ef21544142856d0d021a2c00440038006002e40e8039106601446a9820108e22034017400380160dd4001400b8036007a001c1db0036000c01c804514ea15cc0e3867d00160234072400b850e42bc00540458b1a000c40e8039050a16f46ee805500be0114042819b15710116022909a80bf0c947ec405585020a142c6866d1abe207478880450ae21cac3228def0342015416f82dd06321f9202ac47d028a06947604045864e097478782de8083192c67f402f82ba0372001c1c5003e0dd4001400b9f4a02143bf4003801600bc0e28003103a1634152866d0082051410182dd008a155c53a8e331f820bb447886250c3e168400c88f70491011683d89a90c9a27c4434805f17be35545ec4041805e07147b5804120f626a43268325064e040a020ce33063a42d2017c1c5050a29d42b983272115002e00583270449002e40e847100a222146af8387000b1ab435485728007071400f800b1abe20740018327110a15cc2388a910d5a0462001c00500160eec017800300fe00140058d5f103a1634020832708e10106125802707da0a9402880411a1e324c2bb8a750b5e08ea020c24b0a8e0fb402080550d520ca4022840f1a4e05ac18a40559c6632642078e330ae615c465185af0a9608343a28398808b0ca40b588e8805f0014005881d007234a40178cf9008a092c1dd8ca514ea38cc02a80e11aae0b541948d1b00da15ea022c81d1a52163469c8005001600e41dd80451a36103c4c880519066106a022c47105aa148c4ca402f800601fc00281c500160c0c1278169030e0eec45a4005800607145f4881d17b616345f3807f0016357c01c82a5005e35543288bd506ea0a942a3807f005e08cc381874107da2f6c2bb823b0b5e0b6c0028ddd031100165ed840d04863de45f2400388fa207409f804501262f945f48bdb0b1a2f9c6af83ed096e151c0288003000a0f3c3a987410d7a1eac22e8d7f091a16bc0218bd680a3151c1528d5504661944381805117a9024e40e813f08fa002c6af83ed0b1a0a94049810480a31db4028409380520eec29181090252024c69b8cf9096e05bc47688ef07ba1322049c029054a151c6aa82330e061db408f8cf300a2024a094cce9023f05bc12788b482130a9416782c70cda00ac0848d2919fa19444f84109823e34dc68484b7021232ec04a826713d1047e2a38d550466194438183d91a0904160148d391a4e0eec2a38577047608cc2d7870314ea1ad46518f8d00863462005c81d0b1a348469a8d33001611f409f8d2f008a2f8c0148547054a08cc6aa87030ca21db468180519efe0b2c01540458072006c022807a801734d42a3881d1a4215dc2c68d331abe0fb401c80a3054a01fc024802f00a20d54119823b1aaa33c416d87030e161a543a086e900162f8c00d840d04863de4697400b8a8e093c0b48d630252002c0d6811f079d01460178d350a8e0a940e282c517c600ac11981050e061c2c3b686e91efe04ac1228d2e809334d403f802f054a340c16e82df0092163440e8d331e863482024c547005e08cc38586e9038a2f8c1d983bd1a2a01040b58049041e36346998ca101ce10242ab805111e1091623e816b00fd06a60d482448227044c0e28bae841b15dc3b287510f5a11341e484d70b15049610b8124831308340c4427b9a6219346994277901a199a12cc6c90fc1026626984db013211941d1863884af08740ac832b093628a2025c06f101a05646dd8dfb030a012c26881e684a718e40d442518d760b72124c80d0b3a264a0ffc80d207228ac1eb9039092e07fc3be412d8c0604b2123cbe30c962f82117c375044b071400f401380260e02104c06f0276078454c803107fa3e7c6bc406b80d61bea0d8c27705ea111c2248a1a832f33dc1588cc0814b029402e41938f7a1d520c4c209070d05c62e38542820727c451284af11a901ae03581030a1504be10e8efe820706c4081812f07660efc0c9412f8206065c24088210a2e207409787bb0e4e1d3c7bc412f8312040a035c103031208940b887710ea2065c035812f104e08bc2038f1e845f040c24088210a2e1c9c7bc87ba844b21ec0d8c17100d5065e3ef81030902040c243806b10421eec0d884010a2614442758103032e1e320c9c193104d065e3b6887b0311064e1ca818988f619aa0b8c487020504be28a851102d60ee43a385170a2a3d4a081c12f02061f7c3dd8599007210240b8866b07961dc43b687510f86120c0358d7116b2094c0eb87ed07a2394c393417188ea04be41087bb0b32040c3ef817100d606241f68407025d06266af83b30a2e14542888f1f077a209c285816b089d05c608187df007220843dd85990c96144c288847d0cd6064c1e583ed07ea) (q (ReplayFast.packedGroup 6 0x275c0f484a913c227b409283610a0e00f2023c00911a2084c1184009801228840488ff48013024450d8009095627b2004c0910012059c406897f215e272c03d805301320f0451c8ed500da106420b8287008e01c40f38069101d02660298009012242bc4e5801f06ea0a1c0348623215e0af4031810480a7002485789cb042e1b2400f86230642014c1ba827f04d9024672f80099bba059c04888550c0a17cc35580088123286c02e80911446059c4e5835d024e12b4510815d0132028c1ba80070076051a051c113071a007a048c0911396028c34f85f1064e204a051c0a309f6286a051c4ad1441024627d80911436059c4068855095627b43648631031a0a3a048c09909f60174048835506ae278431b828f02ce215204cc31112fd02464328a1b024e059c04c8091142e047c42a409189b212c42d286051dee0dd467f80910a0a27ea04cc1df071206c203ac49f094201d45104091898625fc468805b01d501ee1898305062228844eb8075809a234202ac35d00a901ae7f0873a803b0074008822104b1016610b819d174a00040ee4033806601ea01bc6ab065605b2014c97d006e00a40358441087e02f44274029806e13cc03a884f006e01744be8983005225b41ae806b00ab1a5c11b8d4e805301744be89831d0a1e7c36d879b1b7e1e74396869700ea213c01b87fb09e225d410c8d4f037612940f581ed01960334064802912e20164827835f03e615ac090896f05120154458816902460ba417285fd047101d601b805d12fa082c142897f09e6260c13f896b0b2a0dcc035c4f112e900de02e897d0416134c4bd8191006e01ac427823f050a01bc4bf869d0a0a25d421f84610f3636fc0488075015a25b203ac207024e0d5482780a300e9024611086a5070242641aa820712d901d60878221020e0232035c0e7006e01744bd819112fa082c269850512ea08640618441012219c433a869b0d3a26044bf806b0f2e1e243c586db0df203b478381b706aa05ac04c406b83220f1c4bb859f02a225bc03a872f00d60d540a58099898622c203ac0cd00e902464be850512ea11044bd819104161fec26987db0a4a1e643cd879f0f061d5c36d80ef01da3a8406580cd019200a44bb896b0886107c3bb83c5180a12ec2018e750af21afc12a403792f6143402e8983071200dc1164075850225aa01bc97d09a600dc11f83890c4100de315897d0d2e00dc06680cf12d625dc853841f12e60f1422385e2806f25f41c480e70d2e082c4b984470a4a1e7c72a80590f321e0c25e8455041600dc0308981043a3bfc090813f037225b201bc973152a3f4a005c06f037d000600081d10292002c04880370396074c74c8ef501ba244c3b48386800307440a4800b012200040a284870276244c03a82bd082e1fd4031c5eb00c501d60e88149006e072c0e98e9900163bd406e80910002051424381c10276244c03a85eb00c611f4808809907123cb40d9409982923bd406e818880eb0cb44e68ed511b5002e24381cb038204ec0a2891303a2052401b81f700160cb40b1815b05e60bdc0af82ef060202cc04c82bd05f1002e23e81d10d5617ac24381cb0276074c74c8145122605240058389077a018c2ec826103a205142f58063090e0af403a406380c61b0a03ac13b03a217ac0e581c103ee11f40e98913028a3a6424386ab2022002c1de84190dfa15a41c481bd00ea00dc060813520f602e2005c00b001a076c1a48189870e0af44c24179803a17e20bbc5e10c8d05be29e81d482cb12040f0409d80de0272098c1f9026104560fd811481c7085c07141578ba21242013c0270cc902760fa809c82630664098407182ee01c20a8cc0f03f904ae29c839e822b07c408a4129845213da05fc80d017e01dc12d8352823f1814316411b83c214ea06fc1e101bd04662a485471a6904262bf8583075503862b28542816f16ec0b8401b803602da04fc4830281008e06e8023013e354a03dc80d08fe01ec070861a805b00b461041078d92062a07bc01b032d01a60d890a7021500366ee828b001a03641ba8221050a0c8419382230e2203dc034862302a1041631181c881ef088c00680d9064e01bc11080f700a6257a081c89f1c92108207ec149200a37aa072cb53208211a42f340e1820e3b7205fc07300ee068a04cc179067e077a04bc7b10b0d024e10f8efe810b244424e891a80bf0a1402140458536140414f402f9a02335465b8c671a6a093468f401b8572070a001c0030036051402280af050a0ef401c802f02920b7c02482df064e0dfc3a5402f80060f0c0c6401b80060f0c0c680030712414c7a38039008a03f4423801b06f609bc0178eab00bd00be0a4804500de000c1de848308ea0b7416f82ef005e059202fc0030712414c7a38039008a03f4423801b029201bc14283c307660a94336801f1aae0c9c18c856d02ca154c1d1809908fa098404940458006011409f83c300ab0c940c34049852a40a430f854c808b01242de85bb00060e2401c8f2d0aca01141e1802501863d2c00f81cd028a0b7418c86ba809301240018389008a4044061404980060e247cb80030712017c02a8045101a006c1e183bd076600e405182a505ba012416f8327063238c42b6884d0c02154c04283e107460a8c23a8093024a136a049cbdf18ca3274698816b041d0216486882f0506) (ReplayFast.packedGroup 6 0x119c09a8d3080e7098c10b8072806b3bbc3368327098607841be8075050e3b8401a80de80eb3bbc0c58155023501b611281c50642188c2618ddd00e215a41de817300ea09fc1108e1900f63f9c0c5806d011a01a4004814f107501ee110827f1bba0c9c19084c3081200e407a84750832257427a835108a61cec0468467026a41ea03ac2250c4601c41de85691bba134c19382871dc2006c08581c88037006c0044071844a377430f83270642188c26186ab03b6261439d895f03c621ac24b406b833e2f72034c03d038a130c845907b06fa0c9c30f8ddd00d201ac6cb84830ad205cc1de804f026a09a415e406b8392037c45f89c914f212841de89c508ea1062034c3ed1076015c0e489c9071229e202bc149007611f451584970b8a1c0202acc871802327c6168c9b1bc23282027c1e10286015a025c5d304c900f60e2803c808f16ec778403d803e00c601e8325008e188c7788623008e39040188623008e20342a681388063188c02385730c46011c01e8031064a3902018c047009e37ac01e806f008e188c426854d1de215b42a98555071214ac02580310bea3c7c0278e310c6a0ecc0b384871ce601540d38d31193a083c5ef40558c5e03fc154404b901a0152023c023007b011c1ba81490c4600f42fa84fb00ea401403487f4807b0dd4311807100ea0a1401e804b07da011c06182d31bba0dd41de848100d62a4403b406b8902011c1c583bd00ea0a1401e804b07da030c1ba81490bda03841698ddd0c4601ac072807784c2037a03acddd0c46011c2b6847b07461fd2032c31900c9012e03a804a80e339043118f3b1c7e01c203ac389008d01a61ba86231d4e2b2c196404b8c461b7a023c6230ae612047598728807b00f402586230a12065471f8f3b008e390201ec3750096188c01e856d0292188c02380691e7500f610b804b0c46155c196803d1d323db4306823d00022a62025c62305a20b240a480750ba615c42a985550aa201ec03b813908ee13d4249821706320f6c1408def00962bea03bc07700ea0b4c1688d5f03c101de03a80830c4615c416982d10a0e02ec03b407b8c4615cc03ac07505a20b4c0b2407587120b4c31180751e3e15b401c848100ef04c448a4075842e1204168828505a601ce54c868d0ed101c60a48046806b1bd42198895006a025a035c6af063205ba034ce9708bd0156231841b110e026a028c5bb00aa071402883b30b1a06343364055838a0ecc02a85d3101a011c09c85530aaa3acc243847b092623ac011818680ab014414283b300d6015403480f904ed01ae1d981da80d320347f881c680a301441124055901a3fc41844051876620342dd89b10ba601441ba866d08e211d4044808a80a301a41d985bb101a26c42e980550d4204e40b88899014e155432f809b0b760ecc2e9880d02e215540288eef203a365c06f4069876603cc1ba871a80ab14e429e84c70e55014e4fb8085167a0bea005c001001601f2025c0ab0c79011e2de80b6806b0d7407440238096121c025817502fa0c9401a803f05020dd418f832b043a01bc406872b1c3216ec6a29023008e0af442b838702660584011404d890619b2025d023043a0114195803f006a012c037880d0306134481f81ab10ad012e0ac8856808b408c192803f06ea0c7c195821d008e1cec0f188570d46021c77f4035806a0112023c7e31399011609e821d1dfe00fc1958ddd10ad00fe01f832520460dd4357831f0656087440683890b7607141de8157025a3a6c02388d700960984022404ba0463bfc39d85e4808f03f42408596808b0e24192902305020dd418f832b090e11f4241866d0d46017402280c701aa0d3c378404585ae179201fc32520460a041ba831f043a01bc40683890716009406183fd1e9602747968e9f00021df433d8209008a00fc5c984d300d6173a01ec217024a00047074031827614241b58030806f0e84229401b90b227247da89c280130024507801b11a237742508a1a8037377450d8009141e012c10e801b00de2034026832b116e061c0c2803d006e01dc14389ef04be352a00dca1b0012283c00d83550986012a00dc21d027e272c09d805d026604840378865143608440048a0f101a00f400d8047144613940298075093e275c51086f70d56130c0a9803713c218fc00f80bf050d014e0048053141d011e09d805d0012283c02380538656012a023c21d00de21940048a0f1c3e0d8c4f0818f0caa27ec023804b893e2882023ca4d152d006e09f89cb0266286c03786910b4a1a5c026832b02a6288c77b8a4d0bde077c00d403d94360024507849d13d9002600488d1008e04ec02e89a708fa120c099813f090e37ec6b3829f139619fc7158a1b007a012c281837501ed011e00488d102b2011c10e812f1c2e061404389cb0d46105c1ba847b0e75012e00488d1101a138c26c89fb142e064c81040478012234401e8a1b044e021c049403d944600f402e800911a208740238a210c0a201412b832b0095011e00488d1043a011c3078ed5063e368c1e0804a808f002446889a7043a288c03788650422275c25489ed008e1e046dd8121027e3f8c03989cb025207a40dc89e10c82285a023c00911a201bc43289d71446148419289cb0bba01540f489fb13c21ecc50b8ed100d2019a01ec00911a2056409d804706560c9418f8a211396))) (q (ReplayFast.packedGroup 6 0x401880030912045c057805f07160a1402480b504fe0dd4009837f0dce00dc0474003801a002c00383ed003200c400180af071601bc0eb81af0292056c031832c800f003472f800b0712001a009c00d003213d402c4007801a085400c86c9000e3f9c72881010cde203406986eb0a51001e00380f50032002c14287ff0256018c2b6400d8032005c00680b10035003600c800d003a036400b907f02560dd414280130ad90076758800784c2001a00dc7730019005e75880190d92001c110800d03160552005c6c9001a007a003c0190062001400580170036001c06f401780321b240058ddd000a00c400d80070c1600a2005c005003200c402f811901ce00e4001800b003a163420481af0766355c00b8c8f1b1e006c0e4401d8032001402f801d20ce023200ec0190062000c00582851ca6101c2be8d4106ea16e200dc37500331b2400f4017800a1b2400f80e704fe0dd405c808d17a62ecc06c82bb12da08fc18c8327020626042568bbf1bba1f0200ac261001f001400a800f1d6625f2007c03d000e00543fd8285109e16f42d7801701be00641ba896d06d242ac1af898300ba0cd44b84007801e001a00cc0df06ea22e200bc1c5007a000c4b6803d003e063400581c8802b134c00a8285109e084400b89831d061e7c36d852100520a044b580cd01e2006445880610ad2405a00cc1c5004639fa00bc03d044a0dd40288597000a25ca00acddd000a25f2003c007130500460e28063003d003e117804c800f120c117800f090e001c0208d02801f34042438007876a09ea002c22506ea001c0e28225000a003c09d817b027e00441918e190c4a155c0a4827904e20eac0ab80690c7206a2008ce31007e38ca007c225001e00440328e308023052400883bd0062155c7e0831d02e63b8485a847d002e187c31286130062000c2418141054a120c0a283890c9e21f41f540118aae38cc53a81450c3e0c744a98633216a0df4129400f844a00c401d85571aae004415e847d055e120c007801305f1004608882ed1f1e0ec410b8176801f05047598e30800b001c1128031038a00ec83d89a9001e14fc23e864d00220134241801504d2051c15e810d11c600141de8389092a28fc5258643018a273404f8424800b0e3c51a800514b10056018804d0076000472f8015071e014c40f8056802b000424181c5077a0df40274011844a00c402681c5044a41ec4d4864d001e11f4018837f00c6008c6ee831f08e23bc437786a3057a2734525849f14a5003e09f822500c63774112803b090611f40a28137006219b400182a5038a05241be87e10e5211c40e2907b02920e243fa808907c215d42a684db0b5e308401680db014a08ea003c1c5044a001c00c8011007a080c00786130c4a187c00a8275075600741258be30ebe06046a88bdd00362f1a00ec61302322efc65082c1004e326c6a88c7500370bfc08e8345063a1a3a00ad07b04d60c3c17180150496328400d82c11bc6035c6f28c95173e250c6004015861e09ac5f182c1002a378c7df80d717b22e7c4a1401b99420b046f18de5192a0094600400f800e11c4770801904fe0a041ba837d06fe15cc2b68ef11ab2154c1c58389001e006c13e877f1ce623e200dc37f06fa0bfc13983190541003e01e81c920f6003c16e80fb1e5a006c41189c080330a041ba80131c6100561608bc31f7e378c0128bd8800f07140c6800680232ecc1258c2c800f00540e28007044a00441c480130032153414382651df6007200ccddd00260ef401e8565008a1d8c00c8a310a8500661de8021007a01142cb8ddd00260dfc1be81c90a7a160c319801905ba000c18c80e3022a01dc2678b248033207c17c4011844a005401e8019135200bc008809501420e3c2058475005500be02582250212099200cc1db0e6e02a47198a75002e18cc08486a71d19001e0e28007007a422c44f802f00321dec66f402f921633ba00cc01905be07241018545005e2ecc5e185790e7e016c3848bc70f4e07bc26e402f80320b7c0e482030a8a08cc1278709022632b43d3857900b635c465f81ef19d500665f1824f19e1001e0e28015007a001c83d89a9001e0064326853e803300f40e480190006004c1928319005e00d46ee8a1e805f26a43878f2100570154125806a803300f44e7802b0b2e0062015c043082e019c0098ddd05f1006602889be801f26a483d803d039214fc2a2800f049631bc63a857900b5003e5e182ad178d001e01e81c9040608d42ab8e6b1c32227c054800f00320b84176909700c638c471989cd0c6602042cb862902fe00bc003806d00fe00ac65c81d905563482036c6170c2a193451389471489001e6818bd3198a0acc003406992a6090453a406386ea004a02dc5c31e3203447444035944a12b446a40138d560894193803500b6088400584830025016e031822500d237743118173077a15a40e2832709860a1c770806d057a006c42c896d139e22fc02d824680c700d401d8225064e130c0318f8e80db15a40854069844a00d423e803b0c3e130c6cb8ddd00d2158c0ff895e80d3089401a8ddd001a0c9c261804314ea0a1c0058ee114aa21dc034403580e201b411281c50642188c2b483bd006a01cc13f8e1900ea2a6483284de80eb00d403986ab044203d413f8eef0cda0c9c1908e5320ce01e439d83890436) (q (ReplayFast.packedGroup 3 0xe005800180060e240004003844a00446e980230e5100060078009002e37740008013000611044f540099bba0052003c9c9000e112c00440178036005c00c801d116e0f046c2401d807e005a00dc017003200fc0c340178ad2167c6ee8471071623e400b40198b3e00641ba8033003d00662b4801d08e200ec6c2801903ea006c29787f4803b00fc0a640138026000600081b4803720340bc4019901a020200bc80d0bcd004e00083e4801b0004085400b80020a1a003c00110b1000e42d8001801a002c10a80190d920e2c0008fe71ca20404337880d01a61bac2e4400180322c2400682150016001c1f680f50032) (ReplayFast.packedGroup 2 0x2377400383bd0012000a000c22500c608940188ddd038a011c1ba837d06fe0014192831f02ae0af40004005800a426a003c00704490026770800a800325b40028ddd0001001e031800880030004003400b80020032004c0010ae5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22519 : (runProg 6 (evenMask 217) (s22519,get4 s22519 0) p22519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h44 h82 h84 h86 h88 h96 h98 h104 h106 h108 h116 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u116 (R u113 (R u98 Z2570 98) 113) 116)
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s22519 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4230 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z753 79),(R (R Z5391 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1944,(R Z6925 u104 104),Z1944,Z1944⟩,(R u127 Z3045 127)⟩,⟨⟨(R Z191 u84 84),Z4867,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z5784,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u106 (R u98 Z2179 98) 106),(R Z7341 u118 118),(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z401 u104 104),Z5030,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1393 u95 95),Z6120,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2389,(R (R Z7716 u104 104) u118 118),Z2389,Z2389⟩,Z3465⟩,⟨⟨Z612,(R (R (R Z5206 u22 22) u84 84) u86 86),Z612,Z612⟩,⟨(R u96 (R Z1655 u95 95) 96),Z6628,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,(R u113 Z2743 113),Z3730⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4590,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R Z5415 u22 22) u86 86),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z2028 u104 104),(R Z7018 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u116 Z3108 116)⟩,⟨⟨(R u65 Z239 65),Z4899,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1286,Z5812,Z1286,Z1286⟩,⟨(R u44 Z2249 44),(R Z7382 u104 104),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u127 Z3292 127)⟩,⟨⟨Z459,(R (R Z5073 u22 22) u86 86),Z459,Z459⟩,⟨(R u96 Z1427 96),(R Z6268 u104 104),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2454,(R Z7802 u104 104),Z2454,Z2454⟩,Z3543⟩,⟨⟨(R u79 Z657 79),(R Z5288 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1798,Z6699,Z1798,Z1798⟩,(R u127 Z2841 127),Z3762⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4748,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z965 u84 84),Z5562,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2045,(R Z7111 u104 104),Z2045,Z2045⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z296 u86 86),(R (R Z4939 u22 22) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u18 Z1308 18),Z5859,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2329,Z7574,Z2329,Z2329⟩,Z3326⟩,⟨⟨Z502,Z5114,Z502,Z502⟩,⟨Z1483,Z6435,Z1483,Z1483⟩,(R u113 Z2538 113),Z3642⟩,⟨⟨Z702,(R (R Z5331 u22 22) u86 86),Z702,Z702⟩,⟨(R u116 Z1854 116),(R Z6777 u118 118),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u49 Z2920 49),Z3832⟩⟩,⟨⟨⟨Z161,(R (R Z4793 u22 22) u86 86),Z161,Z161⟩,⟨(R Z1070 u86 86),Z5758,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2108 u42 42),Z7151,(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3215⟩,⟨⟨(R u79 Z344 79),Z4976,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,(R Z6003 u104 104),Z1341,Z1341⟩,⟨Z2362,Z7639,Z2362,Z2362⟩,Z3405⟩,⟨⟨(R u79 Z556 79),Z5183,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 Z1529 96),Z6532,(R u96 Z1529 96),(R u96 Z1529 96)⟩,(R u113 Z2636 113),Z3689⟩,⟨⟨Z722,(R (R Z5360 u22 22) u86 86),Z722,Z722⟩,⟨Z1917,(R (R Z6867 u104 104) u118 118),Z1917,Z1917⟩,(R Z2989 u42 42),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4262 u22 22) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z760 15),(R (R Z5395 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u98 Z1968 98),Z6970,(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u127 Z3056 127)⟩,⟨⟨(R u1 Z200 1),Z4873,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1235,Z5791,Z1235,Z1235⟩,⟨(R (R u106 Z2185 106) u108 108),Z7349,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u1 Z426 1),Z5042,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1398,(R Z6143 u104 104),Z1398,Z1398⟩,⟨(R u106 Z2393 106),(R Z7732 u118 118),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3493⟩,⟨⟨(R Z616 u108 108),(R Z5226 u84 84),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u106 (R u98 Z1749 98) 106),(R Z6640 u104 104),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,Z2767,Z3738⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4638,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5469,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2033,Z7056,Z2033,Z2033⟩,Z3124⟩,⟨⟨(R Z271 u22 22),Z4912,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u18 Z1293 18),Z5825,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u44 Z2259 44),Z7422,(R u44 Z2259 44),(R u44 Z2259 44)⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z482 u42 42),(R (R Z5078 u22 22) u86 86),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1436,Z6291,Z1436,Z1436⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z7817 u118 118),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3566⟩,⟨⟨Z669,(R Z5307 u84 84),Z669,Z669⟩,⟨(R Z1812 u97 97),Z6713,(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u127 Z2850 127),Z3774⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4760,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u18 Z972 18),Z5574,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2049,(R Z7121 u104 104),Z2049,Z2049⟩,Z3188⟩,⟨⟨(R u15 Z302 15),(R (R Z4944 u22 22) u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1318,Z5865,Z1318,Z1318⟩,⟨Z2342,Z7587,Z2342,Z2342⟩,Z3355⟩,⟨⟨Z512,Z5156,Z512,Z512⟩,⟨Z1493,Z6448,Z1493,Z1493⟩,(R u49 (R u18 Z2550 18) 49),Z3649⟩,⟨⟨Z706,(R (R Z5336 u22 22) u86 86),Z706,Z706⟩,⟨Z1892,Z6817,Z1892,Z1892⟩,(R u113 Z2943 113),Z3848⟩⟩,⟨⟨⟨Z165,(R (R Z4798 u22 22) u86 86),Z165,Z165⟩,⟨Z1075,Z5765,Z1075,Z1075⟩,⟨(R u106 Z2113 106),(R Z7157 u104 104),(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3226⟩,⟨⟨Z366,Z5013,Z366,Z366⟩,⟨Z1364,Z6016,Z1364,Z1364⟩,⟨(R Z2369 u42 42),Z7666,(R Z2369 u42 42),(R Z2369 u42 42)⟩,Z3418⟩,⟨⟨Z579,Z5189,Z579,Z579⟩,⟨(R u96 Z1539 96),Z6579,(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R u116 Z2690 116),Z3694⟩,⟨⟨(R u15 Z731 15),(R (R Z5377 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1922 u97 97),(R Z6883 u118 118),(R Z1922 u97 97),(R Z1922 u97 97)⟩,Z2995,(R (R Z3986 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4282 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z767 15),(R (R Z5406 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2001,Z7001,Z2001,Z2001⟩,Z3068⟩,⟨⟨(R u65 Z221 65),Z4880,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1260 u17 17),Z5803,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2235,(R Z7368 u118 118),Z2235,Z2235⟩,Z3264⟩,⟨⟨(R u65 Z440 65),Z5046,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1408,Z6156,Z1408,Z1408⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7778 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3512⟩,⟨⟨(R u15 Z622 15),(R Z5269 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1765,(R Z6652 u104 104),Z1765,Z1765⟩,Z2806,Z3746⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4710,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 (R Z888 u17 17) 18),Z5546,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z2037,Z7071,Z2037,Z2037⟩,(R u127 Z3151 127)⟩,⟨⟨Z277,(R (R (R Z4921 u22 22) u84 84) u86 86),Z277,Z277⟩,⟨(R u18 Z1297 18),Z5833,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u44 (R Z2263 u42 42) 44),Z7462,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨Z488,(R (R Z5083 u22 22) u86 86),Z488,Z488⟩,⟨Z1452,(R Z6324 u104 104),Z1452,Z1452⟩,⟨(R u49 Z2511 49),(R (R Z7828 u104 104) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3578⟩,⟨⟨Z689,(R (R Z5321 u22 22) u86 86),Z689,Z689⟩,⟨(R Z1817 u97 97),Z6737,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R (R Z2881 u24 24) u52 52),Z3816⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4774 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z995 u24 24) u52 52),Z5581,(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z2053,Z7127,Z2053,Z2053⟩,Z3197⟩,⟨⟨(R u15 Z320 15),(R (R Z4949 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1327,Z5938,Z1327,Z1327⟩,⟨Z2347,(R Z7612 u104 104),Z2347,Z2347⟩,Z3373⟩,⟨⟨(R u15 Z531 15),Z5161,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1497 u95 95),Z6480,(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u116 (R u113 Z2621 113) 116),Z3665⟩,⟨⟨Z714,(R (R Z5342 u22 22) u86 86),Z714,Z714⟩,⟨Z1897,Z6828,Z1897,Z1897⟩,(R u113 Z2953 113),Z3860⟩⟩,⟨⟨⟨Z174,Z4823,Z174,Z174⟩,⟨(R u88 Z1156 88),Z5776,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2121,Z7320,Z2121,Z2121⟩,(R u63 Z3232 63)⟩,⟨⟨(R Z378 u24 24),Z5019,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1371,Z6056,Z1371,Z1371⟩,⟨(R u106 Z2379 106),(R Z7672 u104 104),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3452⟩,⟨⟨Z586,(R (R (R Z5196 u22 22) u84 84) u86 86),Z586,Z586⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6599,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u116 (R (R Z2697 u84 84) u114 114) 116),Z3701⟩,⟨⟨(R u79 Z742 79),(R (R Z5381 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1927,(R Z6894 u104 104),Z1927,Z1927⟩,Z3004,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4302 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z788 79),(R (R Z5411 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2019,Z7008,Z2019,Z2019⟩,(R Z3093 u52 52)⟩,⟨⟨(R u65 Z232 65),Z4891,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1271,Z5808,Z1271,Z1271⟩,⟨(R Z2240 u108 108),Z7376,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z449 65),Z5052,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1421 96),Z6244,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7793,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3524⟩,⟨⟨(R u79 Z646 79),(R Z5275 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1788,(R Z6668 u118 118),Z1788,Z1788⟩,(R u63 Z2826 63),Z3758⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4738,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z940 u17 17),Z5554,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2041,Z7098,Z2041,Z2041⟩,(R u127 Z3162 127)⟩,⟨⟨Z288,(R Z4933 u84 84),Z288,Z288⟩,⟨(R u18 Z1303 18),Z5855,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2304,(R Z7473 u104 104),Z2304,Z2304⟩,Z3320⟩,⟨⟨Z497,(R (R Z5087 u22 22) u86 86),Z497,Z497⟩,⟨Z1479,Z6420,Z1479,Z1479⟩,⟨(R u113 Z2531 113),(R Z7851 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3593⟩,⟨⟨Z694,(R (R Z5326 u22 22) u86 86),Z694,Z694⟩,⟨(R u44 Z1827 44),Z6766,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R (R Z2885 u24 24) u52 52),Z3827⟩⟩,⟨⟨⟨Z141,(R (R Z4785 u22 22) u86 86),Z141,Z141⟩,⟨(R (R Z1048 u17 17) u22 22),Z5639,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2099,Z7144,Z2099,Z2099⟩,Z3202⟩,⟨⟨(R u79 Z335 79),Z4971,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1336 u82 82),Z5984,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2352,Z7622,Z2352,Z2352⟩,Z3392⟩,⟨⟨(R u79 Z545 79),Z5169,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1507,(R Z6507 u104 104),Z1507,Z1507⟩,(R u113 Z2632 113),Z3680⟩,⟨⟨Z718,(R (R Z5350 u22 22) u86 86),Z718,Z718⟩,⟨Z1905,(R Z6856 u104 104),Z1905,Z1905⟩,Z2961,Z3873⟩⟩,⟨⟨⟨Z185,Z4862,Z185,Z185⟩,⟨(R u88 Z1162 88),Z5780,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2169 106),Z7331,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u63 Z3241 63)⟩,⟨⟨Z390,Z5025,Z390,Z390⟩,⟨(R Z1388 u95 95),Z6080,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u106 Z2385 106),(R Z7687 u118 118),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3458⟩,⟨⟨Z602,(R (R (R Z5202 u22 22) u84 84) u86 86),Z602,Z602⟩,⟨(R u96 (R u88 Z1646 88) 96),Z6608,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,(R u49 Z2707 49),Z3725⟩,⟨⟨(R u79 Z747 79),(R (R Z5386 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1934,Z6920,Z1934,Z1934⟩,Z3018,(R (R (R Z4190 u22 22) u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4238 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z755 79),(R (R Z5392 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1948,Z6926,Z1948,Z1948⟩,(R u127 Z3049 127)⟩,⟨⟨(R Z192 u84 84),Z4868,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u88 Z1218 88),Z5785,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 (R u98 Z2180 98) 106),Z7342,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,(R u127 Z3251 127)⟩,⟨⟨Z406,Z5032,Z406,Z406⟩,⟨Z1394,Z6124,Z1394,Z1394⟩,⟨Z2390,(R Z7717 u104 104),Z2390,Z2390⟩,Z3488⟩,⟨⟨(R Z613 u108 108),(R (R (R Z5207 u22 22) u84 84) u86 86),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6631 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2744 113),Z3733⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4606,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u79 Z793 79),(R (R Z5416 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2029,(R (R Z7020 u104 104) u118 118),Z2029,Z2029⟩,(R u116 Z3112 116)⟩,⟨⟨Z247,Z4900,Z247,Z247⟩,⟨Z1287,Z5813,Z1287,Z1287⟩,⟨(R u44 Z2250 44),Z7394,(R u44 Z2250 44),(R u44 Z2250 44)⟩,(R u127 Z3293 127)⟩,⟨⟨Z460,(R (R Z5074 u22 22) u86 86),Z460,Z460⟩,⟨Z1430,Z6272,Z1430,Z1430⟩,⟨(R u44 Z2465 44),(R Z7806 u118 118),(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3553⟩,⟨⟨(R u79 Z658 79),(R Z5289 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1799,Z6700,Z1799,Z1799⟩,(R u127 Z2846 127),Z3763⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4749,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z966 u84 84),Z5563,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2046,Z7117,Z2046,Z2046⟩,Z3175⟩,⟨⟨(R Z297 u86 86),(R (R Z4940 u22 22) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1311,Z5860,Z1311,Z1311⟩,⟨Z2338,Z7577,Z2338,Z2338⟩,Z3327⟩,⟨⟨(R u106 Z503 106),Z5149,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1490,Z6436,Z1490,Z1490⟩,(R (R u113 (R Z2540 u97 97) 113) u114 114),Z3644⟩,⟨⟨Z703,(R (R Z5332 u22 22) u86 86),Z703,Z703⟩,⟨(R u116 (R u98 Z1860 98) 116),(R Z6786 u104 104),(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,(R u49 Z2921 49),Z3842⟩⟩,⟨⟨⟨Z162,(R (R Z4795 u22 22) u86 86),Z162,Z162⟩,⟨(R Z1071 u86 86),Z5762,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2109,(R Z7152 u104 104),Z2109,Z2109⟩,Z3216⟩,⟨⟨(R u79 Z346 79),Z4978,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1355,(R Z6004 u104 104),Z1355,Z1355⟩,⟨Z2363,(R Z7641 u118 118),Z2363,Z2363⟩,Z3412⟩,⟨⟨(R u79 Z557 79),Z5185,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 Z1530 96),Z6572,(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R u116 Z2678 116),Z3690⟩,⟨⟨Z723,(R (R Z5373 u22 22) u86 86),Z723,Z723⟩,⟨(R Z1918 u97 97),(R Z6868 u104 104),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R Z2990 u42 42),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4266 u22 22) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z762 15),(R (R Z5396 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6973,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u127 Z3061 127)⟩,⟨⟨(R u1 Z201 1),Z4877,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1236,Z5792,Z1236,Z1236⟩,⟨Z2189,(R Z7351 u118 118),Z2189,Z2189⟩,(R u127 Z3257 127)⟩,⟨⟨Z429,Z5043,Z429,Z429⟩,⟨Z1402,(R Z6144 u104 104),Z1402,Z1402⟩,⟨Z2394,(R Z7769 u104 104),Z2394,Z2394⟩,Z3495⟩,⟨⟨(R Z617 u108 108),(R Z5227 u84 84),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u106 (R u98 Z1753 98) 106),(R (R Z6647 u104 104) u118 118),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,Z2774,Z3741⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4678,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5484,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2034,Z7057,Z2034,Z2034⟩,(R u63 Z3127 63)⟩,⟨⟨(R Z272 u22 22),Z4916,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1294,Z5826,Z1294,Z1294⟩,⟨(R u44 Z2260 44),Z7425,(R u44 Z2260 44),(R u44 Z2260 44)⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R Z483 u42 42),(R (R Z5079 u22 22) u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u96 Z1439 96),Z6292,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2503 u108 108),(R Z7819 u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3572⟩,⟨⟨Z671,(R Z5308 u84 84),Z671,Z671⟩,⟨(R Z1813 u97 97),Z6719,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u127 Z2852 127),Z3810⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4764,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u18 Z973 18),Z5576,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2050,Z7122,Z2050,Z2050⟩,Z3194⟩,⟨⟨(R u15 Z305 15),(R (R Z4946 u22 22) u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1320,Z5869,Z1320,Z1320⟩,⟨Z2343,Z7604,Z2343,Z2343⟩,Z3357⟩,⟨⟨(R u15 Z518 15),Z5157,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1494 u95 95),Z6460,(R Z1494 u95 95),(R Z1494 u95 95)⟩,Z2594,Z3651⟩,⟨⟨Z708,(R (R Z5337 u22 22) u86 86),Z708,Z708⟩,⟨Z1893,(R Z6822 u104 104),Z1893,Z1893⟩,(R u113 Z2946 113),Z3849⟩⟩,⟨⟨⟨Z166,Z4809,Z166,Z166⟩,⟨Z1129,Z5767,Z1129,Z1129⟩,⟨(R u106 Z2115 106),Z7162,(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R Z3227 u118 118)⟩,⟨⟨Z375,Z5015,Z375,Z375⟩,⟨Z1366,(R Z6024 u118 118),Z1366,Z1366⟩,⟨(R Z2370 u42 42),(R Z7667 u104 104),(R Z2370 u42 42),(R Z2370 u42 42)⟩,Z3420⟩,⟨⟨(R u44 Z580 44),(R (R (R Z5193 u22 22) u84 84) u86 86),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u96 Z1542 96),Z6580,(R u96 Z1542 96),(R u96 Z1542 96)⟩,(R u116 (R Z2694 u114 114) 116),Z3696⟩,⟨⟨(R u15 Z732 15),(R (R Z5378 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1923 u97 97),Z6890,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u106 Z2997 106),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4290 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z785 79),(R (R Z5407 u22 22) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2002,(R Z7002 u104 104),Z2002,Z2002⟩,Z3071⟩,⟨⟨(R u65 Z225 65),Z4881,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1261 u17 17),Z5805,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R Z2236 u108 108),Z7369,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z441 65),Z5047,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1409,(R Z6164 u118 118),Z1409,Z1409⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7780 u104 104) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3517⟩,⟨⟨(R u15 Z630 15),(R Z5271 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1770,Z6659,Z1770,Z1770⟩,(R u63 Z2814 63),Z3747⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4714,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z5547,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z2038,Z7073,Z2038,Z2038⟩,(R u127 Z3152 127)⟩,⟨⟨Z282,(R Z4923 u84 84),Z282,Z282⟩,⟨Z1298,Z5834,Z1298,Z1298⟩,⟨(R u44 (R Z2264 u42 42) 44),Z7467,(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,Z3317⟩,⟨⟨(R u106 Z489 106),(R (R Z5084 u22 22) u86 86),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1470,Z6336,Z1470,Z1470⟩,⟨(R u49 Z2518 49),(R Z7829 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3579⟩,⟨⟨Z690,(R (R Z5323 u22 22) u86 86),Z690,Z690⟩,⟨Z1818,(R Z6741 u104 104),Z1818,Z1818⟩,(R (R Z2882 u24 24) u52 52),Z3817⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4776 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1023,Z5583,Z1023,Z1023⟩,⟨Z2054,Z7137,Z2054,Z2054⟩,Z3198⟩,⟨⟨(R u79 Z328 79),(R (R Z4950 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1330,Z5960,Z1330,Z1330⟩,⟨Z2348,(R Z7614 u104 104),Z2348,Z2348⟩,Z3375⟩,⟨⟨(R u79 Z539 79),Z5163,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1499 u95 95),Z6491,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u116 (R u113 Z2622 113) 116),Z3666⟩,⟨⟨Z715,(R (R Z5346 u22 22) u86 86),Z715,Z715⟩,⟨Z1899,(R Z6832 u104 104),Z1899,Z1899⟩,(R u113 Z2955 113),Z3861⟩⟩,⟨⟨⟨Z176,Z4834,Z176,Z176⟩,⟨(R u88 Z1158 88),Z5777,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2135 u97 97),Z7321,(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z379 u24 24),Z5020,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1375,Z6068,Z1375,Z1375⟩,⟨(R u106 Z2380 106),Z7677,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3454⟩,⟨⟨Z593,(R (R (R Z5198 u22 22) u84 84) u86 86),Z593,Z593⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6600,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u116 (R (R Z2699 u84 84) u114 114) 116),Z3703⟩,⟨⟨(R u79 Z743 79),(R (R Z5382 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1928,Z6895,Z1928,Z1928⟩,(R u106 Z3007 106),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4306 u22 22) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z789 79),(R (R Z5412 u22 22) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2024 u104 104),(R Z7009 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u116 Z3099 116)⟩,⟨⟨(R u65 Z233 65),Z4892,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1282,Z5809,Z1282,Z1282⟩,⟨Z2241,(R Z7377 u104 104),Z2241,Z2241⟩,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z450 65),Z5053,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1423,Z6248,Z1423,Z1423⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7796 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3536⟩,⟨⟨(R u79 Z647 79),(R Z5277 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1789,Z6671,Z1789,Z1789⟩,(R u127 Z2834 127),Z3759⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4743,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z961,Z5555,Z961,Z961⟩,⟨Z2042,(R Z7100 u104 104),Z2042,Z2042⟩,(R u127 Z3163 127)⟩,⟨⟨Z291,(R Z4935 u84 84),Z291,Z291⟩,⟨(R u18 Z1305 18),Z5856,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2317,(R Z7488 u118 118),Z2317,Z2317⟩,Z3321⟩,⟨⟨(R u106 Z498 106),Z5106,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1480,(R Z6423 u104 104),Z1480,Z1480⟩,(R u113 Z2533 113),Z3595⟩,⟨⟨Z695,(R (R Z5327 u22 22) u86 86),Z695,Z695⟩,⟨(R u44 Z1836 44),Z6767,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u116 (R u88 Z2892 88) 116),Z3829⟩⟩,⟨⟨⟨Z158,(R (R Z4789 u22 22) u86 86),Z158,Z158⟩,⟨Z1063,Z5694,Z1063,Z1063⟩,⟨(R Z2104 u42 42),(R Z7145 u104 104),(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3203⟩,⟨⟨(R u79 Z340 79),Z4973,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1338 u82 82),Z5995,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2356,Z7629,Z2356,Z2356⟩,Z3395⟩,⟨⟨(R u79 Z550 79),Z5178,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1510,Z6519,Z1510,Z1510⟩,(R u113 Z2633 113),Z3682⟩,⟨⟨Z719,(R (R Z5351 u22 22) u86 86),Z719,Z719⟩,⟨Z1906,Z6862,Z1906,Z1906⟩,Z2965,Z3874⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4863,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1171,Z5781,Z1171,Z1171⟩,⟨(R u106 (R u98 Z2170 98) 106),Z7334,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u88 Z391 88),Z5026,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1389 u95 95),Z6088,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u106 Z2386 106),Z7697,(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3460⟩,⟨⟨Z603,(R (R (R Z5203 u22 22) u84 84) u86 86),Z603,Z603⟩,⟨(R u96 (R u88 Z1647 88) 96),Z6616,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,(R u49 Z2719 49),Z3726⟩,⟨⟨(R u79 Z748 79),(R (R Z5387 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1938,Z6921,Z1938,Z1938⟩,(R u63 Z3025 63),(R (R (R Z4191 u22 22) u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4254 u22 22) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z5393 u22 22) u86 86),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u98 Z1955 98),(R Z6939 u104 104),(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R u127 Z3050 127)⟩,⟨⟨(R Z193 u84 84),Z4870,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z5788,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u106 Z2181 106),Z7345,(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u1 Z414 1),Z5033,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1396,Z6128,Z1396,Z1396⟩,⟨(R u106 Z2391 106),Z7722,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3489⟩,⟨⟨(R Z614 u108 108),(R Z5208 u84 84),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6632 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2745 113),Z3735⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4610,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z5417 u22 22) u86 86),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2031,(R Z7021 u104 104),Z2031,Z2031⟩,(R u116 Z3115 116)⟩,⟨⟨Z262,Z4902,Z262,Z262⟩,⟨Z1288,Z5823,Z1288,Z1288⟩,⟨(R u44 Z2251 44),(R Z7397 u118 118),(R u44 Z2251 44),(R u44 Z2251 44)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨Z462,(R (R Z5075 u22 22) u86 86),Z462,Z462⟩,⟨(R u96 Z1432 96),Z6280,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2478,Z7807,Z2478,Z2478⟩,Z3557⟩,⟨⟨(R u79 Z659 79),(R Z5299 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1808,(R Z6711 u118 118),Z1808,Z1808⟩,(R u127 Z2847 127),Z3764⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4752 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z967 u84 84),Z5565,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2047,Z7119,Z2047,Z2047⟩,Z3177⟩,⟨⟨(R Z298 u86 86),(R (R Z4942 u22 22) u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1315,Z5862,Z1315,Z1315⟩,⟨Z2340,(R Z7581 u104 104),Z2340,Z2340⟩,Z3351⟩,⟨⟨(R u106 Z504 106),Z5152,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1491,(R Z6444 u118 118),Z1491,Z1491⟩,(R u49 Z2546 49),Z3645⟩,⟨⟨Z704,(R (R Z5334 u22 22) u86 86),Z704,Z704⟩,⟨Z1871,Z6806,Z1871,Z1871⟩,(R u49 Z2932 49),Z3845⟩⟩,⟨⟨⟨Z163,(R (R Z4796 u22 22) u86 86),Z163,Z163⟩,⟨(R Z1072 u86 86),Z5763,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2110 106),(R Z7154 u104 104),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R Z3224 u118 118)⟩,⟨⟨Z349,Z4983,Z349,Z349⟩,⟨Z1362,Z6007,Z1362,Z1362⟩,⟨Z2364,Z7642,Z2364,Z2364⟩,Z3413⟩,⟨⟨Z562,Z5186,Z562,Z562⟩,⟨Z1532,(R Z6575 u104 104),Z1532,Z1532⟩,(R u116 Z2679 116),Z3691⟩,⟨⟨(R u15 Z726 15),(R (R Z5374 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1919 u97 97),Z6873,(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R Z2991 u42 42),Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R Z4274 u22 22) u86 86),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z763 15),(R (R Z5404 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1977,(R Z6975 u104 104),Z1977,Z1977⟩,(R u127 Z3062 127)⟩,⟨⟨(R u1 Z211 1),Z4878,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1241,Z5793,Z1241,Z1241⟩,⟨(R u44 Z2191 44),Z7352,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z434 65),Z5044,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1403,Z6147,Z1403,Z1403⟩,⟨Z2398,(R Z7774 u118 118),Z2398,Z2398⟩,Z3496⟩,⟨⟨Z618,(R Z5230 u84 84),Z618,Z618⟩,⟨(R u106 (R u98 Z1756 98) 106),(R (R Z6648 u104 104) u118 118),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,(R Z2776 u22 22),Z3742⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4686,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u22 22),Z5543,(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨Z2035,(R Z7061 u104 104),Z2035,Z2035⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z273 u22 22),Z4917,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1295,Z5828,Z1295,Z1295⟩,⟨(R u44 Z2261 44),(R Z7427 u104 104),(R u44 Z2261 44),(R u44 Z2261 44)⟩,(R u127 Z3298 127)⟩,⟨⟨(R Z484 u42 42),(R (R Z5080 u22 22) u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1444 u84 84),Z6316,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R Z2504 u104 104),(R (R Z7821 u104 104) u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3575⟩,⟨⟨Z684,(R (R Z5313 u22 22) u86 86),Z684,Z684⟩,⟨(R Z1814 u97 97),(R Z6724 u104 104),(R Z1814 u97 97),(R Z1814 u97 97)⟩,Z2855,Z3813⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4765,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z978,Z5577,Z978,Z978⟩,⟨Z2051,Z7124,Z2051,Z2051⟩,Z3195⟩,⟨⟨(R u15 Z308 15),(R (R Z4947 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1324,Z5870,Z1324,Z1324⟩,⟨Z2344,Z7606,Z2344,Z2344⟩,Z3359⟩,⟨⟨(R u15 Z519 15),Z5159,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1495 u95 95),(R Z6468 u104 104),(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u49 Z2608 49),Z3661⟩,⟨⟨Z711,(R (R Z5338 u22 22) u86 86),Z711,Z711⟩,⟨Z1894,Z6825,Z1894,Z1894⟩,(R u113 Z2947 113),Z3854⟩⟩,⟨⟨⟨Z167,Z4818,Z167,Z167⟩,⟨(R Z1150 u24 24),Z5774,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 Z2116 106),(R Z7172 u118 118),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R Z3228 u118 118)⟩,⟨⟨(R Z376 u24 24),Z5016,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1369,Z6027,Z1369,Z1369⟩,⟨(R Z2371 u42 42),(R Z7669 u104 104),(R Z2371 u42 42),(R Z2371 u42 42)⟩,Z3434⟩,⟨⟨(R u44 Z581 44),(R (R (R Z5194 u22 22) u84 84) u86 86),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1551 u86 86),Z6588,(R Z1551 u86 86),(R Z1551 u86 86)⟩,(R u116 (R (R Z2695 u84 84) u114 114) 116),Z3697⟩,⟨⟨(R u15 Z735 15),(R (R Z5379 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1924,Z6892,Z1924,Z1924⟩,(R u106 Z3001 106),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4294 u22 22) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z786 79),(R (R Z5408 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2015,Z7003,Z2015,Z2015⟩,(R u44 Z3074 44)⟩,⟨⟨(R u65 Z226 65),Z4882,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1262,Z5806,Z1262,Z1262⟩,⟨(R Z2237 u108 108),(R Z7370 u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z446 65),Z5050,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,Z6167,Z1410,Z1410⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7781 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3521⟩,⟨⟨(R u15 Z634 15),(R Z5273 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1786,Z6660,Z1786,Z1786⟩,(R u63 Z2815 63),Z3749⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4734 u84 84),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z917,Z5550,Z917,Z917⟩,⟨Z2039,Z7081,Z2039,Z2039⟩,(R u127 Z3153 127)⟩,⟨⟨Z284,(R Z4927 u84 84),Z284,Z284⟩,⟨(R u18 Z1299 18),Z5836,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u44 Z2267 44),(R Z7470 u104 104),(R u44 Z2267 44),(R u44 Z2267 44)⟩,Z3318⟩,⟨⟨(R u106 Z492 106),(R (R Z5085 u22 22) u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1471,Z6404,Z1471,Z1471⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z7832 u104 104) u118 118),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3589⟩,⟨⟨Z691,(R (R Z5324 u22 22) u86 86),Z691,Z691⟩,⟨(R u44 Z1823 44),Z6747,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R Z2883 u24 24),Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4780 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1045 u17 17) u22 22),Z5613,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2083,(R Z7138 u104 104),Z2083,Z2083⟩,Z3200⟩,⟨⟨(R u79 Z331 79),(R (R Z4951 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1333,Z5968,Z1333,Z1333⟩,⟨Z2350,(R (R Z7616 u104 104) u118 118),Z2350,Z2350⟩,Z3378⟩,⟨⟨(R u79 Z543 79),Z5164,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1500,Z6492,Z1500,Z1500⟩,(R u116 (R u113 Z2623 113) 116),Z3668⟩,⟨⟨Z716,(R (R Z5348 u22 22) u86 86),Z716,Z716⟩,⟨Z1900,Z6838,Z1900,Z1900⟩,(R u113 Z2956 113),Z3866⟩⟩,⟨⟨⟨Z178,Z4859,Z178,Z178⟩,⟨(R u88 Z1159 88),Z5778,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 (R u98 Z2167 98) 106),(R Z7325 u104 104),(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,(R u63 Z3236 63)⟩,⟨⟨(R u88 Z382 88),Z5021,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1376,(R Z6075 u104 104),Z1376,Z1376⟩,⟨(R u106 Z2381 106),(R Z7683 u118 118),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3455⟩,⟨⟨Z594,(R (R (R Z5199 u22 22) u84 84) u86 86),Z594,Z594⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z6603 u104 104),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,Z2700,Z3704⟩,⟨⟨(R u79 Z744 79),(R (R Z5384 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1932,Z6900,Z1932,Z1932⟩,(R u106 Z3010 106),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4310 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 (R u79 Z790 79) 96),(R (R Z5413 u22 22) u86 86),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z2025 u104 104),Z7010,(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3101⟩,⟨⟨(R u65 Z237 65),Z4894,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1283,Z5810,Z1283,Z1283⟩,⟨(R u44 Z2247 44),(R Z7379 u104 104),(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u65 Z452 65),Z5054,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1424,Z6252,Z1424,Z1424⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7797 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3539⟩,⟨⟨(R u79 Z648 79),(R Z5281 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1796,Z6672,Z1796,Z1796⟩,(R u127 Z2837 127),Z3760⟩⟩,⟨⟨⟨Z88,Z4745,Z88,Z88⟩,⟨Z963,Z5556,Z963,Z963⟩,⟨Z2043,Z7106,Z2043,Z2043⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z294 u86 86),(R (R Z4937 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u18 Z1306 18),Z5857,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2318,Z7567,Z2318,Z2318⟩,Z3324⟩,⟨⟨(R u106 Z500 106),Z5110,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1481,(R Z6424 u104 104),Z1481,Z1481⟩,(R u113 Z2534 113),Z3613⟩,⟨⟨Z696,(R (R Z5328 u22 22) u86 86),Z696,Z696⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6768,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,(R u116 (R u88 Z2903 88) 116),Z3830⟩⟩,⟨⟨⟨Z159,(R (R Z4790 u22 22) u86 86),Z159,Z159⟩,⟨Z1064,Z5753,Z1064,Z1064⟩,⟨(R Z2105 u42 42),Z7146,(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3209⟩,⟨⟨(R u79 Z341 79),Z4974,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1339 u82 82),Z5996,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2357,(R Z7632 u118 118),Z2357,Z2357⟩,Z3397⟩,⟨⟨(R u79 Z551 79),Z5179,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1519,(R Z6528 u118 118),Z1519,Z1519⟩,(R u113 Z2634 113),Z3684⟩,⟨⟨Z720,(R (R Z5354 u22 22) u86 86),Z720,Z720⟩,⟨Z1911,(R Z6863 u104 104),Z1911,Z1911⟩,Z2978,Z3875⟩⟩,⟨⟨⟨Z189,Z4864,Z189,Z189⟩,⟨(R Z1181 u95 95),Z5782,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 (R u98 Z2171 98) 106),(R Z7336 u104 104),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u88 Z393 88),Z5027,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1390 u95 95),(R Z6096 u118 118),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u106 Z2387 106),Z7711,(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3463⟩,⟨⟨Z605,(R (R (R Z5204 u22 22) u84 84) u86 86),Z605,Z605⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z6624 u118 118),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,(R u113 Z2738 113),Z3727⟩,⟨⟨(R u79 Z750 79),(R (R Z5388 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1939,Z6923,Z1939,Z1939⟩,(R u63 Z3036 63),(R Z4214 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4258 u22 22) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z759 15),(R (R Z5394 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u98 Z1957 98),(R Z6964 u104 104),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u127 Z3051 127)⟩,⟨⟨Z194,Z4872,Z194,Z194⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5790,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 (R u98 Z2182 98) 106),(R Z7346 u104 104),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u1 Z415 1),Z5034,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1397,Z6136,Z1397,Z1397⟩,⟨(R u106 Z2392 106),Z7729,(R u106 Z2392 106),(R u106 Z2392 106)⟩,Z3491⟩,⟨⟨(R Z615 u108 108),(R Z5223 u84 84),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6639 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2750 u118 118),Z3737⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4634,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5430,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2032,Z7055,Z2032,Z2032⟩,(R Z3120 u108 108)⟩,⟨⟨(R Z270 u22 22),(R (R Z4905 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u18 Z1290 18),Z5824,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u44 Z2252 44),(R Z7416 u104 104),(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u127 Z3295 127)⟩,⟨⟨Z471,(R (R Z5076 u22 22) u86 86),Z471,Z471⟩,⟨(R u96 Z1433 96),(R Z6288 u118 118),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2501 u104 104) u108 108),Z7814,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3559⟩,⟨⟨(R u79 Z660 79),(R Z5301 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1809,(R Z6712 u118 118),Z1809,Z1809⟩,(R u127 Z2849 127),Z3765⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4758,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z969,Z5573,Z969,Z969⟩,⟨Z2048,Z7120,Z2048,Z2048⟩,Z3182⟩,⟨⟨(R Z299 u86 86),(R (R Z4943 u22 22) u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1317,Z5864,Z1317,Z1317⟩,⟨Z2341,Z7584,Z2341,Z2341⟩,Z3352⟩,⟨⟨Z506,Z5153,Z506,Z506⟩,⟨Z1492,Z6447,Z1492,Z1492⟩,(R u49 (R u18 Z2548 18) 49),Z3647⟩,⟨⟨Z705,(R (R Z5335 u22 22) u86 86),Z705,Z705⟩,⟨Z1873,(R Z6811 u104 104),Z1873,Z1873⟩,(R u113 Z2940 113),Z3847⟩⟩,⟨⟨⟨Z164,(R (R Z4797 u22 22) u86 86),Z164,Z164⟩,⟨(R Z1074 u86 86),Z5764,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2112 106),(R (R Z7156 u104 104) u118 118),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R Z3225 u118 118)⟩,⟨⟨Z353,Z4987,Z353,Z353⟩,⟨Z1363,Z6008,Z1363,Z1363⟩,⟨Z2368,(R Z7658 u118 118),Z2368,Z2368⟩,Z3417⟩,⟨⟨Z565,Z5187,Z565,Z565⟩,⟨(R u96 Z1538 96),(R Z6576 u104 104),(R u96 Z1538 96),(R u96 Z1538 96)⟩,(R u116 Z2681 116),Z3692⟩,⟨⟨(R u15 Z728 15),(R (R Z5376 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1920 u97 97),Z6880,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u106 Z2994 106),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4278 u22 22) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z765 15),(R (R Z5405 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1978,(R Z6985 u104 104),Z1978,Z1978⟩,(R u127 Z3063 127)⟩,⟨⟨(R u1 Z213 1),Z4879,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1259 u17 17),Z5802,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2229,(R Z7363 u104 104),Z2229,Z2229⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R u65 Z437 65),Z5045,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1404,Z6148,Z1404,Z1404⟩,⟨Z2401,Z7775,Z2401,Z2401⟩,Z3500⟩,⟨⟨(R u15 Z621 15),(R Z5231 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u114 114),(R Z6651 u104 104),(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R u98 (R Z1761 u97 97) 98) u114 114)⟩,(R Z2778 u22 22),Z3745⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4694,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z5545,(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z2036,Z7067,Z2036,Z2036⟩,(R u63 Z3140 63)⟩,⟨⟨Z275,Z4920,Z275,Z275⟩,⟨(R u18 Z1296 18),Z5832,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u44 Z2262 44),Z7453,(R u44 Z2262 44),(R u44 Z2262 44)⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨(R Z485 u42 42),(R (R Z5082 u22 22) u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1447,(R Z6323 u104 104),Z1447,Z1447⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z7822 u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3577⟩,⟨⟨Z688,(R (R Z5317 u22 22) u86 86),Z688,Z688⟩,⟨(R Z1815 u97 97),Z6736,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2859,Z3814⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u18 Z984 18),Z5580,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2052,(R Z7126 u118 118),Z2052,Z2052⟩,Z3196⟩,⟨⟨(R u15 Z309 15),(R (R Z4948 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1326,Z5871,Z1326,Z1326⟩,⟨Z2345,Z7611,Z2345,Z2345⟩,Z3372⟩,⟨⟨(R u15 Z525 15),Z5160,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1496 u95 95),Z6472,(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u49 Z2610 49),Z3663⟩,⟨⟨Z712,(R (R Z5339 u22 22) u86 86),Z712,Z712⟩,⟨Z1896,(R Z6827 u118 118),Z1896,Z1896⟩,(R u113 Z2952 113),Z3858⟩⟩,⟨⟨⟨Z172,Z4822,Z172,Z172⟩,⟨(R Z1154 u24 24),Z5775,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2119 106),(R Z7300 u104 104),(R u106 Z2119 106),(R u106 Z2119 106)⟩,(R Z3229 u118 118)⟩,⟨⟨(R Z377 u24 24),Z5017,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1370,Z6028,Z1370,Z1370⟩,⟨(R u106 Z2375 106),(R (R Z7671 u104 104) u118 118),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3451⟩,⟨⟨(R u44 Z585 44),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6596 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u116 (R (R Z2696 u84 84) u114 114) 116),Z3699⟩,⟨⟨(R u15 Z741 15),(R (R Z5380 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1926,Z6893,Z1926,Z1926⟩,(R u106 Z3003 106),(R (R Z4058 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4298 u22 22) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R Z5409 u22 22) u86 86),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2016,(R Z7007 u118 118),Z2016,Z2016⟩,(R u44 Z3083 44)⟩,⟨⟨(R u65 Z227 65),Z4890,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1264,Z5807,Z1264,Z1264⟩,⟨(R Z2238 u108 108),(R Z7375 u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z447 65),Z5051,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1414,Z6168,Z1414,Z1414⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7785 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3522⟩,⟨⟨(R u79 Z645 79),(R Z5274 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1787,(R Z6667 u118 118),Z1787,Z1787⟩,(R u63 Z2824 63),Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4735 u22 22) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z922,Z5551,Z922,Z922⟩,⟨Z2040,Z7096,Z2040,Z2040⟩,(R u127 Z3154 127)⟩,⟨⟨Z286,(R Z4931 u84 84),Z286,Z286⟩,⟨(R u18 Z1302 18),Z5853,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2300,(R (R Z7472 u104 104) u118 118),Z2300,Z2300⟩,Z3319⟩,⟨⟨(R u106 Z495 106),(R (R Z5086 u22 22) u86 86),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1478,Z6416,Z1478,Z1478⟩,⟨(R u113 Z2530 113),(R Z7842 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3591⟩,⟨⟨Z693,(R (R Z5325 u22 22) u86 86),Z693,Z693⟩,⟨Z1825,Z6764,Z1825,Z1825⟩,(R (R Z2884 u24 24) u52 52),Z3826⟩⟩,⟨⟨⟨Z139,(R Z4781 u84 84),Z139,Z139⟩,⟨(R (R Z1046 u17 17) u22 22),Z5628,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2096,(R Z7143 u118 118),Z2096,Z2096⟩,Z3201⟩,⟨⟨(R u79 Z334 79),Z4969,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1335 u82 82),Z5980,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2351,(R Z7617 u104 104),Z2351,Z2351⟩,Z3380⟩,⟨⟨(R u79 Z544 79),Z5168,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1506,Z6500,Z1506,Z1506⟩,(R u116 (R u113 Z2624 113) 116),Z3672⟩,⟨⟨Z717,(R (R Z5349 u22 22) u86 86),Z717,Z717⟩,⟨Z1901,Z6855,Z1901,Z1901⟩,(R u113 Z2958 113),Z3868⟩⟩,⟨⟨⟨Z182,Z4860,Z182,Z182⟩,⟨(R u88 Z1161 88),Z5779,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2168 106),(R Z7330 u118 118),(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u88 Z385 88),Z5023,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1377,(R Z6076 u104 104),Z1377,Z1377⟩,⟨Z2384,Z7684,Z2384,Z2384⟩,Z3456⟩,⟨⟨Z599,(R (R (R Z5200 u22 22) u84 84) u86 86),Z599,Z599⟩,⟨(R u96 Z1645 96),(R Z6604 u104 104),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u49 Z2706 49),Z3706⟩,⟨⟨(R u79 Z746 79),(R (R Z5385 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1933,Z6919,Z1933,Z1933⟩,(R Z3013 u114 114),(R (R Z4126 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4574,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z791 79),(R (R Z5414 u22 22) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2027 u104 104),(R Z7016 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u116 Z3106 116)⟩,⟨⟨(R u65 Z238 65),Z4898,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1285,Z5811,Z1285,Z1285⟩,⟨(R u44 Z2248 44),(R (R Z7381 u104 104) u118 118),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u127 Z3291 127)⟩,⟨⟨Z455,(R (R (R Z5057 u22 22) u84 84) u86 86),Z455,Z455⟩,⟨(R u96 Z1426 96),Z6260,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7801 u104 104) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3542⟩,⟨⟨(R u79 Z656 79),(R Z5282 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1797,(R Z6696 u118 118),Z1797,Z1797⟩,(R u127 Z2840 127),Z3761⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4747,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z964 u84 84),Z5558,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2044,Z7107,Z2044,Z2044⟩,(R u127 Z3165 127)⟩,⟨⟨Z295,(R (R Z4938 u22 22) u86 86),Z295,Z295⟩,⟨Z1307,Z5858,Z1307,Z1307⟩,⟨Z2319,(R Z7571 u104 104),Z2319,Z2319⟩,Z3325⟩,⟨⟨(R u106 Z501 106),Z5111,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1482,Z6428,Z1482,Z1482⟩,(R u113 Z2536 113),Z3620⟩,⟨⟨Z697,(R (R Z5330 u22 22) u86 86),Z697,Z697⟩,⟨(R u98 Z1848 98),(R Z6772 u104 104),(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2912,Z3831⟩⟩,⟨⟨⟨Z160,(R (R Z4791 u22 22) u86 86),Z160,Z160⟩,⟨Z1065,Z5757,Z1065,Z1065⟩,⟨(R Z2107 u42 42),(R Z7150 u118 118),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3210⟩,⟨⟨(R u79 Z343 79),Z4975,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1340 u82 82),Z6000,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2358,(R Z7636 u104 104),Z2358,Z2358⟩,Z3399⟩,⟨⟨(R u79 Z555 79),Z5182,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 Z1527 96),Z6531,(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R u113 Z2635 113),Z3686⟩,⟨⟨Z721,(R (R Z5359 u22 22) u86 86),Z721,Z721⟩,⟨Z1912,(R Z6865 u104 104),Z1912,Z1912⟩,(R Z2986 u42 42),Z3879⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4865,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z5783,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u106 Z2172 106),Z7339,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u88 Z396 88),Z5028,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1392 u95 95),Z6099,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2388,(R Z7714 u104 104),Z2388,Z2388⟩,Z3464⟩,⟨⟨Z608,(R (R (R Z5205 u22 22) u84 84) u86 86),Z608,Z608⟩,⟨(R u96 (R u88 Z1650 88) 96),Z6627,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,(R u113 Z2739 113),Z3729⟩,⟨⟨(R u79 Z751 79),(R (R Z5389 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1940,Z6924,Z1940,Z1940⟩,(R u63 Z3037 63),(R Z4218 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22519 ok22519)
