import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s30963 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309941) (lf 90117) (lf 90117)) (node (lf 1269911) (lf 113262583201856) (lf 1269911) (lf 1269911)) (node (lf 12175328519691862294538) (lf 972892977628856332) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484331) (lf 8560235103986494619698) (lf 16980484331) (lf 16980484331))) (node (node (lf 1138699) (lf 119856431841296) (lf 1138699) (lf 1138699)) (node (lf 15637749897) (lf 9298086860234290741312) (lf 15637749897) (lf 15637749897)) (node (lf 63228026216531) (lf 8117450179329202356244) (lf 63228026216531) (lf 63228026216531)) (node (lf 2039929) (lf 1062968271932588092) (lf 2039929) (lf 2039929))) (node (node (lf 114908697043081) (lf 864786790262095896) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424767508519) (lf 972870987127537672) (lf 65424767508519) (lf 65424767508519)) (node (lf 136354006221012) (lf 118758664699946) (lf 136354006221012) (lf 136354006221012)) (node (lf 3326217) (lf 8707908153360427843666) (lf 3326217) (lf 3326217))) (node (node (lf 10330428900450345598996) (lf 8043645193033766928412) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723839311901) (lf 8560226073697495678984) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315726437) (lf 891820483057057840) (lf 7315726437) (lf 7315726437)) (lf 3440961))) (node (node (node (lf 872488965) (lf 3539327) (lf 872488965) (lf 872488965)) (node (lf 12953329821) (lf 136353804124246) (lf 12953329821) (lf 12953329821)) (node (lf 15906463885) (lf 6789167512429386874900) (lf 15906463885) (lf 15906463885)) (node (lf 62129722499121) (lf 8117450199120411656248) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7453250302387237781643) (lf 8855256889685120040976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 9150666042126304673878) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206034056095482002) (lf 8560235087493820203028) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1121530463204868280) (lf 8117504248913009967172) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10403094675) (lf 954868679756480536) (lf 10403094675) (lf 10403094675)) (node (lf 31339772813337) (lf 6789203534629336137736) (lf 31339772813337) (lf 31339772813337)) (node (lf 120960977617050) (lf 7674728333653995716650) (lf 120960977617050) (lf 120960977617050)) (lf 3375385)) (node (node (lf 12550627467) (lf 100066832859176) (lf 12550627467) (lf 12550627467)) (node (lf 35738222010417) (lf 7231790286609372577804) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892455) (lf 936859778536783920) (lf 1892455) (lf 1892455)) (lf 3293515))) (node (node (node (lf 2617319431) (lf 79168327057424) (lf 2617319431) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 9298023799943902789678) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695823) (lf 1062930883168043028) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 9002956965054864048184) (lf 16443662547) (lf 16443662547))) (node (node (lf 702640716170477700) (lf 10469212184) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 62125695639569) (lf 8117197971152999383048) (lf 62125695639569) (lf 62125695639569)) (node (lf 134704738771155) (lf 882796790993518630) (lf 134704738771155) (lf 134704738771155)) (node (lf 16980549821) (lf 8707908145663846449220) (lf 16980549821) (lf 16980549821))) (node (node (lf 46732801187861) (lf 756690502795198492) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279021593) (lf 8560117987306438590472) (lf 66524279021593) (lf 66524279021593)) (node (lf 121510733455517) (lf 9003056036550084984874) (lf 121510733455517) (lf 121510733455517)) (lf 3326247)) (node (node (lf 85837127663781805736230924) (lf 100067235512366) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11953940565910645915652) (lf 990868890009862156) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584161833) (lf 129756868476976) (lf 7584161833) (lf 7584161833)) (lf 3359067))) (node (node (node (lf 1140924423) (lf 8043483056850111528976) (lf 1140924423) (lf 1140924423)) (node (lf 57727112241161) (lf 1080969471201902644) (lf 57727112241161) (lf 57727112241161)) (node (lf 7583965263) (lf 8707691946493453205524) (lf 7583965263) (lf 7583965263)) (node (lf 112434676543674628493180980) (lf 8117450201319434911804) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1187857) (lf 963862685005709336) (lf 1187857) (lf 1187857)) (node (lf 1089973376620322962) (lf 6936723444023752441864) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9002984002601856041108) (lf 8117450189224807006246) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2040001) (lf 1098997069891141706) (lf 2040001) (lf 2040001))) (node (node (lf 1677910035) (lf 8855220867485170778140) (lf 1677910035) (lf 1677910035)) (node (lf 103916399583387) (lf 972885280778911752) (lf 103916399583387) (lf 103916399583387)) (node (lf 827427) (lf 936849882931986480) (lf 827427) (lf 827427)) (lf 3195187)) (node (node (lf 8117288054694580748428) (lf 16107044916) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5436399685) (lf 8560136003903971360780) (lf 5436399685) (lf 5436399685)) (node (lf 7315742795) (lf 8117414167024857743410) (lf 7315742795) (lf 7315742795)) (lf 3309923)))) (node (node (node (node (lf 155659) (lf 3424633) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 131954281152576) (lf 1318945) (lf 1318945)) (node (lf 14698504331) (lf 1044953870201847820) (lf 14698504331) (lf 14698504331)) (node (lf 1135039063399416036) (lf 9003074055346641010738) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5033271307) (lf 783705503489703952) (lf 5033271307) (lf 5033271307)) (node (lf 10994736874783047434250) (lf 9298113881832055013440) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438020456222074355730) (lf 7674737328758622568468) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1693419988264484920) (lf 8707908141265799938108) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 7674566190327676371080) (lf 1135002771930857496) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93696104730989123407757334) (lf 828737101985349640) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16644776148) (lf 9002812842170206535722) (lf 16644776148) (lf 16644776148)) (node (lf 3293453) (lf 1098999269853921372) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 9150512887853136592924) (lf 1269787) (lf 1269787)) (node (lf 139100906021021) (lf 8560235080896750436360) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693637) (lf 118760409694256) (lf 7315693637) (lf 7315693637)) (lf 3178821))) (node (node (node (lf 4630618117) (lf 426019) (lf 4630618117) (lf 4630618117)) (node (lf 352291) (lf 136355548954736) (lf 352291) (lf 352291)) (node (lf 15906611409) (lf 7674611227969055965204) (lf 15906611409) (lf 15906611409)) (node (lf 13577312605488242360368) (lf 7674737348549831868472) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9887580933094851559428) (lf 7896071233846752313360) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11745444006) (lf 846751500964691976) (lf 11745444006) (lf 11745444006)) (node (lf 51132995624981) (lf 1062968269248233492) (lf 51132995624981) (lf 51132995624981)) (node (lf 2072701) (lf 972892981386952772) (lf 2072701) (lf 2072701))) (node (node (lf 14161207443) (lf 1116998268757737496) (lf 14161207443) (lf 14161207443)) (node (lf 31339772715033) (lf 7748434226463977652232) (lf 31339772715033) (lf 31339772715033)) (node (lf 6241869909) (lf 9002893906963499352106) (lf 6241869909) (lf 6241869909)) (lf 3473693)) (node (node (lf 15944730714125) (lf 117659019165736) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557171361) (lf 8559955859918876213260) (lf 106115557171361) (lf 106115557171361)) (node (lf 15638257863) (lf 118761215098928) (lf 15638257863) (lf 15638257863)) (lf 3457359))) (node (node (node (lf 10134560903) (lf 954842291477086224) (lf 10134560903) (lf 10134560903)) (node (lf 127005338443943) (lf 9298239972726016966702) (lf 127005338443943) (lf 127005338443943)) (node (lf 12322920481182758551622) (lf 972875385979420692) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2007157) (lf 1098997068683182136) (lf 2007157) (lf 2007157))) (node (node (lf 3154255887) (lf 837755296490422296) (lf 3154255887) (lf 3154255887)) (node (lf 11216124826914795094032) (lf 6789068426640514777096) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134704470319301) (lf 118758396264486) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664527069) (lf 8560199086184591867974) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 83418980840614172431630340) (lf 100066027552796) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 136901614297257) (lf 7305757404690416893960) (lf 136901614297257) (lf 136901614297257)) (node (lf 16980353237) (lf 891810587452260400) (lf 16980353237) (lf 16980353237)) (lf 3244331)) (node (node (lf 103914386186381) (lf 116559910174766) (lf 103914386186381) (lf 103914386186381)) (node (lf 5839118407) (lf 972875385442549772) (lf 5839118407) (lf 5839118407)) (node (lf 132506789388457) (lf 1098999263142838320) (lf 132506789388457) (lf 132506789388457)) (lf 3318163))) (node (node (node (lf 2751537157) (lf 92368640737296) (lf 2751537157) (lf 2751537157)) (node (lf 57728185999369) (lf 1080980466318344244) (lf 57728185999369) (lf 57728185999369)) (node (lf 925777) (lf 7453331363877431509012) (lf 925777) (lf 925777)) (node (lf 136905641205973) (lf 7674737350748855124028) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 26940249612301) (lf 426008) (lf 26940249612301) (lf 26940249612301)) (node (lf 33538661834773) (lf 7748380183268449107976) (lf 33538661834773) (lf 33538661834773)) (node (lf 65426781003799) (lf 8560199068592405823526) (lf 65426781003799) (lf 65426781003799)) (node (lf 3187075) (lf 9002956978249003581520) (lf 3187075) (lf 3187075))) (node (node (lf 3691175955) (lf 864776894657495068) (lf 3691175955) (lf 3691175955)) (node (lf 103366643826842) (lf 9002893888271801679880) (lf 103366643826842) (lf 103366643826842)) (node (lf 106994141370981130044981282) (lf 1044936275599491120) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424565)) (node (node (lf 8117414157133615890572) (lf 105565330604086) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5436399625) (lf 972885281047347212) (lf 5436399625) (lf 5436399625)) (node (lf 15906726059) (lf 7453367409167124955186) (lf 15906726059) (lf 15906726059)) (lf 3244397)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 270365) (lf 131955220676686) (lf 270365) (lf 270365)) (node (lf 14832771275) (lf 8707908114877520871436) (lf 14832771275) (lf 14832771275)) (node (lf 7584210991) (lf 8117414170323392626744) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403029131) (lf 8855220860888101011472) (lf 10403029131) (lf 10403029131)) (node (lf 102266259726474) (lf 9298239982621621616704) (lf 102266259726474) (lf 102266259726474)) (node (lf 120410819158163) (lf 9002920916466635718676) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712114361) (lf 972886384317087812) (lf 16712114361) (lf 16712114361))) (node (node (lf 936836693155217544) (lf 131948911951896) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 828762948696850582) (lf 909801896485978120) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 51133398212635) (lf 972878685990748202) (lf 51133398212635) (lf 51133398212635)) (node (lf 3457297) (lf 9003056064037875679324) (lf 3457297) (lf 3457297))) (node (node (lf 6107144219) (lf 9298113862040845713436) (lf 6107144219) (lf 6107144219)) (node (lf 1135012671898730652) (lf 1098997065461956616) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15638241477) (lf 1098986069003108400) (lf 15638241477) (lf 15638241477)) (lf 3293509))) (node (node (node (lf 1122437) (lf 16643981379) (lf 1122437) (lf 1122437)) (node (lf 1867944) (lf 864786790262145070) (lf 1867944) (lf 1867944)) (node (lf 14832672909) (lf 846758097833033748) (lf 14832672909) (lf 14832672909)) (node (lf 16175177937) (lf 8560199078488010473528) (lf 16175177937) (lf 16175177937))) (node (node (lf 1206980094371930116) (lf 9298023783451228373008) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 35737416622121) (lf 5460866824533992112136) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327672045637) (lf 9003001981259928535060) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329235005) (lf 9002956971651933814852) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7748434236364146507923) (lf 1080980466318344216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542169) (lf 6936804508817045258248) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605853) (lf 7674755355251759988778) (lf 68725718605853) (lf 68725718605853)) (lf 3408159)) (node (node (lf 51129237020685) (lf 138549740404776) (lf 51129237020685) (lf 51129237020685)) (node (lf 581699) (lf 7453250294686092181516) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 1098992666072973360) (lf 1908841) (lf 1908841)) (lf 3277139))) (node (node (node (lf 13355835527) (lf 1116971880478343184) (lf 13355835527) (lf 13355835527)) (node (lf 1035923583082487942) (lf 954863182198259764) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912858300559) (lf 7231952420594004721684) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867093) (lf 8707908139066776682552) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956871) (lf 981870486713761816) (lf 9731956871) (lf 9731956871)) (node (lf 92487031301390908245950482) (lf 7748299118475156291592) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134705007239381) (lf 8560090982201348735014) (lf 134705007239381) (lf 134705007239381)) (node (lf 1007735) (lf 9002947965552190685254) (lf 1007735) (lf 1007735))) (node (node (lf 117108525670533) (lf 116558702215196) (lf 117108525670533) (lf 117108525670533)) (node (lf 136352328261800) (lf 972880882732335112) (lf 136352328261800) (lf 136352328261800)) (node (lf 1135028616763703452) (lf 990889780730806320) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3408175)) (node (node (lf 121506840682645) (lf 138550143057966) (lf 121506840682645) (lf 121506840682645)) (node (lf 127008023109831) (lf 7674674273965792755724) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150666052579048063144) (lf 6936804531906789441586) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3473761))) (node (node (node (lf 2751668233) (lf 95667175669776) (lf 2751668233) (lf 2751668233)) (node (lf 12416524455) (lf 9150449851752004452406) (lf 12416524455) (lf 12416524455)) (node (lf 16174948559) (lf 8117414150532183326740) (lf 16174948559) (lf 16174948559)) (node (lf 1117027414004498644) (lf 972891881338437692) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 82209907429028706310520840) (lf 13825064984) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 64325524332597) (lf 8707610875103090622472) (lf 64325524332597) (lf 64325524332597)) (node (lf 119311441748119) (lf 1044953871946678310) (lf 119311441748119) (lf 119311441748119)) (node (lf 3285391) (lf 8560280156475442823248) (lf 3285391) (lf 3285391))) (node (node (lf 14429642899) (lf 6863008536317934354460) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026805) (lf 8560181037701221892104) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876163) (lf 891816085010481200) (lf 1876163) (lf 1876163)) (lf 3178809)) (node (node (lf 221207) (lf 138550679928886) (lf 221207) (lf 221207)) (node (lf 7046995977) (lf 9002893890470824935436) (lf 7046995977) (lf 7046995977)) (node (lf 68727060930667) (lf 8707746006181656166450) (lf 68727060930667) (lf 68727060930667)) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 4362346513) (lf 131955623329876) (lf 4362346513) (lf 4362346513)) (node (lf 15906463941) (lf 6936723450620822208532) (lf 15906463941) (lf 15906463941)) (node (lf 62129856913457) (lf 7305793459875714990136) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13624270987) (lf 981863889644191760) (lf 13624270987) (lf 13624270987)) (node (lf 1053944579064422538) (lf 9298239990318203011150) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8929206034056162730178) (lf 8707800032884510294036) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712016089) (lf 9002902928456405270596) (lf 16712016089) (lf 16712016089))) (node (node (lf 5570256915) (lf 1080963973643681816) (lf 5570256915) (lf 5570256915)) (node (lf 100617260679318) (lf 990866690986606600) (lf 100617260679318) (lf 100617260679318)) (node (lf 12765696388745191309338) (lf 7453331375972059414570) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3195157)) (node (node (lf 12550643867) (lf 9298239962830412316700) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 9003056017858387312648) (lf 516155) (lf 516155)) (node (lf 1941733) (lf 990900775847247920) (lf 1941733) (lf 1941733)) (lf 3457353))) (node (node (node (lf 13221601413) (lf 702640708586242064) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 7822239238048180518958) (lf 1368103) (lf 1368103)) (node (lf 1062963874826322060) (lf 945837291111579668) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7852679251) (lf 8560226100085774745656) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321394720901) (lf 9298140877041540218896) (lf 86321394720901) (lf 86321394720901)) (node (lf 62126769446959) (lf 6936606350433440595976) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544308438262509879316) (lf 8560054953404329705510) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 14020088513050138345532) (lf 1098997069488488516) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 29139004497941) (lf 1135026961187029016) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279119897) (lf 7674674271766769500168) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718556701) (lf 972891880130478122) (lf 68725718556701) (lf 68725718556701)) (lf 3162407)) (node (node (lf 85837127537679366701088780) (lf 954855485616848936) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630403) (lf 891789696731316236) (lf 1630403) (lf 1630403)) (node (lf 62129454227497) (lf 1062964968028782640) (lf 62129454227497) (lf 62129454227497)) (lf 3424597))) (node (node (node (lf 7305658333200028598407) (lf 6420169578360718196752) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339370061863) (lf 864793387331960884) (lf 31339370061863) (lf 31339370061863)) (node (lf 114363102445710) (lf 7748461254658811691028) (lf 114363102445710) (lf 114363102445710)) (node (lf 68727329169461) (lf 7453367414664683094076) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13892706443) (lf 92362466721816) (lf 13892706443) (lf 13892706443)) (node (lf 102266796662930) (lf 6272640657369000624136) (lf 102266796662930) (lf 102266796662930)) (node (lf 134704738771093) (lf 7231970444888118886438) (lf 134704738771093) (lf 134704738771093)) (node (lf 2072825) (lf 8560280150977884684358) (lf 2072825) (lf 2072825))) (node (node (lf 116558232961156) (lf 138548935098396) (lf 116558232961156) (lf 116558232961156)) (node (lf 94905178124558541550665754) (lf 9002857859474782650376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 193520221159456) (lf 846777889042399280) (lf 193520221159456) (lf 193520221159456)) (lf 3211569)) (node (node (lf 121506572181645) (lf 13825065012) (lf 121506572181645) (lf 121506572181645)) (node (lf 963883583311200390) (lf 9002839847275296391180) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1117024664621449384) (lf 9002839868166017318962) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3162467))) (node (node (node (lf 79174032212100) (lf 105562780467216) (lf 79174032212100) (lf 79174032212100)) (node (lf 128105521160359) (lf 8855301948771138011194) (lf 128105521160359) (lf 128105521160359)) (node (lf 1728595) (lf 7305793440084505690132) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 9002947960054632546364) (lf 8121147479) (lf 8121147479))) (node (node (lf 79724190736521) (lf 16107044888) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593337364) (lf 6936741458422261956616) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118761685926038) (lf 828755793683021866) (lf 118761685926038) (lf 118761685926038)) (node (lf 3449251) (lf 990910679370924114) (lf 3449251) (lf 3449251))) (node (node (lf 963870385950048390) (lf 8855274910680699322396) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723570860085) (lf 8560199052099731406856) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990891) (lf 990895278289027120) (lf 1990891) (lf 1990891)) (lf 3506491)) (node (node (lf 10551816850932691550222) (lf 117660227125306) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1477237857751433224) (lf 972891878117212172) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 1639378441600868458) (lf 9002902918560800620594) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3506545))))) (node (node (node (node (node (lf 155653) (lf 3342709) (lf 155653) (lf 155653)) (node (lf 1269903) (lf 116561118134336) (lf 1269903) (lf 1269903)) (node (lf 14698537163) (lf 8560235083095773691916) (lf 14698537163) (lf 14698537163)) (node (lf 16175177957) (lf 1044953872751984690) (lf 16175177957) (lf 16175177957))) (node (node (lf 1006739467) (lf 131951059927056) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160329) (lf 8043735284817523802176) (lf 128105521160329) (lf 128105521160329)) (node (lf 102157552558725185994768402) (lf 8560172037099036901396) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528306077753) (lf 1098997068951617596) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 114909770817677) (lf 954858784151683096) (lf 114909770817677) (lf 114909770817677)) (node (lf 93694038668630720082395158) (lf 8560054936911655288840) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564376788) (lf 990885382684278826) (lf 14564376788) (lf 14564376788)) (node (lf 3178765) (lf 9003056058540317540434) (lf 3178765) (lf 3178765))) (node (node (lf 10330428896601853558792) (lf 8855301932278463594524) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570810909) (lf 8707800026287440527368) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852597349) (lf 909834881834975280) (lf 7852597349) (lf 7852597349)) (lf 3506497))) (node (node (node (lf 1409359877) (lf 864770297587589136) (lf 1409359877) (lf 1409359877)) (node (lf 12953329809) (lf 131956025983066) (lf 12953329809) (lf 12953329809)) (node (lf 14832771269) (lf 6936741465019331723284) (lf 14832771269) (lf 14832771269)) (node (lf 62129454063665) (lf 8560172056890246201400) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1155085) (lf 9150404794865009737744) (lf 1155085) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 9298239996915272777818) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1744981) (lf 9002956945263654748180) (lf 1744981) (lf 1744981)) (node (lf 8389615723) (lf 8560226106682844512324) (lf 8389615723) (lf 8389615723))) (node (node (lf 12013707411) (lf 963875879145439256) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136309) (lf 6936777487219280986120) (lf 66524279136309) (lf 66524279136309)) (node (lf 120960977551514) (lf 972885283060613162) (lf 120960977551514) (lf 120960977551514)) (lf 3424537)) (node (node (lf 14698111115) (lf 102265856147496) (lf 14698111115) (lf 14698111115)) (node (lf 11806208975238779568160) (lf 7674512144379207122956) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047274567) (lf 1044946171204288560) (lf 7047274567) (lf 7047274567)) (lf 3342667))) (node (node (node (lf 4764803079) (lf 819734300642705424) (lf 4764803079) (lf 4764803079)) (node (lf 88859811120685952352403462) (lf 8855392014166615818286) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535523139655) (lf 1098959680723877908) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662515) (lf 990910677626093624) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 783712100156669976) (lf 1171471) (lf 1171471)) (node (lf 62126769446929) (lf 8559919828922833928200) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311307530389) (lf 891803990382477350) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980484317) (lf 9003056050843736145988) (lf 16980484317) (lf 16980484317))) (node (node (lf 83417800140907063963435012) (lf 7822176177757792567324) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94300641405253634983526424) (lf 8707691939896383438856) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16980353243) (lf 828760191729549360) (lf 16980353243) (lf 16980353243)) (lf 3424553)) (node (node (lf 86322065875085) (lf 102266258800686) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295801989) (lf 1044912086343614476) (lf 14295801989) (lf 14295801989)) (node (lf 8121032745) (lf 134154915053616) (lf 8121032745) (lf 8121032745)) (lf 3391835))) (node (node (node (lf 1677795335) (lf 8855139796094808195088) (lf 1677795335) (lf 1677795335)) (node (lf 31339370061833) (lf 1116998268757737524) (lf 31339370061833) (lf 31339370061833)) (node (lf 7583965263) (lf 9002839851673342902292) (lf 7583965263) (lf 7583965263)) (node (lf 112434676557187076642734132) (lf 8560172059089269456956) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 26939175854093) (lf 1080956277062172696) (lf 26939175854093) (lf 26939175854093)) (node (lf 33538930286643) (lf 7231871349203642138632) (lf 33538930286643) (lf 33538930286643)) (node (lf 9003002017000365523092) (lf 8560172046994641551398) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1974465) (lf 8560280153176907939914) (lf 1974465) (lf 1974465))) (node (node (lf 1677910023) (lf 9150368772665060474908) (lf 1677910023) (lf 1677910023)) (node (lf 102816351084699) (lf 8117450172732132589576) (lf 102816351084699) (lf 102816351084699)) (node (lf 876647) (lf 945857082320945200) (lf 876647) (lf 876647)) (lf 3309875)) (node (node (lf 8117414157133615939732) (lf 16643981364) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7047012421) (lf 7305793435686459179020) (lf 7047012421) (lf 7047012421)) (node (lf 7315742763) (lf 8560136024794692288562) (lf 7315742763) (lf 7315742763)) (lf 3342691)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 136352327729216) (lf 2214830105) (lf 2214830105)) (node (lf 120410416439435) (lf 1062968268711362572) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211051) (lf 7231970454783723536440) (lf 7584211051) (lf 7584211051))) (node (node (lf 2885902347) (lf 6715398548333900709904) (lf 2885902347) (lf 2885902347)) (node (lf 10994736881380117200906) (lf 8855419045659984740416) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 120410953392339) (lf 8560181044298291658772) (lf 120410953392339) (lf 120410953392339)) (node (lf 1693419988130267192) (lf 9003056046445689634876) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 936828446616682632) (lf 100059182432280) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101717107957927) (lf 846751500763267080) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 7231952432688632627242) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 1062977069904658536) (lf 3326221) (lf 3326221))) (node (node (lf 1946378259) (lf 8043735265026314502172) (lf 1946378259) (lf 1946378259)) (node (lf 139101174472861) (lf 9002956938666584981512) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852564549) (lf 990899676335603760) (lf 7852564549) (lf 7852564549)) (lf 3195205))) (node (node (node (lf 4630683653) (lf 548916) (lf 4630683653) (lf 4630683653)) (node (lf 417827) (lf 138554572243056) (lf 417827) (lf 417827)) (node (lf 14832771213) (lf 9002776801278559600660) (lf 14832771213) (lf 14832771213)) (node (lf 13577312604388730732592) (lf 972886383511781432) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1206973497100812292) (lf 8043645186436697161744) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11745443982) (lf 1098959680724000788) (lf 11745443982) (lf 11745443982)) (node (lf 64327135158341) (lf 1098997066267262996) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727732084845) (lf 8117513256112264724548) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013756563) (lf 1135012667535654936) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136297) (lf 972875385174114312) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369947) (lf 7453376411968333201450) (lf 8389369947) (lf 8389369947)) (lf 3490077)) (node (node (lf 18143888187405) (lf 119858042454056) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559225) (lf 9002677717688710758412) (lf 12953559225) (lf 12953559225)) (node (lf 15638257831) (lf 990906273405468720) (lf 15638257831) (lf 15638257831)) (lf 3490127))) (node (node (node (lf 11208302727) (lf 963849490866044944) (lf 11208302727) (lf 11208302727)) (node (lf 100616656707719) (lf 9298276001523035996206) (lf 100616656707719) (lf 100616656707719)) (node (lf 12322920481182758551566) (lf 8117369114535909539860) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 66528306159701) (lf 8560280143281303289912) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5301739535) (lf 864776894657298456) (lf 5301739535) (lf 5301739535)) (node (lf 11216124835161333628944) (lf 6936642379230459625480) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 117112149942421) (lf 1044926379994775590) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664527037) (lf 972891882009526342) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 83418980840616371454885892) (lf 102265050841116) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 136902151184553) (lf 7453331357280361742344) (lf 136902151184553) (lf 136902151184553)) (node (lf 14832803997) (lf 936846584397054000) (lf 14832803997) (lf 14832803997)) (lf 3309867)) (node (node (lf 121508719730843) (lf 119858445107246) (lf 121508719730843) (lf 121508719730843)) (node (lf 6912860231) (lf 8560090967907697573900) (lf 6912860231) (lf 6912860231)) (node (lf 136904835899561) (lf 1062977062656868400) (lf 136904835899561) (lf 136904835899561)) (lf 3375457))) (node (node (node (lf 22541666230281) (lf 756683905725431824) (lf 22541666230281) (lf 22541666230281)) (node (lf 10920940896786378440712) (lf 1135039055815114804) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 663569) (lf 7674692292762348781588) (lf 663569) (lf 663569)) (node (lf 9298276040563618513108) (lf 972886383780216892) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 44533509398541) (lf 12214255640) (lf 44533509398541) (lf 44533509398541)) (node (lf 64325524299827) (lf 972868788104249352) (lf 64325524299827) (lf 64325524299827)) (node (lf 1540295949585891350) (lf 8560226090190170095654) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3219847) (lf 1044953874765250640) (lf 3219847) (lf 3219847))) (node (node (lf 5838659603) (lf 954848888547082268) (lf 5838659603) (lf 5838659603)) (node (lf 103366643761306) (lf 7674737322161552801800) (lf 103366643761306) (lf 103366643761306)) (node (lf 1892581) (lf 1062950674377408560) (lf 1892581) (lf 1892581)) (lf 3359031)) (node (node (lf 270363) (lf 116560447045686) (lf 270363) (lf 270363)) (node (lf 7047012361) (lf 8117450174931155845132) (lf 7047012361) (lf 7047012361)) (node (lf 15772246187) (lf 7674728338052042227762) (lf 15772246187) (lf 15772246187)) (lf 3260781)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 2214797329) (lf 136353267253326) (lf 2214797329) (lf 2214797329)) (node (lf 15906513099) (lf 9003056020057410568204) (lf 15906513099) (lf 15906513099)) (node (lf 7449731119) (lf 8560136028093227171896) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476770955) (lf 9297942718657935556624) (lf 11476770955) (lf 11476770955)) (node (lf 128655344124075) (lf 9298276011418640646208) (lf 128655344124075) (lf 128655344124075)) (node (lf 133605361377491) (lf 972891878654083092) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641238745) (lf 8117459212916736180292) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1204243) (lf 136347495333912) (lf 1204243) (lf 1204243)) (node (lf 101167352135846) (lf 936823494652854280) (lf 101167352135846) (lf 101167352135846)) (node (lf 67626072694859) (lf 8560118005998136262698) (lf 67626072694859) (lf 67626072694859)) (node (lf 3522833) (lf 9003074078436385194076) (lf 3522833) (lf 3522833))) (node (node (lf 3959644179) (lf 8855419025868775440412) (lf 3959644179) (lf 3959644179)) (node (lf 138551150198940) (lf 8560280116893024223240) (lf 138551150198940) (lf 138551150198940)) (node (lf 1908965) (lf 936857579513495600) (lf 1908965) (lf 1908965)) (lf 3342661))) (node (node (node (lf 13221568645) (lf 954868679756480547) (lf 13221568645) (lf 13221568645)) (node (lf 15302197380) (lf 954858784151732270) (lf 15302197380) (lf 15302197380)) (node (lf 15906414733) (lf 882786895388868628) (lf 15906414733) (lf 15906414733)) (node (lf 16175145169) (lf 8707773031077955321912) (lf 16175145169) (lf 16175145169))) (node (node (lf 86321394720907) (lf 8855364976076177129488) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941189333009) (lf 6124949611188743929864) (lf 26941189333009) (lf 26941189333009)) (node (lf 51132995510293) (lf 8707908119275567382548) (lf 51132995510293) (lf 51132995510293)) (node (lf 68726792364093) (lf 990910678431400004) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1220629) (lf 1117009263874179096) (lf 1220629) (lf 1220629)) (node (lf 66524816023605) (lf 7231952413996934955016) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389369941) (lf 972888581595545642) (lf 8389369941) (lf 8389369941)) (lf 3440927)) (node (node (lf 51131384569877) (lf 7822203205952626606120) (lf 51131384569877) (lf 51131384569877)) (node (lf 614467) (lf 828739301008605196) (lf 614467) (lf 614467)) (node (lf 66528037642343) (lf 118761349333040) (lf 66528037642343) (lf 66528037642343)) (lf 3293523))) (node (node (node (lf 11208417415) (lf 1134986279256260624) (lf 11208417415) (lf 11208417415)) (node (lf 1035927981128999046) (lf 1080963973643681844) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 114912858267791) (lf 7305739396888977145876) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867061) (lf 9003056044246666379320) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745239183) (lf 1080949679992307736) (lf 11745239183) (lf 11745239183)) (node (lf 92487031319405306755432466) (lf 8117233999950018412552) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510599237781) (lf 9002812839971183280166) (lf 121510599237781) (lf 121510599237781)) (node (lf 1007727) (lf 9002956972751445442630) (lf 1007727) (lf 1007727))) (node (node (lf 85771907383428) (lf 119857237147676) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 8117414143935113560072) (lf 1531963) (lf 1531963)) (node (lf 23623073872) (lf 1044932977064558640) (lf 23623073872) (lf 23623073872)) (lf 3506479)) (node (node (lf 103914654638221) (lf 12214255668) (lf 103914654638221) (lf 103914654638221)) (node (lf 118211393151111) (lf 972878683977482252) (lf 118211393151111) (lf 118211393151111)) (node (lf 1080992019110461608) (lf 7674674294856513683506) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3490145))) (node (node (node (lf 79790579942186610048679940) (lf 9664102416) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11342766217) (lf 8855364996966898057270) (lf 11342766217) (lf 11342766217)) (node (lf 14027448465) (lf 8560136008302017871892) (lf 14027448465) (lf 14027448465)) (node (lf 1135041812513980628) (lf 8117504244514963456060) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 82209907429036952849072140) (lf 14227767320) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 64325255864341) (lf 9002758780282980319240) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441649815) (lf 8560280133385698639910) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293443) (lf 9003002014245277368400) (lf 3293443) (lf 3293443))) (node (node (lf 12282159239) (lf 8855256896282189807644) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026781) (lf 8707754990291166740488) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925351) (lf 909830483788398640) (lf 1925351) (lf 1925351)) (lf 3359035)) (node (node (lf 221199) (lf 105565599039546) (lf 221199) (lf 221199)) (node (lf 7047094281) (lf 8560181039900245147660) (lf 7047094281) (lf 7047094281)) (node (lf 68727060930661) (lf 9002893911361545863218) (lf 68727060930661) (lf 68727060930661)) (lf 3375473)))) (node (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 270353) (lf 136353669906516) (lf 270353) (lf 270353)) (node (lf 13624713357) (lf 7231871355800711905300) (lf 13624713357) (lf 13624713357)) (node (lf 62129856716849) (lf 7674728341350577111096) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11476885643) (lf 1080943082922737680) (lf 11476885643) (lf 11476885643)) (node (lf 1433647) (lf 9298276019115222040654) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 9002947938064399990804) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712016057) (lf 8117477227315245695044) (lf 16712016057) (lf 16712016057))) (node (node (lf 5570453523) (lf 1116992771199516696) (lf 5570453523) (lf 5570453523)) (node (lf 1515577) (lf 1044909887320358920) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 8560136020396645777450) (lf 121510733439179) (lf 121510733439179)) (lf 3277077)) (node (node (lf 14698127515) (lf 9298275991627431346204) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 666609713886167052) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 1044943972181000240) (lf 16443547845) (lf 16443547845)) (lf 3162443))) (node (node (node (lf 1220741) (lf 756683904919994384) (lf 1220741) (lf 1220741)) (node (lf 56628540137479) (lf 8855256906177794457646) (lf 56628540137479) (lf 56628540137479)) (node (lf 1062970472298791052) (lf 118757188304916) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 7852679219) (lf 8707800052675719594040) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731940485) (lf 9298239956233342550032) (lf 9731940485) (lf 9731940485)) (node (lf 62125695688721) (lf 7231754255613330292744) (lf 62125695688721) (lf 62125695688721)) (node (lf 12544308438262509764628) (lf 801731996492890150) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 14020088509751603462204) (lf 8560280149878373056580) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 46731190542357) (lf 1117024657037197336) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953443865) (lf 7748461248061741924360) (lf 35737953443865) (lf 35737953443865)) (node (lf 12839492372788973043740) (lf 8560226092389193351210) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3211559)) (node (node (lf 85837127663781805736280084) (lf 1080956277062271016) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 936825693676109836) (lf 1663171) (lf 1663171)) (node (lf 7047258153) (lf 1098993765584617520) (lf 7047258153) (lf 7047258153)) (lf 3359063))) (node (node (node (lf 1122313) (lf 702640710196887568) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 1080966172666970164) (lf 26940786663433) (lf 26940786663433)) (node (lf 113813011087502) (lf 972878684514353172) (lf 113813011087502) (lf 113813011087502)) (node (lf 112434676557187077582389332) (lf 7674728343549600366652) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745222791) (lf 819747494782369816) (lf 11745222791) (lf 11745222791)) (node (lf 133053390700723) (lf 747672308155727880) (lf 133053390700723) (lf 133053390700723)) (node (lf 134705007206597) (lf 8560136018197622521894) (lf 134705007206597) (lf 134705007206597)) (node (lf 2072817) (lf 9003002008747719229510) (lf 2072817) (lf 2072817))) (node (node (lf 954848892909928580) (lf 783712100559470620) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558541550600218) (lf 7305793433487435923464) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 23622975520) (lf 882806686598234160) (lf 23622975520) (lf 23622975520)) (lf 3244337)) (node (node (lf 121508719730837) (lf 14227767348) (lf 121508719730837) (lf 121508719730837)) (node (lf 1035941177349128326) (lf 7231970430594467725324) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925227) (lf 7231970451485188653106) (lf 1925227) (lf 1925227)) (lf 3195235))) (node (node (node (lf 92368171745412) (lf 113259361976336) (lf 92368171745412) (lf 92368171745412)) (node (lf 128104447402121) (lf 9298023806540972556346) (lf 128104447402121) (lf 128104447402121)) (node (lf 50033618231379) (lf 7674728321559367811092) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147447) (lf 8560235109484052758588) (lf 8121147447) (lf 8121147447))) (node (node (lf 114908697059469) (lf 16643981336) (lf 114908697059469) (lf 114908697059469)) (node (lf 1499191) (lf 7231889363602151653384) (lf 1499191) (lf 1499191)) (node (lf 118761685827734) (lf 882798990016774186) (lf 118761685827734) (lf 118761685827734)) (node (lf 3383707) (lf 1098997070428012626) (lf 3383707) (lf 3383707))) (node (node (lf 31337759285257) (lf 9150422815860589019164) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570860061) (lf 8707773004689676255240) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 1044938474622779440) (lf 1990851) (lf 1990851)) (lf 3522875)) (node (node (lf 1319067) (lf 131953878499386) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 8117504218126684389388) (lf 1663051) (lf 1663051)) (node (lf 1639378441399517284) (lf 9002920932959310135346) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3539313))))) (node (node (node (node (node (lf 90119) (lf 3252619) (lf 90119) (lf 90119)) (node (lf 1237135) (lf 117660629778496) (lf 1237135) (lf 1237135)) (node (lf 15772278987) (lf 9002956940865608237068) (lf 15772278987) (lf 15772278987)) (node (lf 16980517101) (lf 1098997068280528946) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812045835) (lf 136349106503696) (lf 1812045835) (lf 1812045835)) (node (lf 1044936279962468488) (lf 8855392024062220468288) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102158438002440724053245970) (lf 8707745989688981749780) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1693419988264583272) (lf 8560280145480326545468) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 114909770817673) (lf 1080959575597105176) (lf 114909770817673) (lf 114909770817673)) (node (lf 93696104730989123407855654) (lf 8707628889501600137224) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136354006221012) (lf 1044928579018031146) (lf 136354006221012) (lf 136354006221012)) (node (lf 3195149) (lf 1044956074325377116) (lf 3195149) (lf 3195149))) (node (node (lf 10330428900450345598984) (lf 9298023790048298139676) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106115557187741) (lf 972892977360420872) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047258181) (lf 936856480001851440) (lf 7047258181) (lf 7047258181)) (lf 3522881))) (node (node (node (lf 4630585349) (lf 864770297789153296) (lf 4630585349) (lf 4630585349)) (node (lf 105563922071696) (lf 136354072559706) (lf 105563922071696) (lf 105563922071696)) (node (lf 15906513093) (lf 7231889370199221420052) (lf 15906513093) (lf 15906513093)) (node (lf 13577312605488510992464) (lf 8707746009480191049784) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 15944059559947) (lf 7600923328666862616592) (lf 15944059559947) (lf 15944059559947)) (node (lf 96218744414351) (lf 9298276025712291807322) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995625029) (lf 990910675210174484) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615707) (lf 8707800059272789360708) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161191059) (lf 981890277923356696) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 7231925392399170682888) (lf 35737953558553) (lf 35737953558553)) (node (lf 120410617757850) (lf 8117450191423830261802) (lf 120410617757850) (lf 120410617757850)) (lf 3490073)) (node (node (lf 14698373275) (lf 105564391079976) (lf 14698373275) (lf 14698373275)) (node (lf 11806208975238779502624) (lf 7748299120674179547148) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7047274535) (lf 1062960569982206000) (lf 7047274535) (lf 7047274535)) (lf 3359055))) (node (node (node (lf 4765048839) (lf 837748699420622864) (lf 4765048839) (lf 4765048839)) (node (lf 100617059377319) (lf 9150539919346505515054) (lf 100617059377319) (lf 100617059377319)) (node (lf 61028197556295) (lf 6789203541226405904404) (lf 61028197556295) (lf 61028197556295)) (node (lf 16309182643) (lf 1044953873154637880) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973579) (lf 85765396856856) (lf 1140973579) (lf 1140973579)) (node (lf 11215908654132681310224) (lf 6124985639985762959368) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 121510330785989) (lf 936839987327270950) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980484285) (lf 9003074065242245660740) (lf 16980484285) (lf 16980484285))) (node (node (lf 83418980732527781374738436) (lf 95667980976156) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115288719529) (lf 9002839845076273135624) (lf 106115288719529) (lf 106115288719529)) (node (lf 14832853149) (lf 846774590507466800) (lf 14832853149) (lf 14832853149)) (lf 3162411)) (node (node (lf 103914386186389) (lf 105564793733166) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026937276495052932) (lf 1062926485121531916) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751488355205487820840) (lf 1044956066809086000) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3539291))) (node (node (node (lf 13745036271621) (lf 9150287701274697891856) (lf 13745036271621) (lf 13745036271621)) (node (lf 57728186064937) (lf 1135012667535654964) (lf 57728186064937) (lf 57728186064937)) (node (lf 5436465169) (lf 7231970434992514236436) (lf 5436465169) (lf 5436465169)) (node (lf 136905641320661) (lf 8707746011679214305340) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 26939175837705) (lf 1116985074618007576) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339638579221) (lf 7453232278088559411208) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002018649834291348) (lf 9002893904764476096550) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 138555110064320) (lf 8117513262709334491216) (lf 138555110064320) (lf 138555110064320))) (node (node (lf 3691192343) (lf 819740897712701468) (lf 3691192343) (lf 3691192343)) (node (lf 846779546229620890) (lf 8560172030501967134728) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 942183) (lf 118759604289584) (lf 942183) (lf 942183)) (lf 3326259)) (node (node (lf 8117414157133615939724) (lf 16912449588) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4765294601) (lf 7674728317161321299980) (lf 4765294601) (lf 4765294601)) (node (lf 7181262891) (lf 9002857882564526833714) (lf 7181262891) (lf 7181262891)) (lf 3211625)))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (node (lf 2214830097) (lf 138551351017536) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 1098997065730392076) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211047) (lf 7674692312553558081592) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033517067) (lf 7084333429808762830864) (lf 5033517067) (lf 5033517067)) (node (lf 102816082649227) (lf 9298140903429819285568) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605092925651) (lf 9002902902068126203924) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712114409) (lf 7453376426261984362564) (lf 16712114409) (lf 16712114409))) (node (node (lf 936836693155233932) (lf 105557411659800) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 101717107957911) (lf 882780298319101960) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278219) (lf 7453313361573549899818) (lf 51133398278219) (lf 51133398278219)) (node (lf 3375377) (lf 1099005866923688040) (lf 3375377) (lf 3375377))) (node (node (lf 1946378251) (lf 8855392004271011168284) (lf 1946378251) (lf 1946378251)) (node (lf 105565801365660) (lf 1044953869933412360) (lf 105565801365660) (lf 105565801365660)) (node (lf 15906709733) (lf 1044942872669356080) (lf 15906709733) (lf 15906709733)) (lf 3227973))) (node (node (node (lf 9463472261) (lf 14630469667) (lf 9463472261) (lf 9463472261)) (node (lf 15369314437) (lf 138555109113976) (lf 15369314437) (lf 15369314437)) (node (lf 15906513037) (lf 801722100888240148) (lf 15906513037) (lf 15906513037)) (node (lf 16175177961) (lf 8560181064089500958776) (lf 16175177961) (lf 16175177961))) (node (node (lf 1206980094371930122) (lf 8855301925681393827856) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 11745411214) (lf 107756703440944) (lf 11745411214) (lf 11745411214)) (node (lf 46734814781461) (lf 8560280123490093989908) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329366109) (lf 8560235113882099269700) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161240211) (lf 1080977167783411736) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136281) (lf 8560090965708674318344) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241869853) (lf 7674737340853250474026) (lf 6241869853) (lf 6241869853)) (lf 3522845)) (node (node (lf 51129505521677) (lf 131952670539816) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115490054304) (lf 747674507178983436) (lf 106115490054304) (lf 106115490054304)) (node (lf 15503777959) (lf 1044949469739221040) (lf 15503777959) (lf 15503777959)) (lf 3162451))) (node (node (node (lf 13355786375) (lf 981863889643962384) (lf 13355786375) (lf 13355786375)) (node (lf 127005875314855) (lf 864791188308672564) (lf 127005875314855) (lf 127005875314855)) (node (lf 12322920481182758518798) (lf 9002812830075578630164) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 68727329415221) (lf 8707854095871248138296) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5301985295) (lf 954848888546885656) (lf 5301985295) (lf 5301985295)) (node (lf 1466419) (lf 7231790284410349322248) (lf 1466419) (lf 1466419)) (node (lf 134704470319253) (lf 1062940778772693030) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664395965) (lf 8117504250012521594950) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 83418980840616371656237060) (lf 105563585773596) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105565532897448) (lf 7674692286165279014920) (lf 105565532897448) (lf 105565532897448)) (node (lf 139103053717661) (lf 945853783786012720) (lf 139103053717661) (lf 139103053717661)) (lf 3326251)) (node (node (lf 88521223348365) (lf 131953073193006) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630687883271) (lf 9002812825677532119052) (lf 56630687883271) (lf 56630687883271)) (node (lf 136905372803241) (lf 1099005860212703280) (lf 136905372803241) (lf 136905372803241)) (lf 3408225))) (node (node (node (lf 1677860873) (lf 7084306408210998558736) (lf 1677860873) (lf 1677860873)) (node (lf 89464347826477860678582280) (lf 7822284278442500816950) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7583965201) (lf 7748479269057321205780) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982863588) (lf 8560181066288524214332) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 44533509398537) (lf 12482723864) (lf 44533509398537) (lf 44533509398537)) (node (lf 64324987412501) (lf 8117315064743311228936) (lf 64324987412501) (lf 64324987412501)) (node (lf 1540295949585793046) (lf 8560235097389424853030) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 3227907) (lf 1062968273274765392) (lf 3227907) (lf 3227907))) (node (node (lf 5838921751) (lf 1080949679992504348) (lf 5838921751) (lf 5838921751)) (node (lf 102816283967642) (lf 972886380290555912) (lf 102816283967642) (lf 102816283967642)) (node (lf 1925349) (lf 1098979471933243440) (lf 1925349) (lf 1925349)) (lf 3424567)) (node (node (lf 270359) (lf 131953610063926) (lf 270359) (lf 270359)) (node (lf 7047094341) (lf 8560172032700990390284) (lf 7047094341) (lf 7047094341)) (node (lf 129758144315562) (lf 8117450195821876772914) (lf 129758144315562) (lf 129758144315562)) (lf 3309933)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 4362346521) (lf 138552290541646) (lf 4362346521) (lf 4362346521)) (node (lf 14027415693) (lf 747678905225494548) (lf 14027415693) (lf 14027415693)) (node (lf 1974385) (lf 8707709980683172020280) (lf 1974385) (lf 1974385))) (node (node (lf 13624254603) (lf 819734300642934800) (lf 13624254603) (lf 13624254603)) (node (lf 128654538793098) (lf 8855401038958056620110) (lf 128654538793098) (lf 128654538793098)) (node (lf 120410953375891) (lf 8117504222524730900500) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641238713) (lf 8560181070686570725444) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3422724115) (lf 138546787024920) (lf 3422724115) (lf 3422724115)) (node (lf 101167352135830) (lf 945830694041813000) (lf 101167352135830) (lf 101167352135830)) (node (lf 12765696388745191374922) (lf 8707691958588081111082) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3391763) (lf 9003074085033454960744) (lf 3391763) (lf 3391763))) (node (node (lf 10537361555) (lf 9150566931048665137180) (lf 10537361555) (lf 10537361555)) (node (lf 138551351550108) (lf 9003001974662858768392) (lf 138551351550108) (lf 138551351550108)) (node (lf 16443613413) (lf 945864778902454320) (lf 16443613413) (lf 16443613413)) (lf 3162439))) (node (node (node (lf 10000375941) (lf 981890277923356707) (lf 10000375941) (lf 10000375941)) (node (lf 15302197380) (lf 1080959575597154350) (lf 15302197380) (lf 15302197380)) (node (lf 1062970472298791108) (lf 891794094777827348) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 132506990739664) (lf 972891881070002232) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 9731940491) (lf 8855391997673941401616) (lf 9731940491) (lf 9731940491)) (node (lf 62125695688745) (lf 630578717843881992) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327672045589) (lf 9003056024455457079316) (lf 64327672045589) (lf 64327672045589)) (node (lf 14020088513050675347548) (lf 1044953873959944260) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15944596496403) (lf 1135023662652096536) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339638497305) (lf 7305739390291907379208) (lf 31339638497305) (lf 31339638497305)) (node (lf 6241820701) (lf 8560199070791429079082) (lf 6241820701) (lf 6241820701)) (lf 3490079)) (node (node (lf 51131384569869) (lf 819747494782468136) (lf 51131384569869) (lf 51131384569869)) (node (lf 680003) (lf 846753699786522636) (lf 680003) (lf 680003)) (node (lf 7584161895) (lf 990907372917112880) (lf 7584161895) (lf 7584161895)) (lf 3342675))) (node (node (node (lf 13355901063) (lf 6198808649475800924176) (lf 13355901063) (lf 13355901063)) (node (lf 1035927981531652230) (lf 1116992771199516724) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114363102478534) (lf 7453313349478921994260) (lf 114363102478534) (lf 114363102478534)) (node (lf 66528306045013) (lf 9003074058645175894072) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13892722831) (lf 1134992876326060056) (lf 13892722831) (lf 13892722831)) (node (lf 102816619585683) (lf 8559955857719852957704) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704738771141) (lf 972878685722312742) (lf 134704738771141) (lf 134704738771141)) (node (lf 974959) (lf 990910678565617734) (lf 974959) (lf 974959))) (node (node (lf 954848892909928580) (lf 131951865233436) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 33539064487979) (lf 8560136001704948105224) (lf 33539064487979) (lf 33539064487979)) (node (lf 193520221159456) (lf 1062947375842476080) (lf 193520221159456) (lf 193520221159456)) (lf 3522863)) (node (node (lf 121508719763613) (lf 12482723892) (lf 121508719763613) (lf 121508719763613)) (node (lf 127008023044231) (lf 8117396131735627300876) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117020816129425576) (lf 8560118010396182773810) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3514795))) (node (node (node (lf 92918464454791) (lf 100065222246416) (lf 92918464454791) (lf 92918464454791)) (node (lf 15637749927) (lf 9150666024534118629430) (lf 15637749927) (lf 15637749927)) (node (lf 16174948497) (lf 8707709960891962720276) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982748884) (lf 8560226102284798001212) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 82209907429036952849072136) (lf 14362001432) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 64325524299797) (lf 765686706665242632) (lf 64325524299797) (lf 64325524299797)) (node (lf 118211661586583) (lf 8707908129171172032550) (lf 118211661586583) (lf 118211661586583)) (node (lf 3318163) (lf 9003056057440805912656) (lf 3318163) (lf 3318163))) (node (node (lf 14429642887) (lf 9297978754052024352796) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311931) (lf 9002902895471056437256) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990887) (lf 936852081955274800) (lf 1990887) (lf 1990887)) (lf 3391803)) (node (node (lf 188431) (lf 113262180548666) (lf 188431) (lf 188431)) (node (lf 1477224662940811272) (lf 8707754992490189996044) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 13429788193594314408036) (lf 7674737345251296985138) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3457393)))) (node (node (node (node (lf 873778601320824964) (lf 3408255) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 532513) (lf 138552693194836) (lf 532513) (lf 532513)) (node (lf 15906611403) (lf 8560036929110215540756) (lf 15906611403) (lf 15906611403)) (node (lf 62129722695761) (lf 7748515317645549535288) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624369291) (lf 1134986279256490000) (lf 13624369291) (lf 13624369291)) (node (lf 26941189349415) (lf 9150566961834990714964) (lf 26941189349415) (lf 26941189349415)) (node (lf 8929188018558074372242) (lf 972892978165727252) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16711884985) (lf 8560199085085080240196) (lf 16711884985) (lf 16711884985))) (node (node (lf 82814444134824463330082835) (lf 1135007169977434136) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737953558581) (lf 1062924286098276360) (lf 35737953558581) (lf 35737953558581)) (node (lf 120960977617098) (lf 7305793452179133595690) (lf 120960977617098) (lf 120960977617098)) (lf 3293461)) (node (node (lf 12550627475) (lf 95668786282536) (lf 12550627475) (lf 12550627475)) (node (lf 516143) (lf 6789068428839538032652) (lf 516143) (lf 516143)) (node (lf 2007269) (lf 1062958370958917680) (lf 2007269) (lf 2007269)) (lf 3244363))) (node (node (node (lf 13221666949) (lf 9663873040) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952419553314) (lf 7822284274044454305838) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1062970471896088716) (lf 990873288056373268) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8255332435) (lf 9002947957855609290808) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537279629) (lf 9298275985030361579536) (lf 10537279629) (lf 10537279629)) (node (lf 35737416572945) (lf 7305541231908302716936) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510599237843) (lf 828753594659766310) (lf 121510599237843) (lf 121510599237843)) (node (lf 16980549869) (lf 8707854102468317904964) (lf 16980549869) (lf 16980549869))) (node (node (lf 29138736029701) (lf 1135039055815114776) (lf 29138736029701) (lf 29138736029701)) (node (lf 66524816023593) (lf 972878683709046792) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832853205) (lf 9002956957358282653738) (lf 14832853205) (lf 14832853205)) (lf 3227943)) (node (node (lf 85837127663781805736280076) (lf 9150404808059149271080) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 945832893065068556) (lf 1728707) (lf 1728707)) (node (lf 8121098345) (lf 120960775323696) (lf 8121098345) (lf 8121098345)) (lf 3424599))) (node (node (node (lf 13745036271623) (lf 7084252365015470014480) (lf 13745036271623) (lf 13745036271623)) (node (lf 57727649128487) (lf 1135009369000722484) (lf 57727649128487) (lf 57727649128487)) (node (lf 1712209) (lf 8117396136133673811988) (lf 1712209) (lf 1712209)) (node (lf 112434676557187077582258228) (lf 7748515319844572790844) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 13892706439) (lf 864783491727163416) (lf 13892706439) (lf 13892706439)) (node (lf 133053122240658) (lf 6567788562548890320904) (lf 133053122240658) (lf 133053122240658)) (node (lf 9003002018649834406084) (lf 7674728331454972461094) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2072769) (lf 8707908146763358076998) (lf 2072769) (lf 2072769))) (node (node (lf 116558702747780) (lf 6862972507520915324956) (lf 116558702747780) (lf 116558702747780)) (node (lf 103916399648939) (lf 7674728314962298044424) (lf 103916399648939) (lf 103916399648939)) (node (lf 876645) (lf 891813885987192880) (lf 876645) (lf 876645)) (lf 3326257)) (node (node (lf 121508719730829) (lf 14362001460) (lf 121508719730829) (lf 121508719730829)) (node (lf 1035945575395639430) (lf 7674692288364302270476) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 7674692309255023198258) (lf 7449976939) (lf 7449976939)) (lf 3228003))) (node (node (node (lf 92368641532038) (lf 116557896908816) (lf 92368641532038) (lf 92368641532038)) (node (lf 12416524425) (lf 9298276008120105762874) (lf 12416524425) (lf 12416524425)) (node (lf 47834460741651) (lf 7748515297854340235284) (lf 47834460741651) (lf 47834460741651)) (node (lf 7986896951) (lf 990910677894529084) (lf 7986896951) (lf 7986896951))) (node (node (lf 114908697059465) (lf 16912449560) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772796967) (lf 7305676339897124077576) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211594469526) (lf 891806189405732906) (lf 118211594469526) (lf 118211594469526)) (node (lf 3211529) (lf 8560280157574954451026) (lf 3211529) (lf 3211529))) (node (node (lf 31338296188937) (lf 9297996768450533867548) (lf 31338296188937) (lf 31338296188937)) (node (lf 35738221977629) (lf 972891877848776712) (lf 35738221977629) (lf 35738221977629)) (node (lf 1089999768121016514) (lf 1062952873400696880) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3350935)) (node (node (lf 1319063) (lf 136351925076026) (lf 1319063) (lf 1319063)) (node (lf 12175256455500754599946) (lf 8560226075896518934540) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1639378441600868452) (lf 8560226096787239862322) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3178869))))) (node (node (node (node (node (lf 155655) (lf 3375481) (lf 155655) (lf 155655)) (node (lf 87971266216078) (lf 119859653066816) (lf 87971266216078) (lf 87971266216078)) (node (lf 13893197963) (lf 990910674673303564) (lf 13893197963) (lf 13893197963)) (node (lf 16980484325) (lf 9003056040948131495986) (lf 16980484325) (lf 16980484325))) (node (node (lf 2885787659) (lf 138548129792016) (lf 2885787659) (lf 2885787659)) (node (lf 1400875) (lf 9150539929242110165056) (lf 1400875) (lf 1400875)) (node (lf 102158438020455122562727954) (lf 9002893894868871446548) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1693419988264583224) (lf 9003002003250161090620) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 720655664502898824) (lf 1116988373152940056) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407855638) (lf 801715503818473480) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16644776150) (lf 7231925411090868355114) (lf 16644776150) (lf 16644776150)) (node (lf 3244301) (lf 1062970472834891868) (lf 3244301) (lf 3244301))) (node (node (lf 10330428900450345582600) (lf 8855364982673246896156) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 139101174472891) (lf 8117513223126915891208) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852630117) (lf 945863679390810160) (lf 7852630117) (lf 7852630117)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 11677319203) (lf 1409392645) (lf 1409392645)) (node (lf 319523) (lf 138553095848026) (lf 319523) (lf 319523)) (node (lf 14027366541) (lf 7453250299084138692628) (lf 14027366541) (lf 14027366541)) (node (lf 13577312605488510795824) (lf 9002893914660080746552) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9887580933094851559428) (lf 7822284257551779889168) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 96218677297294) (lf 828737102455177224) (lf 96218677297294) (lf 96218677297294)) (node (lf 64327672045651) (lf 1044953870738718740) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615675) (lf 9002947964452679057476) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013723795) (lf 1080969471201902616) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023607) (lf 7305712368694143107080) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 8560172049193664806954) (lf 1810525) (lf 1810525)) (lf 3391773)) (node (node (lf 1286173) (lf 116559507521576) (lf 1286173) (lf 1286173)) (node (lf 11806208975238511067168) (lf 972858892767887372) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 6912794663) (lf 945870276460675120) (lf 6912794663) (lf 6912794663)) (lf 3440975))) (node (node (node (lf 9597689991) (lf 864770297587499024) (lf 9597689991) (lf 9597689991)) (node (lf 96218610196615) (lf 9298113871936450363438) (lf 96218610196615) (lf 96218610196615)) (node (lf 43435743043599) (lf 6936777493816350752788) (lf 43435743043599) (lf 43435743043599)) (node (lf 134156727763122) (lf 1062968271664152632) (lf 134156727763122) (lf 134156727763122))) (node (node (lf 1140973575) (lf 819740897712504856) (lf 1140973575) (lf 1140973575)) (node (lf 11216124835161333678120) (lf 666607514862911496) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 121510330785941) (lf 945847186716229670) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980353213) (lf 8117477228414757322822) (lf 16980353213) (lf 16980353213))) (node (node (lf 83418980840616371656237074) (lf 10469408796) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 136902151184567) (lf 7231970428395444469768) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103053766813) (lf 882803388063301680) (lf 139103053766813) (lf 139103053766813)) (lf 3195179)) (node (node (lf 121506572230805) (lf 113261375242286) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 1098955282677366796) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 1062970465587003440) (lf 136904835915945) (lf 136904835915945)) (lf 3244381))) (node (node (node (lf 1677795333) (lf 9297861653864642740240) (lf 1677795333) (lf 1677795333)) (node (lf 57727649128457) (lf 1080977167783411764) (lf 57727649128457) (lf 57727649128457)) (node (lf 62127843434513) (lf 7305757411287486660628) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104933028053) (lf 9002893916859104002108) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 44531361882121) (lf 11677319192) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864371) (lf 7674593206973476683784) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 7674737338654227218470) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 8707809073069113884752) (lf 3162371) (lf 3162371))) (node (node (lf 5838675991) (lf 837755296490618908) (lf 5838675991) (lf 5838675991)) (node (lf 103366643826858) (lf 8707745983091911983112) (lf 103366643826858) (lf 103366643826858)) (node (lf 942187) (lf 990893079265738800) (lf 942187) (lf 942187)) (lf 3375413)) (node (node (lf 8117414155484147122316) (lf 102266795671606) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7047094343) (lf 7748515293456293724172) (lf 7047094343) (lf 7047094343)) (node (lf 15906726091) (lf 7305793456577180106802) (lf 15906726091) (lf 15906726091)) (lf 3178861)))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 4362346525) (lf 116562057658446) (lf 4362346525) (lf 4362346525)) (node (lf 14027415749) (lf 8560280119092047478796) (lf 14027415749) (lf 14027415749)) (node (lf 7584211023) (lf 972880885953560632) (lf 7584211023) (lf 7584211023))) (node (node (lf 9597722763) (lf 7822203192758487072784) (lf 9597722763) (lf 9597722763)) (node (lf 129204361715851) (lf 9150666030031676768320) (lf 129204361715851) (lf 129204361715851)) (node (lf 118211795902611) (lf 8560199058696801173524) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712114393) (lf 7674737355146901635140) (lf 16712114393) (lf 16712114393))) (node (node (lf 936836693155233928) (lf 113254932578328) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 100617327796375) (lf 891787497708060680) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626206978123) (lf 7674674290458467172394) (lf 67626206978123) (lf 67626206978123)) (node (lf 3408145) (lf 1099008065946943596) (lf 3408145) (lf 3408145))) (node (node (lf 3959660571) (lf 9150539909450900865052) (lf 3959660571) (lf 3959660571)) (node (lf 138551351550138) (lf 1062968268442927112) (lf 138551351550138) (lf 138551351550138)) (node (lf 16443580645) (lf 1062957271447273520) (lf 16443580645) (lf 16443580645)) (lf 3260741))) (node (node (node (lf 10000343173) (lf 16643981347) (lf 10000343173) (lf 10000343173)) (node (lf 1376388) (lf 837765192095268910) (lf 1376388) (lf 1376388)) (node (lf 15906611397) (lf 828743699055116308) (lf 15906611397) (lf 15906611397)) (node (lf 132507057856721) (lf 972888582535069752) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1206980094170578948) (lf 9150449830861283524624) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 96218677297294) (lf 1044938474622804028) (lf 96218677297294) (lf 96218677297294)) (node (lf 64327135158293) (lf 8707854076080038838292) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329366077) (lf 8707809066472044118084) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161436819) (lf 981901273039798296) (lf 14161436819) (lf 14161436819)) (node (lf 35737953542185) (lf 9002812823478508863496) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725718605909) (lf 8560181056392919564330) (lf 68725718605909) (lf 68725718605909)) (lf 3359007)) (node (node (lf 33537050976269) (lf 136350717116456) (lf 33537050976269) (lf 33537050976269)) (node (lf 565315) (lf 8560036924712169029644) (lf 565315) (lf 565315)) (node (lf 127558852591782) (lf 1062963868517138480) (lf 127558852591782) (lf 127558852591782)) (lf 3227987))) (node (node (node (lf 11208351879) (lf 1080943082922508304) (lf 11208351879) (lf 11208351879)) (node (lf 100617059360903) (lf 927841584031383604) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912858300615) (lf 6936804515414115024916) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727597867109) (lf 9003002001051137835064) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731956875) (lf 963856087935844376) (lf 9731956875) (lf 9731956875)) (node (lf 32439284441139) (lf 7305577260705321746440) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510599237829) (lf 1098969576328527910) (lf 121510599237829) (lf 121510599237829)) (node (lf 1139544861982818492) (lf 8560226107782356140102) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 117108525670547) (lf 113260167282716) (lf 117108525670547) (lf 117108525670547)) (node (lf 136352328261814) (lf 7748479262460251439112) (lf 136352328261814) (lf 136352328261814)) (node (lf 16980353181) (lf 118759201587248) (lf 16980353181) (lf 16980353181)) (lf 3359023)) (node (node (lf 103914654638229) (lf 136351119769646) (lf 103914654638229) (lf 103914654638229)) (node (lf 98531217821735768159698950) (lf 6936804511016068513804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664621465828) (lf 1099008059235991600) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3440993))) (node (node (node (lf 2751602697) (lf 9297915697060171284496) (lf 2751602697) (lf 2751602697)) (node (lf 10920940896786848227336) (lf 8855301946572114755638) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 7583965201) (lf 972880883537641492) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982863572) (lf 8560199080687033729084) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 82209907356971112272592904) (lf 12885426200) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 33538930286613) (lf 8560036922513145774088) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748167) (lf 9002956955159259398182) (lf 119311441748167) (lf 119311441748167)) (node (lf 3252619) (lf 1098997070293794896) (lf 3252619) (lf 3252619))) (node (node (lf 12282159251) (lf 1134992876326256668) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 8117459179931387346952) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 882808885621522480) (lf 1990885) (lf 1990885)) (lf 3522871)) (node (node (lf 270351) (lf 136351656640566) (lf 270351) (lf 270351)) (node (lf 5436383241) (lf 8707745985290935238668) (lf 5436383241) (lf 5436383241)) (node (lf 1941613) (lf 8560172053591711318066) (lf 1941613) (lf 1941613)) (lf 3342701)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 270361) (lf 119860995244116) (lf 270361) (lf 270361)) (node (lf 14832722117) (lf 6789149498030877360148) (lf 14832722117) (lf 14832722117)) (node (lf 62129856946225) (lf 9002857885863061717048) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11476787339) (lf 864770297587728400) (lf 11476787339) (lf 11476787339)) (node (lf 128655344099466) (lf 9150666037728258162766) (lf 128655344099466) (lf 128655344099466)) (node (lf 133605092909203) (lf 8560226080294565445652) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641107641) (lf 8707755023276515573828) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5570207763) (lf 864791188308672536) (lf 5570207763) (lf 5570207763)) (node (lf 101167352037526) (lf 118756382998536) (lf 101167352037526) (lf 101167352037526)) (node (lf 12765696388745191374874) (lf 7231970447087142141994) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3178773)) (node (node (lf 10537361547) (lf 9298140883638609985564) (lf 10537361547) (lf 10537361547)) (node (lf 532543) (lf 8707908112678497615880) (lf 532543) (lf 532543)) (node (lf 15906676933) (lf 118760543928368) (lf 15906676933) (lf 15906676933)) (lf 3424585))) (node (node (node (lf 1155205) (lf 981890277923381312) (lf 1155205) (lf 1155205)) (node (lf 1867908) (lf 7084369475098456277038) (lf 1867908) (lf 1867908)) (node (lf 990906280788394124) (lf 936830091722620948) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1990771) (lf 8117504242315940200504) (lf 1990771) (lf 1990771))) (node (node (lf 10537246859) (lf 9150566924451595370512) (lf 10537246859) (lf 10537246859)) (node (lf 35737416622097) (lf 6789032397843495747592) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327135043605) (lf 9003074038853966594068) (lf 64327135043605) (lf 64327135043605)) (node (lf 14020088513050675216444) (lf 1062968272469459012) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 29139004465171) (lf 1080981565829988376) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524279119913) (lf 7453313342881852227592) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389369885) (lf 8707773023381373927466) (lf 8389369885) (lf 8389369885)) (lf 3522847)) (node (node (lf 85835946946058649289785356) (lf 864783491727261736) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1614019) (lf 882782497342357516) (lf 1614019) (lf 1614019)) (node (lf 7584161893) (lf 1044950569250865200) (lf 7584161893) (lf 7584161893)) (lf 3391829))) (node (node (node (lf 13356032135) (lf 85771570872336) (lf 13356032135) (lf 13356032135)) (node (lf 1384489) (lf 1135007169977434164) (lf 1384489) (lf 1384489)) (node (lf 114363102478478) (lf 7674674278363839266836) (lf 114363102478478) (lf 114363102478478)) (node (lf 66528305913909) (lf 7305793462074738245692) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11745222795) (lf 11274616856) (lf 11745222795) (lf 11745222795)) (node (lf 133603213631667) (lf 9002677715489687502856) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311307415701) (lf 8560118003799113007142) (lf 119311307415701) (lf 119311307415701)) (node (lf 1720442135784570942) (lf 1044953874094161990) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 116558702747794) (lf 136349911810076) (lf 116558702747794) (lf 116558702747794)) (node (lf 32439015923739) (lf 8707709954294892953608) (lf 32439015923739) (lf 32439015923739)) (node (lf 23623073824) (lf 1098976173398310960) (lf 23623073824) (lf 23623073824)) (lf 3178801)) (node (node (lf 103914386137229) (lf 12885426228) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035945575865442498) (lf 8560117989505461846028) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117024664621465768) (lf 8707691962986127622194) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3539297))) (node (node (node (lf 92918464454789) (lf 102264245534736) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716168335497) (lf 9298239977124063477814) (lf 101716168335497) (lf 101716168335497)) (node (lf 131955422773392) (lf 9002857866071852417044) (lf 131955422773392) (lf 131955422773392)) (node (lf 8121147507) (lf 8707800054874742849596) (lf 8121147507) (lf 8121147507))) (node (node (lf 82209907429036952849055752) (lf 14630469656) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11363716799950966136882) (lf 6789167505832317108232) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 118761685926086) (lf 9003056034351061729318) (lf 118761685926086) (lf 118761685926086)) (node (lf 3350935) (lf 9003074071839315427408) (lf 3350935) (lf 3350935))) (node (node (lf 14429905047) (lf 7084387479601361141788) (lf 14429905047) (lf 14429905047)) (node (lf 33539064504349) (lf 972888579313844232) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892547) (lf 945859281344233520) (lf 1892547) (lf 1892547)) (lf 3440955)) (node (node (lf 516111) (lf 116560715481146) (lf 516111) (lf 516111)) (node (lf 1477237857751449608) (lf 8560199054298754662412) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 1639371844329750628) (lf 8560181060790966075442) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3482023)))) (node (node (node (node (lf 1089541) (lf 3441023) (lf 1089541) (lf 1089541)) (node (lf 10805813393) (lf 131955757547606) (lf 10805813393) (lf 10805813393)) (node (lf 14832722061) (lf 9002758786880050085908) (lf 14832722061) (lf 14832722061)) (node (lf 62129722695729) (lf 972885284000137272) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13624500363) (lf 7084369458605781860368) (lf 13624500363) (lf 13624500363)) (node (lf 91277957943850287122169870) (lf 9298140914424935563348) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929206032956583854226) (lf 8117513229723985657876) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136904835801273) (lf 972891881875308612) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10134659219) (lf 927847081589604376) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813353) (lf 1098953083654111240) (lf 31339772813353) (lf 31339772813353)) (node (lf 990912328639266970) (lf 7453367404769078444074) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326229)) (node (node (lf 14698111123) (lf 11274715176) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 6936642381429482881036) (lf 1581121) (lf 1581121)) (node (lf 1876165) (lf 1098987168514752560) (lf 1876165) (lf 1876165)) (lf 3260747))) (node (node (node (lf 1613957) (lf 783705503086870544) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 9150449847353957941294) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062970472298741900) (lf 1044916484390125588) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 7718199347) (lf 972892980581646392) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537246853) (lf 756690501989793816) (lf 10537246853) (lf 10537246853)) (node (lf 62126769446953) (lf 972854494452875272) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311307530437) (lf 846767993437683750) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980549853) (lf 9003002007648207601732) (lf 16980549853) (lf 16980549853))) (node (node (lf 46732801155093) (lf 92369446043676) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524816023577) (lf 8117396129536604045320) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053766869) (lf 1044953872215113770) (lf 139103053766869) (lf 139103053766869)) (lf 3309863)) (node (node (lf 85837127663780156267462668) (lf 11677368366) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 118756651433996) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 127557845188656) (lf 66528037642281) (lf 66528037642281)) (lf 3490135))) (node (node (node (lf 22541129293831) (lf 7822122127965194256400) (lf 22541129293831) (lf 22541129293831)) (node (lf 31338833174537) (lf 954868679756480564) (lf 31338833174537) (lf 31338833174537)) (node (lf 663631) (lf 8560117993903508357140) (lf 663631) (lf 663631)) (node (lf 112434528969722038816768052) (lf 972885284268572732) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13892968591) (lf 954855485616750616) (lf 13892968591) (lf 13892968591)) (node (lf 133053390676114) (lf 6789149491433807593480) (lf 133053390676114) (lf 133053390676114)) (node (lf 8117540287063797563540) (lf 972885282792177702) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2040049) (lf 9003056051943247773766) (lf 2040049) (lf 2040049))) (node (node (lf 1237015) (lf 7084333436405832597532) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 7748515291257270468616) (lf 103916399648923) (lf 103916399648923)) (node (lf 942181) (lf 909828284765110320) (lf 942181) (lf 942181)) (lf 3162419)) (node (node (lf 6936696433977169445004) (lf 14630469684) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8486466157489704943750) (lf 972880883000770572) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255283307) (lf 972880885550907442) (lf 8255283307) (lf 8255283307)) (lf 3260771))) (node (node (node (lf 92368641532036) (lf 117657408552976) (lf 92368641532036) (lf 92368641532036)) (node (lf 15637881001) (lf 8855365002464456196160) (lf 15637881001) (lf 15637881001)) (node (lf 63228026200147) (lf 972885281584218132) (lf 63228026200147) (lf 63228026200147)) (node (lf 7986667575) (lf 1044953873423073340) (lf 7986667575) (lf 7986667575))) (node (node (lf 88520417976457) (lf 95661001654296) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339772698647) (lf 7453250292487068925960) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762043093) (lf 909820588183650346) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227913) (lf 9003002015344788996178) (lf 3227913) (lf 3227913))) (node (node (lf 10330320810210796666888) (lf 7822284264148849655836) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723839311925) (lf 8117504215927661133832) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876069) (lf 1098981670956531760) (lf 1876069) (lf 1876069)) (lf 3408193)) (node (node (lf 1319055) (lf 138550948364346) (lf 1319055) (lf 1319055)) (node (lf 12175328513094792527882) (lf 8707800028486463782924) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177963) (lf 9002947954557074407474) (lf 16175177963) (lf 16175177963)) (lf 3277173))))))
set_option maxRecDepth 524288 in
private def p30963 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2002804c0db01ae0072803cc3d1af206bc5e04fff8a6a04ec7fb8fa91ffd327664e84af095631fa64ecc9d096e3aa224ec3bd0939401606982aca00715ac11950018b563ec400682529fff083c1b9818f03753aae2578eaa9ffb12dc2578eac8e5b14d47fb82110fae06ec3c3872c9fe708747f943c580660f127fdc5ab0ba93fe63e78809901620227fbc2110a6a155a569cb55158606bc56a4ab19fee2b4c0d981b515612b4e56981af158117462d585d09fef2b2c55c81b116a53bfe6588ebf095a3bfa24ec64509393fbe7f789569feb364462184ad1b751276097849c9fe7155c7cc83a49fe30eec2f5857c9fdf282c1b989fc8e9b1df43a642d184560b427f6c3bd024a12727f5c3bd09391fce1dc85a907b51d3e31487f30e9d3fa606482a09fcf06640f24fe58bd6027c14b4fe38ca61ada7f0c22107593f7e2ce82369fbb29547edc229010e0a2a7eccfd91d6a0fac7484fd987e20f9476b4a6384e20c5412a4a559e9a1c0a526ca4d1612039c5d94a4d81d603b455b491394e2244c5318a4d067e2952531c325065a298a489ca711226242c193890c9faf00ec0a94fd584ce096c5d74fd395e22c7412e8b969fa333041308d8c9f9f00a47e54fcd845202341454fcb8b120f02374c5890bc60ebc114808700520a2c37483c08f231f243c84fbb8b3e3eea7e4c59d0cd91c763e4871c9f8f00dc1174fc58682197a7e1c037046d1b363668fc189a219ba7dfc3af03623dc47c08fbd8f261c7e3be871e9f7700fc1194b87970e2e542558b629e6316b47984fb98c220e7415d80c9053d3ede23785588aff021c2bf4f4b8b0e3d2a3afc08d05110446408875e821704440ff810a9f6b00ec11a46fb81aa042237cc7bb0f7a1bec37c87cb0f4e15640f7844c9f6704bc250430787360c1a7d8c59304653e5e1cb8f969f5f00dc1194fad9e7200740ca82069f57206c3a741b98ab206e47d4c7cd0e4f205c3934fa784463e96069810e9f47064428c4fa18c220ad43144f9f81be115a7cec21d1f2e3e6e2ac8f998f061f4e3ea87d29f2f08741d34f95806a3d5400e4f938c8a04bc16e41e981a6088c08341e783ce07ec0f44f798ad23de42fd4f8185da12dc08a814a8aef026c2bb85730532067400e46fd90261bf200dcf8100362cf42cf8f8e9f23069c0a947218f76206c3904f8f87e2387a7c6c6ad0bf515fe01080e70155006e2bf859f00353e2e2b8856b07b53e0e2b48f798fce20443ec4e3f8c3e17da378c6ad096a1982375c5e10bed15fe3788571006200742cf8e1f0b3a39242bf856d1f062f4c0148f791f0a038471f878b0dd608bc3ac825704e633546b282c905360a7414a8d109c7f0ebc7b883c118b612ac0928e3e9f13178c2fb4f878d5e15727c2c03100f13de62cc8f791c8d3e0e37880310b3e387c1f68f731c693dfe0608f7b8386073410347e98f1a1e6e40287e88e8b074c07f80c08de3013471583e30b3e387a377c6af0cc11ba67bf87448037006c70f44f58de21ffc330440b82ee0c5200dc01b1c5e102c3c686ef0e0e02545e98f8301023dec055401b9f023e0c27a87890dd21e6c1d7856b0102006c00a83e31c560f6c22083ff0bc216647234f83805200945e98b3d1eea164c71a83ed1c8913d627a859d1c9113d61d7857f0782128c7b884b10956316c7218e3f09ea3e0c71544f5803615bc00c849f034612742b58015001e0f6c27a80d9040e07440ad4f8387c63e062c98e4488170ebc2bf856f0036006404a8bd300520f04251840b1c560f8c722858f1c9212c42558e431c7e146c24f440b894615bc2b5801b003200541ed844f081638d424f83ed1c7e3914255858f1c913dfe40887889efb2cf40728d649ef702545e9856b003600547bd8e350b2639141f18e2b089e0f6a7bdc0eb1ac93de630f8d649eef005400780789eeb00540078f73820201e27b8c58b005612dc1e04f6f895e045c0a54f6d82ee13e27b5c3b50c72045c243470f8d6e03d440a88170e1d1c6e3f8871a9ed31e6c40887029ecf06c40584f6582ce19e47b1c1851ec31a247afc7250faa20327aec1ff05593d6e1cd81650cf60c2434485fd8ed6206c403415d8b2608c20abc15d0022055a03fc093018101f603f800d00f917e634c85ce8abb17f42ae85f89eb33d540a94f578bc217ea7aac121023e081a7a9c271045d3d463af88110ff91d0622d88f08def1bdc3a047a18f421d123f9c81b0fe53d3e408879a8f2b1ba43ca4f4d90221d127a5c6af0bf51ec637887b08fcb1bac3f24f498b3e08da7a3c5fb1e8b1e6c3d0c8110fcd1cee409873a8deb1bd43d04f438e76204c3a34f4189ae3cfa39cc8110e713cfe1db83c48e9320143a44f3d81ee3cee3e887118fee1c4279cc17102ea007279bc17302de007279ac19b0a413cce06482b701e93cc602b82529e5f11c4796c40308ad0e961cb83a49e57048c16e467580ea01dc00e466f8cea15bc3374a719e5629c419c8323122d29c67958a71064224a2795c333063a0cc448d4f2997aa039459f4f278c4618847284f258c860b72791c1fd040207926eec5830d06196a6e9cddd1e46374c1758e3c9e470bc41718dfe9bbb377470682e71cf13c860ff820303c93c7e1f183f116d93c760cc83689e37048c00e857b05bd3c6678c86210c3a35ea78ccd7d0c463a22027c04f00a6081a78bc21d0745) (ReplayFast.packedGroup 6 0x90288fc06d0309447609c820b0375446e15d8626a23300bc03c431182de0c423d4c7a90fa106560ca814f03c1443e2998217221d445e09182d8a22b05dc27d51138a661a9c88986b68ea31fc43a85113a0423eda888c2c1135d443e2ab910da0421ada885cb1d07ca3672884d0090559441e1de83bb0a3d441606f82aca20706140fa80f4a20319fc18350db82ca11ac86d50ff9f3e3f9487150fd8812068c29150fb805e01e487cc01702a543de0cf82068e1b1c3407a50f58a46080c22b472981ea1ca40dd50f3868a422238ac7230e2943c602085a51e7943be15d89cea0ef183c83b50ed806a0302875c245055143a62088524a1cf1d0c13650e58b5a015c1ee50e381be0aaa870c0ab21bf1c2c3c9426f8b8209ba86ec28b0082002c3a55067826e419a86dc32120f9436602d82390b620a1237dc0bd0df5435e0178f5b003943567418c6f096e397a869c203021d42962f584569fef084409d90a51fed40ee10e903aa1a3048c0ac50cf852a0a442f59046a19b15b414a50cb8b263f0a864c031218f166411b50c58f7a1f3a861c7c30f99430603580f4a17f1cac3c150bd8ada3f0a85dc59304fe3ed285cc7bb0f96156a85bc24f05aa007285ac5930ba942ce0ca81970ce942c605c8fac86b7063c1ad50af832a065c00e435b86f60d6a856c16503091c4e2e0806f0e2542ae0cc836aa15306540a781e2a14f156c852d013030d428e38587eea143184c225509f8c260a7a84ec6cf213700ec7ef5099807608da84bc029015d42560268078a1270e041d250918f2e0fda847c5370ab142363e887f50e221f2c7d582c1019218447d087ff04c203d21adc6a706b5422e2cd8f3e8eff1fc43bf47998f321f42844c245062e421e10282ac9e5f3cbc20180dd01b2147c248801ca10b01b407a505183364142841c15f026605fa840d0310c4d41fe0b2907d843601b483dc55b2026061283cc0bf02a2078283bc3fb089541d603680f720e73cec2ad5071a0d60e92837c3a3205e0612836cf37062d41ae3c187d30ab541a6066844ca0cf062c0dd5065879219fc0b684eca0c711bc161903aa0c315bc16e505f81aa043a82ec4030a3d1ae635c8558a0b7059c0c250598b3208c282bc19b0a454156234855aa0a7064429886a50a3141462018522a087410c225504f880e0282826c4031f3d412e05e810ca093100c823c1a50a4541160188234a0870fec21e5041836230fa81fcfa9037940f606982aaa0773e6c1d250398c0e08c281bc58f0ba91fee3c287faa06b00c47d8503382660782818d02d0ab540be3928782a05b1f4c3fc470d8f4a1c32815c61305411c4e07a87130c5140a62ce82308e531c443945027806201ea812c7b10f1d405e3d69016a047155c35cc6b920431fc43e64fe99f6e3f2e79d80f49f7f02f40f04f9d8e9a1cd27c6c03b1f613e0606480f49eff134c0ab4f678de61f2a7adc0470092081a79ec00b0e653cce2378f3d1f6d1c4e38987fa8ad31f8c2b44f17819603d2531c031045d208629b8556903f12ac619477b8ef61f5a40ec12f0c8a0b7a40dc00d002e056a40cc0a30215205e01a8f7e902b298c12841b9842206e2409cc9d1d7120460138f668de3161c378480b8b0e3e321cbc3971f3920161968f5a8fff0e747f447f7875e3f2a3eac02b1f7d1d7e2f2875e8e8b00b43a247c980563e021d3c397074d0a7e1ce829e851708a4145428984520a223d5c2191e650c261cd83088483089c120423d844e08f211fc227047d090e113824285430e7415043ff87660ffa182c39b06090c0e1cd830285470e7415142d384560b4a3c3c3971e2d0e8e1cb83a287830ebc1e04485876a12121e7c3b1079d12261da848889070ed4241472f8f0e1cba3c2c7870f091dee3c3877a8edf1e1c3b747558f0e1d52389c7870e2507e63ea81f88e571f54395477d8faa1eaa392c7d50e491d763be875c8e171df438547018efa1c023b2c77d0ec9002e3e4800a8e131f2438447b38f921eca3fac7f70fe91ea63fb87a88f331fdc3cc47b990161ee23b4c80b0ed11ef640587bc8f2f202c3cb411d902e04723f8c81710291f0e40b87c28f6f205c3db4775902e1dd23eec81b0fb91bce40d86f28f83206c3e047bb90361eea3d2c81b0f491dce40d87728ed7206c3b547e38fe21ffa3e3c8050f8d1e76402879c8eb720143ad4707900a1c1a3acc8130eb11cde40887368dcf204437347ad90221eb236bc8210dad1f8640e86d68fbf207c36b47dd90321b5a2b4c7df0ad11f6e3ee85688fb31f6c2b447378fb215a239ac7e30ad11cce3f0856883f31cd40fc472f8e6e07e238ac73303f11bce39781f8823b1c5408e400b8de6002a376c6ed00151b9e373800aa03f1034227843e86b30e641ac435b87320d6a1fec3b307f910061d98400890f0ed42435001843a155a1e2c27520010ede1db83c49f6f086c7db4fcd8bca3f327d9c6451f653dc61d78f709f1701347c5501d8b223d0280dc5471e693d4e01d8f52881b0eec2064499877a1262250c3bd0941126e1de849a87bb0ee41ee43df87720f7a1edc3b907b50f5e1dc83d687b30ee41ec449f877a127a80cc59d1f69405e3fe865ea02b0604809c7cf0e47202c3915011824a056a398c73103f1403e2ba866c8e87202c3a147bf8faa1efa3b6c80b0ed9400e0069002a01b1e44400500b8e3a)) (q (ReplayFast.packedGroup 6 0x452c0bb84c109f51ebe28692010a761f1c3d74921a54e4aa452f813912414aa60a0813b12194a9e4658969027e25fa952cfc704fe4a8e8cb8634a2530aec064846f22523eda233c0cb08ce183c22645f7a42617842208a9d0bed4a8604982968df7087c37d523d8c1e48f294fc19125354a7610881baa53708440de529984e241628acc63b05a142e610b90b922b147be08b91eea52f1eb42425295858203d2336c6430cd93dce0168f72a527450c3ddc7bb100d4876286921d23bd01ee13e807aa3ef16748fb52918946467a947c03f1e9141161399044a37b0bcc8de528d895e197a945c27322e94a2600b82dca46b09f40189234a50f199c1ca528581260a52941c56b21314a060ed81569e67086c79951b7845216048db50618246418484c502f83022a8e81783a293332a8c4cc527f8d5a196a93ec3af096247843f48fcea40f0a74903527b84ae3eea93cc7930e1646e2551c52d154549de0918152a4eb0f0486f80ae8e53083439452739e9e484a938c5a50082098411f526f8bd20a5a54ec61508ed263e54e852d131d49b623280cb20e549ae0178277246949a62f48608a403143490052678c86499609182dea4c7167492f52618b2a497e0188236a4bb464486f87f68fbf20243ef525b8dda1e749095259842e155c92bcff90d11495680a855689eb13d43c752538aea0b72928c4bf076d48269048792a49f1abc4f2524d813e17ac2064fbd804e045c1da84ad1f7a3f3a925c01501814926916919703c1491e2ce8fc2a48b0d741c75243807a135c0ac500b801a0f6249cd00b0cc12346468852d0a6e24e284fc0cd213d490691d85589f7b3ef40a2523f822e18e479e523d88de3edc91dd02d0c5148e605592378e0e1bb254ac45f15291dfe10e86a50a560dfc8b8877f0d6d48d6025807aa4670a7411f5231824a1282917c1231fad3ece1de8fb2a45b166484c522b809a0f624c5c9910a56262a914c1a506d5489e2f091eb8b1247aa912c5330ca2155c8a4cff90d0d23468a488d0a4470d4c14b5221808a08fa90fc69f0ba948762b38486a43745a420647638f661d8a90cc4412425485e04480aaa42b1b7c2845213811248462f083fe8ddf0bd437781af10021c747b7520f8616094a906c5a52241482e18582dc8f6b1ed4904c71f02913d1e04485e11e8e0ffa903c23f05921d6c39e5205901e1a1a366c6970d99480e2c786410d2619c2900c11b0c7e121a8ffc5950ce547f600482d2a3f7178c2fd51f986ea275a8fbc6970ce1203e3c2880e8fd71f8c3f551f585a61d9439a51f382961c6c3c783c0a3e315e433551ef8a1a121a8f6c56505a147a68f487ed0bf547ae1e087e90bed47a63c88f70a3cf01040bd80728ddf12bc31c86ee858f0a7416351e58956197a8f1c6830cbd47862f1880aa3bf02242868400a3bb02241ff51db8c3e17128ecc7ed0e1246e28ebc2bb058624028eac6411fd5474e3568f56a3a30c9443a51cf864a27028e6c4d902b13e7634985ce8bcb17947ce8fcca3970cb419f89e8a39321cc4df82b713ad471e4ce82b7134905560ed8154a38b046c37351c3820244628e0cf5f030128f616182bb147946fe3f1865ea37b1a0c4f151bb8af219b28dcc08701550a662f5809f053146de2f18736a36b17941ff51b390860c9c42351b18b5a015c12a51af809a0f728d6c08d0bca10028d5c089015d46a62778502a34f01347b951a58c8219aa8d1c12f0c8a0b8280ec03d20394686547832d14dd467e01f859f1e7d4676505832513dd3f167e28148a3370524805865e946b298415b8a349c7f160471f51998c860b6a8cbc5991f8546561b98a5ca327428c0575191810e02ba8c7c01902b146361aa918b8bc63f6a8c4c5911e7d461e2c7867092cf25a44b3837512dd3fb62778feca30b13bc8c1c5a907b9460631f811b090945fe0928158a2fb166c26a83b6a2f700f479f51798b360eda8bbc63b0cbd45d601891738b3a08d288dc611223545c61bf83a287330e6435387dc892f15d41ed849709f945be0ff8456a1430334850516d8132023c21c516b817a087c0f25169834a14828b3c21700da11ac8535165819e034400e51638d4e0d628b0c20d0f961f443798711035203ba8afc21b08d6156a8aec67f02da0c228adc537037945660b3867909d540866cd83e51b191aee81086baa2af1f3c3e888090fea1a2436a8624a2ab156c8a8876f8ede1f5a7cac0931f2944d62349134930f11a422f8986a2a708440c8852d207f40fc2ab5065865a04b23a0c47307b51be63a088f5118223ac47c88fd0c1e0f2483285370df1454619681650cf60c225d3c1b3036a2e9a8a7c679228620343e987bf0ab607b4275514da29a289c2968958a29b14ac29b8952a29705dc27e51498a5623528a3c6a50d71451610b8184a28719e4343412d82ca41ea094c12d0252081a8a0c5c107ed41ee10b907a8a5f1a9429786b6a27f08541bf913d86620e8a89dc199040d42b603690aca273152c83c819500390abe12282aea14b429414a5137817a042a89ac45f152d44ce06f8458a09f065c06c904ea20305b48805131839e3d52897c093225b17a414a512b843a0e92867c6430ce1176687e81a5219e0daa2ebc5d70ad61762894cf3b01e5449e06d824f055941ce10d907301e9449624584f89ecf059c7b3855aa247165433651218082) (ReplayFast.packedGroup 6 0x4f3c9888946a79f04e409d89daa79b05943918809030a099c0584fa99f52155a9e5cfa925354f2609c8180a76711a49d953c7a78a27ba392c725101a02c29e2c1652745412e10f904aa78714cc2ab4a75867e0c9453a53c1843e4a9a390c72103094efe29b8381265d4ef623182170c494eee0b8849e9a5b34b41f18d20a7733b4475341b983e206e29dbc165060d4ed633c84eca2ab085c8aa53b38b7a18929d8c9d306fa25227ecc37d26693c7e7ec8f1ea67316f440252f1a642220c9788a088383070499c8a09056227329d7c8ef275b239c15c88f8a757117c99a53a981763cda9d3c67b065a1a22312c6250ab51c5638a81809547085409c837d1546060a7b1c67b02ca3d8a9d2cf5f03094e8e234907aa7430c74474539f86620c944e94e4f8d661abc727539d8a12122c283539b830a3d7c3435399810e158c144539782ee0c5a9cac33f11f14a06269928097eb30445fa8bee9dbb2e5c76083e51db94e4e10d855b1e7603ba910c5a72441410e70d8b3907ca38a23bec7d30efa154c2ad852703de410a9b7c12b26dd4e4610783810745070699c89ac837f4dcc2914187837e07ac0e04183830e07b40c14bf587c62fd20ddc1f103754d5629b908f1f520702987d30f127d4c269aa89ad11060acc4e652cfa61226b49678882a71f142428384bd09f94e360ce8674a71707741ca4895a7162254420832310852256196833911294e2e45189e3064221429c4d38913c6294c1968910a7134e2419c832312314e2653a832112753c9e7938e3b0c3e38e29c3c341124d335e66b8b4104ba2b7a66bc26704b6335a837c21520dd4d76048935ca70b4a841c2807ea707012427e538184fa298a9bfc1a506d94df602b8250a6f7117c53f4f618cf63d8483e534581ae4d129bcd33515094dde5c88f0d07e23ae28a4c6532292156a9bac65322853c7e5c68f1f16c12dd65ba8b9907c62da29b9c1a503360e4a9b8c05509e60f729b7c35f05bd4db610b867b02ca156c3e7936b8e461db4404830703020bb434353678c3e3a929b2d36726c93bb6775861f1dd94da66418b7119694d9e311862119654d9664c861f192d4c0610a845f26014d8e10b855aa49700349255361866226929afc339133d4d760e480c0a6ab4d5415a82c110e14d6e47382b511ad4d663f487f6a6af3d0c11f535590d20aec4ce50918946055a3d3d0910f4d4d4e15c89ce8f331e642ad535186c20a5a9a7c07113494d364f482bf13414d2e83289d2a6933c3465382ed1c054d1e1089318a68b024c153534382724d0680a855aa67f23bc161883ca67b0854980533b827e0602888d11111092f2e6098ba905da2f2a99cd33905720afc4ce5339934a0ad44e253378b8626b299ac21d26014cce43982c313ad4cc610281069d2f0fac1f88e969f373e6c1d1532fa0023e643c3532d88be2842995ca0b057e26ba994c2c311094c9e4df82bb10e54c964ed8a1d0ca6286a991c019018142e685c89dca5df4c8c15c92eea64716f44e75321a6420aec15c8878a64327141618870a63f02f41ca531d8586221a98dc9d70cb2280a7e9c2671fa54c6692b855aa62f091418b531593ae0ce4477531387062782988c13f12a14c3e1608856a61b1a5c28440b18cf61a22056c0b1000202b2985c04d0fe54c269848879057e21a2984c2c105862692983c3ef1ce94c167fc855aa607087c05e8106a60341ac1d152ff99ee096c5cc52fd8272278297dc0d3054d18963e887f50c494be697c92fb06660cc449d52fb93c60cfc48852f9951e298419c8926a5ef278497ac37f14554bce4f0833111f14bc615b89cca5df16f450549ffa5de0dfc1b889fea5df27cc1bc8a0ca5db282c4f1833111f54b6696c89aca5d7034c10f810ea5d3196432b8a2ca5cf07ec1018106a5cb0c3409382dca5c7087c0ef52e182ce41ea96fc04d07b54b7631d82d3822a0b4a96dc6ad14554b662de89aea5af00ec11752d5843e041a969c11522b14b461859289241d4b3e15e8a08a59b005414a527f81360a522f2c3b30bc9429e10b90a69ecf085c7b35075842641d28f1c58323c51ebe25287aea3cf161c93f515b84be479a377c5870ddd451e2959146a15b08448ad507d842642b2767c46b20f92dae7678b6aa253086c894529f8a5a4a7a8f7c4a923dd4aae01483c0a0f3152c83c50638436418a0b9c17325551bee23986faa41b09849064fed89863fb2849c20f2125423e108908ea0a315148284fcf875e3f3a3afc2290ebd33ae69d829d19d54b2e0fd820302194b261c792c7872a06641b652c58b3e3f0a961c61f13594b0604385e30511055601d8154a57f3d540ad52bd805e056295ac54125690c1e33d8306a577164c14252b98126023c15552b78ab21ea422652b589163cd2194c07106524512959c05507b14ac695883ef07d23a42958cb6d07c22d82957c20103fa078224bc01702e2125a459c46b08d2117c45952ad80a2081a955c24b062d3a3e10f80d1040d2dc625884b719592d6e5ad8e8f1d9e0fac5b84e8f96b62dac5ae83e716c92d6e7478b5aa55309f403e4e8f9d9e3a3c5b84b5b96d62d6a747cecf07e63a3a5b8cb711d453b3e1f78ece9da33b441f183e11de93b4676f83ed1da13b3e1f883e51d9d2dc61f983e91d292dae5b88b8107c62daa5b8c3ed07c22dc281ac28120694a9e06a8206a403))) (q (q (ReplayFast.packedGroup 6 0x42829eec50927ba141aa4bd3df07da0f9c70c51c1865a4702a4ac55b0b7a48ea64fcc9f09563202a49cd971b7e0f8c6c45491832214b494e537b88d24deaa47cbc30d062f1a182c67b0609207e40f8c38a91b0f9c1f68d80a0d741ac7cb548b9aca36fc3418dc2a9130f945f95071843a41c29d4c0b52751521e0fe8205021152162698508a90714242478506a60b1a940c885310a2d1dee847877b06b52f665a280e517b10d669829142860f0c1c0f88358a9031e1489f480f8ca644fc407868aa8ff2f440728b38a8fb22c41c18896a8f720748a55479808a09029d2c167274a450a51bc3392879222e51b888aa8ef0ddc1bc8984950b188c3108f14947b28f454282b71485223e44788a6916b38d477786831dd5223e45a82b9111d51d62958980947708742ad46b58fe21ad251bca37058628eaa39c8ff0576244242cc2b910b151c6329868aa8df04bc24f546da8da51bc4578339108d51be198833310a151b64f18897067e2102a35c33923ad28de51b8a6ea8d3514c27e54678fba1aac34251b38576257a44fc02d00f1222e44f888b1141228e45191b3067e0cb444f48a3915e214419288a2946f0aec51b5393843611ac98c485ba7260dfc1c0885aa727219c1be889c94770adc51d488b8572222a444d393111151961e98058946b28d416182bb14614e4e44d82b9112d475e036846b1d9e07d49c9483fa8ca475c42382b9107d5196493884f056e2412a31c53d09421382a30c12509b94f2e31188049c7b079426981de9c1b38f462b82f51c194e360c793ca834306849c6539b84fa09cc18b47998f320fda958c217273546864909364970739dc30f8e7497032e04311861f17052e065c08621172d29e61b98a6114f20ddc4c14f0b92320c9c4934a7594ea4682776c48f09f12db6a308eed07e60f9c5b64eed971a0fa476b4ecb9dda188c3108f0a91970874108821711953a7e73f8e5f07e22d425bed2b116fa3a7c1f28ecaa8c32df477583eb1d95517e5be8e9f07e23baaa2ec01905bd4cc60fe9330a8b70054006824b1e6e0162a1dca8705722912a1cc2e91bb1374670b8c4f05da37429fbc9850a5a2a321dec3bd27ed25f61b8837d06fe25f29aac1fd287542fe32194388af7048c2bd497984224d522bdc57b22c906de107837d277242fc0db457b8af60b724aec37d06e225721b9c97912da0dcc52d497986fa0dc44bc54599d7e3c441f18eda9db33b641f28ebaa8af190c7e454558122023c103545380a20f6aa28c10701a60702a27c09b040d434e0fd90d2a8735004270501583fa50e23b3c53520290bde3b382f6a89b14f48b44fa98a6e3ea4856544b81b60ab2a04c1670cf20ce4a0449b9827626e2a24c03700fd4a6e10885590f9e1f343b68727061207c494d472d82761cb29fdc32d27f54dae0b2867b26d506ee29a81baa4af156c33c9256a61f4c3c4aa5447864227a2a22c2cf11d9510e22f83c90ab61ea4834487b88d621ea2fec5fd01614ee6107837d07453b4676893b8a883086c232855aa7c314cc9f051c182ca19ec8e0543f9f5e08cc018810a9297252c4a3837313a9252e1be8371129549fe1b3927f06d150f609c8537037550ee102810e832b02f42a5810b021a4b2c0ca81e1005e4592a1cc205021950de23a810aa40b0cfc89f865324094fee10b855b1ff24fea9ead3d510794fd69fa8a0aa86b04e48b3543384021482a12c211284950aea158a00a8630f6c8a55255842e04fc2999254a027404c2ab542f843e035405e847302191c9610b92248303085c0b2936d0272188c3928180a85b16f4344542b8572271aa14c54b03cd509e7fc868aa84b0e0ca1241bb8416155c3e787cd0e461c9c0dd8180a84b14dca11c6531fc6155aa10c2b91289507e2de868aa83b272415c8a02a837275ca0cc2b9137d505e2848f6ca82b0aec43b541392aa0e0451554118a6a04ec2aa940fa02605fa817c331205d50361c1894ca81732a430f8ca6a05f08548175409827e195c8e04fd9a6062304474831d1fb14d0e0b2821706424d0a009c013046d195632a8f78a05f04e41be902ea80f0c844eb540589f213dc0ba83da877b0ef41dc84f6a33b472c8ce54039f86042aa00c3bd0c8a15f29ffc3bf08714ff61228f5ca7f7455483290d901614fe619380b0a79b085c2ad93cd0f9d4cde2de9336a6234c4447488f3028223029fbcf3909f544468888a28a7eb221415b89cea7e7180c9f553ef8ca64fba9f8c5430a454fbe7f1855290f7117c43d4fe38f9e1f3440487f10d0e1b447f153cba79615529ddc4fb277613da9f6c09705294fae23a8634a7d33bac74f83e31d95250e09f89428653059419453e7842e059480a53e58cb2278a9f1c33f26794f861bf932ea7bf38e471483e31c354c5698a833f066623a29eec4bf09f93b467688ec307ce3a629edc5c307f1443e10b92250ca21b4488741878276061a9ecc19b0a8a148a2a3c54720ad4f5e4e882b714194f5647382b711dd48de91b80aea383470434353cf86ba0a4a9a5c139279d471e9a589e2a02b40542aa42b1a38e4f5443c82b110e14f5643491c7a38e0af415989c4a7a705dc18c53d182720e0c84785370f9e1f34391872702fe07c494e53cf87064d5235dc6530d7529a60b684ea8d7714dc84783830d752636534898d12d929a609c813b14d1263609f898ca623) (ReplayFast.packedGroup 6 0x40c28a0c4692281556eaad886900e220f2aadc06f00da235aaacc51b28dd1d1e22792b2858f1d1c3ac82c8847b097430f85a50b02553c14e87470e761f943ac823d0b8a0c9c1635557889e349aaaac5750ade173a398c11d0e61554e12282acaaa33a1c25b8e60a85b19e4a16474f8e9e3ee2a3dd47b0815430e108852d0ab2430c28b4f079e0a187c783554f853a4b024bbc4db233d259e4b3897d28ee25da938c4b12555456614e927084770444113863b022a1cdc373823b22b155362ba856f0ba95136245944caa9705dc2058319048a0d428cdc639022e466aaa4cf5502b124ee67c8d4306aa35620f7c21f03c503de53a893a81e303c40f780f6aa8f0afc83555458736059439747b78aae12ec3db87cc8e1b032c3868466aa870d4418b55418ab2430c28c553f9a4e4452a9ecfc703d154ee58f8dcd07e23642a9cc56b04610bde1bc82f6aa6f0a44a27c097289d48ee15d86111c4f53ac237923a9c3b38747135535a8de452a168c11b05a117362e68634aa67398c72d83e71cad172e2e385cb0af9437e86f80a8a9cf10dca73843eaa6316242c2858b1e294e1e19e9386aa5f15cc2b685ceaa5b0394055552b804e06bc057552993da0c9447c55278032003c0a950378d2640daa92cf5525795336a668b9b03662ed2a91d0a32321548611480870dcd526e190888a9c83089c720484589564aac806949a9083210c42282cf1081547e08b84af26af18e42434307a6ae0a2217bc323059e1a9c32982f70ed61dcc1834669a9d63e64a7646658cd219942be503f842240faa8ec5a907ad067e0d1819eaa371a4c28455198d7e3f02a8bc2230759544ea898458a1eb100c87a5515834a0da2a83c58f0cd50eee1dd85952a0d067e0cf801c8927124ca024f61865a3d82a89c20509f954460d28524aa1f035422c550d80664252a85c037018154260179094807300e479f55078bce15f23d9c7b3100101ee018807aaa0b0bcc8f15503a8aa03fc44f5501812600720c9c08f012a115a045cf4d01160a2c0c986e685a318fc16854ff8bc21002862c55b218a13b2a7ec5370702418a7cdc21d1f35349e02b94fc9a3b013c12a4afb9a3a349c1f58afaa9fb16b41ed53e58ca24f92a7dc7f30b52514c02b82aca9f309fc0ae54f78b3a19ca3b1c63b023645643b18484a9eb053c0a89008a21b14cc32c86a7221a154a815c0cd205553ce2c685cea0d70874234906a8d1319e434454f1840a1162a77d2171ed2484aa76c2c3074d4ed60b393b4a06340c47d0511f8426447a342c46f29d61f3c3e888090fea1a1436a8628a9d7086c237855a9f2f0cfc7cb47c78aba428c056453b896a3dc43e3853a8f93162c3e4863b12712a8e1988aa2a31300e48c454e98ae615e424f801707b528f658b8dbf07e23622447ca3d111d539e2f3840c946b0f946c84889946a2222a72d0e50559397625284b11e052a8600e900900960ab254bcaa107922a5a64bce5d1cf60fc45a74c899912325a999d33313c1461e2c785cf0aea461a8f8c59523e21822a71cb0f29c316a42e754df90fa280c1618a18a9bb280c4ed837113ed536ea568ec2a95f52bc6c454bda97a362c6e484b7187953662598d86a9af15ac2b98608a3f321cc4f082c1133d27fe4ff89d523f22792a6acd8b07e22c62a69cd8b1b6a12b461e54d18a921b3aa4ac4692929053678c8d74828f08748354003829a000c0a354cf8b52174a920c211248153360d881b5186141068208bc2991331ec1f18c88a99737146cc83e31b15525e2e0862aa7bf4f7ca4b8e2307c238b28adc02322b51bbe01386eea023076480853b7865a4eda834c61320d14df62d6937ca3eb0e2478e5107845647d2389c46d0e253cbe8838f2ea99335a46ad83e31ab94e0e0269382a98f48ec2ad54c589fa141aa07c217281d530e73f83ed1cbd25fe4bf852d150553061f083ed1cd91f1e3e3878c97cf12bc5f354ad9e0612b465a4ff58362052c00480a8903f52b440f8ff4a97f166411954bda97a310c2588c32a97b12d42598d90a9774cc418b54b981a6041a65ecb091ad2098465e54b78b26174a4d0c9a511ae0cfc4d747679342235c83289ae8c4f084409d8766874b189c1d254b59ad2356c1f88b08830b01c40c254b389620f0255ecabd07c62b0a8dac3f107ca3b7a313c7fb0c4d023604691b49e7b12c42528b8a8fab30fc6a987d51b8939060228f3c941f28642318a0e9c4f314463184ab18b1387670e84b7095a390270ece27095e3872a58c6390c762ca2568d4b1159a2b442558ad6a96352c425b84ad171552c65b484af16bd52be6e184b71875404601a84c7202152b67fa84af096e361aa4dc6390cc12c3e5878d85295a2c32587d49b295a0f84587549ba9362c4aa56c3e907de3602a55cd971b120f9458b549da93a36a2a54cd97162e0fac6df4cc9962e36fc1308cc8a94f452c28354a3a94652965898dad07e23612a51d4a307da0fcc58654a396360fbc6c654a1a6aa434c08792a728a540868108b1b161e0f8c5865021a0420fac1f88d80a93f386c59c83f11c714c1e9838b55168e0fb45a65307a60e0fcc1f88e5aa60f4c1c731549d962e0fbc6c4546f8c8a51baa4dc3e51b2552366ad8d5d07ca2c22885d10b1b1d366ea4d948d1b1a0f846cd549b9b0a364c1f18daca71b08449c65499938a428450047a98f52)) (q (ReplayFast.packedGroup 6 0x81c8578f58832b087c0ca55ed82764702af5c1c31eb157a695683daabcf56cc8234f9b87023e6aa82d32f13ad3d4631d82fd25a63d44a8250bda17a4a12af2c639236d402e8058236abc7133c8cf55e191f24db44f655df81ca21c2447c83f027e223a87cc00d21f109460068250abbb0b740088236abb7134c95e521d9e9e1eb490e55d98b2609d47da55d780d602b28dfcf710f12044408a863b25a6162c7b892090f1e0cb48df55d58b264262168c2fd05a1574e05e92f0aba316ac2e955cf8f22572aae6c9df0a562792433c6610ace3d2a3e4c2ed0f912186433852b10c1572e2c2802b078148267b8802b241157261a59058ab8f15b411b4a278ade08da50bca27143a14ac50b4a278a6614a451343a585720e92ae2c1672681257615c895caaef196429c86b6901f0ce44074f2f86ea4cba1e1c19b1e5e0f0cabb55c38bfe180c2be4f63842a3d8aae0c63b0b0e1abc2f186610ffa3d340888354ab7f167c84c519b85e605ec8cd501785ce405c8c055bd822e12b424244f58b1612c435684f50fed14c638191908323064429855bba7a60d3a079c21b01e548f61f5923c9f7f15140cd8fbeab73163430452ad80aa4ab2adbc21f017a152cadad0af03c156ce04f85eb05293efe10f8fbea867037400e51258916449429f9432ab63064410895409fd311bc10d8fe8858f0b1c96055afa8f6349c9cb55ad8d4a14ac3ee87cb0aad132e01e812509960562abbc54b03363cbc20180bf086d004e0099576a213004c88445cb8026172a332c0130cc9067e009819e9543004c55054f5802653d2858c013216142be00990aea0db004c83653a980264ea20d0c013034142ce00990b2a8b7004ca2d4195802606528b2c01322c944e600991389f2b004c7ca50b7802642da86bc01321ad3eb60098fac9e6f004c79b4f3980263ce233ac0130ce90076009801c8afb004c2be55ab8c42489a7e2c6ad0ab91c6e17987e30e363f12ac9c56710151fae31c91e10fd6479a33bc6770e6d441e08a863b220d42fe2b790be9f5308447d44be98c222fa2abec67b2b2525f61cf897ca9db0354abe5031842e40c2249c575092519a610e8668a8631234a184f75833a3dd2776c4ff1dd949c62c59270a8ef0864a765009802640227fac0271fe942fe2ba90bea823082ca084181867206029b5c32326d54f4610893d0a79b0cb49e64f2f8a7a3cbaa1ec383287950c62ba9430a697082c9a553bd8c1e4ef22f2c2290bc941d6235907486e30dc4a3b536d86724db22fac5890be956a606a84568a6314c488e558d80524642a66c5bf0c511196109806b08c9470e1b6838c8f571eac8af4f7585aa0db23ddc4ef21c91a2634487bb276932768e181011eea0124023881690273274ac68812a96352c4597863f171539062d38e40a00f533480355a786f62992ad2cbdd1ce606c463555a382ee4e3c88a48dd82f62c5a41dc83b11b95686ad08b4707d6398aad0c3e507c62d52acfc2bb161138f610f8e3c8edf1dbc8ae4e199c32388c1f58b32ab3b2cd41f18b409c5b0f941f88e2c9abb2c246b483eb1ab911ee33f847aab3718bc81055998856077aa20c45b08ed3f36308959888cb032c2328fcb28811d8617387609a5f0fc469747ab9e761eaa7a1cf431f99566611c82a08e4b19ec3925597842e4702193c67b064e1a1aacac5bd1c451c96196872494d316f47b0447b88f629a25b7cb6316de0f8c5c955938b860cac9c95341842e4d0274ec3e51d3915362a684e2ab230f8c619478786fe0ccc3c3556b866a0d044f1544384363f2a8f2c0d32aa5184e30994429f4317042348fa08e270b0438946b58d6a1f325f4c2b90c51200e35286b68ecb55ac5f447618b1618ec16887651006479239dc2fd05a21d8439d9478ab1f06641b247a18b0a187c3d04ed7a7d20f841f68ed6a32b1c0c7a791de92fb46544be54798b4e51e2ac6ccab095a3beaac5c42d021d4a5627e85028ae30e1478e447d842601ac94a40138ae2004a0b5c16b08fa13aa77ccef91d6612ac7844e9387d63a4aac4c0df08b521162c58844ab0f465c0f3558598d231c42868c6caaeb2684aba51958702259a4bec96712fa4652ac1d025090d56062388d26aaff1524271557d88e6107422b557b86664cd23d3c7a720d155e62de8798a04f01348134a3782ca0cb48a24855a77e21524ddc383146d26de4eb8873057a267a44bc54b086d21ae4358896907720ec16082bf108d225e53089bb113521ae4358897058226da435c2bf058621aaabbc57d0bd20aaa471c98d11a6050448848dd91ba238aabac9a5127e4efc4d851bb8ada46eaab9c863056e25823d0cf890f421d7aab7c5430a4129be537956f064a0c8453048dd909e0af4493483b9076237416188e2aae305c427c5367aae2188c9b355719d461884760556f92220c7449349bb857a26ea994ca0b265228a253dc38314f52e0e78c8b8294df294c48c833114dd55b665484b71e1d55ae60084ab181954061b48290877301341dc802d2a0145d613e9174aad33f3c01490e0a937526c41f556781d606bc05655658a921392ab1c0292ac1025e2f48096aac303ac8dc546399aa0a7468851fda8c613921aac35523fa0a2a04bd26f0526025c156555f903a102a390c1670e424ed2861c191218555762348798a28311a42ad87cf0f2e4502818c5c108d2) (q (ReplayFast.packedGroup 6 0x4d3c47756c7a8320e3aa1fc13b129911d623a943ead8b33ec1f88af4a15f07940f3802f215d5a4e0cf851ea7d308040508f36813b006404e93e8ac7b127440954879d1e5a4a497c92f0a5624d276bced71b894fa67ad963ca7534ea4a434ed796320fac6cc4e91a7d23b5c74883e71d695b0eab596c3065e0cdc49456c393c60d0419e890c932f14a44cb549fa93e5b0c1f983ef1c455b0e59983ed16815b067aa812909c15afead1850684a308c4117856b04a119ae2b585750cd55af604e819f0819466e011919aad774dbc18c4f3f8fe60f5c00684ff1e7d39061d88e40ac6b4ab4b1a8206ad7339945ab83f11d115ade57c8d1707e2346aa9fd53f27a55ad61f88b1cad6735ec58583f11add5ac66bd8b0b04c232fab57cbc3176e0f8c5dc5591a192465c08553eb9b7e0fb46c445c9987e564461a4475ad5e11d42e493eaad5f4fac0809035254550de2718508a7d750dc86493eaad5b06541ca53eba7d650dab55c5850b02363ab54d16525a94fae81a93eaad4f16842d285a307b6330ab4ec0ff2d395a962f38456a6a3026c9a856a3897e467a904c4b7241152de2d594b6ad4340d4085569f8b263ebab4ec0f91eaa19d2b4dc4e1102623ca463c8c706462312b4cd2bb1f8517262e48fc2ad2f53cc36294d6ad2b16347e15693819e44e24c9c9990a6e14ac4c956918b5213eab47ce1f1c6a0fbc59e4131a90604c21b0c3612a6d51d629b9474ad1b4094afc50b1816642c2b45d48322c95a269ae8f77113e1d147ad51bb816a3ce203dc07500f516562ca91bb0c1106760ce8207024e0db27bac0b51ee92af60e78abcac730054b1c568788164392ae3d5b31ebd508e2038456a7e7085ca11447588ea4fcca01429385220a4c00795c6957b42640e28abcaabf557c7b656858dba0e4a944d4a116b5494e9448237001a004492983daa51315ac2b7928907b543360068015219a08dab41c21f03c115ee01d857a9eeb3dd400e5681820603ec1035489871e0b5c9634abd8ad657a255dcabb157a0fc4a44529b8a6e4a6aa25c04b289559fe531810a84a708bc118800d04a53d0601e8f40aca302f453192d497c7141c78f4a3781da28da55dcbe317da0fac55d4f13aca23c4ab3ec4b318f959ee63e84b71dfd49260ff8203249159e69478f1eacef005c7c256758af20a5ab39c01b1f85421e1389087069d59c62948533151959be10b8846acdb349c78f566b9fca10f2b34c4c123ed599e28d924ca10f421c18c566586320d3ab2ad6551f85598e9818394980b12b425b8c04974b2e845d584ab174959862a4843cacbf12dc25a8eb2acbb09c41544acf959e320c56a83e519152b3eb2e83f107c62b3ab2ecacd07d631e2b2dc6c5072959660cf8522acaf15e4170540fa81e4d8aab6d56d1d6d137e21584deacab15b4950565388561392b28c4b7096a3af280bc63b202d5876802961cac87025c1545639803205e2b07c13f030554ce2f4964490cb22f4a1e8864a9830a5c79c836186c2081a9e5d3cb22a926364c688e311e5397eb078e5e9caf58e472b8b4907c22d1a72bc3e907de395a76ec5a90bf13a5e20585069cd3349cad04d0fac862d423b1c2fd0ec5342e57b8d0f07de342a69dd3970a0d15de1ec92df09e615dc1034d2f8cea45940504d2daa66530473a83e31cd124e649c814a96030fc45804b7383420daa5b3cd2d1a752bf676e8e9716ce0f8c5b94afb95f659446978afcaca30f8c1f28b02ac77520ca6255a1ab4258ec72b4f5d9eba0eb2b27d2e725c559362bc82dcac9715b42bc95dc97bb592c5ee409181220302b25c0eb01ca2d32b24d22d03cd591e2cc926884a715ac12956458db21822b21c17b18dd59061038f371a3958fe27f90e4a1db080c0ff81e2a16f034c05c819923ea44ec85b804f1e7229d2029c09300a643b240bcd270559014e0498817039a014c7ca563d82f2081ab1dce6d07e22d22b1bc5ab2c6d58e67348b4d07ca396ab1bc6d90b9d58d627983d8ac67088c0864bdb97b658c655c83f117c158be026889eac5b048c00e543f88ea50fc2c993f2ac571ab43598d7e9fbb3f748dc5419843e06640f053ada00a506419893aca83350644f0541ba8362782b14cf3909f9589e04e8206ac4b067c2904a7388d229ca785c311122529d6093817881ef29d478580f694e7117c5394f83844e3e0ab11c2811f75588605a8674823b04743f044878ace176c243850b0819120e7a787ad29fe0024241561f8c423f12b0ec079002e4422b0dd1b92a421c0ab0cc45f08d22a62533c45f08d2299a7c1c5e10766161c31c8f830dd5585e40e90471f6558560cf84090141584e204851eac231b7c7fd552d804254b2b07cb5107ca39aa847c3e91ec91ea63d4908eac1b1a049f285331e11582e2348a3aac1311ac0a352c7a58e0d9aa5dc34525763f0ca5d4f99a6c63e647cb560781b2033c23b5605a45251bab01c21f2275124e1eb8493249906ee09f833106fa06eab00cff10bd210e2affc28d055557f62c694ceabf70d7440e42d185ce0b42afcc6392b793dbe01381b11edd57de26a919e86c70d8c10355f5a72e1272969c2ed25a5327e0178f5898fb327cafa8ca3096231f2afac4a5094e321a64fcc9f196157ce9be91b10692102a7afc47108ae3e7c9f64713a74e3d7c51b40cb8196183c38955f1844206641c281deabdf) (ReplayFast.packedGroup 6 0x384aaccc1651d9d078eacc81e2ad2b23041928948a3a3474441e568f828e2832727ce4f1caa1ac472646b58d6a155aae3d07111dd47468e88878a8cb35fc6be86ad1af132fe65f825f161505d60ba9464a0872f0c1f88ab48ecf1b8c97687669a1723ac47d832311d121b6460915311ed17d62fa87f68ecf1d9c436862f2d2a29342d884752d1e141c9cb972f110a20f48218875042e21c433d8805053a4c64685887b0bd2571ab4ad69510d9410e23a910529f621ec821486dae621d9e1429717197a11d428393970ecd2156436885510dd51f633d9258a8cb0374a32485b90b651f442e57318c665cc2b99c83d110a4fec43a5731ae6216c423a8a4d110a20f421f852724b219e433d887f272e21d23b3c76708d621a2b98d6992d3d5cbe6ad8b0907de35827c1c5a51f055c9e0a38878a8ff00a48f5545f8bc647aa451c46b11451d9eaad8766a7d308149f4509d89562d3a53ad09d03cd0d8e53a8362988b0bac17a8c449a7f053c0e192ad0039242e2488f3491b7086c1088838863f236c18f890a8beb1fa42fa4d23850a5c5a580cd3f1602348a46dc8db12154b362e08a28a1eb349c87a52b3824e0b7261dc3dd29ca4b3246ecd6511ba30ea526ca4d28fe358287ad39725660c5a331d45f0cc62e341f68b608cc70fcc1f78eb48cbb00940158ac885c3049c170455f8cc6157c32e49bd8a7a43d2472c64d0e6d236e4de88e50646236a4dec33913795c5eb8b9726a48311a49205717a0525c5ab93d35f2e4d13de7b68f3109ed55ae239950ea1031844840535fa6be55ac47d833711d15cb659f86ad16855cae2c894ceae53034c9f65727803608c2095c12b06d55c5e0ae86a0a6d3049c16f5361ae2e4da49b0557185ba3e4cab84dfda2d23e4ca8a431faad60cdc18f4a7d86ee0e0c53e49978a6a14cc4cb4391a2d20e426facdf51bd60f8c6fe5725828e282276ac5791da9583e548852b15154ade9bd837d130d2fae30792b686bf0c341af820687032874501838112a12e86b078beb03662e82b07c1b5035e32020eac2012c1d072e0ea81cb040d14960cf8524ae4711d480281c0ae431874620571f83a60724103500fa916278a4dac56b201d242e4f1890b13c626d419688d8ae3b30c46bf82ed1a893ac661b82f51b613aae268867098fb3aac63e84b51d611d6e3ad82c492170d0448551c7a38e23a2870c08921c24aaab8dc61f1d6d5c6661984a518715c5e4eb88e90676267a48dcc3f1b9a0bb46a941278256049c10347d58faa373218fc31f123526f6ab5832113795c566178d6d05da350ab7cd25d19f14da619a832f11dd0e4679a8390a6bf26bc9af88d696e34da45b896f8ae2716ac802571181aa58ca496c2f51b99146e81e81c088bf11a422f892c8937146c24d56fbadf600ac0148b9aae1f178c7ee570d8d2e3f029b0d36111ad322e1f08c8aa027060c10b9012ae1756a491553eba7d636a2485c32b12155c16b82887c96e34da45b884b31e2139ce7398bfb035e3252603cc07035e32928dfc4b7237d5c268718fe52b1158062b9856d2c010a66926944d05311f1e35981b50f8d586e014961a994f3ad465384b71e195c1e61b84b51b615c162378a18adff5bfc14c5703891a15f2958c67b02ca4ac2b80d1652c655bfea8a924caccf10e4b33843e9df7129477d56fd9af635bc1f18d709a9b45dc32f86391a993c166e18d89096236f276ac56f0c113ace7828eb307c63b521ddc3bb086d5bee5db802718655be676184b51d7549e60149278adef11ccad4563d894658f2b7ad191015e022467f5613928e27941bd89d4ac1f07f40ef44938aea124aaf6c20b2bd93d461798f50a37f0bb48df519b895e466aad8c52d2b610f0e23883c29ec70cfc7b155c185d65702abbc3832aed4cee10b933aabff0ce4b0747c9896e1f2292ec02924b942fe2bc90be9043084441041a38346584a06bc0d72bfd3bb60b88eeca8bb0d742b7856d28ba0a5aa81c0152a05022e114808a9fc7194c7f1557988d255e2471c4a311c544361bc910ca34b13048d256f3857a051ab6bca03134e0af443e56c3adae282a4d0d6c3134131fe7598eb9096a31fa7d9d2291f6558062bc96008f5711ac3d54e799cf2396c25b8c6aade310e4206853d087d59f679b83149e3700ec78d4eb1895259f475854318a0e50c428456ef8a0e520c8a556ed8a4a13142914a8786722a1a499c333066224ca76dce1f167a0f947154b959db60f945ca56eba42e428c37552079c2635641338b3099af01042d29206997b335c65e55a7891a4e0a53dcd6907da356a163c29d058d125e16c849705b526264b1906913112966ad38a5886e30dc453d567b9e7213e277fc0770cea3ce409484fc9d573bfcb3d8eab18f95ba61ed8f1e80b33ce42778058adcf1ad42ac52eda62a4bb2b72c1bb133d500e81a9402adc7184c51056e1820a03f410356d5a1920a12b65d40d2d955b3e4f296d513ad5036b67940d14195b7e47788fd277e2302b6ec0b30172007285cc9e3217223a2b6dc5070a12130c8a556d1ada223bab01c3952c060e3ab6cc3951ab15b5e4ab838114595b561c08946ada74e5c50256d191fa0e0446056cf86fe0df44ac4e7196a239fc1f98e70a3b347647c4543fa87e23bab66ce711cd72d441f48e6aad97275c4f293bf128d4ea69d48316ad9345a424e937ea69f))))) (q (q (q (ReplayFast.packedGroup 6 0x1e865808b7715d62e345c7829d0f412d8675a8b0116c23adc66b8cde881314f4204843ca59b4b3496c5337822e4822966d33725993c064eb899f057e2782647c9f306ee2532422cc111e023b044228f148ddf1bbc7e780290f261c2c90b80ad035e323a377cc831d5a1bbc7614cb39d1232cc17a8f14af2f2ea417a8c12af2b2aec567802715f62aecb878afc97435df45d08946af272aec7ee8afaad0b11a44f05657ad0a0e329e7c35d2cae4f3abc8d1691fca1472a28c47528a15e3e36c839482574acc9f6812aacdf0874b374d519b2233ec6a395c11b1d340e6bc8dc91b8e3544ae08d02af1b09846e65475915614ac45849ab935614ac4d853f7a8ea4fda73bca07056e272a64ccbff193206bc73b4cf395ea2c2c58f95c1160d2bb6679826704ba2bb28ffced523fd59ee47c812d13d9123e00c848f2cf55e2e1229104af1343bc4425445a88a23aa877d0ef145159be10d966eaf0f12c42528dbaabd707140a949f793d6286c50e89db05ee27da9f9c8810a56221a75cd3351405331e1308cc6975b2ad41308bac9d1b0ebc1d88e8c9d0f14f487e4de1806a05625fdcb5504b6336a5e0cc711bc23a1a4b4c96913c52b065fd8ac1178136d66da84ab1b91397672e8eb89d9b3b345bf83eb1de1335e12d8cd6a09f0ce49f9490b816e413a2a0c541121515de026857684770bb411d4059801a016285bc0b3216d34be03b8d2e99af187c66b4f3f8b523cfa883c1fb2bd5265e17691069317265c4c557858c16183439b577b91e628644a88a1b13b606044f54aa593ca266ebbd88fc8abf1f8c2af4995954a266c2958994a63b283498e8a2aa2df45bc1d6578391b6155abc0c9d1110e0aec5154f3d8402081479e41b5979e06d40d98b9c94ab021c8c88a5505115dfea6b8ed500250abe98b8205055d5df64f28537128d5dee516936d13e15de60a8814f00392a9629b852d154904ae16e812b05b557b64f189e511d2251c4ed89d327ca57b2739c94505762552624cc491ce54c9e99389e0979f313c70881b1179d2b0607680eb15815dde4a689550cd2215abbac14711dd5dce15492f091b7085c46d576d9296275a7ccc8e91f32275abb5c245272d5da6bb589e294c3051c5308a30970f5db4bb44b5f96be2e1a6e8cb45166612ac59d4c47988e3742bb8cd591ada0bac6a1576f9c92383c17a8c5aaedb5db462182ef1afd5db617882f318615dae51f833f11fd25a64b4833f11895da66ac8d6d05ea30babb3c12705b1065e0cb80a0a3670b0c8d9570784c23052ad2d7071b554dbe7cf937d08a94a4e9b781e089db19e40b3929309d9312662495a497832c640738bc0aecb36d461e84af1b91483e6d88dab094e369a141c28314c5482e008920b0aea483aa53c4c3294d5d8e6cf83e31b995d860e781c51eb5322e1f68c8aaa4b086c1ac54e588d211ac44d5423803a50cca1154d5aa4a077a51acd9f146a2c7a5eec69f17b9410e8218bb692e30eac37248d58b7a51f2464c8d506f223249b68970a8c35d3c8d84ec79d363b8c1f18ec6964f0f8c593497589ba25d425040dba9ca036c06f83d8a2af53546e24cf39726096c67950098b7a455a69fc1cd1a7d2f7613f85d6976b2f745da4c49836606d45d14975a8c2139246ac8d526da25d253ec1b1036a31ca432cc491d0632ac1748e04854f4024153485190ca21424bdca7d13360de44bd4af384ba099c579575f8422156abaed74f26f9377e9bb8c4998920bd41768dde989331241758c6e9897312c1758cb0893312644094de185da3782badc81d09c52fee6d58bfb01ca2dfa5d2cad101ca2e92bacc4e509ba5d5e0928fd6a1ab128c0ab90d4aeab361c6c884a71b155366a6984a929b129669738a5925c529868408a60945f037412a481b83a2206a4aed0e51eda46c24adc95d057228cc47f8a2f1ffe256aba9cc6518e60fc45655751a66a297aba7d0e31a4e0aa2ba6c03b21a15d2e1f88b12ab7756ec2824eb19d6235d2b54c20303fe077a52cc14f02a25aa24bed0090555259e8c781591e6e048c18c437194b2259c4be837094b325f452c896692e7234c9db8972a8670364a19574989de141aba3c3d10b5d07460e881c7040d58169e991a31ed9463e007918e9e7b028479c4efda156445a77dcf3706312e865588ef917420fc46568c0f835e303a77ccb531cc20fc47424e5d9cba3bea754cea91df13bee75684a71d853ae67888ebb09563bf25afcf3d16be129c5b44ea99d7212c47544eb99df63ae2aa8d22928de0d9aa6dd55118e151062df862aa36b104ca2051a3a8de48a440e4ffd84364232754c4a71d5129aeb0291a294b725b4535837b14b528fe5188a3f06722402685cd0b06420ce44f74e9993c6274c9fd88e89943536c7fe8ca10956320a5bacb75236a3a641f58ec2980b153c0f04bf196960fc47374ba5974a2f9e6028be717e15d164e2906914015d0e458853710b934662f185e11a315cfe07294ee988f5cfc17982e7188d5cfeb9f8c76ae83005c8c1573f85ca3792b9ec4532bd15cee66094791b015ce61f28ab4ae6f00ac0128aca97bb2f7407580ed15712ed65da8d7501ce2c2a65fccbf04c609645705359a6b21572991c011264556769f683609efb1a0c2c1919a9c5b3df45e94e199c3238b4ace573589621ab42fa573187e2317a3b3c6df0ecd5cbe7058b3107e2) (ReplayFast.packedGroup 6 0x3ec081890f09ca138c094931f0dc203ec05a8058921f113422e80b3258a4c7c37083450a1228f49628475154a3fbc9bb838527ca5dea3d0c4751bbd0c36059844d07564e2a059c44d1f8615bc2b692c5006e09c43d09005250a0c3427284e30166434c1d580bd016a470c09786d922ca016600e80590a0d211623a845e81671a74059430d889a4b1418688450cc50c362268fc30ada09c480292850ade00dc36c80b387560d3c05982012d7502ceb40830d1e6e02cc8e148458db214223d0c549089a4b1436397970cc51b1e215844d82161134212844d0b321b1c3d08a590216117423a890f0c1249a423984290bb61394271869d108a1b941a28237003e03845d08aa52b422bec55d83791fb9243e22686c7183613942718599021609c42398601108a1b642d797030a0d2116277900a8ebb1ac4b158dce8ddf371c3578dc8889b4a3c22644e19d023a0c73f861f0d5a2662226c44d147a1e84270822303d20d1437086c70946113408584730636141c3778acd09c51bbeb59933125ce149c9c7925312e23544672864c8bcb34a461944e18d8e1e8422694d114b2337cb59444d821611cc3d086c729a2296422e8271063603845b0839f04461b841a281e9089a1394271843d0a0e2da42778ba1154a56841bc9794889b041c067810b08e6534497382570a4e104422684e11f260da4148875c889b149c08380c314b2128c085845d26624b9c07084bd271e0f1caf485a1089a0b34098897122ca2a9400f864d12fe0de42f2444d81c22c1422688450dde278c462947d12c921162a984750f9e1f2c3b687a5131216f44b9444d88ea08442aa87cf0f961db43d2844d0706278c42293b714a62fac527484591fe41a4487444d8f961e943e7876d08ea038454c844d0dde21144f193b714ad11362de8619089a2a6a54cca4920d22a625b0c10b08e61e8436394d116c21394271843d14b2128c138831b16d2337c5bd4b6984e240145b44b7b81c2345cba98ba12dbe58c409c96b924ba5ada5b4d24d2dfe4e741a48f9296c31b1c3d094d114b244b408584110f421b1ca688a59094609c407084bd19be25fa582c0e112ff2f6cb5c8c971d8625fc7338e6319b2396430f8f8292ff5cdc8708bf092f711d49d748c9ac2625ec1c188c891ab06bc5f747a182164b9c3d084292d0625fa3d0c6c725ce1e842a596828f434a3c3d04307853a011418348138b0e16046e647a1875630923aec0e116c219343d083f1269117960708aa50c9a1794a9883c10f261c2c3ae82cb10260fc430f94b11609204e5e580ab2372022469a45e596f6204c2f28b688c9b11d44f189e113a6235447445e585da193468385e51bd14b8e58683eb1b0130963638c252aca0e52612cc2507292b3627790209027204c5664c258d8e4cc4138838d06a6152436c84e3069e0c641ae850709de0384bca4c1b8a921b1a409cc2518363212363c6c70216467c22e88130dba57c437083450a123fbe4fb8aa527ca4dda409d79725ce1b1cb4192e306de4cc410f92a72972042c8cf845d0636153c1c78fbf1d72204c78f946f29d256741b64a0fa87e0ae4473813b12891b1e8cf933125ce11d4bcb8a0f0b3208dc00686c704461b7495394d72dd11b1e8cf86c72f2e3fbc36c912c9fdf467c5078599046e003c363979704e23fba896ccdf1d3d3fbe7f790d5a00a44b27f7d2e706d64ddc74f8fef2eda195ca6e4a0f8d8e5e5c8cf933125ce283c11186e1068a07a436e810721aa4fb4b258970a1ab042c22e92e706d62a94af689f70cb319649bb4a0f8d8e5e5c8cf827108ea283c36c90d4a6f30dc474f4a0f8d8e5e5c8cf827108ea283c86accdf21aa5acc6efca031432401415c89c8941f4014367834f0216467c22e933125ce0c6c23a84730a863a7c6ef8293219a0da4a3784f910260f6450794929bbf0dac9bc8ddf2ed94de6b02963d28391b1e3638f078dc25e3a363c6c712ff0eacb2d46c7af2e09c41d5836f0216467c22e933125ce0c6c23a834f0d8e0c64802897f26ee1274a3791150a46113c51e8475141e5c6cb2f940a8d8f11d4363497f86de148463e975126f228f4783943b2af625fabcbc69d0a115c6e23a88f914524f8c50451878d26461ab83c2711f8d2da65b48ec4aa6f0d74bb3497186d254da0a6cb8302991b1e36389708ec30bf43b056cf987e5c1c563500387b2400c1eb4cb38bc63ada377ccb30dde5e5aa9acc1d19da12b4671451b88ea146a95bd5350815283ea0d8a0f283a4adc5015421a8422552a0eceb914064cde4a8837d13b5454e4ef9153128d4ba69f292e913c94b6629a853312b14ade199935314513daea0e8a18944f0b6416d8011144d1ed63da8f6aa3d3015c00e4579881a15e49324ec3aa6216042c38ec29e271a4c2eb4caf9e2632ba874d0e922d13b0666f977d1fe6275a422c8450dde304c6018bed266e2ea25cbc2ed1d152bc65cb825d15e133ce6798b1c9ccb54c45bdcb7b1d86161c7604b7b8b024ada582cb0516f647a45784d179a2e399295bc5831d893ad6b8d8eb4a3d316942f24cd7a1ca568260dcc1b19ae320a7f1cdcb172e096c67a4ce599ca0bd4694cc3f07e22b1a672cb1f07e237325b4cce51d862da466b8d289d6f161c8f44d179cc62d1c66c8cd71a2d337ea0696ce8ccf199ca684b8fa956460c51e4b77a56e299a580cfe31041)) (q (ReplayFast.packedGroup 6 0x232436c895712e214a425186a9042e28ec0a387cf0eda2024402894902ca4fe4832936b064e4edc9a080230b0618ec08a8938900b0e7c36d977723ca1252294c8050a52253436d89712eed253e19d96f2928b1b7c4ab485782ca0c8499d45298a5224fc40288c910ae085c03686db12aa53ac3e787d10e461c444a290f31292251c190907c928b25147398f808a53201446489510dc6215c0358257042e255498794eb2282423406585c10f961f441e38945129e531c3e087112b121b4c23e83fb080607cc4a985290a3120164a888c90dba11d44aa93630fae1e143e78723042e25341d3893f100a255c683897120d5341e23a8495200a09144a48d0702ca4cec4a34805929a25542de88051f2d0e9e15f833b074d345e3918167223d341eb4a86e1129933965318b16830b059c0c2480592aa253424a82c3057e215c49f900504720914402894892e30cc44a348c9919211ac23a88568c9b016c18d8971068a193467288fb1182509447e4ce5842e404c2ab81390f9e255c9b5894892e309dc802805b06365b7c4b8895b2025336646584752dbe40142ab87cf0e4645140b289c113d20ae44f64caf88ea4dec22f89871546299a64bc07514c5323e261917e989711a49a04be98986055a16dc2d905b60064b3a497188ea5a144b8428b8bc60a2a3fdc2b917d21fec8954c2588ea29ba60dcc1b0572473a4b8c9710165306e23a9528980f11d422f937b064a29ca5fdd6290a0525c623a897097e33dac4bd813b09292fae68591c68e7b169c022873c860f169c1834bdfa7e2411c1c94bdb870a37f25e5d49b11112f06328942727852e8613a82810ecd014e152805296f71acc2fd4a6babea29aa5b0c2ed25b92c16582905880ab13cc02a4b05a45a16641389197160a49a411b800f24de2e845bd8b690dba2d825d3d74b1b092c16947919704fa09fc9168631160a4c1a5d0c27116e22dee06b827121a92dc6882847696d3153c0f34b61a20a0c6c36188b318925dda582c2710db61b8c15696a919bd2a669fa8a9920ca4f5254cc9c113d21eac43a4a5b89de16ba4c6d55b259a2c6a2bdc4f30a0d13867e98fe2892f2fec133825d15c101664c680592176296c0858a9909c2147c52d821f29721bec24b83490dc2016401d92e725aa0794067857b084608dca80856b06ca57a434ec9ff2b41147e2a786ce89c3016485d8a5b0216125c02c81571532534452d86e1245e4b9c2708f7f08460da49bc44e188e6125c02c815721f23f5c77683d9024a296c9178a990dc21384207869d2eb11386973815729a211d44cc851f06d20dc473e84e129512a6e99a8a089533125c36c80591532076c37d8a5b092e1b841c7803b2b7e08dc4b9917f087a15b48c7921a95333c1c24b4a5b892e1b8402c8035017a26240a9815721f23bb4bc794d119be296c34f91832d99296eadf9306892f125c85d8058931300d405e8988931b48b402c4973a6624b9c10f948725a9125e02c8973131a088c08380d5092e2a6428495bf1e3d125e4c68973044607a408380d1019e4b9c02c913914b6125c9179500892f088c08380d515321b74085845d25ce0d141b584972b7e568254cd28328a5296e1d5897294b35ad46c74a4fa4f23f3a4ccc4d309ae10f24b9c98d00b24cc4138803b069e25cc868831892e701641a78271131a4cc49738973266248bc18c498d80b200d405e898d04463d6407d95bf046e15ac944498d817a016401a898d26aa49dc1a782710631263605e8059006a262607d81031eb125feb9285bd06ed25ce74792d5019e5de24b8d0052835256e23a8495027225ea4a5c94b174e301a4a5cc6f17be06c473e475b8bc23ada02cc27f00b11cf6919829d0eb61cf2487cf37069d238e36a9318919311a44aa4463812642920bcd26906d5015602a8178889b3e644f14377828e282a098c9d1141a0ae4515412ba8262822059c14713ad0166226919700b2113401b827101660ddc11186e1068a1b74802928f046e15b42b7928502560d9c23190d326aa043c953813122c9118e22e8463017a125e4648aa488c710ac27284e32e925682098c6630262125c283437781660164226827108c64a3ca518037046e15b494790d308ea40149429307032a506c24a836b06ee0df44f946c789ca138c277961688c70164226803704e203ec0818463251e08dc2b686c7200a4a12363d2fb0d8e5acc05e8cde8d8f15bc3638cdf13fe563c972913a8d8f11d4a0d897b2ea604e405e8495a8422532231c0b300b253420f7c94b191e5db2059c059089a09c405986e1068a07bc947830d8a12198a0f7c223200a00dc8cf82370ada15bc942812b085602f41b386dd03de52f44fb41ef88ea5decaf692d9178211d45b88c7d195e55448d1861f131a312c52d40b380b209c418690d308c61b3c0f7928f19be02ca231c30d00b2113401b8271200a4a3c11b856d250a434c1b580bd200a11d420f95a90166252c53c976d140212542318eb0816711d40598e791e32238cba9449592b64682186c059089a09c48cf86c70d9e02f466f80b325b2536a059c7a12d6501662268037258a02cc1868059092a139427196ad04461b84b45810e892b01649aa90d3061a02cc2268fc30ada4b1401b931f04463e9c087959d254e459405e9455072610d420696c9092a45a202cc30d01661134962803704e2) (ReplayFast.packedGroup 6 0x3cd46f99779003a047c18a825521c610341cc933329be27fc6ed8b5f07e239721ccc9531a0653746be962b073137ce05b8e16993b075c855493b8d9e27fcb9743119c2e02dc8cb8fc72baa25d464e8635006a323c70b81c3039a3d6c139827d03ae0764947909b21ae5de4b1683112b1e24ec537814d055253749788952927718d43678df312763c9c51549759c2e07340eb81c3213257547e3909b006a25d413e82731eb63f84350801b016e435cb168f0a92eb426c70b81d903ae4264aea928f006a39044ba86a1003645fc7548fe1126125d67e38e411c2e02dc84d919703b2075c36790990ade5754947803512ea45fc70a8ea91c0a0d144fb4e419c2e02dcaea928f006a34fc78f4e17a6463f5a70ad28f0d4209c413e834b0552384649c89ff2d6525d60eb81d9006a563c914836521a225d469f91149c1735146bf82e71ab138261a28fe12a4e48bc1a2967c9c0f00d4101910694bb0764367493baee224ec52e4d519aa20fc46a98dcb1a0a57046e642e3aee20b8c178823c9c030fc47004e05869e0d4413889669bff55547e44dfd930646cc42e4ddb9c16376c1738e669bf7135c2844df989ae467a6f9ce4f1c2e38443568e149bd300a493a4dd9896634de01591f29a6b13548c44d338b1a535c2fc4d319a8e30cc1768d909a571bac04491929a5351bc1b6436583323bf41b24d1f81b644ca686ceaf1d8a12bc64249dd84020d82090c1212bd526e62c5866091ab2354642449f833e127a107c20b041e23ba4a1c127061e589c00e411993c604644ee49419372250c4a049b9827226e267fcfbb0b2640d46694c27ac72513a32ac6392519192e325865497633a4496f8662962f4a3c4e34aff87d22c5a2afcf7105e6157c3c746958d2a2bfc0188f490d2a2bfc5d890c91a6d2ec634a8aff206a34d467f861f1a3e309c5d881011bb1309e34a8aff206a34d4613827304fa343401880a307c634ac6998d29184a4fa418b4d298dc234a42bd939a984f1a545318afe8d2b1a5469a8de919fe09fc6868d3100b611d4aea93ad184e05ec47788e90dc252ec6854de98d2a34d42c984751f76347c2e985a907ca34aa34ac6951f7637ca34ac5b11a62016c14286951ae534c66988d1f1bf209d46f44df988ea37e4a5b8d349bf334c46f9c3f11a3d37a61f88d349a6334c4695859f08ea0fac69a8de584ea5742698c5ad00ae5d7413a8d3507b611cc1f98d309bb30fb46984d578b5234262c78f9c8d2b11d46ab8d350b1e1a542e785a91a560f946844d5787e2342668f8d3309aa4c32669c5d71ff61d9a626c2f324112f3601e84d721a12cbe36585948dff1a442ca423da51e37cc11e8bcd006e432c70386ff165e0fb41f18dff234e37e237fd28f1be608f45e690cb07e2381a11ed28f1be637f46ec8029047a40d42c9815d2baa09d45978237189a334c0078d5701ca456c37f8e050e0e02ac8dc80891a1237ec2f5829506261a648028894847b4a3c6f98e07047a0fc4597423d9bd2381c9478df31bca37f46ec925f14c64324139856b0ada355c7048cd3047a34241f6935107c637fc6fc8e0525be4dc4882844f2dc23d7c7204de99c0e37f46ec86e11bd22cbc53190c904e6355c70483130c3e1b8c9c44de59bfa37646f28e73075a1b847f086dd03f607f41b483151a16584a739cde51bfa37647398d570742275c1778c4d2baa48b496b8e071c12187c50486df211229c2739cd571bca37f46ec83a113ae0bbc62695d5245a42647038e090ada187c50486db24fe27fa72cc4270c6939069788d569bfb4e045978dfd1c0e09fc7dd8df307ca37e46da8e049bfb4e045978de987e24a3c6f94ddf84fe3ec26dac59304fe16a490f4749a1f2011c0069107039a3d6a1bdc04d09fe5c2c03c40af810e1d24383879b231602bc1bd91fa9ae709f402c4d2988ea4e2268bc1d32e7a5c7a579caf325fd341e36e86db259d31164e988732b3223a25d0c69309a21afca834a878076323a51fcc452872318a499d769147e0ccc1988906926323cc4988933150d24c64f1833f14bd240ea139362909324c442491291205223e30894c68f2b223c4444499a77612621e7c795079d277e7c689c784fe2e824b8c4751ff601f43b34959a526079a4abc34f28b60d424aad0a32b19254ebaa97871b691f766b58bb32df2356a3d7d0df255518f687a914a873335146b98d6f1aee1ebc6bc42a18d2e433a08cc8e9042e19e40b3895313c2046423490c525c20fac92b411992a62784234895313c21a049af92ed11d20cb44e990f3137e18441ce831b02ce19e4273821726c642e486287cb0fa211e47d587dd0e221fd408c887304460eb436e89e5073256b44ea89df070a54442c183fb0f52100c4ec41198c7a18441ce82170576446c064923b1f7203d407982a10bbe3d9c2c0808700ca0464720495391d21a040b3847510e623a476789518dc64bb24a6c611138d25268598a62928f15bc2b592d0800318e400480010956560c1e04945876a579249fd10529f524e636f92f0918308e488245839182251c29489590b06255423493630fae1e143e78809227e253437089570b7a0ce4a3845838b062512464cecf03ea41ca402c2170ab6345c3e745838a521b8c4a6833f11925b2c99a45298db6255410b8529127e23242ad87d70f0a0e9c2c145298a52160e36e894c8a53))) (q (q (ReplayFast.packedGroup 6 0x591c864889901a61094156896503d24cc430384732c6e24fc69386c5160a1b644d08e1892cb10b4ac8493f84921b6469380130a12141c24684fc916f349c810464d89de036a13bd14d04ee016c18d864d0dc20d2466c41b593c6244c0da88c512ca4ce44b641b5836a2f3c5ea81af18b922662f487c7852a1cc600790c68aff1af4b2344ed88d203da22fc46926590ef69c08019a51e117481a8019077a1b8460393df14c601d43e343bd94c613b40bb939a803313b422e805b003243d488a96ef0a12298c0ca80770afe32ba00cc47500b600649bd84750e62117a00cc45d09da298c03b867d00ea15fc3e380192c760ef23e3c3db0ad6497a398d13514e63d8c2de932c8cfb46ec80a457fac425c02276c4ed08ea19f453344ed80b611d422f857f0e624dec44c84ed0f8d22660b3906e8f8f11d43988b7689db13b4533473188ea299c276847508be261c105847508be016c370857f226a1c841f38f648cfb11d422f833106724dec370913489db11d453180750afe19f437084ec8cfb11d422f8167017a087c02d937b042a416c391878122e258642a790af06de41ba276c47508be44d419c8507206a1b74b0c865309da15fe2348a9489db117427683e71e1a0654337456186de079c1c0451198ca0fb4639450f9f0a0a12262d5b327da115a1c8d1050b5a44ca17fc0272a5606bc0048144823b32ac08e8c8719e62b5c1f88cb50b260e441f28edd191905f62c98de482d3113c96f411d898a00fc681857f084a32dc2078c910bc20ecc26284271756022481a8ad70042108c6588aab02d2323402187c71132047463182750ac2307c62180e529de485c22387030e0a1ce47a786e70dfa51e4a7f91df00e60bf417f851102fa1cc20b4c4c5206a2b5c2bf8427175600842078c91084a32dc2c883910b52173c62180e529de110479f8caa823b15fc2128cb7081e32442f083b3098a109c5d58089206a2b5c010842319622aac02187c718c6226413a8c1f1886089c2d380e52dd6485c30b87030e723d3c373873728f253fc8ef81690cfa0bf428785110239226601f8fb109891f1e01f8ddf098915fe65584c50d32326c262903515ae16441c885cf0b520fa464644c5898a33cc56b44c5988632d42628bab07e6109c64d44c5996a131465b842512e9131630f858101ca0084b758c91081e25d21c8c61519e62b5c6a88cb718862d7c5d5802101ca0e4465a86350b020fc4643840f2dd632421c8cc4316be2eac6798ad701ca0e4423a89c710d20e444e38593188633cc56b825b04c6307c6318ffb0d3e32aa241c58923b10e466798ad718862d7c5d580e50042354465b84830b52467c1c88cb1082e1314af18c9129de1104a02951c8723376c64d848319e62b5c5af8bab1aa2149c21d83910afe30ac7dd95b304ea24fa1c8ccf315ae310c01f8d51196e120c5af8bab01ca18543e38d0318ee376c29386db08ea1c143ac82cb073e328c65596a31b6a318c7d883911132173419988b69947354465b86150e161fbc6514ddb99e62b5c6218b5f175603940108d51196e1854211840f1962324404485e1242e1c0c3858f4f0fde1004651c52b0ab9120e6798ad718862d7c5d580e50042354465b8c8d07d2467c64d8cab081e108c25196a3192232c4651921729de143438183c90905340e12b8fb096bf2d7c2188d032d4632aa681cb5f084e32c46218cf315ae326c0768d03192211d4651851d0a1a22025afcb5f0467164c01b89c704652d7e6798ad7196a2d7c6a88e589a07106c6438d03082a326a6a8cc431aa233cc56b82670c5a32d26a8cd51175633cc56b8433190e340c64d862f07e232d26a8ccf315ae354465a928f16bd354623a8b170c5e310c64d80eb10d134fe2198e589a070fbc1f68ad7206a32d2679ca631a7e33cc68186e1141233cc139827d18c634fc62193ad1272512c7c24cf384e609f469f8c43206a32d46798c6311f228a41968cab1a7627b269fd035196a11d47c2804d009232341f18cab190e1b7c9ee4d03988640d465a8cf38c3e432465b4c9d84ae298a5e8c27314c52d7e1f88c8692eb0fcc64d47ab938e18d23aeca0d13a21eac44346efacee576a34ec6a50a56408a1ccc20303fe07821b2cbd10362315a188c1e70b050a9e26c930c838708ac8e24055a8ca1d74377405380aa512484c856d250a014c0eb81c3254200d4884812306d101567e38e1703ae0a9c02a81cd84fa3f8202ac975006a3f1c70b81d7054e426c8cb90990ade575494786e11c123cac28484a300aa33cc6a896b280ab385c0eb8035054e3f1c704836506221b8c84d919703b21b3cbc0932700aa0de44e1941513f5015670b81d903ae07344ba8fc7054e1b8428490a9006a38240e195d5251e0e6410380552b410e6670b81d7006a5754947808f1a7e5682188c2a904e23f82153c9752136465c70b81d903ae1b3caea8fc7251e0c441cc8271054e048c0a7958f13fe5acc15489392b750a9e4ba83112136465c70b81d903ae07340e190990ad6575494782a7040e1b3c85593710d390a9e4ba83991bc23f1c1388035054e323c188909b232e385c0ec81d70d9e57549478205011e34fc85584fd1c22141a49dd2f120410e6684d928f232e575484c856f1c2e07640eb83111f8e4aec64e893b24ca070c0e6804f12ea1b3c0d3856d0ad600d464792ed0dbe) (ReplayFast.packedGroup 6 0x406426484ab1992323c2cf426984d2097c665459f998e36da288c64123ed0b7e12b82df20522c7a16fc25716363eec58684db2d9e12dc2888011006e2eb42e68b1d1f9e167c3c685670c6e18ec31c879b160e2c5416f83530dd22bd4afd8f4b2d61173612b90588b3f2c6c26d96cf0a2200dc5d6825715b63eec58684b70b0a0ebc2d282271f9e1e243c7878d022246dc39b87e30f362bd42f08b111fca08c41a98b61160e5174b5882f510cd144612b822e89b7095c96b44c9963e5e34667426199762c1c1308d5288ab09c44a38234887744ccad98454876f439477691e880670edc632803f012e00cc63a8c310a2231ccb118ddf1596313c13184c918d61884076919f08762e7c2188c7109b634d4637443b876e31942888c732c462b2c61884c918d603b40198c750c4200fc6ef8c4f04c6025c8cf843b082e31c426d84d518dd136e08e94d10d5a22ec43785cd0dc651b221dc3b718ca14446399623159600840518c31099231ac076803318ea31a421d8bd509b60472264c3b718ca14446399623159630c40198c75084e108c5cf840f233e31c4072802118d217845ea9217023a1c0c2648f4f23be31b2288cc310a22167c63545d1899204722cfc3b718ca167c2138b9e8b3f167c565803318ea16041db8c650042103c63b8c688b3f00cc63a861f0b020edc632859f081e109c2118c69173e178437580890fce3d3c200958524a231ba288c511076e319404b83e72a1a319a288c3f315950ede1db8acb0a2231cc1f18c670062013404b80788a2333641dbc3bf012e016c1f283f107de319c6378c7318d616a49b88db50b26313c1db8767062e173c61886e116e22f2a1dbc63302f90dee258811c858f09d42e84097986200cc63a928f18ca162404b8c6b01c20dec56590350202298c1398c73173e095c8028c190c3e00a416396eb184656cc634437ba51e319423a83f118e6164c1f28c671dba31ba04bcc311a3a11d40198c750c42025c63983f3159631bc8be95e3023a00cc63a8c710d9e4b6a04bc47508ba5a8420d95a908bd00ce0198097085231aa04bc09718ca35446f08097885e00ce04b874d1862025c2198b9f006631ccb118acb01ca1174085862d1be500ce63780970a22376c8138419084a01340198597076e45f4928837b023a5a4cac2827d189e1a0c5124ddb95960fcc3a6c42518d51446633842507ce31aa04bc74d0a22025c635451198ca0fbc28883e115962c5c8138c66812f1d343028c6518e218bc238842d082631cc5cf81e718d216141f1914d25b24aac633850b208e1e246938f4f012e46b46114d1d9a3a31923a6cc311bb63794635874d08422e7c0758df388d2220a3a6cddb1bca31ac4598441186231a421b8f9f225e308c04687a30e9a1d7c14e8c1926de09d42884de59bb63194638842d082611dc5cf81e718d2110404485831bca14b41fe4de598d2022461887a31e9e1c2c3c4952d24e22b2c930811c9bb7319463880e1036a308c6ed842d08262e7c0f38c69005246e4381870b1e9e1e4c8d692710a16047435e914c9bb731946358ddb1bc340d42884ddb98d635461f78aca9a3b0fbc2888cd9a06a2b2a657c33926e90f7e56b902523dd03ee07c924701f601647e340fba48e00dc8b280d101f2035406980fb03fe080c86592c51f8632bc2b58d1d19b2102c1ef8b5a9a07426c069803722ca048c0688205213232bc679c56b10290b8e1718e0a99b30b5405e9656996f36b46b08db1237a30da65ac2752d3d32c658e8dcb1b9e36e47be8c40995f03e47e38cad9f86164c655cd73050923660a088d8995302242f090f0994745ec2b78fec993705ec0d8800299230ecc044925a991b103c22d4c878cf61a1a4aac58912aa3e222fdd54f0e963d3438487910fce56341e085390bf52f1625b8f508f2b04540a147798c823fb23bbc4ef23a91dd6067867514c51aae5e280e71b5d198665487951b810d6e7a191588543134415042898bb60a2211dc0e501da2ffa0fcc4b700560ebc31d81150cc23f3c9048d370d561e243c7820b035204443f192d316c245dc0b2835b0cf61ddc3bc87750eda07e43f083090106177411d4c778c3e0394b754c0f981e06cc0d88be0981f303c74247b5822e1ed2631c43f087a11c49264abf96a206bc55f4c4398fe597c2598f0890cf1abc2c38866985719842b38eb6983f16246f44bf188ea2fc260acdcd0c76354a603cba9195a29f42c146618b0e19848068fce86ab1abc2c385e323f61f9c7a681110c760d525eac5870bc2485c38596eb0fde18844058c6b084631c25cccad5165a2d845cc426d80e209b25e7d5a116ea0bd4567411f9fae48bc08f83149757097c60a4b778b0e5baa5afc21f216d2b5e25995ca83870ed40e149dd84062772000c58b00012aae2c486ea874f08541d3448f8022123a54ac3b31d1906d623a81b494e719b4b324a6784ea05724e3c21f2161261e00a96148a2b1a94295851492eb07fc83c943292db11740ca493f88065bda3e3d0b325cd15fe9e880e526950d36a278294836b43242f49729036a0d344b281fd0d8a580a1a6c22312c906d6b2386dd2c8e22642f497290f8e24fc2bf834d12ca087c36c8913200a08e48cb90c70076042c214976f03690d3602c834c8f8f591c36e86070bd21f1c49f82ad048a54cc1a8971692cb562c083493fab22)) (q (ReplayFast.packedGroup 6 0x186e1e1887a89930cb499790011e5e0dbc3e788771e3a1db4264439b88ba19ec41e832d042e0e6c36e8887244a21f437188831166186c4de95ad11012b661968879277e221c4cbc6db1183220c97888b311824f2a313c4751e024794a0d41b98372189a1adcbfd0c3e2ffa119d247232e3afc11986db1f8e18d475d847500a6320436f91bd1c424e045b18ebd0dc609c4670858700a6320420a8e9b0bc20d6c73082f5249d0d6e1d985a5071e0d4c4cb8ded06ba0d6c69241c98392345a569c88700da23f23bbc4c10eed2b16b4394609587163ca704a398d1a53ca50ec4c1240527ae693914a936704940aa47a1a4263d145554695810e022434a45fd8a96151495b8502860b17f418243a7a6c609be03682130f9e1f4439187112205035e3628b68807311d44d9803901ae28644d388f3074e0cec3c0874300e209ba06bca19057e269a01cc9b3073e11d44e480d700721e8450c824513d6287411c88f326721b6450d4a1d807228745694279938e4b5201ccac3147211d401c9005049209e48cf94b484f3163c2e786931ac900e68028279261a52a451e8d270b3611cc01c810a95872b0c069923505592b0e51c9179206a034c53d94c91ac211cc40b4a39a4c6491ca5c93fd148d035e4e489b301ae2b1451c8ad31586042c56c9105077a35cc6b04ad984e6042a569c39f08ea1e8450c824508d2291c99a4a399366272451c839f1196035c23a8ad3195a091450c8a4714652b4e56989c8958b035c22e933515874794523c9eb064a23ca522c1b50826065a521c21f21660404a6a4a3981a62b4c98140d7a00a0e7ca6e933701ae28e450eca1d06fe276a51cc21f01a62d7c8fa92d5024e19d2519c3a30f061f4cb0549b395b211d452189b30bae2b6423a8a431366164c1639035158a29145198a0311e609fca5d96991472042c22e936c94872b1456c8a4508ea16f452149b394061b744d98ac5146623cc56c8a45067219bc5238d73158526ce56289b315bb09440734ad98dc2280a562ca030446034c56586e115892b2eaa4802f006a041a562ca03158a2b2c56aca6315a709cc8024acb81a6088c08380bd26212b1636e866f264a0472561c6531ca52ace10b84da8953175c07344a7aeca12a461c84a702392a7e15592f0944b039440844b5941623bc5048a6913d112a6bb284a9096a36ea4c5c11d0d0630fa4a3c2c308de41c245dc98b0a5a14d429b8a9e86f712cc1bd486791f616f447c481989aa422a3a7d2a12cd51d3653190208d670814a34465b842642122e6d0070b05167e201958884c70af415f888708ea28aa12cc25917562b1a12cc26304b22b12270d69d14c5136ea4a85bd08d2238a264c2cd276d125e693817d16b50bfe29b8f9a85a713fc95b41b782720df48178aa3266a07c402d845d103206da159c5bd120509a60b3902e84cf004416a967c84cb04541728dd884c3100c22d425d8822116a121c4bd28dd052e17d8f9281cf095c531825701ce09a4130802904ca099c0a5825d04864164270861f1f9e489c3c4945f15ca044456c92d7205208c47f28ac515e651741a98b6115b9090e073814b04ba09a42c2826704ca09840148257092e1734270861f1f9e489c3c9878f0f1a2b9438587e30f36196c2ae8af30d6640645768ac52ace1044573414b84ce0994130826901ce095c169814b20b22bc20a5c49715de00a405182571f9e1e243c987390e3e1c2c17f8af3203245cc56a8ad3002254ac056800500120acc160814b28fe0ba42b18b2d04860bec79242ff9f9e1e343cd878f0fc61e4c38587890e7200a412b886705be3e1c7a582eb15aa0b0415a8563165a3ed4055856f000a3cac17d824285a7039c1338aef04ca0984134825720b213847e787891e9a0444aa78b0325ae40a4118822f0ada517400792231731099e073825704ce40a4579426781ce099c12d826904c2099407284db183a095c169849705be416467a42df85ea1abc61542d38052416467a8fcf0f121e4c088870b2372485c65c8ce91fca0d4c1ae8b6119a1099613480e704ae0994131826704b632f41698c1d0076406457984ab19e2323c67642d3877e04cc25b953515e61444678426584d2039c1328aef04b232f41698ad5096e12b45798b8d0a222e22169c2570076406457984ab171a323c5c4426584d2039c12b826504ba32f41698ac50076406457984ab15d6323c57442d3896e12b45798aeb0a222ba2134c0e704ae09a4133825b1f76338a134c0e704ae09a412e8fbb15c509a612b8fbb16c90986130825704d23f1c561426984c2039c12b825d1f8e2aca130c0e704ae3f1c7ea40e784ae167c0738fc71785039e2cf825701ce41646e540e784c25ac416f859f1996010412b8fbb1fa209a401285891f9e1e243c9878f0f1a1ce438f870b0fc61e6c05782d32d9e00ec7da90190ade132435788671e96157417585630bba354c795812305f6090c17f80e70e9d0bfe3858f9101590b4e17f81af2bad09862cf82df04ae3eec7e8826920b2372c7e78789022209843a68d0484c3095c117800f046215b496b96cf2052167ca2e829704c2305448d835305a51d367e787930e16009403791b88cb71abc7a5855d0ace16fc32d459f85be095c7dd83f11fa11446320966884d3128c16f8269197a1d34b6784b7095a132466485110b3d1d3616f82570076) (q (ReplayFast.packedGroup 6 0x26949b085c31781086613189b1056226bc4348219157a4f0a131c391067a098c15893e1136d0ac63278583057a28344778879056211742bf89b6857b160c4d082b108ba0af417f8886857b0af4aba464f93425b5c158845d2ab6193c4d2886911ae4cd485391d706de04cc05194288c9f556c0d389a1056211741c885c304c6203c43c88ef144e156c83d90a712061f3c0b0864f0ca61e5c69b93da901f170c15e883d101e26da131c26314190e4644282bd14150ac615892cf1496416431a8391159642d21c8c39110f52b2e36f92ce94974b3c36f8a4a957b1f5c3c28787136d29d67dd8cd2949701f4aad89a106a22ce212dc25702ba095c525425984b22b2412d8c1694bb3eec3b34a4b84a6039a522c4ef0d321402247c4771a4e123a513c219042623ba4efc4b71b1925c66e786831b95254636f895083934dc40e4431d863a23aa4abc20b06724f224a0cb170c69243e24e93971f25237e0da903c91b3298c58d415b807653dc067815a91930f9461a48bf817a25ca45cc157043e2b2a430d0711411099e2788502817f02fc05b826690b3250445f88d911bd1f2602984e28ebb2c5cb4f474f8c8653da133c26700390f5605f80b707a9123e985876687ab0f54247801c8a1f011c22d4409962e11d4204850e8d972b4c3ae466d8d8219b2364c8850993132443a46abaa26141a11dc23b0d55198690e870323550e8e18d966f0745164643085370a5a22e22bcc47527e5153e29588808a9b08941034153805e4464bb081528a8f13f422986b2856f0adc5254035806a092c0bb840b28aa58b228fc40f1c3d0a0e1408282896b00b4b444283a2fa0a0c2c7869312e11286349955517410f7e4ef91868713162ca594365a366216214bc2c108de01ac1a088c8845b26bc9af8359135107961b28e3683af06c461b40d79e7653aa067c0cf01ae1b24365909b2b0d05be26d8a0a81af153c06792470d8229d2067c54f03ae0a5c06b80cf0dba1aa40d3816f03ca1b3c36c928f07121b6c51392f11226356c6b68c2f0f92350a0f2c6c503ae561a0b7c1d702de465c36281e682df075c14b80d7019e1b7435481a70d9e1b6494783890db60a4c97894bd03ca3f0c865856f02de356c67c8d671ada30bc6b58d690bc600ac3e497351a86187440e8d611ac6105431c83df1abd05be01b822d08160c54b3e893102de02542718547094108b640e854d12610796a5e81a7255e1f74498975b0629075e14b80cf0dba1b6c91686cf03ae4a3c84c859325e211dc55e8d9a83af48b436781cf038a0e240eb829701ae07949479099045a0a4c21f843d0ad6242c22891312c82435c95d4409809a0a1214bc4090db60a5a204c0d72112079214bc0d70a9e079406786dd052e0dbc1c486d91226102428f952f0af211dc4598d612e662a6c16184b48af3438c882874f0b2258da28fc36f0a3e43fc87197091fca4a3c88290e5087a09240e492b9017e3ce228fc477116638ec71c8d610c3e2a6a204c6c5052d004e2cc8012852f153c36780d7019e1b7436c8913052e10b4b244297852e4ccc06e8dd320c2383214bcd6129ca48b45c340dd88d637ca06bc6db251e0794138827f04fa1b7406b854f0a3e0e2406e8435087e3f9415495d32945037606b851f0712153c0f282710db2037436e8297255e1024947834f063220742a685088813033c36e80d70a9e0794138851f07124a3c21e8fe505524bc406e95650cc234046e18d89177e49f46de429781ae147c1c481e504fe4a3c138827d0db2033c36e80372caa3f0c9ae82a90ad6574c14b80b7121d035e06e919701ad0a5e68b902081bb1b6406e922d0a3e0e242a781d70dba56fc1a7803b21323d4c702856f09ba49949e98efb081248c206ec6d91bf648b42a786dd0db20d3c28f81c5039e0e240eb80cf087a0a5c522800d002a4ab40278957191e3bec06e901b0af12916067922d0a9e075c21f843d0dba1b6436d803b1c0a5de4203847688cb113c8104297aec244620f2c1e5019e341a0f2c1e50712033c36e8a45045e08c40ae800f0ada0a5c52e8879134a039c12890e3140211944774a5d846215b4117800f052e297443493612c112b961f88b0694bb057419780e704a21b6c87188b3028d291606786dd10e611ac9b080b2918311bca2041e5a0b2147a067c0bd019d0566a6c971929a5033e947854f043e033c79081e512924b52067d42f019d0436a07897a819f033c1c4836f021a117436e86c5087a0fec7f2903d12f6085c36c855b25da1f2c99a88c0819f29740ac92d501a603440678f2107124cc401d92d72baa3f7c84c8f1b19e632aa0acca6300ea087c857807714ba043407e913102b2128c0e28389206a1b740d390d7270211cc522843d157a3f9436c87dd1226529ca494a5d8a9e5a0c4a492e6821b087c05e92cb180a153c10f80bd021a033cb3f810b00ee4b2c7ad928f01aa5de48bf901b29cd075e0eb8a5c95c7042c08680d507792b6605e942f077a042a4cbcc7f18860dec65248c18f4a5262264c83d042e132446087cf132e28ee36e8886932f155c29382fb104214ac2c1888110e62f6c17b88769183085c46044c990f21324443821711821e043e78f97132e28ea460d36b10e5132633d920510e50e6e43a867b107a0cb434082172e660e6c43c88c115b2160c36d8887244a21f4264852b1102) (ReplayFast.packedGroup 6 0x87cada430b804e008c55c43058baa2c5c2e742bf8e7204448f69120857b1044b3342b187de387a134d311006508b6a918f88830f009c0d8866082d308b41588c5702d2108c6284169845a05a463082b10852315a0b4c22d0562315c0b4842b173905a62f782b118ae061c13482bd02d22b2215ec1872e6109a60c38c5f07e22b2481383e318a5061e1588c570c6640d45648029077e08b41588c5707ca314c62d85a90822342462a81871f9e1e243c98f4f0e16484c220848f01c2485a12cc7550dad08b661782bf173a31741588c57045a0964630840f18aa02242f082692c46467c564952d0e061c2c7a787ef23be202c2e88c5884d30ac41348c5684d7008463b4259860a08b61588c5718a209ac8648ac907e2317c317817d057e2e7413590c9159231441588c5708263154044952d0e0a1bf438187391e9a03941f88c5f0e0e00a41d78c1704b2089c020822d0dda01cc6108161036a0af2135cc51057e10f41858c5f04d62b242c98c510562315c1f28c5318b616a4aab87670bf109ae135830b857e2e741588c570b620fc4564816914c50c16158842518ad0afe1588c57085a316c15f8c5118ba31841588c57082a3154182830b0bc231442c48f5716f61ab4627821902390c2e3f68791206a2b2432e87f707ca0dec15a8c52860b0ac462b8c5f07e22b2408083e32c5e314a15fc2b1084e315a158c2b1251e314215ecc4b05790ac615883ef15910af615e860511050af6b238b1700e10ad62d481b885630fb4135d03518bd05a61348c510052318462f8273006230bc30f83e318b6314c026826b0822113c0b48c5d07b215cc52d84e709e65af462c96e1094a3ddc7e791eb003a1e242b38113252d09ae1348c5118be31840148c2f0c3e09cc1f18c53009a316c2c08c550f42489cb7584410946038423b92df07b21b6c36f8a5b0cd63872134cc5f18c2103c2118c5518ba17848cf8c2f1c7e1f9c7a791df18b212fc62d422da4660a749cc42198d2606e436089b48373342458b9036830f128c5228e1c82bb055c08e407180e21b840dc8071043209a40dc818702ba21a4a7587cf101218548fc846f04364444354865326be08b4a12868b0b064b0c35a853313564ad44d342698372061c30a815d23f221a4237821b222201c436886dd13624d7c8a442198dba26c20dcc15d030e0b04439883d030e05741608071147605740c3861522220cdc2df865301ba240a0aec18700e21b740ae935b03720ad44e789d10b7e0d044df89bb0ca6160c48181c188ba2b620dcc07103721b744d889af030e05749ad8a6304460eb41b7935f133e50f48878583117e269a0dcca6300e254f40e0831b04a206e44d792d7133e01c436e89b114c650942c180bd2c9d07061d580708373061c30a84a8836f0c6c7674187830e01c437189ac830f01c43708187036e28a40dc89e1066e0e142c18387284a28aa0dcc071030e08642b881c1036e54544c9858306ce1b8451481b913da19ec19585d7259a039c92c957d268e3cc4441845d0876211210cc1b700e21b8451481b913da0cac16685d7259a039c11c830483831b7403841b980e21b840db85d700e21b840c381b71452278419b80e703721b747f08a631456160c1c192068373278418586dd0ae228aca128582830f06dc03881870b06088406786e1145227ec51581b90636070444189e106f223e40358219209e475c293852b01d6288c853819b20650866441831b0146475a0e0c0bd14c60c6c0678a2b00e21b8451489e106f223e40678a2b221e25cc50c41b9830e160c0678a2b00e21b845148221075a0dbc4f083370372298c47c910f117e28620dcc1870b06033c51580710dc228a44f08653066e220c7e38c9d20522f620c3c187036f1b8c038418791f2061c44180710dc24444984834100d606dc87f88b3214e04e48fc41b788ba4bf4853418788ea057403886e10bae2b720aeca632a7a01c610c84752e46146c0e08a6304720a9414d815d072209ac0388a09135a0cec0c389fb2606160c1b98fff266a00e422e84ff1a3e117a0c3c21708ea0a340c3858325d6087c96a80b92276117479b8f390ab627b43b78a1e830f11d40db4071843211d4135839102ba070414d8071057e061c01c84ff135206e42c18269133d06e610c847503825c8c28d82a52ca1061e0c38071057e086423a83912e46070428d82a514c64b54b728582830f0e4410c80712c161f343938469014602f42c181b90a6a0e840c34071934a0e4410c84750382085c2bf845d0ab61f3c3919361056227a489382bd043211d40e0829b00720e440ae97230a360a94531850300e209e47fb8582857b2694135839102ba13fc0c28a0485632694194839084d709ac234821908ea268453181c104d61174975858314120e440dbc1b713c109ae10c89a107220cf413582bd08ea282410f8583036e189a135c3910432268413589a5057a087c15885828aff08647e3967e84d70e444d0932b042e16fc2ad87cf0e860e4410c9723047201c41354391843211d447788d7057e23e219ec21908ea5c8c11c833d265645549a6433d935a27b49e68a28857b08645318fc728a106e609d853503710ac60db899e82bb3eec10c8a630562042c0ae972308e659b2158c2192e2e5c1cb9142199a0e2b2c10c42639e5e21da10cc2191416283415888790436)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x136461b81d71ac213545d38dad04ea1b5c32e41d7822206cc1508db109aa2e9c6d6827f03ad0a8632481b305422e9c6d686612baa30da15ac1b3174e36b485d8d6105ce576436b8d4a8543369c31c8111094606cc58984d7007e133c61b8dab0046045c1508ddf1ac20bcc0bd87b50292143438e8da1100210643788dae854306cc08884d7099e19241b992c50d65044615a8db11b4e06cc1508c370076467c6c284ab174e36b4319868917763f3c3c4811105a243446a542d1a176358416895d919891a260298d03117118ce6d782a1245a30da150c2b50c66467c33041d7854e30dc2ce8faf03ae0a82327c1b3294918ce0d98dad233e2e9a15ac689077e06cca5282b5161d06ce9c081b31ac2193c61b96230c6636b20d9cd610c9e30dc6c290351b5a06cc6a586b51b622f145e88cc48d6b35843278c3703661674018823525161ad20d9c64f036630da327d0351b5a426c6d8864f0986135c6d38d85270235843418bd1198a1d843a4464fa06a426c6d88dad233e298c13e8d610d0636145e88cc5005e193c8bf8d4b0ec2369a3a4c64f1a951c5ea81969c8daf40d458786d10b2616a40dc8f930cc2426461b46d1a93a2c3c18b86cd8b524dc2327c1b3186e048c32784a32579193e6c281b3186e048c0188d611fae1b3464795db1b4e36ac31c864f1bba20043c892711776014c3a496dc8d9b16c49f541b38366298a35ac2bf19891ace947843f20b209f413f94a485430a84947843f22ea416413f94a2854314446d3859d0d2e134415086cd1f82352c6ba80cf05d225ac2568689a33e36120ebcbbb0266075c0d78dab0d9a35d2330cd851b4e40d45898db10b161984587866b8b2616a418246618d021a7c8cd8d608cbb0afc6628275294636b4589831b0266467c1f58d931b5213543dd83728687139c87242bf9a960b9418d811504ae08e417e865d050a2c4c95d8b17004605ec15f87170ee205241a184a30d02467ca71465d850236b42d8831b04720a146a5865d1b6246f45e286a10c66361232ecda90b620c6c11c82850cc219746a582fd05ca13441898a508cc30a042518da922fa36142568da72352366a32ec27d1ac20a046d68273198a352c93181331b6256947a841b384fa35840d9827d1ac219846d441b3850209f40188dab03663f7c32e41b3826632dca2b80cf0d821b746ba82ef036625a2330c133050209f43308cb70b3a190c75546618d1e19761408dad1b5218cc6c2858504e63314340827d006236c41798bc5096e352c32e8dab0cc2369c32a95cf1001198625e890e8cbb12dc2af864f8d5a431c6d7463380625a8caf18819241e369c6d58db10c720bcc8f187fd10021eb438e91ef1ede368420d8bba8c5f036c9f68c3a8c4f46d422c45cf8b1a0c121c8c46914f10ac606e839082434c440ab8168821b40d402d8475021a1b84090858319be0e540d18e130c3e23e45518a08824350bc08683bd0dc240d409085cf1a4e43d480282b08b9f0434a1783bd14c61b8481a928f04e640142e7859f27bd048692f928f1f165322086c1210219068e66f96d8821b0434284801a821b298c81a85ef00ea01dc02d84750036189c10f942f2b6e152c0ca90b3017a5de41de813309ae130c07e96e11332068cb1a815f249a5324155810c8c4f160c66f83951ab2384c30f85d594124efc515412194c601d403b8223075a006c28485070c4e130c92f856b0242327c06a86b28243298c03b8075206a088c1d6801b0a12141c3138273272e418409085d500b611d4a178195070a0ef4b70967b02be187c83d94451ba9189e1b795b702d2160c1c98139289a23ec47e914d1601175681a8d690036141c531805b08ea498c94782730baa4e5c51488fb13de187409645d59ada40d46b486532916141c9cb85bd206a11d449e8a7b26da29da2e8c22321660e1495395ae8b9f25ecbba459f80b641ec853815f02725b8485985828a3f11d44f488ef278a2822158c05b12f64d8c09687d713d252044f84289a16603f40808e3d148509ae33286a0814f0bc4177811c8037029c59e801b24bd029eb3980a71c6a4a3c15840a784d6391428f8e4717a6008402d8e2d1aca15cc316801b0852104c7218e2f0ba202242c180a7019e1c0c93495b91e9a3444a3182888a3f2f4c02d8e2d251e387c1358e450ae65c5c6b28b1700420fbc28f8e3507ca3444715859f0882113cb9f8e2e8b3f359471585a900360c143468e491c6a1fcca298015055a1b8423b95b3052a25ec71785db26c6485ca7787cb0e161e943f797451e964eaa249c4931fe1147e010826b1c8a120c8dc86150e063d340be954f19a909ae2e7859f1c8e16046b283f10a3e387c717842704d62f4a2cfc5cf0bde167c7c745d1836248b40b4451f87e2147a2e7c3f31c69167e2128e468aff1a2484792568ae709d4b8b41cf8b3e11da0e2c1c5039e081a0ebc1d71775146e2b9856d060907ae2a295e726fd06a610b855b0f9e1ef49da87230cf2416c1f5931881df07ac0f881f300da03bc0d4817e89530384993807113c223a48798a6913a5123eb898304887726fc439923b13c10e46438888f11050e1e47c883d2476239a1bdd6c703cd0de634c830486e730dc6b08dad162636c47be8da686cf03ec087435f8db2268219ec35f26d10cee64a8e371dca2dfc7788f7d1de50cae00b8fea8653) (ReplayFast.packedGroup 6 0x27a2135c475110a457c3eb8785227e1b8c5054215842a0c6c4f1828d14164cd4135837f14590a360498215110a01c418d834511f656644f742158636085414682cf051e160a167c2ff13ae26ec477428f842a01c41a78245055209ac18d8093036e554c102828d063249140ff8203059e0a3c0ef81e106de0e3c1ae85272a964fbc08c42cf80e2554c12294f50076259a146c071042a0d3c13581b72aa607fc10180930636283447e93e306de337c146828fa54a014c0f1428d8126221c47e81ff0406077c09994f5214e19bc28780e50a123032135c6db036d085637181b78636024c03880d306960d14058c0dd02da06042de84c909524e4c33d88eb0162459c4f881390a51060644289ef11f6436c4f1416d945257844f0413b910623e44f680ed2561043639288e881a7024c06e810d012601c4069932901720d240818165036d0436049933310f204341be837f0b0604ae067931c821b024c43c80b906364cf2069c09306364ccc069931d019e160c06e80b902725d7c8b387d710f21e141be83a282071a2443a40d38d021aa437240b9a67e23e2058d36312061f3c32988090162274a04bc885107a21cc441818110e9024e038900504e2401403891e5078a006436e8ad500e24014124824723ca024c489928f1c321d04a4f40938db200660869005047240f4069807123ca11d404980970032088c320867301721174181845f15c601dc22b8d1f032617aca6040b980e23a6468593fb059d01666858e98803301c400c80b900b21924049809723ca46740869005048e08e40698475064e28a45168a0b2c164efc3e785830eda09e48ae8a2081730064049809700e247948ce810d200a091c11c80d308ea006c28382790b06175499c8a2d277e282a00cd005246a01c4049809723ca043402d919d02ca11d4096851f27460064837942f0255025e8028bd1021a024c47d867b11fa01c48028247047240f406991e5012e028c05c8fa711d2117468582f711da040c2c183832535040e11189c706c615c205cc09311fa025c051810d11f619ec23a88f900e24014123823901a6479448980b9138e23d48ae876b100e50b205cc8ef11fa160cb6893910f021e0c3b6872b061207c4856409781a601c48f281e925aa042c48988ef0b06117417f409380e24014124903d01a6479423a809711fa23e408180b901260a34147809f11da199409d9035246a1a8413584ff08d2087c8d786f88277034c96a903d050e160c359877a8173043404b88fd0206085447a867f02da01c437088ef043a11d447c9005049202e48d78469218a0f24ab588f0817301c48028103012e23f412380d302765de496a80b92b6d04ee08686e1027623ba10ac0710dc223bc0869005048e034c776867504f204ee2c186b327420bfa081c09711fa1b8456a810325d6042cb6880a308ea23e42348583262225e2081c6e111de0434069845d1fb1025e0388ad50d222b5404b8fa52972109c04b80d315aa01c4a5c92b9200a091c81e813b1f4a040c01b801d02523e5410a84de82073e5434684270d32594a04bc33b02062b5410f858303fa01c4370900501a647941e2928f042a1a84b018cdf2136025c707817b157d085609d8ad50dc2043427f80db042a386219dc13b15aa087c35981fb00e240148f2810b25720f1401b83b716b62db426784bf08361354b7684d7229a0cea359d00508ba042c95c845d08ea117ca8780bb076d09ae613828f09fe09aa09dc0d311720a6c01c80710dc204340698ad52606160c09d86b30d231a4402c46b382d208561929406821b01c48f2810d13de1b844f48215273e23aa10ac07123ca04344f788eb0dc227a410a86b2821b01c48f29005048e40f406988df0d82088c4e9810d03d23e5432086811a1623ac0b48139017a160a086c68113a6342c91a86b50dba0432360c07123ca23ac4f4821523961ace23a89ed0d6628ca35ac47513da40d491a85bd1ca11ace03891e52762033c4f8837f13a50c9e8a8876b100e4ce41938a088d1327a416189ec8ce71904a8b43d3803a50cc1e9845a8cc33f1c9238d728c83088c9c094f9251e19841a58d73248e042c99892e708e61b744da8fc92bd2190427e8be28cc34a3ca7c9381044601c41188fc70ad6042c97384730cbb57a4810407b80f6298a327c653283d14a606785288c6718cc9e38a288c674ac44f682b388d20aca181c47508ba417c22f42cf93de4d8c0b293430f9e160c3b68303059a0b3c2b889fc8a1f4ba499243df88ea235c4d78ab313590c46099852703620c421b9c9930b7a2652168c1e71892160a15fd0b322d50a0e1418f12856b1a3c35f91a48543163c18241d7809a143a0d9d4331919044632186c10ce500f601e8da880a300842c08ca8807b075c168901d06e604440eb803d097a06cc65194a3097a3fb42ba9371230a014440d41d782225a8c150403d83ae00f4150cc37054206cc5d38dad04ea09fc6628d610dae0afa01ec2b50079056e092815a856b06cc1508b17203a361408884c31b5642ec0be83df1ac233146d884b1056a1b4436b8d4b05fa29420adc64102b50dce0d98b0e85a304440d996a3294500f6327803d191e0442150c1112d4604440d98ba71b5a2c3c2c987bb1b6a1d9ca6741d7ad4604460d98111054236c426a859d174e36b434981d719a606cc08882a11b62)) (q (ReplayFast.packedGroup 6 0x415c37180cf00a60e3c06780a321da0aac13185798af239dc29593d684c7033c23a89510c36475c43c8263110d19fe33d865b0eba00dc23a807f0182024421586db0dc643f41ca914d06d60dc47bb8ef88cf71d7495146659b1a30cc6c88cc11ea2351a32dc75d1a7d0cf619e82dc8c670df42c143838b2653e453a40b9899a02e2188c0a3062106461c181908c3713349ea45d580425cfa2e8c45d15c5170e0998c42890700a424140a7814e28fa2cfc00f130d15cea7c85728b231354a8d4571898e26ca163c593058d157e0fd89dc899b024c4bd415b899a056a2a7ca63131909de13b80708933128c24c452f8126306a0d2c1a521d1027617387628133026404e4529896e157a28fc09312b5137e6ca8cc31b3e1d846a444cfa702298c87d80cf2232012cb6a8b171a6512ee25e8a6a89531644236899287773b54a6b83ba87bf523c5d943c588ba26f445943c3847a445c08e43a7895e1ed21d1c4a910e50d8e786903517210cee0298032864f0e3c067838c863311a4450430988ee22cc01e4303ad0e0c4a17fcb271659034e06992f085a70c6c05842b1af124c9c0b684c90576239c157d36d13810a360ab821f2a9106ce0d9847684f32c5c136c0711611075600a800d0e8a325c9ae8f5a830b0ecc0284063842e019c08f8063287a0b3c2c181d504da061487986e30562220c2de828c830b019c08f8063287a160c0ea826d059e085c4348185068e221432984db0b861a2c48188831782203443d887d0fa609e20c2d55b059e21a400d8185272e08e437180dd11064d8c2e090e70f9d0616aad8869042e21fc281818525c21c8c06e887b0f9e09e61e1854f0aad09b60e086e126c61f3c3a18641003611d42839397047209e4966826d07bd09e6320822102e600f41d6859f070a09e406a95ae83ab047c031943d0b06075423a864100360abc9b187cf10121b840b685090c9e27bc181812c855f018c0ea943d0382160a0eac06300ce0b3c26488850dc2047a031c11f00c61b8468540638672047c0ea806308d20a34147c47504d71b845144063823e0c6c19c833504d6085c0318583051e1b8433989cf070a50bc50995af2dc50a3e08f833903aa0a32031c33903aa018a146c6e11109018e1c193630f9a1c9c08f86e1105e20c4031426ba1e61b844d741d5866a047c033806d08d6457c83a93d10f961f4405185830ee61c4432d81f303ea0324a07813305ca0bbcaf89163134643cc4e1411f80ce1aa408f806d08d6436c8af9075059e4f443e880a306364d8419885830e2227a432d81f50192503c4e28133262e091415781d5248a0c4a08fc21700ce047c18d936106420cc44f4887905f2415423487cb1f5647944e2826b140211cc01e426ba056184c11c96d2823f019ca1e8583023e11a4b93821720aa1f2c3d287cf0e460a3c033846906ee41aca1e85830d5209ac503852b051a060cae293e700b64d3c50289e90df60d2487a82d300350a3605e8133027e0dec2a58a0284d7066c2a28fbf22d604cc1c793412092411c0fa90771401047e17c837f27c24cbc99a826b0a56047c146428f80ce1a04329833913760acc2c182cf051e0be6504847510f10a3e1bf93e10efe0a3a167c46b074d0a3e135828d023e5c6cb93428d944611d4440426b90fa11d450c411f92da186c441406780ce194c19c826b13760acc2c1811f051a443c827852b051e21e4441887d1102186cabd428f80ce0a34827852b0672443c08f89bb0b061aa4235916728d6201499a8eb90266028c5028a07285251341c7428d823e019c4dd858304d60ce41b7837f10f2459ca358133027e028ca148a02823f019c3298339056609ac08f8071051a132403686e30c650a364dd858306720d14371801b1fc2141c284836f256a413c2958a2284d7019c13589bb0b0509ae23a80670672047c038821f04d607049b181a902da1f5c50f878502ee44fc50486410ce60e149cb81730ba251ecad7824d04f2114ca50426b80ce0ce432982b280cf047c038882f106209ac51481eb08d24d8c3e68727051a27bc879834521de2214339836f02e6018c2c1838505f227f48868a1a80c7085c09c89790a6e4f4494e906700ce018c0c69238851b28a423493630f9e1c8c17d885706424d0c0c08a1b05fe160a0f5c11f0d5209ac00c415da622057200cca292652282c00c9352823f01c408f86e10d52085c146828f08ea00641678a09138a41543e787b903d60c6c19089e902e60c247b5931b027e14cc25c8479285e280431e861314090c2623a8a0905f3085c82a87cf0e460be4181c05b117d0be60388195017a25cc3e3854b017a087c83c832921065b820f5c11f0dc20a341478475059e282423482ff023e1b8435481eb13fe066410b828d051e11d41678a0920aa1f2c3d287cf0f721c8c23480191ed64c6c09f853324aa12ec0c1815f07ca4f04ba241eb8d52047c3708217051a0a3c23a82cf141241543e687f10f9e1da4234801906063dac98d813f221a14bc17c89f3140e0b340f54303823e1b84146828f08ea0b3c504846905ff01c40ca80bd0b3e25ca167c6a9023e1b84146828f003211d4198837f27c24cd44b68f6a851f21e4198837f266a1b7c06e428d80e21b8407090db22be1f5c3c2913f13d20d248448938823f160c09c83830d521b841ca943d00660c6c1908331023e) (ReplayFast.packedGroup 6 0x40549c7843e8747278c1d19332871b4e045ad432b89de0cac8c24375884a00f2183c46b08d2213a0a9d67702a50bdea8693dc851f40d414781eb1e1a06546e1428fa06a4e04018828f0ce61b841d686dd1fc201e428381fd009a4e3c9c193dd273a4534a2c428fa70240d45e880e700620e7c0f5828f006a5874310861f1dea394c67b82f71a8256cc2af81d704461b84b7b96e101fa141c2bb817109e24e5c76f8f03279e342c39d823c83af01e40eb847685ef187c02d85e3053a239c10b955d0e7a0c1c0708087096a304a175d5b303ad0a3e37081eb27022f4428393971ada40d46e68a6301c6342c30e8e9883d7373c0188bd114c609f472a961d051e07ac03c893900924e6c48941eb97a200c4b0e828f14c609f481a8dcf1caa11d40718a851e2a16f430d821702da1b6409881eb283505b65058933074205b2147cdcf14c609f472a903517a23c3c02d86e301c62a143708507272e2faa135c2070252127a105c3490a0d07c66878e0e8383071487c41bd87ae0f642ba832a83771f2421b41a98b52173a0cac61f01c505b630883a482cf18ec17586af1371048622a800d24150426283801a81c7042447c81bd021223e410b80e3143e04840d483f307ce1c8209dc0cf0b05048608480e3143e23e410b857e821328a437081210212282406792f68243282401a8ff310c204240678a2b0a6628644b680dc821328240718a1f11f2059c2c1902f13c1038e47c80e313c2018c36040e381c628ac03189e081c7038c4f040ef83ea3f2a071c58301c628640dd8a0901de0ce413540ef8b06038c50c81bb14120484084834b01dd042607181210b0628640dd8a090272082c514865702ba47044f683452051038e36e80e281df0d1c12d89ac81c7160c09c8a09066218cc35a85270a5a288ca2686b309160e3451485210a3a00cc9f181fb0406381c2018c9f08ba0424459403591f2278401a8a090662070201ac9e101de038c2c180cf145600d403886e11fc20884514836f070a413c4fd852b05ee288c4f693731d0e15040b99079003903be0718583019e28ac01a80710636070450486e1068a28a44f0816d0ca611740ca813a81c7038c44180ef063607043208a0881df038c44188f90da20a3ca8b86dd06de28ac29b86d681c723e40718537145603bc5048375038103be07185370dba28aa071c0e301de282436e9313145506f619c89e081df0e840e040e381c607c407081a72f061f34393911d13c1038e07081a701c628a4bc187cf0e46255c4f040e381c2084403885d901ba01b42aa87cf0f9a1f443eb87230e4e1c44077817f037a038c8b09545073a27b484489cc806b00d437086d194124bcc0e045d986360d2c35a8a08806b28643688071145200d418d86b514120d144f088f913da195c09f9596806b28a42ec86f11412286436888f9006a220ca8b86dd06de28ac36bd04f13c100d650c8a290da223e410b85570f9e1c8c03880350dae27b201ac9e1143228a436888f9042e155c3e787230bb21bc4504807106724cec09f94092bfe048400d815f02d2287c02d8fe104424a0418b80351e511bc61cf81c125e20cfc26646d7946e4fea2ecca290126220c038846b0bb2282487989ed27f623e22ecca29272a07021bad3950db228a20e0c39f0d6a1b4450c81c10b0614b45118375036e024c36b86f1289a29e499a43758d6a0e7c0e085830a5a288c29392f1099a24fc508930106de17641ba41c18a4e033c515852b1446066c37c92f1038245ac1b78a9a8df301c40db80930dae220c378976b13da41fc47c46f18dae287c06d81cf209a38a41e48a108daf117482688b28da314d429986c10b051ad64f0932f0d6a4bd21bac39f14f227ec067837514551b060678a2a8d6b4cbc0678632814f029c62346b389fe449214fc7ff21ba0a7a348c9b1133e018c46b467fa6c251da33dc46f282207d47f4465d83ea504232dc31b059d17d69cd8a6284cf099cb70457997362f1c25b8bb686e337344ef8c3e86ab0d3c320845d06360d5436e834e86ab31145528583284a50f447d42e9817a014a131d1431ff2155a119c2331bc60bd411e423385d22e5a09ec2eb06a901fe227843c80ab1d7401b84750cb6005c02a807f0182024436d86e3072a0dac1b88f772d6501568cb86e3248e033c00b84750cf6105432d80530c2a10aca5e813d27025c1c11990ed00aa0ab485e90ab13fe35f46b797371a3217d2119c13d270211d400b865b0cf61d7401b8471046e15ac9ae81d30cb904f68cb803708ea19ec20a842b002e196c029861512a2356c6af8d6b02d2359c01585e12e6a3f7c6b640178cfe01c401b80b7027a005c00e82472199005e32d867b08561b7c119875d0cfe11c4067803708ea014c00b8237248e15ac1ed8eb328b2143ca4184e2846719ec33f842b006e105482b86e3016e033c03885790466091e00e8247221108ce33f867b085611d420a9057019e285c029865b248e138c27286df290504f633f867b085600dc23a841520ae1b8c067865b00a6098c9639247027a285c2bc84e3025e25f209ec67f0cf61b7c3ae842d08e2098c0cc836b03a600dc11b856b2bd2033c92386e3258e10ac05b807108ea105432d80530c2a08cc76394590a1e128c271812f2c2e3e4c4be8f392736472430d8afd159e04f491342638cfe19ec2158475082a))) (q (q (ReplayFast.packedGroup 6 0x936a9f817709f63db4a00946f07aa225a0ddc15107a60d3c1aa82090152071430180cf20b22c5c23a85070a12152c1e295c32246093452d81ba878b0d3c28381770a1250c4246824b14e606ea1aac0a90dc602a40e28355019e11d41e2842104121064186841d07fa1cc4a7343fd81520714104841920b20f4c20e8b17033614849ce93ea87a71b7c05443c5a3920eae30d80630d950d5682c965d0152416436f86e304e22c14b21835d210d0c6620c90e30bd23d7a186c0a90dbe4164371830d2f160d3a186c48b01521b7c371834f01520c642cc928f245a08dc0089059162e1b8c0e280cf061a115c20e81e72912570c22c820b0cc50c3682c80a90dbe2c5c0e2820312ea0c3218cc5e909890b4e00690c68493092488241c5815218140e282098c6202a20e2d05901522c5c947815119be0e5423a831b0746160c98395092dbe00cc09c977d2a09054637180a982a202a424f905901a653e4947827d294506f627781bc82a348b41d5849f20b20d2c1a2815105a6122c05494f92945054624f9059038a53941a581510a12122c1a280a9063610cc21781e70dba0f142548ac110a20c6418388db26d61f3c2ab41c5a0b20d2c1a280a9093e0b4c01e4151a0b20d2c05840a9a0b209f4a7c849f0926104c212842920b202a41a581c501620d2c1a282d308ee14242838acd09c60d544858151029e0f4a0e2c4b52c8d02a624f80d3096a127c23b84930882104c212842d085202a45888ab50a5a1e247a7808d2c8e2bd2054c49f096a11dc054964721c502a6212842d208602a47a7849f096a535c23b84410826109421481c5204228f48ab83f11b46022404683ff07fa34142ed850d0c5e13bc6db41c5893e12d4a6b84770882104c21284291b06362c044808d07fe0ff48108a3d19f6176c286862f09de361a054c49f096a535c23b849308261094216842908ba0c6c2f787030f1215042aa902108a628f49b880a91ade592466f40a99b0602246c58021072a0c9c0e281a7208e44eca5e80a9041201b4530892f0d8e34c22aac3f11b9a49c46e2454197860fc45db44b5893e11dc20984250dba12d4ac4893a8a5b2c7c58c9271161912d624f84770dba10b42148453096a2a7c067922d0d8a173225ad299093e11dc8828898893f41646b984938d7a1bfa15fc0bd00ea01dc4a480fd057e0ca48988d2e891709f482c4459849a5d1a1f2c3e31b290ee6318803c85431a34150432b8286572437180b18286190436e80b0812f01c40db80350b060d1404b846f056102c60a1928f06560c6c9c09059068a02c451e4179a51e28f20a1d0c90285057619c801a82874a3c37186dd0dc21664a6b85cf02f2050c2148662828705740a141798dc24a3c36e86e329ae173c69185990c12179c9348673075a0ee40fd81ff02f246d4a30955f21c90576597909909c9050e8f8814304462594924815c828742648f894d70b9e3b544cb814308ba10b48f8815d04424abc0f08959132e080c18a88f32efe0ac446e415d8a1e05721dcc5cf22de2ec2195c62d2b721a6c28d4143ae0a22d450d400394c600ac38f81430226001c0048003095a12dc3ca870b0dee04cc1df825706560f94245823d08b252b4139881f19de16949198d3d095a12dc1df84931da60ee484b8be6892712dc09983e32959116625184588917498c1f2445984fa09cc48743e5865600ac38f8003096e128c3ca83bf07ca4ddc2ce848b07e21164595448b8b3a380c22cc74f0c861b6433843e58e3e000c015879502860cac22c8113095a128c24584930eee0bfe17f83e507e237da249ce011651122e3a780cf1189116625684b7094604cc11e8459295a0fc45c54459877e12742778b7486570a0401587010e3e1e5422c8003094612dc2568143000e044c12b8b1702660efc245827504fe124c03983ef230e08f4487832b103e3ba42158ba48657128c1df8b9518fa191419544938946461c11e890f15a1122e25184ad162e09d413f848b1656243c5c2448b895a124c12b802b00e6122c01b9473268a091a249c4a31a9e243c6d9448b89460394600890f17911166259800288ab2c5c35e868d1bfd100e2d4849287cf3e4c40e93971f650f5e22c841508b50e960b28714849f0df4abd4015801a0054127906c8747054c1c6895127bd0d961b28dfc81bb0e9406e8b5a82a70e945ad815301bb366c95480dd074a2d6c7bb93df179600c45e8906c82a72d6c5e880312c390376370838d1b361b8c1d28b5b07ae3f841d180dd02a50f5e1d28b5b21f60f5c20180dd871a4f7c06e82f307ce0b947688d2d1bea167433640dd8dc60e9406e415382a60f5e1eb8c88805b01541d28b5b1eee00b40608d9b071a59dc25a8aa11fc24bc21ebcc8b07ad100e6cd8b5b00620e9403c944b218e18d499343e796b60bbc9c093de87af322463c83e719050d961b29572874b366c5ad8475074a03e407f80bd0126160ca878c9f07ae1b84266941b0272117c64443d7874a543c05a8b5b14c601d403b847500b63a441c693df003a117cb778bea874b0e9422a950f07ad0e965ad807b074a1b8480a8bd1062e4f7c2018c2488ab2d6c03d83a50dc240545e8831727be30940da8403a5f6366c266852f2a1e28044e2846119d62d9c14e8cdd07c6339a1ebcb5b14c610e403b8e912c02027cb3396f117f50e965ad90c91d22) (ReplayFast.packedGroup 6 0x36043418cc1044e02242f083b3155a18e439a87db0fb21bdc3ce87e52e76488420092130b8a0c04308909f0a26096200cc039206a06d423a80351d6a11d401c9035020a03f4531807724c611cc0da845d00b6063400c84a30a12140c04d86e109fa13340af940f026632840ca8d0c8033041407e810114c601dc03a839b013a12f400c409d812611d428486e11ed5006681a810501fa0404531807700ea498c1cd841108e6063454a80930072149c0da8e6508ea59842a5853d09a609dc2c181a30a0e5afc2738019075a0d840b893cf17a20a3c04e81951c4a3abc6f88683202d02767118ead1bde0274671401988ea00d481a8019122656520d1c4750126498c81a8e650202117402d86810dc2133410781310aa6047c3e7879707ea0fe42d1819503d623546428eaf0d3a1ae432a8639105a1a8c2b44039808a40d408280fd14c601dc03a9263036a399407080290072024c0d181c707821e4c38580ab015a02040d3801d0522049c0d083692dc23ce47838506838f041407e8a6300ee11cc0d1818d08ea00e481a9263036a117402d84a30a12140c04d86e109fa13340af940f026612dc650819503d5068e23a8039008a40d408280fd0202298c03b807524c60e6c20881b51cca068c25181c7052a55b20e3ca6300ee03f414641a3812600a423a80e107821e4c38580ab015a02040d3801d02525b0429285510dba3daa01cd035007236fc01c847307c6365c7c5925e8073498c81a810501fa298c03b8473031a00e4bb1418d902e15da01cd035020a03f40808a6300ee01d4931839b007212f4269854b008a00a40da8e65031a0f043c787e303465afc8a5820b0d021b840e386390cbe5e3c5c341c787ca36da0d1d035020a03f40808a6300ee01d4931839b007212f426981b5008a00a4732818d07821e243d681a30d02141c2738d73038e57e44c58168838f36dc3418d62834740d408280fd0202298c03b807524c60e6c01c84bd09a6152c0da84112cc201140148e65031a0f043c787e3038e068c32083ad13c654dc5e8891b2e2a0f8c26f41a3ad86099c0d1865f0c6e18e4170835d1aed068e538834f0345099e6a683952e39071e37084ff184e00740938d4d281a5e3cb8e4039808a00a493181b5206a39940c683c10f261c2c08280fd14c601dc23980e10072140c14d85771dfe0204055418d81fa298c03b92630946063404d828d103d026e53180fd020a04a4133809b0ce9063625180fd14c601dc931828d295d011608280fd0202298c03b8075073601140e3818d176d071e0da8101206a11d40e38c0b032a30220e3c093008a128c08280fd0202298c03b926308e6117402d85090a0615dc3708eff099a026ca27826702be2f9ca07418d8946498c5318077020203f40828579178e4afc0e384ab177e099c5de404594c611cc03b810101fa041481a80452d5e205c2bb8bbe808b40d408081b508ea038c1c683af17a2298c13e810501fa01dc03a926307361044732847308ba016c04983c518262ebc5fb8c11044e1784604857717e601142d383d30dc23dacb30854b09a612f409885831752300c3578fa90056063491f43d397ae5afc5f543c5832a2fd42bb8c0a873706d4239843d013e493400e81292c490e365db8bed0c3e2fba1c1cbb31ace06c43ee42d988ea024ca0d42c78dbe47fa0fdd291094607ec371800f295e0a54195956c852b065465341fb9fc2055a04bc0710696025a007c6e10b62164c16394f9046e42641d695171eba003c00881fb03fa0c5c16c95012c9a0a5216cc36b05b2029c21d435581c65e241cd846f0576239c9fd89c0861b227cb4c42d38dc21b746ff405980b20c7a150c39519be055c0f84283ada223bc3fd88e6849306dc04b92f0843322542379388812b0254a8541b98d260a0c58b82a1043206e41699788837306e450e8283162e1a4c2d582a10942146c2c8845504920ab423b820322da10d4206956f1bfd0b4e34985070b621a4c1508283162e355c28492010992038c1c3923b1ec2270210cc2d3014608641418b1709421a4c28484d928521732169c2d3143a0a0c58b8d570d260a8422e86ab11650b4e1698a1d05062c5c6ab8693054212842c88455086a11dc22d820529890b4e1418b171aae164401e8415176e2ee414097388507164416982830d26163caa691f719a50b4e14186930b1e1354a7c8cd285431a4c23a85d7054211d48c342a188aa40d4349858f09a213542609247046e4b9c085843d001e148428d8473081909e65ae817b18f509b609c8168849b497457b4005803609b458b84a1000908fe3108034800b08fc5a195f7248e0934002843c849b491c21f423f88aa09b2002c0050b560a82002c40f1666162455b8411167e0d5495587930e160c346f48005015a2b7c2078b330b122c242088b3f04f20d54955878d0f361e2439c82d30b1e08fc1268eda847f1a4c0dc85d70b42095c11f82bb0aba1aa46ff4355894a12cc59d815b02d10c3655b81b1213605a2169cb09082a2adc014858915ee178c53385fb15bd09362278402830f045c0c34209a06a0e0a0e2d13f0f061f4c8af41118b3a0442077c21b08d64d8c077940e8377085ca6341518da618a2054d28f038a0d549ec81510152082402a830c82a305441aa83d30152416458b8209038a180c2ff834f0376093416983d90719)) (q (ReplayFast.packedGroup 6 0x2e49b182792012273a13cc61105724ecc50542779266184484093b302d909ae29789e884cf117423a80b92b8d09365a18b33049a2ada050d6070141096632a87b326ad083e2f09195242d082e2e386a084030a1418f41f9803222fa0fbce4b1ace187c72641c786f60e520d1c9990a1103be03680ee833b4a3c091418da4f6048a0b8c03b2c59048e01e807102e2068c0c68ea504e6048c36f81f7007a068c038817104e62d740c68ea50b32067401e807102e209cc0d1818d1d4a02a470d81c71079048e09181f8833b03947e18be4824700f4038817104e62d740ce81a3031a3a940548e1b0c2a1b8c02a86db17ca039417c83a1024507e60fc803d00e205c41398b5d03463a8c07188670b7a01b444241f9807a01c40b882730346063475281f782161084ad48496838f48b413c4123872a396a025c03b009616b487292df2846048caf98093223106760d1818d1d4a02a470d8951007a068c0c68ea5033a033c0e381eb85b24cca0e3c0a91c3648b463d82e505e637ac75391970e9e152c1dd419d819e068c0c68ea50152386c75186e30dc2165475391bd0339068e0b8803d034309d4038419f8a565e020cbc8e7225220f20b8c03d00e205c401e8071031a3a9405496d482e32c5c1408593032e432c0b88be52c023a9430480cf0d86160c75081b1033b48b463d419796ba164c66e803d1a420aa414e8fc3007a2f94b5095de82e306341408b5d0b26432c5f28171213231ea0c6c5ef007a3a8c31a819482e304cc01e80e50146016c08581711c3609e441e4171807a17bc3d5827f26ce038a093c4b705bd041617681f882030d2c1a28aa481fb11d40498130819b11a401e409988d23092040d61d12a24bc203dc0c905763fa2022d71505e60b9c616401994c6498c6b9801914c601d403b810101fa041404c9549193e5de40cb8413008a498c81a86a114c601dc07e81050132552427f80752bde040464f80192ef2065c3a38081019e069c2518c8f09a63d54921807b05561b8434080e11cca02740668d8b1b1e364467d87eb1b0d0336b5780290f5d027623a84cd00c604c204cc07b008a298c03a80770202041404c84232b6a1b6420781708133298c03a8077013a56dc022809d00f61b6493190350d4213fc53186e1003201d403b80fd020a0334093867502e202644a1841109c60e541f34171820a03f453186e1019a049c00c810102e234bcbb3820127350276022807b24c640d43508a630dc2006403a8077020203f408286d9013a06342a88411019a067c0938d2e831b140c00c8a6300ea01dc08080fd020a42cc7d6841101410276022807b24c640d435086d90a06298c370807500ee040407e81052b6a03340c68c7d01390636278864504d503369318395014d027604e8395170d01ee23a807b1222298c02286e1121a03f400c9263206a0aac47f82b90d421174838836f05121b64760407b808a498c81a86a114c61b8403b80fd020a01ec066976705b20c9c1448f5903de00cc6ac8d7f251e35148df8d6e81ef295c1928a64819b03f400c8a63020a06841b692b30ade497a03dc019206a011453186e10202117402d86d905b211cc87a807b03422dcc0b896e1072a10440af94190266503a03dc32713fe4a3cb7e404588ea011401a809308e60334a1592ef08ea011404980cd08ba00d426682170ab61f3c3cb805b07f20efcaae83c70f961e9403d8019020240d407093bd079217bc07b8933139e429c1598bd71a2612dc52740f7857242845058a0507f61c4c21e95a313d1033623a8045006a024c531903500f611cc9318101020a117402d80e10dba0eb404d85bd019a0fec209840f1cca03dc47e88e711e218443d487a707921df42c183c711ea20341c288e928f6016432740f7873e095c9b1821701ee1f3c3e595791012063450a806713b106361d887a50c2e16f41e590a10896209c4e882c503ee17c4a3386770ead0336531817108ea011401a805b08ba041404d85bd0dba024c239801900ee040407e80cd11fa239c47888ed0d4e1e9c1e483c711ea3cf477f84fd0b3e065c23c88f72186160a066c171008a026c23a8035012611cc06680f682e30064531810101fa04140d0819d1a5d03de10b85bd27664ef44a640cd88ea011401a805b08ba041403d809b0b7a4d8c3e7879707f20efc10b9579078e1c4c1d6836f08e6006408085ef087a149c07b8583019a27d44f383c92b4627e207bc6dd24c6016c2a5850f0a120d8a066c0e1031e4e3439686952ad1026e36e8a2d11f6019c4f1404580f6011436e809b145a23ec03189e281371b7400c9263020240d4070948b07be1424251809b0b7a34146b48087019a25c4ab4928f1b19033681a8a63003201d403b845d0bde10a4209862b1b8a0afcb2c87f911a21f4c9b1409b88ea038a022c475206a01ec022847324c6026c07b90f5019a522c6cb9115152d03360668506813711d481a8101003201ec022847324c6298c03a8077020a117404d40cd97a24e5a04dc91321d643d44998611013623ec5099363042e033430987cb14423eac7e693968137522ca4a96bf2db656d4465404588ba25fc6b4403989b60dda00cd28f08e606d4143926314c601d403b8257020203f408290351cca0e6c2088045007200646c88d8f1b1a360c13e8bd11ab65a9c6c4818d02e2361c25e809a82e3) (q (ReplayFast.packedGroup 6 0x12a04dc01102162f4488283bc80eb4a3c1d1404b8022043c085805b2d4211d4071804b0c82088c37096332e2217443ba809b0b7a38e47758507290618f45f5404b8022043c085816300960c6c30d805b05b2019c07e80cf0a3e429a025c10f02c6186c23a80e3002259fc085807500ee016cb508217251e03741e38799032a05bc02581430652160c070827703c90386025810f02c60044085967f2d4211d494780dd02de050c168807500ee0ca4091811f0c3603845f886c509fe535c8d7414388ea1b0ca6b94ed25bd03860da83af0022042c02d80e11746503c0a18c28809711d40718011021e042c02d81630c36085cb50928f01ba0f1c3cc81952af2156c3e78723202a04cca07818302ca05b4025831704d505be23a80e30022043c085805b02c6186c10b811f2d424a3c06e83c70f3216dc30c81952af2156c3e587a52596405421f843907f61124a1593c11efe160c30d821708ea038c00896a11e4e05b41ad936519322fc428f8a0f026a06bc94386d9097a3bdc07e8ee7228e09620b1c47502c311a4071411f88ea004408796a1023e4a3c06e411f803611d40718011021e042cb50811f25be43d448986d929ae3b2a08fc11f0c3611d4008810f259640549e08583192604e4a0d411f8c3611d4008810f2cfe042c02d90152d420384099819d075e0efc06e801b023e035422b95b3281e34e45fc814382c2058cb0d411fa4564b7c87a84f91226056c105400b82c2058c005410f823e01c408794f92d3232d4087c11f00e200440a1816f1a4e035422b8421023e00440a1807102de349c06a819308c646c4125810f0c3611d40718b8103123c9c562817b006e58b49b2418980e25c1c0b7c6610509050e08f810f08ea038c008950f16d650ac230819c823f043c07c903508ea038c00882d9016a412c270851f21924d92087c10f017a190481a80f900e201d403b86e10ce60dbc11186dd08ea038c0518011016a007408f867d0a0e050c765411f8b06081c87b8189229a40fa087c01126aa088c86992a70c8201c408786e12d32349c05d91652c7615cc5b641078a02006a050c0110bed0276008810a80c728c4480813912bd007eaab95a080231174031809d0022006618d81468023007c0678473013a018c008801908ba028429385490a8610ac81d815726624b9c1b781ef0c660da4a37810711ba23a2083c503252a18f492940a1803e041c008835f003e11cc04e806301424a3c00c845d023e41c41b786cf037222dc142411f803e027403180a1251e006422e847520e20dbc3678a3d29561b645614107813a018c22e8146813b004404e88ee81675e3c333409d803e1b6423a80e3042e018c00892ed02dd018e23a80110126007c06784950172085c16c845d26c61f5c3c2806306fa44f2031c475006a004404980b908ba4d8c3e587a5003e033c24a82d9268611cca15851f042e4a3c00c89c513d25d1430983c7140a44548a58063013a53e45f48ace813b102c917816880c71b64976401f8022007c16c80930139007e00880b3003e23a447e837f04cd007e00f80b308ea038c031821f06360044947801908ba4e7c1988473017a43d44ec90710c1e0dbc4ff81bb1fce16c42fe8f1e8167004405940638022018c059c9d711de047c506406388ba004466f9070803f1174008801f2eea018cb4740b199be06644ff401f8022117405940118ce6190400c81bf2662088c97392a7002202c41428d2701424a3c57e8223003206fc99892e7254e004432080b1050a349c08386e1251e11740708e1915763c7c02c85072c760c54ad7863d22ca57ec1a9801f2e1e2bea058c6dd01621a420dfc67313120dbc0518011251e0064239842b082a02f432086dd037e071c038858322a65a6443681391a4e2b3a0e3c6410dc200449478019296a408469390f5040102c600880e704ae00647e381e904a1004637084750bae164c111928f003211d433995550a360c1436e848f05a616a42d58fc329764cc4973834d2baa08dc00882dd06da0e4c0f088bf1f7e4e3c24c89f6814311d405480b101421b84b4b9516814302c482c845501424a3c23a81c704f234cc13442798162071c46584750b1a416446f8455014217bc94786c32eb217e42e3827884d310a4bac40b181524a3c00c9059050a02c423981f99a4e38620e3c1f9014105c66e291bd1b9102c605480b10dba545c00c80a1232e088c45f839306a6166423a86090bb6535c9739331254e041ca2990c7003e06d494780e12f2502c6054801920b20a14050928f08ea4bb40688093017202c4a0d40d1947a58fc81040b18662018c36c8a0c8143028428180b10dc206d400c84750db210b4a6b841308524cc4973852301a2580c1c78d290a8d034600c92e722d6055c66f8268814302a405880a10d421b6416340a188ea02a400c80b10b3259142f381b5085a4b9c05086d9085216c446f86e108ba03448b581570542252c14188d281a3006499881b52c06071c96480d102e102c605484750a12006c14480b113410a260548509003606d4146891321d60a22146c47501610a2614480a90a12006c2f7928f0032117423a92f9126224cc1468291042e0874495892908525832148c61121024ecc31282b913c616c432c8a92851b0a24284928f019e1b0c0ab899685131af4337427988ea038c22e82770072) (ReplayFast.packedGroup 6 0x3ac9478e63011a2d542088e6f0112028438580aa800700bc70980a901d64a3c051808d0a4e000c019808124d6007c21e4081805e384c0548e8901d6020474586ad0a4e1b3c0dd8cdb01da35ec0738a6310de03945aa40eda51e398c07580811d1649c43c6879b0f261c2c38087890e72000c0178e1301523a240148aaf04ae09f46bd8b552a5a0394020880b010a020c05680730ac606b41d282408103000c019802f1c264a3c15391751d3d000e0018e8b005e384c0548e8901d64a3c73184b31f9e1e4c385917501022d52001c02f1c2602a474480eb251e398c25980a30a4e04cc21e8c0f24ba346c2f5809f03ce192400186ad0d9e14ec285896f203e2f3a075c0ed17c102065128d7a805f39fc9478e63010200bc019802b01da2f840758e8509661fdc3c9871f01fa326c5aa800300623f7c74540fd81d63a14040928f1cc600bc01984b301da303c0f38be105e63a2c07e8fbd1cf6130446640fd805e00cc1798e8b010203b494780eb1cc63a14607858904ca378c18d81bb02f62d540188bd12cee03f479240eb81da2f84040802f00664a3c731802b011a03ac2088e6f0112064c3fb87890f263d3c38f94ff0a1604540df8145189a069c74586bf0aa106fe04080ed17c202342088e6f251e398c01780330056064c3fb87891e9e484c220831b037605ec5aa810908ed045608b81151cf6090c6f14193805e00cc9478e63096e3a2c2ce84ad056a39ea0c3c477220a2222050c5890f461fbc05040ed811a4a3c0c98e6281d7134425e8e8b01da39ea040ce7f1d1203740178033251e398c04681bb0852104c2168e8517c2303c0f384b308ee020404681bb01ba11dc0178033251e398c2148e85096610b45f084131cde0c6c37083ad030e141c0ff8e7b09de189a040ce6f1d120374046845d037602041b28187220a56243dd8e7a8103232c83889830c5640b482a402f863600bc07580811d122d540dd805317c200840468d7b050a03940df8e85038e39bc207801e838f06ec0298be10bc2485c107870b1cf61fbc0ad880b1d1506fe0dd805317c202340df84231cc506fe5aa808d077e104473785d5088239a2040c02f16aa023404081bb00a62f846bd808d084a398c2098e6f011254b4385879324e2426c74540eb80e235ea055d52d1af500be01781bb21f502062148e84805f298c01781bb17a207340408d7a811b4a3c0df8e89011a465c5f0408d83c239bc6bd8e751cc606fc74480dd014600a40758089086e02ac36187032c8e3d3c68d808d0886071c73641e1837e3a24210841d17c23a14188922d006506fe6bd81630bde053401a4007a51e4c1a001c1e900664a3c7318f710f121ce43c984b70b1600ac17982011d0a07940df81e103623a240018d3709ea1ab400385650a522f441a0832d0482336a0f2d28f1cc63dc43c6879b03ca2f848cb8e891cea3a14b0f8d7a840308049478e63006646fc6f1831b037603b40f28e7b17c20814121854517a2512425d4205a98639d2100d28f1cc606fc102803303c20802102c1bb0dde39fa100ce89251e398c7b887891e9e12dc0df8029037610447379213244e110454e41e583c206ec73a81e51af507beaac843883cb0bcc5c180eb02c6226a0f0c2f3096e078406e8d7b03ca39d40758f710f261c7c3858ff52ac63a1468d86c32c8d07960f78009014607946f441ef814634dc0f2c429181d03b60f080ed16aa07940f4d3811c2507960f080ed16aa4a3c7318f710f1e1f8c3c48739005600c425781170c7206ec1798c4d0e3619541968bd119b651e484a8e6c83c3162c9478e6281db4a3c731811703c203b40f481e501ca35ea0f4ce6300b606fc98341e59ee21e243d695f90f1e1f8c3c9870b015a04cc09c8a7d0caa19e492c40ed822e398c0f08e131ee21e243d695f909ce1e4c380871f0046016c25783b50c9248240a282330242336c11380410dce03b403993072b42095c80181bf0112113c73740ed814a06fc73a80ed1af507860bd8c4c8377012c6bd4193885a3a242c48011248e3a2c0dd87e90325071e7a78f4d0ebe023414e84411a4e336a0dfc01117c2014c019858b1ee21e343cd81bb885610542168e851cde474c74441939ee20cea0c4c47102c5060ea2e823682131b7c02a86e308ea3ddc0188bd120da244c23a807d162e058c06e8f7700622f442048079009241b4b3b910908ba016c084801b2706142417b938f273a130c2518c6302d22a641c1416fab02058a090c271024105b6025803c82cb4414184416381ba18d2087c94101bb043c22e80dd00ea2c5c5318fbb162e01c4087845d01ba2c3a08fc3951af1043e86480dd0152043c58b811f084a254470c414396de048e76c83f11d25047e06e810f162e2dac0ce410f80e20dd406e959b007903f67bb906c81c32c5c14240dda0b22c5c06e80a91a4e5b5206ec0dd17a203740708a6281bb11c494780dd01522c5c4a8949e81bb18b430280dd08ea02a407e937d0ece039c2cb8433085e3d0420c847100e21b7c3718457077208141cc95431146293442a40fd81ba02a406d910509e60f44798831508e243fc16b95c281bb03f406e80a90b32411420440dd821e18b40548599050a198c693919f063217fc06e410f81fa560407040fd81525c5a070c0a90c5a5b5206ec5ad12ba5c0c872409385ba55c4ba0404b8126))))) (q (q (q (ReplayFast.packedGroup 6 0x109c5a98b4715ae1e343cd803e814f03fc59880010022014c01980a7000e000c2139449085610b45a381a7019e2d4c5ab858504ca2c8ca2b8b590d0603f207fc007000602a45ab8b0b0c3e015407140fd8d5a14a2053c0010dbe10b45ab800701fe000a042c42d16ad003e9098b4a800f164c003827504fe2c5c5708b31001e2d440dc8b592aaa021401980a701fa0bf4aee8b2281fb2cc417989d2814f09fc13a8d3a810b003c0008b510cd62d240038b172aaa06e45ac827f166209d45708257002237e40298b4715720214a3c873f0f2249c4a428b52810b0bec17e8f2b1645003e5a88007161609fc5988275000206e45ac95d5001d020e0088476801f1b8458b801100660bcc0c34007800e53e436f8cfe800f3e3401980010022175c370800703721a7c5ac8b3105e621ac58540079f76164c2e985a91cbd0006003800f00022c8c5a694f91662020c13a8b1715c20bf404286e1062629ba042c66b2aaa0c4c72b8e6b14a603f480e80a68107164c041961114b9020e4d6817d197d003e5a6808501062d3408a8b0b0c422d5c22a800e822b2c2c30a8b4d0c422d5cafe928f1cad021600186231615020e5a68b0b0c4248b45ab4001800257540009307179a39c201fce3f161500060038001007e003e0548b3100662d641798b0b0096037400780dd266500fe00080dd015206e422a81f116165a7cb3f832b1075000608a8129168e5cdc01f803316b212dc08f841f02522d1cb9b8b59006612dc5ab8b4d1ee2047c1fd87930e1600fc293859315522ae45858bb50c425584ab480ad23d62be404280830356176c2ef812f0e5e1f147d18001169e599ca00812b0b5253c2097cb5716b200cc5a68129168e3dc401f9737096e1e2408f8b0b0c4247ac2ef85dd0bb62ae45da9569010a0fec3d685270b262aa40af812b169e57e4a8f84e90a321f0c3f0412b8c8a04bc0f79401097a5a448fe411f96ae2d345a3811f169504a601f8b5700662d34585862108622ae41858bb5082e2d2cb75858712ee2d6201fcb57169a04a45a3803f16161884095969f162e038a095c5931562079c0858bb510c62c5c11a412996ae2d345a98033077e5cdc25987f70f1a1e6c21f8b0b2c3e491c5ac411fab562c2a08ac1b916a103fe0ca8b0a81fb166c26a867081f30bfc6f78de707d62c92060c475042a472436d83aa816f2c5c0b740959b1e1abc6c8408f81ba189a027c081006e4a3c7e1856f0056013c9c0856b21964d7406093232892023c04a91c3044a0cf204ac3a9204228f402c937128aa030202cd0212946072451e404f9f8615b40408055006e013c02c93852666019c05c4059809e015401a802b2e0e3f1c86591970102491c1549773264e0d2c1a297890ca62a14158404f80565c1c7e1856d1f8e015404080ff05525dccbc0834b019e0922015cfc30ada4a3c86591970102014c02a9247009e05a402c80351e4e10ac20a81f701f202dc07e8e251c6600ac1c487891e9a3d3c07f8d150ebe025414d86dd264103fe02a803701024e14095944881fb0654711875b1c6103e672a81951ca502de35480812196465c027805900aa00d4793842b251e00dc20a81f700a605a47e1856d0d5a3894719802b07121e247a68f4f012a34549c2818326660bb46eb40958ebe46b414d819e80b3013c94790cb296a013c9478d5b219635a40ea83ed00b1013e040804f03aa3f1c139830c80b33dcc01e404f9f8e4a3c8658081006e4d740298055248e5a6407e8059009e025405b842b294502de1ca94bd17be02dc37088bb02e203e205bc4e509c61eec810404f816e491c9478081006e01540298fc71f8615ac07e805903ba52f4b4c935d03a6013c2b6801d01fe1b849c28385022a095410c90e308ee00f208ad4bd2cfa207427188f30a12237207fc081248e00dc02a805321964a3c7e380fd00b25a649ae832701fe091416a90bd06d903fe48980d101d50166b4c80a301fe077405b805925e24ccc05c824506421a248e840598dc20e1408a821900b10456b3e8245103a4c9cbc48f3509c631f419c8a17109103fe01a80a3072a03042c192b92f024c9c29b86e12f120ce40cb40fd9f8615ac7e38081006e4d7406780c12892033c047924b2d324ae412a86dd23860c3c2a640f99316263c61e408188ea004403b80ab01f203f408586610dba0204947949f08d229ba07ec0f90dba004403b810b0cc200dc7e18fc72d320c9c2b6824504964a147ba40fb9c4a08fc6ad40f980ee004408580fb01f201dcb3140f980ee00441118367013503b60088077226d03ae52388f314da0c8452f40d5836a0daa04ec2270309026e04e8077a702012c008803d077a0044ad480eb0db20ef4203801101aa412c07692cb01d6298c3708077206a11d404d90c7214a0e541b580e307220532076c0eb14c61b84025801101fe03e405a80bd007a138433a83bd02524a3c79695a9083e056492384e30db20e0445d811e81d7298c0758011251e40d41d140eb802240d4075928f00964fac2bd85f481d740d403b80ab077a4a3c025801127d629ec283850909de15ec07680eb0e2e56a420f8fdf09c503b623a84ec819b00440258475019a4be2075c2230ba102ae008816c810300442c99402805f17bc32486ad0d9e264200fc4ad169e14445a84003805e384c9c0802f1c26000c74280a91d12) (ReplayFast.packedGroup 6 0x2df20ebc0030509075600194a2811f037c0474183a6ca060c61f41d38cf21f7c65741cf81060e8a03cc46b00f1060eb90803c801f072430d806d0305001e0078006811f003c04741cd801e4fca0b2c00f02c9072600786c8838f003c1aa4097801e025a0e0c00f0c4d034e00780d2837f003c18341bb801e133a0dac00f061106ce00797888207003c08141ad801e0ac20c0c00f0301067e007931c832f003c1c34193801e10ea0c3c00f2ee5061600781ce80a7003c0294183801e2a620b8c00f0a9d05be007947482db003cb37415f801e4fd20acc00f239105360079326828b003cbc0412f801e236a096c00f2e8504ae007885a8253003ca85411f801e5122048c00f0121045600792f08217003c42040ff801e4ca207ec00f28d903ee007889481ef003c11240ed801e2092075c00f104503a6007889c81ab003c43e40cd801e221a05ec00f10e502ee007883c816b003c43c40ab801e2212053c00f10ed026e00788708133003c449408d801e2232042c00f11490206007885280fb003c4534079801e22b203bc00f10fd016e007884a809b003c421404b801e22f2024c00f10b9011e0078838807f003c4484033801e211a018c00f115100be00788ae8057003c458401f801e2132008c8ab001f003c330809a801f0204076800f2a2e007c36c80cc801f545c00f800f013202aa007c077005600040558011001e0fcc046400f803e545c0668077000202ac1f783e900960044007810b1ae235bc05d80b5076e4622015d51719bd007e947801f0102545c02580ab00ee004423a810b21a602f46ac80d50721007e055847501f602ac025807707de2c22007c07700224ea2001d263006201dc03c804d001e01f414080031b9a007c9548109008e59dc0d9944b0066532c6c6830907ae46d4b578dcb24fa0bac6824003801e00c403b8079009a000c6cf92a9003e0424023807d050259dca2580331b320c240d983d7236a3604b578d9d24fa0bac67e400380061b840174003803e003c03b92a9021200c403c804d00fa59dc7bb8bd1005e41b401981b305020f8c023804d0092356c6c894cb000635bc36c82f10d6203dc48a40038056070400194bd1f26138c0754033803e01dc9548109006201e4023804d04ba11da017c3e3001e01dc954803100f2011c026804900fa0a040178d5b1b221a0c4f191bd05e217240e08d6e805f007c03b92a9021200c403c804d2cee06ca00fc077006201e4026807d050201d2007c03100ee01e4026807d050201d403b92a902122f445b880772552042403e8281001e00c403b92f124c6431c99386dd0d42001c147400f80ee4aa4084932700ee4aa4084800f003e16742cc828f0dba1b84003401f801e01dc954810908ee00c403c804d00fa0a045e881d7080a1b842d785070a12569c2be400f88ba01dc9548109006201e40248bd1062e01dc41f805b179604b44454003a97a1994b5787d507c6000a003d7890ca65e02001ccc3186a367c7a88d48800300040078b47000610945ab40039616001c001861f0b02003c5a3808515720004211840f16a62d2c2f086eb0fce1fb47a7870923be2d3c265803315620c2c8d5400f810a2ae405380a916ae007c7e787891e9e0efc00395a1001e349c003800315c216940428ab9014e02a45ab801f1f9e1e2c3f2802f0b0a2c2c07391da803f029c5a8801f00660a9c543909d16b1007e05384b7003e2d62017c0ff010a2ae405380a916ae3f3c3c487ad0636000422e80e9007e2d4c0178133054e5d345438b590d9e2c8c5a786ad2302571449a402f807e2d4c07480851572029c0548b571f9e1e243d6868106360004008845d0066079c558802f10be2d642ce85110ce22d3c31b95252b7900fe0428ab9014e02a45ab8fcf0f1a1e6c0038003000210445a585e1007d03a60428ab9014e02a45ab8fcf0f121e4401483af000e000c07484d309a212f40198b59169e18e407e8af928be16cc8db40fd814e02a45ab831b000e000c2c283af010a2ae40008aa9050e0414591812115c2089c2d287330bc203f2074c0851572029c0548b570d020efc003800316a603a454385110066079c5588b590d9e49743568af90a76142c631837281d32d4c0428ab9014e02a45ab8fcf0f1a1e6c0038003169e03a45ac8b0b0c3e3f12074cb53010a2ae405380a916ae3f3c18d80070006192426c803315623ef4585878d0f361e4c38587890f5a38fc408856701d24e94ade40ff800e0efc74f40fd88222d2a053cb31014e00cc07e80ff16b212dc17989da81ff2d4407e80a700662cc408a80ff05ca2c8c3a780cf262104562ce808515720c445a984ad056a2d3a07fc9db01fb021455c80a700660c445a9800101fa10a45ab40fd8946021455c80a700660c445a98007000616141df8fcf0f1e1f8c07e84d11d3d03f6598800700062d6434182f3237a1a8432a84bd169d029e59880851572001c001803b21362d64341922d16ae029c86884a31f9e1e3c3c687e30f3603f45a9959323cd03f6053803b21a2134c5a840a7810a2ae4014909b16b22cc459182e7245a2d5c31d84f516a603f45a784c7000e0efc05391a91d3d03f600380030d0616141df84ab202e1d842738cd715c1003e0428ab900021104227800e814f001c1df95a0810b000404280a715f2178c00380030002004402980330856)) (q (ReplayFast.packedGroup 6 0x54c59c8127013e2d1455b808b1f9e1e34208879b166e17847a5817482a70efc2f78127013e2d1455b808b098e11740a98fcf03de1e3c59087e302ce05d62b8800082a7022c80884a30bde0efc0048438813f056c0454065894600241df85ef08720efc6e880050946002459b8ab70052022c2c483af1c32028438591ab034e01943548f470882349c3b3808280cb00145a08b3b0bc202242a881a50a16499ca7f8b211e9e1bd4115863f0fce1ccc2da86ea801310441df8065013e022c59c803b02a6002409291e902e9054e01d80650bde02bc6e8812502a505d61f08b3482a7027c00e849b02ea0af2057c00501cd00d6aea80351681022e1df8169015e049c55b808b1f9e1e245848f4f00e209d402e4127877e054a06bd5571c323b6c2d5859306f102be3b380d7168a001405740d782d22ccc55381270002054c55b8065050e035c590817186ba0b6c149945d046243cc193412782d22ccc0938ab702a7054c86580e682a732d402a8b41032a2c2209ec00516822ccc21583ed1671039e3b380af96822c2407382852585022e59984a3096e12b400d8b451676001409e4065966601945a28005011602bc25184ad00362cec09ece1909de1a3c08340af81162ccc55b8af70bc601945a2800516820fb404385890bde3f3ca3f86e9049a55a43c4878d0c3e06bc0d581b11e9a1e6c96091fb01921a9c387408b80ca2d140028b4115ee178c55b8b33011600d4a3f408b96662adc57b85e3005201945a2800516820fb459c858901164b0452a874b1e9a1c2437a87e7237247ec7c48e3f041a0f8c29c870d167e484c2088b3681172ccc55b8af70052162404587030fce46e4acf8f88811701945a2800516822adc57b8b33011600d4241408b95ee2adc0438f4d051605a40328b4506a6499c5908357231a3d3c5998029000a2d041f685890192567c116805d1c322b7c00d954f0ef21ca42528b3a80cb2adc57b8b3324fa2cfc045816900ca022c57b8b33156e49f404385e3005216242f78fcf28fe1ba412695690f121e340c78f4d015e4b0415d80c908da1ca2045cab715ee021c2f18b33096e3dc4a3f95690f123d34acf92c080cb19242518dd12e9a15c4590813d0001017670c949f2aae349c90c8b3680132c24004861f03422d02004c5ef156e2ccc0148b3b00ba489c0719359166e00245a2972d0822293406a4009800a00240b18411167d01765998b3b1ba212940028b3f293e2ccc2088b370f4211040fc4009956e00145a0859d001206c484c816880132ccc55b84a51f9e1e343cd87890f5a149c2f7843f087a1604126809f1612187c71f8de901c600242388486806b187c584400b8c2203241ce821b0ab6004c840923b006a1f2c3eb805d00ca3eac7dc87ff0bc6021c005808b02a614c2005d5450de64834005873e82a703240c7818b053d05362df88e31c4d051636c89e2825348f423341058db61b7c33740f380e243044d640df8692422206cc03b23990016a7c800480a3089c02840d78b0e0412047c5d702e101d616088c0806b11bc06b80f2805b2b1c4648c32802711bca2194ea800f03740b080d901ba001cadc85e9002606d4871928f1a660caca6b8a39007a10a4782802d02da03742f780e321022722016c013007a036494780dd29ae001c51c8d33085248b4272401381b2037400395b90bd234cc19594d70b1a174c08a818721c65d3c13d81dc800f037406c8ed529ae02a40168007006a01c40eb8d270dc2045406f8012806b000c00380350d1e05e201ad22d0006036401a803d085a104c06e842929ae00b405480070d424a3c03a87bb09de075c1ee800d297d01d6a5e84e30a3a1b842b0907115062a242959156806b000c22e81e4800f00b403a80dd01b2535ca29845301be04a40ea80dd006a06cc0b085bd1dea001c0a6407581b2037403a832b0dc901d601680a900ea075c69380d90b320514212808e828b0374b528608825303742ca408f81ba10a401680a900ea075c06c94d726e21eec02b8ed50b32004c40a9457213250da03ac0d901ba3b54a6b801301525c5c06c80dd005a4df494794d70152298c9b88071062e0c7ca5a402d80ea10b406e8429010600b40e0922d073100b6047842d086600b2047c58301ba05840a98129028a023c0e78083077e06720a9c03d08521094a4994cb20425abc0d881bb0b91051606e86e1022904a606e81610b06036405485ef0252054c03881d7048a06cc0a286bb0299054e06e8161007a10940f0412981ba05840548153036a00f4212812903ae1d32094c0d901ba535c094415381ba058406c94d7015201c40eb81290106054c20c8597085e06a4bbf82030a4645340018ecc835301c406e80a9038d04a606e808f145e070206cc0cf01ba07a40da86d903ce06a40e080d92d2e1b0c09485832baa401a0f4c1e70db2173c2d580dd2d2e1b740d486c3019e48b40f4818702c2020c08f82d083cf1b0c36c80cf01ba079c07185830d8a1b7491680ff0b7a465c6078c0683d3037404786dd0229079e00181e7251e40820f3c0a92072075c35e86010c0e1b642d6857d0d8a079c32382e30f76403a0f3c6010c0e02a481c81d7019e1b0c35e86c50b5a50040ea842d084a254c84c9007170e55fc4b541e5a51e528a0ead28f03a907860019020839f037404781ce83bb117c041819d077e) (ReplayFast.packedGroup 6 0x144694089800a2a2a01fc005007d021e0028960810700144934073800a24f2033c005152101960028a4880b33eec016404b800a01c407181b701a61b841a281c908de06b2022d28f0dba012cabf80cf0a9213740038053087e266402290990ada549c7eb80f7081a11447aa404b8096016400280cf005a025c06940598096559402c84ff005a033c36e806480b3012cab286d90a0d012e2a484c3019e5d62022c53f008a001c3674045800a011424886dd00b2034c02540598dba1b6402280cf00b2019600280b90b064bb4bab826c80b30114248804b819e3f5c02040458a7e45a436e832680834a3c016c067008240d4016804b008900b6020903500ce012c02c8065005a0bcca464059800a010481a804b170e05c42c98007295e527446e94ab0b5219ac2e98059217e23ca02cc5cb012617b422790f4809700142c9827f17ba012c2e94041800a019c00185e529460bcc17a94b52d6602a40068e6500b25bec821807302e204840418b0d19f6363466080410452021c38187e723c2455c0da844108220034b7a800f026e3242043c5a50e722514906814b1b0d020e82182f3296a02a41d78f710f121e4c38580831636332c6828041232204dca9040839ee21e241d7800d07e25b1456d82291966178c2d288e480e7019c2f282ed12362b9469840598006013c7e1856b00b1019e9478067000654ea033d035251e370c51a80658d3219aa02ec0050105015600281be80a300140da404b8b5252aa021c00d08ba187478c892d0305008e002819f0172019c0f5400d801a000c58e400d801a008c6c78df91b81008e00683f12baa372a006c00d004653e46e54023a51e000c52c400d9b8200146208003163a35ac0bd8023001a5a8cafb95e31b72129c6e78cb11b8e045c179817d02920e9c66687190a1a010412f86fd1b4a01cc20d840f047500360028c411ad6000c52c8dcb0372373c179910b0d9a363c58e817b02fa48248df8317022e35547c98db8800b1b7c0028209000a3eec001800d00e24082006c043001a058c23880052a720f6a021c005045d005e06380f4800b015400280430dbe005c087845d0429010e00286e30dbe4224489800301c24a3c0878b170085005e001928f000a2c5c0878471204228f4ba780db09de349c15682030096043c9478003162e11c48108d2703ae001436d86df055a514c4da953b01b6139c51e84ef01ba005c52c904303461794b7d881f00a20fc43fb968d1629003e6c183f116210016947800f00062c5c087801701ba1854b55805d00ca10448ab9043204228f452c955701121b7c28485070946001414c96c4800b021c2f18f8928fe1f9c3f68b0d1b0e33047a687390e120084020920d038616947ed800505f6351c4a2835323320f0a044c4ef0dbe141a032c10f162e119202ec00f00062c5c51e80dd087a1b6c00780dd002e000c52c8b172086017430a970d2a76485425184bd09a61794b7d805107e2489c5884051961a361c6c183b50c72045c02882711981017600180e1021e5604001800f162e25446ae400f8dbe003a025d24d08221482007c05d001d010e23881f8801f0194007800301c22c5c3718043016e1b6c087801701ba10440a18afd01ae012c5ba94571d2e244a025c6830d5a2a4c15b804a80cb003c00180e1162e1b8c02180b7002e037421e95191c322dd4341815e8087000c070800f162e02dc78f400f8006043c02e80e108e21b7c371800f12a2006a007d19f08ba12fc28389eb001d005e58b81890086019458b80af01c2349c9479021002e2aea021c065162e075c0328d2702122c5c0b18b172cf208e40608615162e022c2938411084640840218b7916ca02242c48aab0052489c69587e70946069c7a794ff0a161b6c2a8404380ca185458b8e190182095c01080e50086027c04485d5242e5bac38187050e16161c2c48f4f0eb21fbc74a94ff05960b242ae8445088e0e8440187510545027e74e8ec88117030430a8b1701162e4c0918ed70042039420795f71dc62ddc788408b80ca028c0608615162e25445a08e19081e5a8c6fc95f71c62027c04540438042030430a8b1704ae03741148087090646e474a87050e161c1c1d880430dfa1fbc37680731f12044c0bd8e6501b22b3a060c065162e03744a88e50815f0424032d28f00c9027e010858710263c0c072820e8117008469596eb01ca4102032c055162e019402e8d8c80cb0374032805d013e00a430a843d162e372c6d18589244e022c695409f962e01745e1408b8006128c0d38a3d020a3dfc1b84065962e062413e8b1702c6104402e8dc51b1a019430a8a3d2042022c682924d2b661934bc8408b978600a44aa945f034e4244820405d962e058c22e805c80cb2c5c0b1845d01ba372c02ec6e30dbe030201ac6d919bd0026115863f0e6500160d8802723210006000928f166500060008007168500060458001167e049c55b802900122d140ad800516763d3c25287890fed00260008b3f09620022002c3bf024e2adc002805d015d00260938ab70052000459f87f70f1a1e6c04580351f89000604580530002022c1df8ab71f9e1e247a795d500ba039a000c001077e374409e80648003022c2c483af098e04940938ab7013e2d140a9800900362cdc2f0974d02aa2c84000822b0c761abc7a38f7908820f2c0de8b3482a7))) (q (q (ReplayFast.packedGroup 6 0x23402dc60f01fe41340424055805e01544d285c101c5015603882110ab61f4438880f501861e64026c3c70099013eabb800a809b01c4130805080030004017c46900f1000653189a500020be404f80d700de0132000c07102da0004017892920aa268413740018016298c4d2833706a24d3c000404d86a20002023d44711dd010e70c8b7505ce03e201bc07f00b900d6af88fc7006a0e140274035806a066401b800b05d202a4110827f248e038c0258043024100de7f08035823e00dc048836a806701c4047401f849e002a00cc65709461a040198019006a007c02a8479093a017c083804d00b6025ca7580750f9e248c4048345008d016e32b8019006a015423c8681094600cc24e805f009a086c33c914f244a11bc0678072809b013402d405f85ca033c337823c809b19e4343880d0f7e13ac06781ed244a020200fc0350032195c251868100be016c02680fb2286041c4068807069e1efc3b5847b2202007c16681230215017e32b805f012623ac3e783231012321a02ac0350d02128c00c8505006604cc067866f251e5a6a023c68b0b7e238201ac019006600d432b84a3008e04bc04588cf00ea11bca75892106b21f4c18d8337118e216487980151185006600c80cf003200cc01a84a3008e022c03a86dd1241006601a85830d02195c01984a30cde01ec05d80930f9e202400c88eb02ee04cc251850900aa13ec777805d08a602840e5854528de2192050c4a3233e170a03dc6810cae01ec4758323190e20343e98093010214cc02a85528127086ca7593c300e501ee25194168067195c251805f00f6024c0b685570f9e1f5c3dc88090f0a12e400c847900661a040508787282e245a050d417123900ce049805f0d0200cc050807300ea24aa050c68100be024c01984a30a0a195c337811d02ae01ec0b685570f9e1ee425c84790f6e0efc75481d90fae1e1401a8787010611bc0504033810200cc07e93e0812702ec32b807b0436155c3e78809003202cc049805f0f7212e423c84a30d0219bc08e8157014a076ca0b80b3043601ec251868100be19bc32b85050162025a059c65700f6086c2ab87cf10120064475807b08de195c10d85570f9e1ee425c84790f6e128c340805f0cde04740ab8035014a076428480a1877e001c78787651dde00a42088ee101421c2c8d540b184c60c6c0fd40a59e12505c282407b80be14cc47e4075866619a202fc13b006b195c0a0853509461a040d38157023a19bc35f8509194900661918c86802b0aec30887530ff21ffc08a8628801702f4474806d01c602f4474801913c60a5c4cf80150016275c06e807b238e43cc4df40278be217cc7db87cd0fe21c9c3e587c10f4a524494f86a5260a414c0138135014a1adc32a86390ffa3d3c3d687370dce484424283cd08cd006600586e113ad005600589d70dc2046400a800b13ae017c4ed86dd256a573200ac00b13ae1b74bbe400b80be276c05e80e301ba001c1cf82c3089a00d400580b32ef9002e07180bd0586037400c80350a4e0e7c07180bd0586037422688e900ea20a441586d90cd2251c005939f06de27fc4df8015262e02fc791403581c602f416188e901de23a41cf80e3017a0b0c06e844d00ea03844df8397273e0c6c98b81fd002a418c01a80cf13fe02c41b780bf03bd01d607180dd017a0b0c1cf9361028d017e07180e9017a3edc3eb878500be01d433f89d680eb017c4cf80bd01c61b844f1829711d1017e05e805f0b0603a425180e300ea0dbc83189d707161b841c289e50a1e444c4ea407580ea26fc08289d70dc21b7487989e313ca04344e9410581d2038c05e8fb70fae1e1403a89bf00be160c1cf9063058651dc18d931513c61b6405889ff11d24e7c98b81fd020a077c077c13301dd041603a89bf0636005402f80bf0b0503a6299805f0b06033c4f2407580be04ec03a853313c901d603a80e181c603744eb821d0ab21f2c7d5829b02b20e5c18d80bd024a4d8203ac29b0dc204144f1405f80be049c4eb807513c6084407180dd0a6a15643eb8785034e038401a906281c3275c07480e12125049e03a86e113c5017e03a8144802f017c00b41258c2201ec91d90d90ffd01d609381250422038c06e85350ab21f443fa80bd105620a44e9813100e2267c2df8075299a1a14306860b0ca2192a098c681020a43cc9764127824a084407180dd0a6a15643eb8785017a274ca3b89d7024e43cc082412780e2038c06e80bd029a267a092c21101ba14d42ac87cf101204949d388e8824b16f4071410581c616f40824123870a5452090c1e30079045e1388252813b2c340738cc1082202746c141158b6208e40eb40f381c611bc04d40e783ca03cc08a80f3293a00f408b827f01cd045e57f8d9681e703cc947949c81e7045caea803d02424a3c079412183722c7caea8ac700020bcc06e803c822f015401e40f387de30cc0bd8d5a800b00140794115800a2f72089c00502c9043e00281c681c7001407140b9800a02e2081c005020501e60028078821300140cb4105800a064a07fc005030903de002886681cf0014b9540e5800a0582047c005011d038600281ea81bb0014b4240db800a04c206cc0052c1d035e002938681a7001408a40c7800a03fa060c005120902de0028a7e815f00144c1409f800a2a3a04bc005126d024e00289188117) (ReplayFast.packedGroup 6 0x1400b800b0d2e00b200bc00b003a005c00d800b003a005c947801f02e6000c13a9397171d005e0028016803b002c0eb80250042006c350909b0039009601292ed00064a3ca5a4025800a075c0058003251e52d400ed28f0006007c00e80d1005a4084088830280434bb400d401f808e4e7c18e401dad66179417794b4802f06e4020400181be000200ac1130001004e14d80d2801f43cc000400d82da038c0728038801311bca7587d300290006000800d001e1b844e24001801e000452086d90011003e0098009001d004e009821d08d2005c00e85590fae1e14005837f227e418c05d401d802e0e7c00e852b01a601d44e54017803a0e7c067809901b6242400b9608803b004c04d85830db253f44e840178662002a009c01300ca1b64009800900c9004e060803f038a002a000c00100261b644e840138dc20032004c0091266000600089ce8013004c04d800900022404067806322cd00260048907001650d404d401380260e7c0af8907013624cc1674013819e026c0798013003e230a009d363067e19a43eb80cf0f0a021c9dc800a802304e419c800680030004007c00d13a100060058001133a239c19c80cf0b0604e4003834501e60aba006c09b139e038ca7587cf101216f400586530d160ce40844009819e258a000c257133a0004037809a8003038c00089cf133a16fc038820911b1000604d8001133a01c4531825b11ce0d1c035801116110006000899d001200fc235894f018100264ce800100160cbcaa34007803605a4002c00d0012134c26b8053000a00ec96b922d001e266421f8007029e0174203824700261b840694013803a091c125810e800f48b400484d300a6135c005843f1332003400795572baa001c001922f00850026004800d001f000c84c92bb25ad0036025800480133d4caec974d0016001c0018df900862b1402b85ad26e22054152801302ad001e34784d90a1100160298003000e57546fc80052041001e00180e709a65d340298003000e0034aea8423208640840288411088200840048b1b1b1a354c6db8da3004a08ac08d94ef00c23242004d5d50006134c211902100a20084220841100a6410cba68007001a5aac00780170766178490987a107e21bd42da8b1500122c1a010c4d32351005e0288441000e5aac269974d00a6000c0068d83161a2edc6a392e324263d1c01087a30f3e1aa438587b12356069c2a8850b002e361c2b8815b012a35ba00bc0030c7e046c04e83430911004e7bd81d1000b001c01b843e8003000436c800480230cd40054005934a00f4009802f002200144c08a8d124a01ac9e8800a800b00140338013119600f49fb8557015e1f3439380830322002a002c005094600440178013119600f49fb85570fa21fd438887cb0f821f3c3cb8071134a005c0658073292e170403783f91f9e00c43c4927320a5005e00880131196269401389a5009a004c4c288cb007a4fdc2ab87d1005e01c400887f501960f1c540958907f656c42e08150800b00440178013119600f49fb85570fa21c444d28017130a2a24002892a802f004c01e88cb27ee155c3e889a5005e01c43fa87cd0fe2005c0448981150617040a8804e804f01bc8a04017802200bc009803d27ee01c44d280171196155c05787d10e22016c03940178026232c01e93f70aae1f2c3e090530766004401787d10e221f3439387cf0e4600040388681134a005c07188f3106601ac0c8847d1e6607d40bf81af004e1a7200bc013119600f49fb85570f961f0482983fb002200bc3e887110f4a01c44d280050106423400b891f120256241e3934f2281005e094926c800b01c4035867b0cba0012008c0130092232c01e93f70aae1f2c3e080110056414c1fd82f9005e1f443fa87cd0e4e01c44d2801708823e84a4b808d2b120f1c8a0806929de00a200bc05d007a0044009804911964fdc2ab87cb0f8200ac82983fb005e1f343938007134a005c051802982564a7a00bd3ff0319004e01781a7007a01c44d2801701b205bcb3894eb0b8201bc3e787d100261e5c38887f5018a0fe40398c1f292d005e01781a7007a01c44d285530f9e1f443cb87bd0e221fd403c8089151a004441a88370b82015410d806f0196005c03994c7002645041fc86d50c1a03140148de9212e48dc381816b079d01e60b6802f0aa61f4438881a700e2269401880b500e701bc07840318aa61f4438887cb0f821f3c3cb8071134a00c417c806700de1a9478b80f5016e030c0f980c52a82145c1fd845b078e0fdc1fa85bb0f4237a425596e68063154c3e887f50f961f040008071134a17047d09497298e183c02d80ed01d600ac056808d010a01543818f4f2f0a484c28a8479090211fc018807d220a13fc27b405b8b82531c305860f0aa61f443fa81510f9e1e5c037801307f207cc0629541212e3da48ee40558b7217cc315403da69e00f2026c06700562904a75846f1ff900f6038805b043601544d2802f0ab61f4438880f5018600f4057804d228100f6038802f00e6066c0898051007a151407f905d0f763392039c05b00aa01c40398075a0a20142039c0af12be017e064801280b7269417c805b011a40c405d405b80e2269417c85c1005e0be40b68799298e0f1c02d405580e226940d3821100aa0be4015812d10421f443fa802f0b821e647d09241078e)) (q (ReplayFast.packedGroup 3 0xe005800301c6000400d800d0016002418d834508de53ac08087cf1012005447d801911d623cc0098c86802b0024025865a80271924022400981c6000400d800d001611bc004800f0dba266a006c0010026012c1a2800d022e0052006c00100260d2c025800c80270004071800b0026003c10d846f0ab61f3c404801b002e038a00dc6e10001005e685864f0301004e00480e2801b038c91d80f7042601b40718611001a5254055400d80be038a000c0010016000e038902925ae0162000c0030096000c00980b90016008c06780e50b0600449a180c70002040a001c01729f200340018178801b005c18d928f001a) (q (ReplayFast.packedGroup 1 0x38c00080030176006c05581c9068a003c1ce861100160ce4008815d000e160c002813f019e3f8401a80d5019a0dbc053904f0d4e07340e992b500ed) (ReplayFast.packedGroup 0 0x1b0066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30963 : (runProg 6 (evenMask 217) (s30963,get4 s30963 0) p30963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h48 h76 h82 h86 h88 h90 h100 h102 h112 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s30963 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3848,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z747 79),(R (R Z5365 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1896 u38 38),(R Z7022 u44 44),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2787 102),Z7620,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z194,(R (R Z4794 u22 22) u86 86),Z194,Z194⟩,⟨(R u82 Z1012 82),Z5731,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2095,Z7133,Z2095,Z2095⟩,⟨Z3071,(R Z7725 u44 44),Z3071,Z3071⟩⟩,⟨⟨Z392,(R Z4955 u76 76),Z392,Z392⟩,⟨Z1350,(R Z6788 u44 44),Z1350,Z1350⟩,⟨(R (R Z2289 u100 100) u112 112),(R (R Z7406 u44 44) u88 88),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3359,Z7840,Z3359,Z3359⟩⟩,⟨⟨(R Z588 u44 44),Z5143,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1516,Z6866,Z1516,Z1516⟩,⟨(R u49 Z2542 49),(R Z7522 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3886,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z787 79),(R (R Z5406 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1960 102),Z7070,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2875,Z7648,Z2875,Z2875⟩⟩,⟨⟨Z244,Z4835,Z244,Z244⟩,⟨Z1154,Z5860,Z1154,Z1154⟩,⟨Z2135,Z7160,Z2135,Z2135⟩,⟨(R Z3121 u123 123),Z7750,(R Z3121 u123 123),(R Z3121 u123 123)⟩⟩,⟨⟨(R u65 Z437 65),(R Z5005 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1397,Z6806,Z1397,Z1397⟩,⟨(R (R Z2344 u111 111) u125 125),Z7446,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3432⟩,⟨⟨(R u79 Z658 79),(R (R Z5195 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1617,Z6891,Z1617,Z1617⟩,⟨Z2594,(R Z7539 u88 88),Z2594,Z2594⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4737 u76 76) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z941,Z5463,Z941,Z941⟩,⟨Z1977,(R Z7093 u88 88),Z1977,Z1977⟩,⟨(R u113 Z2946 113),Z7677,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z294 u86 86),(R (R (R Z4905 u22 22) u76 76) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1201,Z6727,Z1201,Z1201⟩,⟨Z2165,(R Z7310 u88 88),Z2165,Z2165⟩,⟨(R u128 Z3216 128),Z7766,(R u128 Z3216 128),(R u128 Z3216 128)⟩⟩,⟨⟨Z478,(R Z5059 u90 90),Z478,Z478⟩,⟨Z1414,Z6826,Z1414,Z1414⟩,⟨Z2381,Z7487,Z2381,Z2381⟩,Z3506⟩,⟨⟨Z697,(R (R Z5314 u22 22) u86 86),Z697,Z697⟩,⟨(R Z1737 u38 38),(R Z6955 u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u36 Z2666 36),(R (R Z7559 u44 44) u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3733⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4763,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z980,(R Z5539 u90 90),Z980,Z980⟩,⟨(R u36 Z2036 36),Z7116,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2990,Z7693,Z2990,Z2990⟩⟩,⟨⟨Z353,(R Z4931 u76 76),Z353,Z353⟩,⟨(R Z1287 u81 81),Z6768,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2186,Z7358,Z2186,Z2186⟩,⟨(R u128 (R u127 Z3297 127) 128),(R Z7811 u44 44),(R u128 (R u127 Z3297 127) 128),(R u128 (R u127 Z3297 127) 128)⟩⟩,⟨⟨(R u15 Z513 15),Z5099,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1481,(R Z6843 u44 44),Z1481,Z1481⟩,⟨(R u49 Z2513 49),(R Z7505 u88 88),(R u49 Z2513 49),(R u49 Z2513 49)⟩,Z3555⟩,⟨⟨Z719,(R (R (R Z5337 u22 22) u86 86) u90 90),Z719,Z719⟩,⟨(R u36 Z1819 36),Z6989,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2706 49),Z7584,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3860,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,(R (R Z5370 u22 22) u86 86),Z758,Z758⟩,⟨(R u102 Z1906 102),(R Z7028 u44 44),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2801 u86 86),Z7632,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4799 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1046 u22 22),Z5737,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2109,Z7138,Z2109,Z2109⟩,⟨(R (R Z3096 u44 44) u64 64),Z7730,(R (R Z3096 u44 44) u64 64),(R (R Z3096 u44 44) u64 64)⟩⟩,⟨⟨Z401,(R Z4965 u76 76),Z401,Z401⟩,⟨Z1366,(R Z6794 u88 88),Z1366,Z1366⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z7422,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3378,(R Z7845 u44 44),Z3378,Z3378⟩⟩,⟨⟨Z618,Z5170,Z618,Z618⟩,⟨Z1536,Z6871,Z1536,Z1536⟩,⟨(R u49 Z2547 49),(R (R Z7526 u44 44) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4257 u22 22) u86 86) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5415 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1964 102),Z7075,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R Z2884 u64 64),Z7653,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z269 u38 38),Z4853,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z5985,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z2143,(R Z7165 u44 44),Z2143,Z2143⟩,⟨Z3177,(R Z7754 u44 44),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z447 65),(R Z5010 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1402,Z6812,Z1402,Z1402⟩,⟨(R u48 Z2349 48),Z7452,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3455⟩,⟨⟨Z676,(R (R Z5202 u22 22) u86 86),Z676,Z676⟩,⟨Z1644,Z6898,Z1644,Z1644⟩,⟨(R u113 Z2623 113),(R (R Z7547 u44 44) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4744 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z950,Z5507,Z950,Z950⟩,⟨(R Z1998 u47 47),(R Z7102 u44 44),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2965,(R Z7681 u44 44),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z308 15),(R Z4909 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1205 u22 22),Z6736,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2170,(R (R Z7315 u44 44) u88 88),Z2170,Z2170⟩,⟨Z3220,Z7773,Z3220,Z3220⟩⟩,⟨⟨Z483,(R (R Z5075 u22 22) u86 86),Z483,Z483⟩,⟨Z1429,Z6830,Z1429,Z1429⟩,⟨(R u102 Z2391 102),(R Z7492 u88 88),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3521⟩,⟨⟨Z705,(R (R Z5320 u22 22) u86 86),Z705,Z705⟩,⟨(R u36 Z1770 36),(R Z6966 u44 44),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2686,(R Z7563 u88 88),Z2686,Z2686⟩,Z3756⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R Z4768 u22 22) u86 86),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z990,(R Z5569 u90 90),Z990,Z990⟩,⟨(R u48 (R u36 Z2047 36) 48),Z7120,(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,⟨Z3005,Z7698,Z3005,Z3005⟩⟩,⟨⟨Z367,(R (R (R (R Z4938 u22 22) u76 76) u86 86) u90 90),Z367,Z367⟩,⟨Z1294,Z6773,Z1294,Z1294⟩,⟨Z2205,Z7374,Z2205,Z2205⟩,⟨Z3318,Z7822,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z524 15),(R Z5104 u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1496 u95 95) u125 125),Z6847,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u49 Z2524 49),(R Z7509 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3566⟩,⟨⟨Z723,(R (R Z5341 u22 22) u86 86),Z723,Z723⟩,⟨(R u36 Z1825 36),(R Z6996 u44 44),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2733 113),Z7589,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u48 (R u15 Z762 15) 48),(R (R Z5394 u22 22) u86 86),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u102 Z1952 102),Z7034,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u63 Z2815 63),Z7639,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4810,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5751,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2116,Z7151,Z2116,Z2116⟩,⟨(R u128 Z3110 128),(R Z7736 u44 44),(R u128 Z3110 128),(R u128 Z3110 128)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4976 u76 76) u90 90),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1388 u95 95),(R Z6798 u88 88),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2304,(R Z7429 u44 44),Z2304,Z2304⟩,⟨Z3395,Z7850,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z622 15),Z5177,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1549 u90 90),(R Z6877 u44 44),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2570 113),(R Z7530 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4307 u22 22) u86 86),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R Z5420 u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1968 102),(R Z7084 u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u128 Z2899 128),Z7664,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4858,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1187,Z6713,Z1187,Z1187⟩,⟨Z2153,Z7169,Z2153,Z2153⟩,⟨Z3196,Z7758,Z3196,Z3196⟩⟩,⟨⟨Z455,(R Z5039 u76 76),Z455,Z455⟩,⟨Z1406,Z6818,Z1406,Z1406⟩,⟨Z2358,Z7461,Z2358,Z2358⟩,Z3462⟩,⟨⟨Z689,(R (R Z5207 u22 22) u86 86),Z689,Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6938,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,(R Z7551 u88 88),Z2647,Z2647⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4749 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z966 u81 81),(R Z5514 u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2007,Z7108,Z2007,Z2007⟩,⟨Z2977,Z7685,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z331 79),(R Z4916 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1259,Z6742,Z1259,Z1259⟩,⟨Z2174,Z7329,Z2174,Z2174⟩,⟨(R u63 Z3237 63),Z7781,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z503,(R (R Z5081 u22 22) u86 86),Z503,Z503⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z6834 u44 44),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R Z2397 u112 112),(R Z7497 u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3538⟩,⟨⟨Z710,(R (R Z5326 u22 22) u86 86),Z710,Z710⟩,⟨Z1808,Z6975,Z1808,Z1808⟩,⟨Z2695,Z7567,Z2695,Z2695⟩,Z3761⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4784 u22 22) u86 86),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u82 Z998 82),Z5606,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u102 Z2059 102),Z7124,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z3015 u90 90),(R Z7713 u44 44),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z376,(R (R (R Z4944 u22 22) u76 76) u86 86),Z376,Z376⟩,⟨Z1301,Z6777,Z1301,Z1301⟩,⟨Z2219,(R Z7389 u44 44),Z2219,Z2219⟩,⟨Z3324,Z7827,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z551 79),Z5115,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1501,Z6853,Z1501,Z1501⟩,⟨(R u113 Z2528 113),(R Z7513 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3581⟩,⟨⟨(R u15 Z731 15),(R (R Z5351 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1834 36),Z7000,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2755,Z7595,Z2755,Z2755⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z766 15),(R (R Z5400 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1956 102),Z7057,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2866,Z7643,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z233 65),(R Z4821 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1075 u81 81),Z5836,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2130,Z7156,Z2130,Z2130⟩,⟨(R u128 Z3114 128),Z7740,(R u128 Z3114 128),(R u128 Z3114 128)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4988 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z6802 u88 88),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R Z2319 u47 47),Z7436,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3413⟩,⟨⟨(R u79 Z647 79),Z5191,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6882,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z7535 u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4733 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,Z5436,Z917,Z917⟩,⟨(R u102 Z1973 102),(R Z7089 u88 88),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u49 Z2920 49),Z7670,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z284,Z4897,Z284,Z284⟩,⟨Z1191,Z6720,Z1191,Z1191⟩,⟨(R Z2159 u44 44),Z7304,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3201 u64 64),(R Z7762 u44 44),(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨Z471,(R Z5050 u76 76),Z471,Z471⟩,⟨Z1410,Z6822,Z1410,Z1410⟩,⟨Z2367,(R Z7469 u44 44),Z2367,Z2367⟩,Z3498⟩,⟨⟨Z693,(R Z5228 u90 90),Z693,Z693⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6950 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2660,(R Z7555 u88 88),Z2660,Z2660⟩,Z3710⟩⟩,⟨⟨⟨Z139,Z4753,Z139,Z139⟩,⟨Z975,(R Z5521 u90 90),Z975,Z975⟩,⟨(R (R Z2028 u111 111) u119 119),Z7112,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨Z2984,Z7689,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4923 u76 76) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6764,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2178,Z7343,Z2178,Z2178⟩,⟨(R u128 (R u127 Z3291 127) 128),Z7791,(R u128 (R u127 Z3291 127) 128),(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5087 u22 22) u86 86),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1470,Z6838,Z1470,Z1470⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),(R Z7501 u88 88),(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩,Z3546⟩,⟨⟨Z715,(R (R (R Z5332 u22 22) u86 86) u90 90),Z715,Z715⟩,⟨(R Z1813 u100 100),Z6981,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2699 u100 100),Z7577,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3765⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4788 u22 22) u86 86),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1005,Z5660,Z1005,Z1005⟩,⟨Z2083,Z7128,Z2083,Z2083⟩,⟨(R u63 Z3024 63),Z7717,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z380,(R (R (R Z4949 u22 22) u76 76) u86 86),Z380,Z380⟩,⟨Z1311,Z6782,Z1311,Z1311⟩,⟨(R (R Z2238 u111 111) u123 123),(R Z7399 u88 88),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨Z3333,(R Z7833 u44 44),Z3333,Z3333⟩⟩,⟨⟨(R Z562 u76 76),Z5135,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1507,Z6860,Z1507,Z1507⟩,⟨(R u113 Z2534 113),(R Z7518 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3595⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z5357 u22 22) u86 86),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R (R u36 Z1844 36) u44 44),(R Z7017 u44 44),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7604,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3849,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z748 79),(R (R Z5366 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1899 102),Z7024,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2791 102),(R Z7624 u44 44),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4796 u22 22) u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1016,Z5733,Z1016,Z1016⟩,⟨Z2105,Z7134,Z2105,Z2105⟩,⟨Z3086,(R Z7726 u44 44),Z3086,Z3086⟩⟩,⟨⟨Z394,(R Z4959 u76 76),Z394,Z394⟩,⟨Z1362,Z6790,Z1362,Z1362⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z7407 u88 88),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3372,Z7841,Z3372,Z3372⟩⟩,⟨⟨(R Z589 u44 44),Z5145,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1519,Z6867,Z1519,Z1519⟩,⟨(R u49 Z2543 49),(R Z7523 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4005,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z792 79),(R (R Z5409 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1961 102),Z7071,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2878,Z7649,Z2878,Z2878⟩⟩,⟨⟨Z247,Z4836,Z247,Z247⟩,⟨Z1155,Z5867,Z1155,Z1155⟩,⟨Z2136,Z7162,Z2136,Z2136⟩,⟨(R u63 Z3126 63),Z7751,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z5006 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1398,Z6807,Z1398,Z1398⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z7448 u44 44),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3434⟩,⟨⟨(R u79 Z659 79),(R (R Z5196 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1629 u64 64),Z6894,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2597 49),(R Z7543 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4738 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z943,Z5491,Z943,Z943⟩,⟨Z1978,(R Z7094 u88 88),Z1978,Z1978⟩,⟨(R u113 Z2947 113),(R Z7678 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z300,(R Z4906 u76 76),Z300,Z300⟩,⟨Z1202,Z6728,Z1202,Z1202⟩,⟨Z2166,(R Z7311 u88 88),Z2166,Z2166⟩,⟨(R u128 Z3217 128),Z7767,(R u128 Z3217 128),(R u128 Z3217 128)⟩⟩,⟨⟨Z480,Z5066,Z480,Z480⟩,⟨Z1418,Z6827,Z1418,Z1418⟩,⟨(R u102 Z2382 102),(R Z7489 u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3510⟩,⟨⟨Z702,(R (R Z5315 u22 22) u86 86),Z702,Z702⟩,⟨(R u102 Z1756 102),(R Z6956 u88 88),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u36 Z2667 36),(R (R Z7560 u44 44) u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3735⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4765,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z987,(R Z5540 u90 90),Z987,Z987⟩,⟨(R u48 Z2038 48),Z7117,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2991,Z7694,Z2991,Z2991⟩⟩,⟨⟨Z356,(R Z4934 u76 76),Z356,Z356⟩,⟨Z1289,Z6769,Z1289,Z1289⟩,⟨Z2187,Z7359,Z2187,Z2187⟩,⟨(R u128 (R u127 Z3299 127) 128),Z7812,(R u128 (R u127 Z3299 127) 128),(R u128 (R u127 Z3299 127) 128)⟩⟩,⟨⟨(R u15 Z517 15),Z5100,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1490,Z6844,Z1490,Z1490⟩,⟨(R u49 Z2514 49),(R Z7506 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3560⟩,⟨⟨Z720,(R (R (R Z5338 u22 22) u86 86) u90 90),Z720,Z720⟩,⟨(R u36 Z1821 36),Z6992,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2707 49),Z7585,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z759 15),(R (R Z5371 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1912,(R Z7029 u44 44),Z1912,Z1912⟩,⟨(R u63 Z2808 63),Z7633,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z211 1),Z4800,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1048 u22 22),Z5744,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2110,Z7142,Z2110,Z2110⟩,⟨(R (R Z3097 u44 44) u64 64),Z7731,(R (R Z3097 u44 44) u64 64),(R (R Z3097 u44 44) u64 64)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4966 u76 76) u90 90),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1369,(R Z6795 u88 88),Z1369,Z1369⟩,⟨Z2295,Z7424,Z2295,Z2295⟩,⟨Z3380,(R Z7846 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z619 15),Z5173,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1542,Z6873,Z1542,Z1542⟩,⟨(R u49 Z2549 49),(R Z7527 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4259 u22 22) u86 86) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5416 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1965 102),Z7081,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R Z2885 u64 64),(R Z7655 u44 44),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4854,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z6165,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨Z2144,(R Z7166 u44 44),Z2144,Z2144⟩,⟨Z3182,Z7755,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z449 65),(R Z5011 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1403,(R Z6813 u44 44),Z1403,Z1403⟩,⟨(R u48 Z2351 48),Z7453,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3456⟩,⟨⟨Z682,(R (R Z5203 u22 22) u86 86),Z682,Z682⟩,⟨(R u128 Z1645 128),Z6900,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u113 Z2624 113),(R Z7548 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4745 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z951,Z5508,Z951,Z951⟩,⟨(R Z2001 u47 47),Z7103,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2968,Z7682,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z309 15),(R Z4910 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1208 u22 22),Z6737,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2171,(R Z7317 u88 88),Z2171,Z2171⟩,⟨Z3221,(R Z7777 u44 44),Z3221,Z3221⟩⟩,⟨⟨Z484,(R (R Z5076 u22 22) u86 86),Z484,Z484⟩,⟨Z1438,Z6831,Z1438,Z1438⟩,⟨(R u102 Z2392 102),(R Z7494 u88 88),(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3524⟩,⟨⟨Z707,(R (R Z5322 u22 22) u86 86),Z707,Z707⟩,⟨(R u36 Z1771 36),Z6968,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2688,(R Z7564 u88 88),Z2688,Z2688⟩,Z3758⟩⟩,⟨⟨⟨Z158,(R Z4770 u90 90),Z158,Z158⟩,⟨(R Z994 u18 18),(R Z5585 u90 90),(R Z994 u18 18),(R Z994 u18 18)⟩,⟨(R u48 (R u36 Z2048 36) 48),Z7121,(R u48 (R u36 Z2048 36) 48),(R u48 (R u36 Z2048 36) 48)⟩,⟨Z3012,(R Z7700 u44 44),Z3012,Z3012⟩⟩,⟨⟨Z369,(R (R (R Z4939 u22 22) u76 76) u86 86),Z369,Z369⟩,⟨Z1295,(R Z6774 u44 44),Z1295,Z1295⟩,⟨(R (R Z2212 u44 44) u47 47),Z7380,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3320,(R Z7824 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z525 15),(R Z5108 u90 90),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1497 u95 95) u125 125),Z6849,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u113 Z2525 113),(R Z7510 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3572⟩,⟨⟨(R u15 Z726 15),(R (R Z5345 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1828 36),Z6997,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2745 113),Z7590,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z763 15),(R (R Z5395 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1953 102),Z7035,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u63 Z2826 63),Z7640,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4812,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5752,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2121,(R Z7153 u44 44),Z2121,Z2121⟩,⟨Z3111,Z7737,Z3111,Z3111⟩⟩,⟨⟨Z406,(R (R Z4977 u76 76) u90 90),Z406,Z406⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z6799 u88 88),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z2312,Z7431,Z2312,Z2312⟩,⟨Z3399,Z7851,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z630 15),Z5184,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6878,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z7532 u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4525,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u86 86),(R Z5424 u90 90),(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨(R u102 Z1969 102),(R Z7085 u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u128 Z2902 128),Z7665,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z275,Z4880,Z275,Z275⟩,⟨Z1188,Z6715,Z1188,Z1188⟩,⟨Z2154,Z7170,Z2154,Z2154⟩,⟨Z3197,(R Z7759 u44 44),Z3197,Z3197⟩⟩,⟨⟨Z459,(R Z5040 u76 76),Z459,Z459⟩,⟨Z1407,Z6819,Z1407,Z1407⟩,⟨(R u48 Z2360 48),(R Z7463 u44 44),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3463⟩,⟨⟨Z690,Z5215,Z690,Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6947 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2652,(R (R Z7552 u44 44) u88 88),Z2652,Z2652⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4750 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z967 u81 81),(R Z5518 u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2010,Z7109,Z2010,Z2010⟩,⟨Z2978,Z7686,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z334 79),(R Z4918 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1260,Z6744,Z1260,Z1260⟩,⟨Z2175,Z7331,Z2175,Z2175⟩,⟨(R u63 Z3238 63),Z7786,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5083 u22 22) u86 86),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1447,Z6835,Z1447,Z1447⟩,⟨(R (R u48 (R (R Z2475 u44 44) u47 47) 48) u64 64),(R Z7498 u88 88),(R (R u48 (R (R Z2475 u44 44) u47 47) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u47 47) 48) u64 64)⟩,Z3542⟩,⟨⟨Z711,(R (R (R Z5327 u22 22) u86 86) u90 90),Z711,Z711⟩,⟨Z1809,(R Z6977 u44 44),Z1809,Z1809⟩,⟨(R Z2696 u100 100),Z7571,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3762⟩⟩,⟨⟨⟨Z162,(R (R (R Z4785 u22 22) u86 86) u90 90),Z162,Z162⟩,⟨(R u82 Z999 82),Z5629,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u102 Z2060 102),Z7125,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z3016 u90 90),Z7714,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z377,(R (R (R Z4945 u22 22) u76 76) u86 86),Z377,Z377⟩,⟨Z1304,Z6778,Z1304,Z1304⟩,⟨Z2224,Z7392,Z2224,Z2224⟩,⟨Z3325,Z7829,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z555 79),Z5124,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1503,Z6854,Z1503,Z1503⟩,⟨(R u113 Z2530 113),(R Z7514 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3589⟩,⟨⟨(R u15 Z732 15),(R (R Z5352 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1837 36),Z7006,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2764,Z7596,Z2764,Z2764⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R (R Z5401 u22 22) u86 86),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u102 Z1957 102),Z7058,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2869,Z7645,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z237 65),(R Z4823 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1129,Z5837,Z1129,Z1129⟩,⟨Z2131,Z7157,Z2131,Z2131⟩,⟨(R u128 Z3115 128),Z7744,(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4989 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1394,(R Z6803 u88 88),Z1394,Z1394⟩,⟨Z2326,Z7441,Z2326,Z2326⟩,Z3417⟩,⟨⟨(R u79 Z648 79),Z5192,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6887 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2575 113),(R Z7536 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4734 u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z937,Z5440,Z937,Z937⟩,⟨(R u102 Z1974 102),(R (R Z7090 u44 44) u88 88),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u49 Z2921 49),Z7671,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 Z286 102),Z4902,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1192,Z6721,Z1192,Z1192⟩,⟨(R Z2162 u44 44),(R Z7307 u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3203 u64 64),Z7763,(R Z3203 u64 64),(R Z3203 u64 64)⟩⟩,⟨⟨Z472,(R Z5054 u76 76),Z472,Z472⟩,⟨Z1411,Z6823,Z1411,Z1411⟩,⟨(R Z2373 u38 38),Z7471,(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3500⟩,⟨⟨Z694,(R Z5232 u90 90),Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6952 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u36 Z2663 36),(R Z7556 u88 88),(R u36 Z2663 36),(R u36 Z2663 36)⟩,Z3716⟩⟩,⟨⟨⟨Z141,(R Z4754 u90 90),Z141,Z141⟩,⟨Z976,(R Z5529 u90 90),Z976,Z976⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z7113 u44 44),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨Z2986,Z7690,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z343 79),(R Z4924 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6765 u88 88),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2179,Z7350,Z2179,Z2179⟩,⟨(R u128 (R u127 Z3292 127) 128),Z7793,(R u128 (R u127 Z3292 127) 128),(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨(R Z510 u90 90),(R Z5088 u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1471,Z6839,Z1471,Z1471⟩,⟨(R (R u48 (R (R Z2479 u44 44) u47 47) 48) u64 64),(R Z7502 u88 88),(R (R u48 (R (R Z2479 u44 44) u47 47) 48) u64 64),(R (R u48 (R (R Z2479 u44 44) u47 47) 48) u64 64)⟩,Z3547⟩,⟨⟨Z716,(R (R (R Z5333 u22 22) u86 86) u90 90),Z716,Z716⟩,⟨(R Z1814 u100 100),Z6982,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2700,Z7578,Z2700,Z2700⟩,Z3767⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4791 u22 22) u86 86),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1006,Z5662,Z1006,Z1006⟩,⟨Z2084,Z7130,Z2084,Z2084⟩,⟨(R u63 Z3025 63),Z7720,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z383,(R (R (R Z4950 u22 22) u76 76) u86 86),Z383,Z383⟩,⟨Z1341,Z6783,Z1341,Z1341⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z7401 u88 88),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3341,(R Z7836 u44 44),Z3341,Z3341⟩⟩,⟨⟨Z579,Z5136,Z579,Z579⟩,⟨Z1510,Z6861,Z1510,Z1510⟩,⟨(R u113 Z2537 113),(R Z7519 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3596⟩,⟨⟨(R u79 Z742 79),(R (R Z5360 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,Z7018,Z1871,Z1871⟩,⟨(R (R Z2778 u22 22) u38 38),Z7611,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z751 79),(R (R Z5367 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1900 102),Z7026,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2793 102),(R Z7626 u44 44),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4797 u22 22) u86 86),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1021 u88 88),Z5735,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2107,Z7135,Z2107,Z2107⟩,⟨(R (R Z3092 u44 44) u64 64),Z7727,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z397,(R Z4963 u76 76),Z397,Z397⟩,⟨Z1363,Z6791,Z1363,Z1363⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z7408 u88 88),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3373,(R Z7843 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R Z590 u44 44),Z5147,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1529,(R Z6869 u44 44),Z1529,Z1529⟩,⟨(R u49 Z2544 49),(R Z7524 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4007,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R Z5410 u22 22) u86 86),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u102 Z1962 102),Z7072,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2880 u64 64),Z7650,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z249,Z4851,Z249,Z249⟩,⟨Z1167,Z5868,Z1167,Z1167⟩,⟨Z2141,(R Z7163 u44 44),Z2141,Z2141⟩,⟨(R u63 Z3127 63),Z7752,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5007 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,Z6808,Z1400,Z1400⟩,⟨(R (R Z2347 u111 111) u125 125),Z7449,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3437⟩,⟨⟨(R u79 Z660 79),(R (R Z5197 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1630 u64 64),Z6895,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u49 Z2598 49),(R Z7544 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4739 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z948,Z5492,Z948,Z948⟩,⟨Z1989,Z7095,Z1989,Z1989⟩,⟨(R u113 Z2958 113),(R Z7679 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4907 u76 76) u90 90),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1203 u22 22),Z6732,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2167,(R Z7313 u88 88),Z2167,Z2167⟩,⟨(R u128 Z3218 128),Z7768,(R u128 Z3218 128),(R u128 Z3218 128)⟩⟩,⟨⟨Z481,(R (R Z5073 u22 22) u86 86),Z481,Z481⟩,⟨Z1425,Z6828,Z1425,Z1425⟩,⟨(R u102 Z2383 102),(R Z7490 u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3517⟩,⟨⟨Z703,(R (R Z5316 u22 22) u86 86),Z703,Z703⟩,⟨(R Z1762 u100 100),(R Z6957 u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2669,(R Z7561 u88 88),Z2669,Z2669⟩,Z3741⟩⟩,⟨⟨⟨Z152,Z4766,Z152,Z152⟩,⟨Z988,(R Z5541 u90 90),Z988,Z988⟩,⟨(R u48 Z2039 48),Z7118,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2994,Z7695,Z2994,Z2994⟩⟩,⟨⟨Z365,(R Z4935 u76 76),Z365,Z365⟩,⟨Z1291,Z6771,Z1291,Z1291⟩,⟨Z2188,Z7361,Z2188,Z2188⟩,⟨(R u128 (R Z3316 u112 112) 128),Z7819,(R u128 (R Z3316 u112 112) 128),(R u128 (R Z3316 u112 112) 128)⟩⟩,⟨⟨(R u15 Z518 15),(R Z5102 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1494 u95 95),Z6845,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2515 49),(R (R Z7507 u44 44) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3561⟩,⟨⟨Z721,(R (R (R Z5339 u22 22) u86 86) u90 90),Z721,Z721⟩,⟨(R u36 Z1822 36),Z6994,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2719 49),Z7587,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),(R (R Z5372 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,(R Z7030 u44 44),Z1923,Z1923⟩,⟨(R u63 Z2811 63),Z7636,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4802,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1063,Z5746,Z1063,Z1063⟩,⟨Z2112,Z7144,Z2112,Z2112⟩,⟨(R u128 Z3108 128),Z7733,(R u128 Z3108 128),(R u128 Z3108 128)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4968 u76 76) u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1370,(R Z6796 u88 88),Z1370,Z1370⟩,⟨Z2300,Z7426,Z2300,Z2300⟩,⟨Z3392,(R Z7847 u44 44),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z620 15),Z5175,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z6875 u44 44),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2568 113),(R Z7528 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4293 u22 22) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z906 82),(R (R Z5417 u22 22) u86 86),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u102 Z1966 102),(R Z7082 u88 88),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u128 Z2896 128),Z7657,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4856,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R Z6361 u88 88),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨Z2145,Z7167,Z2145,Z2145⟩,⟨Z3194,Z7756,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z450 65),(R Z5033 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1404,Z6815,Z1404,Z1404⟩,⟨(R u48 Z2352 48),Z7454,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3458⟩,⟨⟨Z686,(R (R Z5205 u22 22) u86 86),Z686,Z686⟩,⟨(R (R Z1653 u88 88) u95 95),(R Z6918 u88 88),(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R u113 Z2636 113),(R Z7549 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4746 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z952,(R Z5510 u90 90),Z952,Z952⟩,⟨(R Z2002 u47 47),Z7106,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2972,Z7683,Z2972,Z2972⟩⟩,⟨⟨(R u15 Z320 15),(R Z4914 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1235,Z6738,Z1235,Z1235⟩,⟨Z2172,(R Z7318 u88 88),Z2172,Z2172⟩,⟨Z3222,Z7778,Z3222,Z3222⟩⟩,⟨⟨Z485,(R (R Z5077 u22 22) u86 86),Z485,Z485⟩,⟨(R (R Z1441 u76 76) u90 90),Z6832,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2393,(R Z7495 u88 88),Z2393,Z2393⟩,Z3525⟩,⟨⟨Z708,(R (R Z5324 u22 22) u86 86),Z708,Z708⟩,⟨Z1785,Z6970,Z1785,Z1785⟩,⟨Z2691,(R Z7565 u88 88),Z2691,Z2691⟩,Z3759⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4773,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z995,Z5601,Z995,Z995⟩,⟨(R u36 Z2049 36),Z7122,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z3013 u90 90),Z7702,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z372,(R (R (R Z4940 u22 22) u76 76) u86 86),Z372,Z372⟩,⟨Z1298,Z6775,Z1298,Z1298⟩,⟨(R (R Z2214 u44 44) u47 47),Z7385,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3321,(R Z7825 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z531 15),(R Z5112 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z6851 u44 44),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u113 Z2526 113),(R Z7511 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3575⟩,⟨⟨(R u15 Z727 15),(R (R Z5349 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1830 36),Z6998,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R Z2750 u119 119) u125 125),Z7593,(R (R Z2750 u119 119) u125 125),(R (R Z2750 u119 119) u125 125)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z764 15),(R (R Z5396 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1954 102),(R Z7054 u88 88),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2859,Z7641,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z227 65),(R Z4813 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5825,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2122,Z7154,Z2122,Z2122⟩,⟨Z3112,Z7738,Z3112,Z3112⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4978 u76 76) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z6800 u88 88),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R Z2316 u47 47),Z7432,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3403,Z7852,Z3403,Z3403⟩⟩,⟨⟨(R u79 Z645 79),Z5185,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6880,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2572 113),(R Z7533 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4533,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5428 u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u102 Z1971 102),(R Z7086 u88 88),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R (R Z2908 u88 88) u119 119),(R Z7668 u44 44),(R (R Z2908 u88 88) u119 119),(R (R Z2908 u88 88) u119 119)⟩⟩,⟨⟨(R u102 Z277 102),Z4886,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1189,(R Z6717 u88 88),Z1189,Z1189⟩,⟨Z2155,Z7171,Z2155,Z2155⟩,⟨(R Z3198 u64 64),(R Z7760 u44 44),(R Z3198 u64 64),(R Z3198 u64 64)⟩⟩,⟨⟨Z460,(R Z5041 u76 76),Z460,Z460⟩,⟨Z1408,Z6820,Z1408,Z1408⟩,⟨(R u48 Z2361 48),Z7465,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3465⟩,⟨⟨Z691,(R Z5222 u90 90),Z691,Z691⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6948 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u36 Z2653 36),(R Z7553 u88 88),(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4751,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z969 u81 81),(R Z5519 u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z2024 u111 111) u119 119),Z7110,(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨Z2979,Z7687,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z335 79),(R Z4920 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1273,Z6745,Z1273,Z1273⟩,⟨Z2176,(R Z7338 u44 44),Z2176,Z2176⟩,⟨(R u63 Z3241 63),(R Z7787 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z5085 u22 22) u86 86),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1452,Z6836,Z1452,Z1452⟩,⟨(R u48 (R (R Z2476 u44 44) u47 47) 48),(R Z7499 u88 88),(R u48 (R (R Z2476 u44 44) u47 47) 48),(R u48 (R (R Z2476 u44 44) u47 47) 48)⟩,Z3543⟩,⟨⟨Z713,(R (R (R Z5328 u22 22) u86 86) u90 90),Z713,Z713⟩,⟨Z1811,Z6978,Z1811,Z1811⟩,⟨(R Z2697 u100 100),Z7575,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3763⟩⟩,⟨⟨⟨Z173,(R (R Z4786 u22 22) u86 86),Z173,Z173⟩,⟨(R u82 Z1000 82),Z5650,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u102 Z2072 102),Z7126,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z3017 u90 90),Z7715,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z378,(R (R (R Z4946 u22 22) u76 76) u86 86),Z378,Z378⟩,⟨Z1307,(R Z6779 u88 88),Z1307,Z1307⟩,⟨Z2230,Z7395,Z2230,Z2230⟩,⟨Z3326,Z7831,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z556 79),Z5126,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1504,Z6855,Z1504,Z1504⟩,⟨(R u113 Z2531 113),(R Z7515 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3591⟩,⟨⟨(R u15 Z735 15),(R (R Z5355 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R u36 Z1840 36) u44 44),Z7007,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R Z2774 u38 38),Z7598,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3882,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u48 (R u15 Z768 15) 48),(R (R Z5402 u22 22) u86 86),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u102 Z1958 102),Z7065,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2871,Z7646,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z238 65),(R Z4825 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1130,Z5845,Z1130,Z1130⟩,⟨Z2133,(R Z7158 u44 44),Z2133,Z2133⟩,⟨(R u128 Z3116 128),Z7745,(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨Z429,(R Z4990 u76 76),Z429,Z429⟩,⟨Z1395,(R Z6804 u88 88),Z1395,Z1395⟩,⟨(R (R Z2342 u111 111) u125 125),Z7444,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3418⟩,⟨⟨(R u79 Z656 79),(R (R Z5193 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6889,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z7537 u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z939,Z5457,Z939,Z939⟩,⟨(R u102 Z1975 102),(R Z7091 u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2929 49),Z7672,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u102 Z288 102),Z4903,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1199,Z6722,Z1199,Z1199⟩,⟨Z2163,(R Z7308 u88 88),Z2163,Z2163⟩,⟨(R u128 Z3214 128),Z7764,(R u128 Z3214 128),(R u128 Z3214 128)⟩⟩,⟨⟨Z473,(R Z5055 u76 76),Z473,Z473⟩,⟨Z1412,(R Z6824 u44 44),Z1412,Z1412⟩,⟨(R u102 Z2379 102),Z7478,(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3501⟩,⟨⟨Z695,Z5245,Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6953 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u36 Z2664 36),(R (R Z7557 u44 44) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3719⟩⟩,⟨⟨⟨Z146,Z4757,Z146,Z146⟩,⟨Z977,(R Z5531 u90 90),Z977,Z977⟩,⟨Z2030,Z7114,Z2030,Z2030⟩,⟨Z2988,Z7691,Z2988,Z2988⟩⟩,⟨⟨(R u79 Z344 79),(R Z4926 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6766,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2183,Z7355,Z2183,Z2183⟩,⟨(R u128 (R u127 Z3294 127) 128),Z7794,(R u128 (R u127 Z3294 127) 128),(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5090,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1478,Z6841,Z1478,Z1478⟩,⟨(R u49 Z2510 49),(R Z7503 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3551⟩,⟨⟨Z717,(R (R (R Z5334 u22 22) u86 86) u90 90),Z717,Z717⟩,⟨(R Z1815 u100 100),Z6985,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2701 49),Z7581,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3769⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4792 u22 22) u86 86),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u82 Z1010 82),Z5707,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2087,Z7131,Z2087,Z2087⟩,⟨(R u63 Z3031 63),(R Z7723 u44 44),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z386,(R (R (R Z4951 u22 22) u76 76) u86 86),Z386,Z386⟩,⟨Z1343,Z6784,Z1343,Z1343⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z7402 u88 88),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3352,Z7837,Z3352,Z3352⟩⟩,⟨⟨Z582,Z5137,Z582,Z582⟩,⟨Z1512,(R Z6864 u44 44),Z1512,Z1512⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7520 u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3613⟩,⟨⟨(R u79 Z743 79),(R (R Z5361 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1893 u38 38),Z7019,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7615,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3858,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z5368 u22 22) u86 86),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u102 Z1901 102),(R Z7027 u44 44),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2796 102),Z7631,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4798 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1023,Z5736,Z1023,Z1023⟩,⟨Z2108,Z7136,Z2108,Z2108⟩,⟨(R (R Z3094 u44 44) u64 64),Z7729,(R (R Z3094 u44 44) u64 64),(R (R Z3094 u44 44) u64 64)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4964 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1364,(R Z6793 u88 88),Z1364,Z1364⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z7413,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3375,(R Z7844 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R Z591 u44 44),Z5169,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1530,Z6870,Z1530,Z1530⟩,⟨(R u49 Z2546 49),(R Z7525 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4253 u22 22) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5411 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1963 102),Z7074,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2883 u64 64),Z7651,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z268 u22 22),Z4852,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5981,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2142,(R Z7164 u44 44),Z2142,Z2142⟩,⟨(R u63 Z3128 63),Z7753,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5009 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,Z6809,Z1401,Z1401⟩,⟨Z2348,Z7450,Z2348,Z2348⟩,Z3452⟩,⟨⟨Z671,(R (R Z5201 u22 22) u86 86),Z671,Z671⟩,⟨(R Z1631 u64 64),(R Z6896 u44 44),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u49 Z2610 49),(R Z7546 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4740 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z949,Z5493,Z949,Z949⟩,⟨Z1990,Z7096,Z1990,Z1990⟩,⟨(R (R Z2961 u123 123) u125 125),(R Z7680 u44 44),(R (R Z2961 u123 123) u125 125),(R (R Z2961 u123 123) u125 125)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4908 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1204 u22 22),(R Z6734 u88 88),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2169,(R Z7314 u88 88),Z2169,Z2169⟩,⟨(R u128 Z3219 128),Z7772,(R u128 Z3219 128),(R u128 Z3219 128)⟩⟩,⟨⟨Z482,(R (R (R Z5074 u22 22) u86 86) u90 90),Z482,Z482⟩,⟨Z1427,Z6829,Z1427,Z1427⟩,⟨Z2384,(R Z7491 u88 88),Z2384,Z2384⟩,Z3519⟩,⟨⟨Z704,(R (R Z5319 u22 22) u86 86),Z704,Z704⟩,⟨Z1765,(R Z6958 u88 88),Z1765,Z1765⟩,⟨Z2682,(R Z7562 u88 88),Z2682,Z2682⟩,Z3745⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4767,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z989,(R Z5563 u90 90),Z989,Z989⟩,⟨Z2040,Z7119,Z2040,Z2040⟩,⟨Z3003,Z7696,Z3003,Z3003⟩⟩,⟨⟨Z366,(R (R (R Z4937 u22 22) u76 76) u86 86),Z366,Z366⟩,⟨Z1292,Z6772,Z1292,Z1292⟩,⟨Z2189,Z7363,Z2189,Z2189⟩,⟨Z3317,Z7821,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z519 15),(R Z5103 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1495 u95 95) u125 125),Z6846,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u49 Z2518 49),(R Z7508 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3563⟩,⟨⟨Z722,(R (R Z5340 u22 22) u86 86),Z722,Z722⟩,⟨(R u36 Z1824 36),Z6995,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2732 113),Z7588,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z761 15),(R (R Z5390 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1951 102),Z7031,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u63 Z2814 63),(R Z7638 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4806,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1065,Z5750,Z1065,Z1065⟩,⟨Z2113,Z7149,Z2113,Z2113⟩,⟨(R u128 Z3109 128),Z7734,(R u128 Z3109 128),(R u128 Z3109 128)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4971 u76 76) u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1381,(R Z6797 u88 88),Z1381,Z1381⟩,⟨Z2303,Z7427,Z2303,Z2303⟩,⟨Z3393,(R Z7848 u44 44),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z621 15),Z5176,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z6876 u44 44),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2569 113),(R Z7529 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4305 u22 22) u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R Z5419 u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1967 102),(R Z7083 u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2897,(R Z7662 u44 44),Z2897,Z2897⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4857,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1181 u95 95) u119 119),Z6521,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z2146,Z7168,Z2146,Z2146⟩,⟨Z3195,Z7757,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z452 65),(R Z5037 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1405,Z6817,Z1405,Z1405⟩,⟨Z2354,Z7458,Z2354,Z2354⟩,Z3460⟩,⟨⟨Z688,(R (R Z5206 u22 22) u86 86),Z688,Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6929,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2645 u119 119) u123 123),(R Z7550 u88 88),(R (R Z2645 u119 119) u123 123),(R (R Z2645 u119 119) u123 123)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4748 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z960,(R Z5513 u90 90),Z960,Z960⟩,⟨Z2004,Z7107,Z2004,Z2004⟩,⟨Z2976,Z7684,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z328 79),(R Z4915 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1236,Z6739,Z1236,Z1236⟩,⟨Z2173,(R Z7319 u88 88),Z2173,Z2173⟩,⟨(R Z3228 u125 125),Z7779,(R Z3228 u125 125),(R Z3228 u125 125)⟩⟩,⟨⟨Z492,(R (R Z5080 u22 22) u86 86),Z492,Z492⟩,⟨(R (R Z1443 u76 76) u90 90),Z6833,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u102 Z2394 102),(R (R Z7496 u44 44) u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3536⟩,⟨⟨Z709,(R (R Z5325 u22 22) u86 86),Z709,Z709⟩,⟨Z1791,Z6971,Z1791,Z1791⟩,⟨(R Z2694 u100 100),(R Z7566 u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3760⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4783,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z996 u18 18),Z5605,(R Z996 u18 18),(R Z996 u18 18)⟩,⟨(R u48 Z2050 48),(R Z7123 u44 44),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3014 u90 90),Z7709,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z375,(R (R (R Z4941 u22 22) u76 76) u86 86),Z375,Z375⟩,⟨Z1300,Z6776,Z1300,Z1300⟩,⟨Z2217,Z7387,Z2217,Z2217⟩,⟨Z3322,(R Z7826 u44 44),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z550 79),(R Z5114 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1500,Z6852,Z1500,Z1500⟩,⟨(R u113 Z2527 113),(R Z7512 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3579⟩,⟨⟨(R u15 Z728 15),(R (R Z5350 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1831 36),Z6999,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2753,Z7594,Z2753,Z2753⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u48 (R u15 Z765 15) 48),(R (R Z5398 u22 22) u86 86),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u102 Z1955 102),Z7056,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2863,Z7642,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z232 65),(R Z4815 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5835,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2125,Z7155,Z2125,Z2125⟩,⟨Z3113,Z7739,Z3113,Z3113⟩⟩,⟨⟨(R u1 Z415 1),(R Z4980 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z6801 u44 44) u88 88),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R Z2318 u47 47),Z7434,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3412⟩,⟨⟨(R u79 Z646 79),Z5186,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6881,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2573 113),(R (R Z7534 u44 44) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4535,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),Z5432,(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1972 102),(R Z7088 u88 88),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2912,Z7669,Z2912,Z2912⟩⟩,⟨⟨(R u102 Z282 102),Z4896,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1190,Z6719,Z1190,Z1190⟩,⟨Z2156,Z7172,Z2156,Z2156⟩,⟨(R Z3200 u64 64),(R Z7761 u44 44),(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩,⟨⟨Z465,(R Z5044 u76 76),Z465,Z465⟩,⟨Z1409,Z6821,Z1409,Z1409⟩,⟨(R u48 Z2364 48),Z7466,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3467⟩,⟨⟨Z692,(R Z5224 u90 90),Z692,Z692⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6949 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u36 Z2659 36),(R Z7554 u88 88),(R u36 Z2659 36),(R u36 Z2659 36)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4752 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z970,(R Z5520 u90 90),Z970,Z970⟩,⟨(R (R Z2027 u111 111) u119 119),Z7111,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨Z2981,Z7688,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4921 u22 22) u76 76) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1274,Z6747,Z1274,Z1274⟩,⟨Z2177,Z7340,Z2177,Z2177⟩,⟨(R (R u63 (R Z3247 u47 47) 63) u64 64),(R Z7788 u44 44),(R (R u63 (R Z3247 u47 47) 63) u64 64),(R (R u63 (R Z3247 u47 47) 63) u64 64)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5086 u22 22) u86 86),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1464,Z6837,Z1464,Z1464⟩,⟨(R (R u48 (R (R Z2477 u44 44) u47 47) 48) u64 64),(R Z7500 u88 88),(R (R u48 (R (R Z2477 u44 44) u47 47) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u47 47) 48) u64 64)⟩,Z3545⟩,⟨⟨Z714,(R (R (R Z5329 u22 22) u86 86) u90 90),Z714,Z714⟩,⟨(R Z1812 u100 100),Z6979,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2698 u100 100),Z7576,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3764⟩⟩,⟨⟨⟨Z179,(R (R Z4787 u22 22) u86 86),Z179,Z179⟩,⟨Z1004,Z5651,Z1004,Z1004⟩,⟨(R (R Z2081 u100 100) u112 112),Z7127,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u63 Z3019 63),Z7716,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z379,(R (R (R Z4947 u22 22) u76 76) u86 86),Z379,Z379⟩,⟨(R Z1310 u18 18),Z6781,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R (R Z2236 u111 111) u123 123),Z7396,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3328,Z7832,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z557 79),Z5127,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1506,(R Z6858 u44 44),Z1506,Z1506⟩,⟨(R u113 Z2532 113),(R Z7516 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3593⟩,⟨⟨(R u15 Z738 15),(R (R Z5356 u22 22) u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R u36 Z1843 36) u44 44),Z7013,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7602,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨Z35,Z3883,Z35,Z35⟩,⟨(R u79 Z786 79),(R (R Z5405 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1959 102),Z7067,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2872,(R Z7647 u44 44),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z239 65),Z4827,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1153,Z5846,Z1153,Z1153⟩,⟨Z2134,Z7159,Z2134,Z2134⟩,⟨Z3117,(R Z7749 u44 44),Z3117,Z3117⟩⟩,⟨⟨(R u65 Z434 65),(R Z5004 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1396,(R Z6805 u88 88),Z1396,Z1396⟩,⟨(R Z2343 u111 111),Z7445,(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3420⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5194 u22 22) u86 86) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1606,Z6890,Z1606,Z1606⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7538 u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3666⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4736 u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z940,Z5462,Z940,Z940⟩,⟨(R u102 Z1976 102),(R Z7092 u88 88),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u49 Z2932 49),(R Z7673 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4904 u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1200,(R Z6726 u44 44),Z1200,Z1200⟩,⟨Z2164,(R Z7309 u88 88),Z2164,Z2164⟩,⟨(R u128 Z3215 128),Z7765,(R u128 Z3215 128),(R u128 Z3215 128)⟩⟩,⟨⟨Z475,(R (R Z5057 u22 22) u86 86),Z475,Z475⟩,⟨Z1413,Z6825,Z1413,Z1413⟩,⟨Z2380,(R Z7480 u44 44),Z2380,Z2380⟩,Z3505⟩,⟨⟨Z696,(R (R (R Z5313 u22 22) u86 86) u90 90),Z696,Z696⟩,⟨Z1712,(R (R Z6954 u44 44) u88 88),Z1712,Z1712⟩,⟨Z2665,(R (R Z7558 u44 44) u88 88),Z2665,Z2665⟩,Z3722⟩⟩,⟨⟨⟨Z147,Z4761,Z147,Z147⟩,⟨Z978,(R Z5535 u90 90),Z978,Z978⟩,⟨(R u48 (R u36 Z2035 36) 48),Z7115,(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,⟨Z2989,(R Z7692 u44 44),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z346 79),(R Z4930 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6767,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2184,(R Z7357 u44 44),Z2184,Z2184⟩,⟨(R u128 (R u127 Z3295 127) 128),Z7795,(R u128 (R u127 Z3295 127) 128),(R u128 (R u127 Z3295 127) 128)⟩⟩,⟨⟨Z512,Z5091,Z512,Z512⟩,⟨Z1479,Z6842,Z1479,Z1479⟩,⟨(R u49 Z2511 49),(R Z7504 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3553⟩,⟨⟨Z718,(R (R (R Z5335 u22 22) u86 86) u90 90),Z718,Z718⟩,⟨Z1817,(R Z6987 u44 44),Z1817,Z1817⟩,⟨(R u49 Z2705 49),(R Z7583 u44 44),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3771⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4793 u22 22) u86 86),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u82 Z1011 82),Z5729,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2089,(R Z7132 u44 44),Z2089,Z2089⟩,⟨(R u63 Z3037 63),(R Z7724 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z390,(R (R Z4952 u76 76) u90 90),Z390,Z390⟩,⟨Z1349,Z6785,Z1349,Z1349⟩,⟨Z2271,(R Z7403 u88 88),Z2271,Z2271⟩,⟨Z3353,Z7839,Z3353,Z3353⟩⟩,⟨⟨(R Z587 u44 44),Z5141,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1513,Z6865,Z1513,Z1513⟩,⟨Z2541,(R Z7521 u88 88),Z2541,Z2541⟩,Z3615⟩,⟨⟨(R u79 Z744 79),(R (R Z5362 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1894 u38 38),Z7020,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2782 102),Z7617,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30963 ok30963)
