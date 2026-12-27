import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s36913 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473695) (lf 7748515297854340235284) (lf 90117)) (node (lf 270353) (lf 981891933633462330) (lf 8560172056890246201400) (lf 270353)) (node (lf 1441184869865881632) (lf 7896026213243641315372) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1099008067021611204) (lf 134155184103516) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 13624369291) (lf 3195219) (lf 1062950674377408548) (lf 13624369291)) (node (lf 102816082665643) (lf 6715317483540607893520) (lf 134153706799174) (lf 102816082665643)) (node (lf 15906463885) (lf 8855419056655101018196) (lf 15906463885) (lf 15906463885)) (node (lf 16175177957) (lf 101158828245000) (lf 16175177957) (lf 16175177957))) (node (node (lf 1543675923) (lf 89619861536784) (lf 891806189405732906) (lf 1543675923)) (node (lf 26941189333009) (lf 9298239956233342550032) (lf 26941189333009) (lf 26941189333009)) (node (lf 134705007206611) (lf 134153237594132) (lf 134705007206611) (lf 134705007206611)) (node (lf 2023543) (lf 134155183292424) (lf 2023543) (lf 2023543))) (node (node (lf 12550627467) (lf 963877533110681628) (lf 134153572483120) (lf 12550627467)) (node (lf 8120639543) (lf 8043555121041219354652) (lf 8120639543) (lf 8120639543)) (node (lf 68725718605853) (lf 882810542673657912) (lf 68725718605853) (lf 68725718605853)) (node (lf 9335178535360133824700) (lf 972854491232206860) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1204363) (lf 3375405) (lf 134150351355924) (lf 1204363)) (node (lf 88859811120685952419553314) (lf 963886879429279828) (lf 8707908139066776682552) (lf 88859811120685952419553314)) (node (lf 11953940565910645915652) (lf 963864886311043116) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908841) (lf 76971182751752) (lf 1908841) (lf 1908841))) (node (node (lf 10537246859) (lf 3244381) (lf 108857020432420) (lf 10537246859)) (node (lf 26941055131661) (lf 8043537100045640073232) (lf 1062968266563715152) (lf 26941055131661)) (node (lf 100949364644900102929432590) (lf 12818186248) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194319) (lf 909824986230177800) (lf 16175194319) (lf 16175194319))) (node (node (lf 46730922074131) (lf 963877532305375248) (lf 7969876238833885413418) (lf 46730922074131)) (node (lf 7718002739) (lf 837764092583575576) (lf 7718002739) (lf 7718002739)) (node (lf 8117540287063797563540) (lf 129755190755364) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13872528070710259286072) (lf 891789696731217932) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 85837127663781805736230924) (lf 819749701120606252) (lf 1044953867785797680) (lf 85837127663781805736230924)) (node (lf 1531963) (lf 9298113862040845713436) (lf 1531963) (lf 1531963)) (node (lf 16980353181) (lf 107764957970500) (lf 16980353181) (lf 16980353181)) (node (lf 2105535) (lf 1044916484390027284) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630814725) (lf 3506487) (lf 828755793682972708) (lf 4630814725)) (node (lf 26940786663461) (lf 1135024764781297750) (lf 972880879511273532) (lf 26940786663461)) (node (lf 4765294601) (lf 8043735274921919152174) (lf 4765294601) (lf 4765294601)) (node (lf 1925227) (lf 972858889278226440) (lf 1925227) (lf 1925227))) (node (node (lf 5301739535) (lf 3375473) (lf 1062968266563715108) (lf 5301739535)) (node (lf 59926403915789) (lf 7822203192758487072784) (lf 1099008067020619880) (lf 59926403915789)) (node (lf 50033618231379) (lf 16376127496) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991999184944) (lf 882808885621522440) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1677910035) (lf 102265520603160) (lf 882803388063301680) (lf 1677910035)) (node (lf 3422855189) (lf 100063611633688) (lf 3422855189) (lf 3422855189)) (node (lf 1108004270019068054) (lf 1044940128319766570) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16846250203) (lf 828739301008605196) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117414157133615939732) (lf 837765199141748782) (lf 1098981675117281330) (lf 8117414157133615939732)) (node (lf 9224227824150619963546) (lf 7895990182247599030312) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 134153707708486) (lf 876645) (lf 876645)) (node (lf 2105585) (lf 990873288056373268) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1677860873) (lf 3293509) (lf 118753161773092) (lf 1677860873)) (node (lf 31339370061833) (lf 702640708586242064) (lf 1098989372906750020) (lf 31339370061833)) (node (lf 7047159817) (lf 8855419042361449857082) (lf 7047159817) (lf 7047159817)) (node (lf 1941613) (lf 127550328438792) (lf 1941613) (lf 1941613))) (node (node (lf 44531361882121) (lf 3219847) (lf 6936804525309719674918) (lf 44531361882121)) (node (lf 25841409253391) (lf 8855364976076177129488) (lf 25841409253391) (lf 25841409253391)) (node (lf 1744981) (lf 1044940126306500620) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 1062958370958917640) (lf 16443662547) (lf 16443662547))) (node (node (lf 84626873552489231146975240) (lf 774708756574732316) (lf 134152767078448) (lf 84626873552489231146975240)) (node (lf 135802102669491) (lf 6346436651858344083484) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794139) (lf 129749620613168) (lf 1794139) (lf 1794139)) (node (lf 139105067245757) (lf 828739302619283468) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319063) (lf 837769597188259894) (lf 1098999267303587890) (lf 1319063)) (node (lf 8389107757) (lf 8855401018067335692328) (lf 8389107757) (lf 8389107757)) (node (lf 1990851) (lf 127550328922192) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 8560117993903508357140) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 90119) (lf 3195173) (lf 8707745989688981749780) (lf 90119)) (node (lf 1335331) (lf 1135014320964337722) (lf 7969885253729721565240) (lf 1335331)) (node (lf 1441222253261226016) (lf 9297978762848117375020) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 7986798663) (lf 134155988697183) (lf 7986798663) (lf 7986798663))) (node (node (lf 15944059559947) (lf 3539285) (lf 103359462211620) (lf 15944059559947)) (node (lf 129205167038635) (lf 7895909104260166680592) (lf 1098999268645765190) (lf 129205167038635)) (node (lf 15906611341) (lf 8855419057754612645974) (lf 15906611341) (lf 15906611341)) (node (lf 16175177901) (lf 111055640854536) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094675) (lf 756694357259911184) (lf 1062942977795948586) (lf 10403094675)) (node (lf 3288703017) (lf 981870486713761816) (lf 3288703017) (lf 3288703017)) (node (lf 134704470319253) (lf 12818186276) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121147447) (lf 666609713080860684) (lf 8121147447) (lf 8121147447))) (node (node (lf 1286173) (lf 107212853674012) (lf 990900775847247920) (lf 1286173)) (node (lf 991289) (lf 6715398554930970476572) (lf 991289) (lf 991289)) (node (lf 14832853205) (lf 134153237889080) (lf 14832853205) (lf 14832853205)) (node (lf 1056879) (lf 134149814485004) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1597587) (lf 3408175) (lf 1098997066267033620) (lf 1597587)) (node (lf 96218610196615) (lf 1080980466318344227) (lf 882808886426894396) (lf 96218610196615)) (node (lf 1630279) (lf 1135001672419835948) (lf 1630279) (lf 1630279)) (node (lf 8121098345) (lf 81366276538376) (lf 8121098345) (lf 8121098345))) (node (node (lf 95118293082253) (lf 3514795) (lf 134153706717220) (lf 95118293082253)) (node (lf 59926403964965) (lf 6420241635954756255760) (lf 134155183292496) (lf 59926403964965)) (node (lf 131405532684431) (lf 108864469516296) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 990889780730806280) (lf 16040911055) (lf 16040911055))) (node (node (lf 1677893637) (lf 1080971122617221136) (lf 8707755008982864412714) (lf 1677893637)) (node (lf 133602945163411) (lf 94566053412888) (lf 133602945163411) (lf 133602945163411)) (node (lf 9003002018649834291348) (lf 860288695038050342) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056315) (lf 1062926485121433612) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186381) (lf 954857689941966892) (lf 1062977062656868400) (lf 103914386186381)) (node (lf 11585104750433446281242) (lf 1080949680529866780) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 778331) (lf 1044942878508122180) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 1098969578475929620) (lf 2023663) (lf 2023663)))) (node (node (node (lf 107762072780933) (lf 3506491) (lf 93463857414180) (lf 107762072780933)) (node (lf 31339370061863) (lf 1080983764853276739) (lf 134153035710524) (lf 31339370061863)) (node (lf 7047159879) (lf 8855401021365870575662) (lf 7047159879) (lf 7047159879)) (node (lf 7315742763) (lf 134150350864392) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956875) (lf 3482023) (lf 1062977062656868388) (lf 9731956875)) (node (lf 130304812884139) (lf 783705508053106704) (lf 130304812884139) (lf 130304812884139)) (node (lf 102158438020455122562727954) (lf 860280996711710732) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141303419347177) (lf 1044938474622779400) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5838921751) (lf 116561319460888) (lf 1062947375842476080) (lf 5838921751)) (node (lf 4093943829) (lf 981897974504865816) (lf 4093943829) (lf 4093943829)) (node (lf 5973401685) (lf 105015306240048) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 909804095509233676) (lf 2072701) (lf 2072701))) (node (node (lf 270363) (lf 954870335063883822) (lf 8560172053591711318066) (lf 270363)) (node (lf 4094124077) (lf 8855256902879259574312) (lf 4094124077) (lf 4094124077)) (node (lf 1892581) (lf 972888583004946506) (lf 1892581) (lf 1892581)) (node (lf 3227907) (lf 7231925398996240449556) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1138699) (lf 3244363) (lf 828760191729549348) (lf 1138699)) (node (lf 128105521160359) (lf 819734300642705424) (lf 134153572581444) (lf 128105521160359)) (node (lf 12175328513094792527882) (lf 954876378753957966) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930605) (lf 828753594659684360) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82209907356971112272592904) (lf 3441021) (lf 1098981674311974950) (lf 82209907356971112272592904)) (node (lf 96218744414351) (lf 8043735258429244735504) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995625029) (lf 105013292859412) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315731) (lf 134153975185416) (lf 16846315731) (lf 16846315731))) (node (node (lf 84628054252200188107194376) (lf 783715955829489692) (lf 972880879511109680) (lf 84628054252200188107194376)) (node (lf 135801968418983) (lf 7822176177757792567324) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825607806998102042) (lf 882810542271004722) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304224719069) (lf 7231970430594467725324) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269903) (lf 954870335600754742) (lf 7231970454783723536440) (lf 1269903)) (node (lf 139100906021037) (lf 1080956277599633448) (lf 139100906021037) (lf 139100906021037)) (node (lf 7315726437) (lf 16375341136) (lf 7315726437) (lf 7315726437)) (node (lf 3490065) (lf 7305757411287486660628) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 1098987170662236180) (lf 1138821)) (node (lf 417827) (lf 963883583041880142) (lf 1044936275599687736) (lf 417827)) (node (lf 614467) (lf 8855364991469339918380) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 765688905285599240) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887580933094851559428) (lf 3473751) (lf 1062952873400696868) (lf 9887580933094851559428)) (node (lf 6862972516324592599178) (lf 9297861653864642740240) (lf 1062960569982255178) (lf 6862972516324592599178)) (node (lf 129757137682572) (lf 1135026961187274842) (lf 129757137682572) (lf 129757137682572)) (node (lf 16980484269) (lf 120952453464072) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161207443) (lf 878297594512916496) (lf 7231970447087142141994) (lf 14161207443)) (node (lf 3288670225) (lf 783718697226534936) (lf 3288670225) (lf 3288670225)) (node (lf 134704738771141) (lf 107764957872164) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577781975) (lf 7231790286609372577804) (lf 16577781975) (lf 16577781975))) (node (node (lf 51129237020685) (lf 783718705078321192) (lf 111056043720752) (lf 51129237020685)) (node (lf 8120639529) (lf 8855220867485170778140) (lf 8120639529) (lf 8120639529)) (node (lf 14832853205) (lf 103360469008444) (lf 14832853205) (lf 14832853205)) (node (lf 1007711) (lf 8707908114877520871436) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1409359877) (lf 3211569) (lf 1099008061383475220) (lf 1409359877)) (node (lf 100617059360903) (lf 116561319755860) (lf 1098986073834946620) (lf 100617059360903)) (node (lf 1035945575865442498) (lf 8855256906177794457646) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 132506789404841) (lf 801722100888010760) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10537246853) (lf 3342691) (lf 118753162035236) (lf 10537246853)) (node (lf 33538393350181) (lf 7895981161854204739600) (lf 1098997070427783250) (lf 33538393350181)) (node (lf 130855776862350) (lf 12818448392) (lf 130855776862350) (lf 130855776862350)) (node (lf 1974385) (lf 846777889042399240) (lf 1974385) (lf 1974385))) (node (node (lf 117108525670533) (lf 1135014318145765392) (lf 990885382684540970) (lf 117108525670533)) (node (lf 1089971177395601554) (lf 954858784151683096) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 103367511432038939215052822) (lf 860285396771553322) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255266875) (lf 6789167508031340363788) (lf 8255266875) (lf 8255266875))) (node (node (lf 121506840682645) (lf 1080958479508570156) (lf 7305739413381651562546) (lf 121506840682645)) (node (lf 138001394393267) (lf 6862963506918730334248) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832836769) (lf 134153572704324) (lf 14832836769) (lf 14832836769)) (node (lf 8658067577) (lf 801722100888240148) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 1062942977795899428) (lf 11208351879)) (node (lf 57728185999399) (lf 1135026963804553306) (lf 1098997068951388220) (lf 57728185999399)) (node (lf 7047094341) (lf 981880384332185646) (lf 7047094341) (lf 7047094341)) (node (lf 15906726091) (lf 101158828146696) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222795) (lf 3375481) (lf 765703201487142950) (lf 11745222795)) (node (lf 129754989961386) (lf 8855256889685120040976) (lf 129754989961386) (lf 129754989961386)) (node (lf 118211795902611) (lf 860290892316508172) (lf 118211795902611) (lf 118211795902611)) (node (lf 140753663541484) (lf 107757508788232) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14429642887) (lf 131952334995480) (lf 891813885987192880) (lf 14429642887)) (node (lf 1499191) (lf 1080980466318344216) (lf 1499191) (lf 1499191)) (node (lf 5973401625) (lf 107764957872176) (lf 5973401625) (lf 5973401625)) (node (lf 14020102025499227553884) (lf 1044912086343614476) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 221207) (lf 1080959579020197934) (lf 1098987172675502130) (lf 221207)) (node (lf 8389107771) (lf 7896044225443127574568) (lf 8389107771) (lf 8389107771)) (node (lf 1876131) (lf 134153976143946) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 1098976175545794580) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5033517067) (lf 3408207) (lf 1044932977064558628) (lf 5033517067)) (node (lf 127555698237606) (lf 963849490866044944) (lf 1098997069488259140) (lf 127555698237606)) (node (lf 15772278987) (lf 8855419053356566134862) (lf 15772278987) (lf 15772278987)) (node (lf 13429788193594314407980) (lf 1062940778772611080) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 82209907429036952849055752) (lf 3383707) (lf 972868784883367974) (lf 82209907429036952849055752)) (node (lf 1071961176664260774) (lf 8043744265628499492880) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51133264076821) (lf 860288693830090772) (lf 51133264076821) (lf 51133264076821)) (node (lf 139104664576213) (lf 129749620490248) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6107144219) (lf 878301993364799516) (lf 134153035546672) (lf 6107144219)) (node (lf 9076653869361651826838) (lf 756690507358601244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020867820241098) (lf 97862910869554) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 139104664527069) (lf 8560136003903971360780) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1564815) (lf 1135007172595253302) (lf 8560136028093227171896) (lf 1564815)) (node (lf 138551150198956) (lf 6862972516317008347180) (lf 138551150198956) (lf 138551150198956)) (node (lf 7315693605) (lf 134154512228434) (lf 7315693605) (lf 7315693605)) (node (lf 3490073) (lf 7969840197942238478356) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 972858889278717972) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 113260637388878) (lf 1098993770148020280) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 954857687056285740) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 846753699786227720) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887652997286160605188) (lf 3391835) (lf 972885277557686308) (lf 9887652997286160605188)) (node (lf 8633913991695749628042) (lf 6862945479326081286160) (lf 1062964968028782672) (lf 8633913991695749628042)) (node (lf 44535523139655) (lf 105013292728328) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584210991) (lf 828760191729549320) (lf 7584210991) (lf 7584210991))) (node (node (lf 7748434236364146507923) (lf 927848735286345744) (lf 8560136020396645777450) (lf 7748434236364146507923)) (node (lf 91882494582086001678942224) (lf 1080956277062172696) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510330671253) (lf 6375997476) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926621024345) (lf 76969035464716) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 85837127537679366701088780) (lf 963862690173468712) (lf 129749620490288) (lf 85837127537679366701088780)) (node (lf 1515702) (lf 9297996768450533867548) (lf 1515702) (lf 1515702)) (node (lf 16980353237) (lf 891820491177246788) (lf 16980353237) (lf 16980353237)) (node (lf 14093889000144529899614) (lf 846758097832935444) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 2483134469) (lf 3424565) (lf 91264834125860) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 981902379597906006) (lf 8707755018878469062716) (lf 8486285992611741450374)) (node (lf 8486466157489704943750) (lf 837765196256067630) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080992019110461608) (lf 891794094777597960) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1171471) (lf 3260781) (lf 16375218212) (lf 1171471)) (node (lf 59927477755949) (lf 9297933711458680799248) (lf 8707908156658962727000) (lf 59927477755949)) (node (lf 62127843434513) (lf 120952655151112) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926084186161) (lf 972878680487821320) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 116558232961156) (lf 107213926793240) (lf 8707836073776157229098) (lf 116558232961156)) (node (lf 3825623077) (lf 95665565057048) (lf 3825623077) (lf 3825623077)) (node (lf 135804250415303) (lf 105014769614890) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599003) (lf 765688907835981836) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730837) (lf 107213927415852) (lf 7231970451485188653106) (lf 121508719730837)) (node (lf 138001260109995) (lf 774711502937882664) (lf 138001260109995) (lf 138001260109995)) (node (lf 140752254075040) (lf 972886377539240006) (lf 140752254075040) (lf 140752254075040)) (node (lf 1056889) (lf 891794094777827348) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 103358119936036) (lf 13356032135)) (node (lf 57727649128485) (lf 1135039058432458864) (lf 7969885260326791331908) (lf 57727649128485)) (node (lf 7046995977) (lf 1135002771931463726) (lf 7046995977) (lf 7046995977)) (node (lf 16846250187) (lf 5369004040) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892968591) (lf 3473785) (lf 91264834207782) (lf 13892968591)) (node (lf 129754989961356) (lf 8855274904083629555728) (lf 129754989961356) (lf 129754989961356)) (node (lf 8929206034056162730178) (lf 909832137485139980) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986896979) (lf 134153572483080) (lf 7986896979) (lf 7986896979))) (node (node (lf 31337759285257) (lf 138549404860440) (lf 972878680487821360) (lf 31337759285257)) (node (lf 11437512781245968695318) (lf 1080983764853276696) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 66526426865689) (lf 6375997488) (lf 66526426865689) (lf 66526426865689)) (node (lf 14020088513050138345532) (lf 1098976175008923660) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 778263) (lf 95665565229102) (lf 134152364621874) (lf 778263)) (node (lf 1024061) (lf 7822347321140702724136) (lf 1024061) (lf 1024061)) (node (lf 1892515) (lf 118760074313808) (lf 1892515) (lf 1892515)) (node (lf 3195149) (lf 7453313349478921994260) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13624254603) (lf 3539279) (lf 882806686598234148) (lf 13624254603)) (node (lf 32438747504683) (lf 1134986279256260624) (lf 1099008064604700740) (lf 32438747504683)) (node (lf 15906463941) (lf 9298239990318203011150) (lf 15906463941) (lf 15906463941)) (node (lf 16175177963) (lf 882798990016725000) (lf 16175177963) (lf 16175177963))) (node (node (lf 87970662170764) (lf 3506559) (lf 1099008062591434790) (lf 87970662170764)) (node (lf 3288719405) (lf 8855419019271705673744) (lf 3288719405) (lf 3288719405)) (node (lf 121510599237843) (lf 81370236452884) (lf 121510599237843) (lf 121510599237843)) (node (lf 138554908754132) (lf 1044953867785797640) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 12550643867) (lf 927848736091652124) (lf 972885277557686320) (lf 12550643867)) (node (lf 3825655833) (lf 6862963500321660567580) (lf 3825655833) (lf 3825655833)) (node (lf 1126020317460381850) (lf 1044932977064927282) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9445872513900345131228) (lf 1098986070613721100) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 2214830097) (lf 954865386523361338) (lf 882806687403638840) (lf 2214830097)) (node (lf 1564859) (lf 8855220876281263800364) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 134154915668056) (lf 15638241477) (lf 15638241477)) (node (lf 3473693) (lf 1098981673104015380) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 155653) (lf 3490079) (lf 7969876226739257507860) (lf 155653)) (node (lf 10805813393) (lf 1080966176089964602) (lf 8707746009480191049784) (lf 10805813393)) (node (lf 1441222253529727024) (lf 8043600165833586163756) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 1892455) (lf 134155183317084) (lf 1892455) (lf 1892455))) (node (node (lf 13624500363) (lf 3227987) (lf 134152767078436) (lf 13624500363)) (node (lf 96218878664843) (lf 6862891436130552741904) (lf 1098993771087544390) (lf 96218878664843)) (node (lf 15906611397) (lf 981901275053113428) (lf 15906611397) (lf 15906611397)) (node (lf 132507057823917) (lf 103358119936008) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5570207763) (lf 107212047581200) (lf 93463857463338) (lf 5570207763)) (node (lf 3288719377) (lf 1134986279257047056) (lf 3288719377) (lf 3288719377)) (node (lf 121510330785941) (lf 134150351478804) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147507) (lf 1062977062656868360) (lf 8121147507) (lf 8121147507))) (node (node (lf 14698111115) (lf 981874339434151964) (lf 909835981346619440) (lf 14698111115)) (node (lf 66524279136281) (lf 8855211860285916020764) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718556701) (lf 945860937456959544) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872510601273245884) (lf 990868890010124300) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1335435) (lf 3391789) (lf 8117513229723985657876) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 963886881576763476) (lf 1099005864776106040) (lf 88859811084653856798556166)) (node (lf 15369674949) (lf 8855419034664868462636) (lf 15369674949) (lf 15369674949)) (node (lf 8121032807) (lf 990868890009567240) (lf 8121032807) (lf 8121032807))) (node (node (lf 11610988683) (lf 3277149) (lf 972886377069330468) (lf 11610988683)) (node (lf 59926672416811) (lf 8855193839290336739344) (lf 134154914824272) (lf 59926672416811)) (node (lf 100949364644899552838074382) (lf 105015708942344) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194287) (lf 97861903990792) (lf 16175194287) (lf 16175194287))) (node (node (lf 1946329107) (lf 981874338628845584) (lf 8707746001783609655338) (lf 1946329107)) (node (lf 92487031319406406267060242) (lf 954857684640038936) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9003002018649834406036) (lf 16376127524) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13872496543862660726840) (lf 76971182948364) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 86322065875085) (lf 878301994438541356) (lf 1062968266563715120) (lf 86322065875085)) (node (lf 33539064487979) (lf 8043744272225569259548) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353237) (lf 107758515519556) (lf 16980353237) (lf 16980353237)) (node (lf 2056439) (lf 1062930883167944724) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 846770192460890148) (lf 10000375941)) (node (lf 31338833174565) (lf 1135024766928781398) (lf 990895278289190972) (lf 31338833174565)) (node (lf 5973352519) (lf 8855392014166615818286) (lf 5973352519) (lf 5973352519)) (node (lf 7449976939) (lf 990873288056143880) (lf 7449976939) (lf 7449976939))) (node (node (lf 3154239499) (lf 3408241) (lf 134154914824228) (lf 3154239499)) (node (lf 59927477723149) (lf 7895990169053459496976) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438020456222141603906) (lf 16375341064) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 111225898279995991998988336) (lf 891816085010481160) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1677910023) (lf 107214866432024) (lf 97861903990832) (lf 1677910023)) (node (lf 4094107685) (lf 1080966172666970136) (lf 4094107685) (lf 4094107685)) (node (lf 1108004270018969750) (lf 1044928579018416170) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16846250171) (lf 846753699786522636) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117414157133615939724) (lf 927837191689322542) (lf 882803388868755506) (lf 8117414157133615939724)) (node (lf 9224227823600260169882) (lf 8855220874082240544808) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 134153706922054) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 1044916484390125588) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2751602697) (lf 3342661) (lf 127550328537124) (lf 2751602697)) (node (lf 57728186064937) (lf 756683904919994384) (lf 972885277557784644) (lf 57728186064937)) (node (lf 1663051) (lf 9298239979323086733370) (lf 1663051) (lf 1663051)) (node (lf 68727060930667) (lf 129749620129800) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 44533509398541) (lf 3375485) (lf 828753596270444582) (lf 44533509398541)) (node (lf 11142328842871013457934) (lf 927820696129224720) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 51133264076883) (lf 1044912086343999500) (lf 51133264076883) (lf 51133264076883)) (node (lf 16443662515) (lf 134153706717192) (lf 16443662515) (lf 16443662515))) (node (node (lf 84628054252200188107210772) (lf 774704902311346204) (lf 882808885621522480) (lf 84628054252200188107210772)) (node (lf 101717107859607) (lf 6420223628153316507676) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278219) (lf 16376127536) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067180221) (lf 8117396131735627300876) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1319055) (lf 927841589735833654) (lf 8707908135768241799218) (lf 1319055)) (node (lf 8389107741) (lf 963862687287787560) (lf 8389107741) (lf 8389107741)) (node (lf 1990819) (lf 129755190755408) (lf 1990819) (lf 1990819)) (node (lf 3408145) (lf 8707691946493453205524) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 155659) (lf 3227941) (lf 1098986071150592020) (lf 155659)) (node (lf 303139) (lf 954876381639639118) (lf 8560181064089500958776) (lf 303139)) (node (lf 1597507) (lf 8855274919476792344620) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 134156257165407) (lf 6912794663) (lf 6912794663))) (node (node (lf 15944059559941) (lf 3359063) (lf 972880879511109668) (lf 15944059559941)) (node (lf 102816082649227) (lf 8043483056850111528976) (lf 8707908146763358076998) (lf 102816082649227)) (node (lf 129757137682628) (lf 981902374564741206) (lf 129757137682628) (lf 129757137682628)) (node (lf 16980484325) (lf 5369102344) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013707411) (lf 774708755769425936) (lf 6936777505910978658346) (lf 12013707411)) (node (lf 3288702993) (lf 1080949679992307736) (lf 3288702993) (lf 3288702993)) (node (lf 121510599237829) (lf 105015306240036) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986667575) (lf 666609713886167052) (lf 7986667575) (lf 7986667575))) (node (node (lf 51129237069837) (lf 1134996726765027356) (lf 1044943972181000240) (lf 51129237069837)) (node (lf 8120639529) (lf 7600842270470639566876) (lf 8120639529) (lf 8120639529)) (node (lf 1810651) (lf 882810542942093372) (lf 1810651) (lf 1810651)) (node (lf 1056863) (lf 1098993767195230220) (lf 1056863) (lf 1056863)))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 1098999265290321940) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 1080980469741125716) (lf 7969876248729490063420) (lf 127005338443943)) (node (lf 5839118407) (lf 7600878309163263246382) (lf 5839118407) (lf 5839118407)) (node (lf 7584161833) (lf 747678904554258440) (lf 7584161833) (lf 7584161833))) (node (node (lf 10537279629) (lf 3162467) (lf 111056043720740) (lf 10537279629)) (node (lf 33538124898317) (lf 6715389541134645952528) (lf 1062977062656868432) (lf 33538124898317)) (node (lf 130855776895174) (lf 108858027065352) (lf 130855776895174) (lf 130855776895174)) (node (lf 16040911023) (lf 1044932977064558600) (lf 16040911023) (lf 16040911023))) (node (node (lf 5704458261) (lf 89619862323216) (lf 1098987172138631210) (lf 5704458261)) (node (lf 133603213598867) (lf 1135001672419213336) (lf 133603213598867) (lf 133603213598867)) (node (lf 1761367) (lf 91265841102886) (lf 1761367) (lf 1761367)) (node (lf 8389615723) (lf 134149814124556) (lf 8389615723) (lf 8389615723))) (node (node (lf 121506572230797) (lf 963864889196724268) (lf 134155988697136) (lf 121506572230797)) (node (lf 11585104750433446215706) (lf 9298239962830412316700) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 778327) (lf 1044942872669577284) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 6936741465019331723284) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 945849385739436068) (lf 2617319431)) (node (lf 26940786663433) (lf 1080983770423492698) (lf 1098993770416455740) (lf 26940786663433)) (node (lf 5973270537) (lf 963865985822670894) (lf 5973270537) (lf 5973270537)) (node (lf 7181262891) (lf 91262015537160) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731956871) (lf 3506545) (lf 134155988697124) (lf 9731956871)) (node (lf 130303739125901) (lf 9297942718657935556624) (lf 130303739125901) (lf 130303739125901)) (node (lf 102158438020456222074355730) (lf 105012756086796) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153054011731837160) (lf 1062952873400696840) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12282159251) (lf 117658683621400) (lf 134152364376112) (lf 12282159251)) (node (lf 11363464596172407341076) (lf 1080977167783411736) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 66526426882133) (lf 105015708942384) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727732019293) (lf 76971183046668) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 270359) (lf 963865988708352046) (lf 8707746006181656166450) (lf 270359)) (node (lf 4094124061) (lf 819747499211669544) (lf 4094124061) (lf 4094124061)) (node (lf 1925349) (lf 990902981514461258) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 801722102901522452) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1006739467) (lf 3293515) (lf 846774590507466788) (lf 1006739467)) (node (lf 12349415590) (lf 837748699420622864) (lf 1098993770953326660) (lf 12349415590)) (node (lf 12175328519691862294538) (lf 8043744299713359953998) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314408036) (lf 909818389160312840) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 82209907429028706310520840) (lf 3506557) (lf 882796791798988838) (lf 82209907429028706310520840)) (node (lf 131403384971431) (lf 8855391997673941401616) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995624981) (lf 860280997248581652) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315699) (lf 118753162035208) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269787) (lf 783712101566103580) (lf 990895278289027120) (lf 1269787)) (node (lf 7010591510958326464662) (lf 7895963154052764991516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439179) (lf 882803389875388466) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719037) (lf 7305757406889440149516) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1564827) (lf 981884785264377910) (lf 7305757431078695960632) (lf 1564827)) (node (lf 139100906021021) (lf 9298239969427482083368) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258181) (lf 972892981051457618) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 7453331363877431509012) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 909808493958610964) (lf 1204357)) (node (lf 1368227) (lf 981897979403911246) (lf 1062950674377605176) (lf 1368227)) (node (lf 680003) (lf 9298086849239174463532) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 76969035268104) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887652990688889487364) (lf 3490135) (lf 134153035546660) (lf 9887652990688889487364)) (node (lf 8633913991695816810658) (lf 6346436645261274316816) (lf 134153975234634) (lf 8633913991695816810658)) (node (lf 1062970471896088716) (lf 1135039055815180400) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 9298240007368016167084) (lf 127550328537096) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013756563) (lf 819744752043212816) (lf 7453331375972059414570) (lf 12013756563)) (node (lf 7583703081) (lf 819747494782369816) (lf 7583703081) (lf 7583703081)) (node (lf 119311307415701) (lf 108864469516324) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781943) (lf 666609716033650700) (lf 16577781943) (lf 16577781943))) (node (node (lf 51131384569877) (lf 819747502097350696) (lf 118753162035248) (lf 51131384569877)) (node (lf 8120639513) (lf 783712105122873372) (lf 8120639513) (lf 8120639513)) (node (lf 16980353243) (lf 972882535489667132) (lf 16980353243) (lf 16980353243)) (node (lf 974959) (lf 81367081975828) (lf 974959) (lf 974959)))) (node (node (node (lf 2483101701) (lf 3244337) (lf 91262686642212) (lf 2483101701)) (node (lf 127005875364007) (lf 1135023665269669972) (lf 891816085681651772) (lf 127005875364007)) (node (lf 963883583311200390) (lf 819750797746552878) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132506789388457) (lf 828743699054886920) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11610988677) (lf 3211625) (lf 120952453726244) (lf 11610988677)) (node (lf 26941055082509) (lf 8043555114444149587984) (lf 1098999269451071570) (lf 26941055082509)) (node (lf 1071970524325265550) (lf 6375997448) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129856946225) (lf 882806686598234120) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 85771907383428) (lf 107212852920344) (lf 1044928579018293290) (lf 85771907383428)) (node (lf 1089973376418857106) (lf 963865983540641816) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 119311441748167) (lf 882810541734133802) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255135803) (lf 6936741460621285212172) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914654638221) (lf 1080958476085649452) (lf 828760193340211250) (lf 103914654638221)) (node (lf 103916399583387) (lf 7822194198753371848744) (lf 103916399583387) (lf 103916399583387)) (node (lf 17248755873) (lf 909835989198389318) (lf 17248755873) (lf 17248755873)) (node (lf 8658067569) (lf 828743699055116308) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 134151827439652) (lf 13355835527)) (node (lf 57727112241161) (lf 1135026965952036954) (lf 8707908141265799938108) (lf 57727112241161)) (node (lf 5436383241) (lf 9298140893534214635566) (lf 5436383241) (lf 5436383241)) (node (lf 15906726059) (lf 103358119837704) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892706443) (lf 3408249) (lf 828753594659766310) (lf 13892706443)) (node (lf 129753983303820) (lf 819734305072136208) (lf 129753983303820) (lf 129753983303820)) (node (lf 133605361361107) (lf 882810539720867852) (lf 133605361361107) (lf 133605361361107)) (node (lf 140753663541480) (lf 972885277557686280) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14429905047) (lf 131954482479128) (lf 909828284765110320) (lf 14429905047)) (node (lf 31339772796967) (lf 116556286296088) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882073) (lf 108864469516336) (lf 66526426882073) (lf 66526426882073)) (node (lf 14020102025499227553852) (lf 1062926485121531916) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 221199) (lf 1080971124630487086) (lf 8560199075189475590194) (lf 221199)) (node (lf 68723570860061) (lf 8043618178033072422952) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925351) (lf 134153975357514) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 6936804515414115024916) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597722763) (lf 3440975) (lf 1062947375842476068) (lf 9597722763)) (node (lf 127555698237606) (lf 981863889643962384) (lf 1098999268511547460) (lf 127555698237606)) (node (lf 15772377291) (lf 981897976518230094) (lf 15772377291) (lf 15772377291)) (node (lf 13429788191944845590572) (lf 134151558971400) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 87970662170764) (lf 3408255) (lf 1062940778772955174) (lf 87970662170764)) (node (lf 1071961176664260750) (lf 8855401004873196158992) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972254741) (lf 860290892853379092) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664461525) (lf 16375218184) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6107389979) (lf 837759151358033948) (lf 891820483057057840) (lf 6107389979)) (node (lf 9076653868811560468630) (lf 9297915703657241051164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 990912328639266970) (lf 972882534818578482) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 139104664527037) (lf 8707709956493916209164) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 855771900466610318) (lf 1135014320695902262) (lf 8707709980683172020280) (lf 855771900466610318)) (node (lf 138551150198940) (lf 7600842279266732589100) (lf 138551150198940) (lf 138551150198940)) (node (lf 6778560549) (lf 990910678095855704) (lf 6778560549) (lf 6778560549)) (node (lf 3522841) (lf 8117414150532183326740) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 990873288056635412) (lf 1204359)) (node (lf 1368103) (lf 113262784872526) (lf 8560262128882793775160) (lf 1368103)) (node (lf 1728707) (lf 9298113870836938735660) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 882782497342062600) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321394720907) (lf 3490139) (lf 1044942872669356068) (lf 86321394720907)) (node (lf 1417261) (lf 7600815242275805528080) (lf 134154512121936) (lf 1417261)) (node (lf 61028197556295) (lf 81370235961352) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449731119) (lf 846774590507466760) (lf 7449731119) (lf 7449731119))) (node (node (lf 1220629) (lf 954852740864573456) (lf 8707709972986590625834) (lf 1220629)) (node (lf 1466419) (lf 92367030124568) (lf 1466419) (lf 1466419)) (node (lf 134705007206549) (lf 118760074313764) (lf 134705007206549) (lf 134705007206549)) (node (lf 66527500640313) (lf 828739301008506892) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 85837127663781805736280084) (lf 92369916461096) (lf 16375218224) (lf 85837127663781805736280084)) (node (lf 12416630952) (lf 8043708243428550230044) (lf 12416630952) (lf 12416630952)) (node (lf 14832803997) (lf 891820484734795844) (lf 14832803997) (lf 14832803997)) (node (lf 2105595) (lf 882786895388770324) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 1044926379994693668) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 1080981569252753494) (lf 1098987173346590780) (lf 8486322021408760414342)) (node (lf 5436399685) (lf 7822347324439237607470) (lf 5436399685) (lf 5436399685)) (node (lf 128108541542568) (lf 909808493555515400) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1140973579) (lf 3309933) (lf 1044950569250865188) (lf 1140973579)) (node (lf 59926672416781) (lf 6715398548333900709904) (lf 1099005866923589720) (lf 59926672416781)) (node (lf 7583965201) (lf 127556167467016) (lf 7583965201) (lf 7583965201)) (node (lf 62129722499121) (lf 1044936275599491080) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 954848892909928580) (lf 95668450738200) (lf 8707908131370195288106) (lf 954848892909928580)) (node (lf 3825623061) (lf 1135002771930857496) (lf 3825623061) (lf 3825623061)) (node (lf 119311441649815) (lf 93464864358442) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980598971) (lf 7969759128750899150860) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730829) (lf 1135001675037114412) (lf 846774591849726002) (lf 121508719730829)) (node (lf 7010609527555859234970) (lf 9297933724652820332584) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 17181671584) (lf 1044943978019749958) (lf 17181671584) (lf 17181671584)) (node (lf 1056881) (lf 81369229557780) (lf 1056881) (lf 1056881)))) (node (node (node (lf 891803995751956615) (lf 3178821) (lf 107756703318052) (lf 891803995751956615)) (node (lf 31338833158153) (lf 1135039060579942512) (lf 8560181070686570725444) (lf 31338833158153)) (node (lf 7047159889) (lf 8855392018564662329398) (lf 7047159889) (lf 7047159889)) (node (lf 16846250155) (lf 115454224138248) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600842263877932630150) (lf 3506553) (lf 1044926379994775590) (lf 7600842263877932630150)) (node (lf 1433647) (lf 9297996761853464100880) (lf 1433647) (lf 1433647)) (node (lf 8929188018558074372242) (lf 105012756348940) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7718199347) (lf 108857020432392) (lf 7718199347) (lf 7718199347))) (node (node (lf 48929945329673) (lf 138551552344088) (lf 990893079265738800) (lf 48929945329673)) (node (lf 11437512781245968597014) (lf 119854821228568) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 8120901657) (lf 118760074313776) (lf 8120901657) (lf 8120901657)) (node (lf 14020102025498287898684) (lf 6936804511016068513804) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 778255) (lf 107214061633582) (lf 8560262125584258891826) (lf 778255)) (node (lf 4094009373) (lf 927833890268758056) (lf 4094009373) (lf 4094009373)) (node (lf 1990891) (lf 118753631862864) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 828743700665794580) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11476787339) (lf 3211601) (lf 891813885987192868) (lf 11476787339)) (node (lf 90068884532267570048622626) (lf 6198808649475800924176) (lf 972886377069412422) (lf 90068884532267570048622626)) (node (lf 13624713357) (lf 8043744303011894837332) (lf 13624713357) (lf 13624713357)) (node (lf 16980484331) (lf 93463857414152) (lf 16980484331) (lf 16980484331))) (node (node (lf 10738606222) (lf 3539327) (lf 828755793683021866) (lf 10738606222)) (node (lf 26941189365777) (lf 981863891657768976) (lf 26941189365777) (lf 26941189365777)) (node (lf 119311307530437) (lf 972882532805312532) (lf 119311307530437) (lf 119311307530437)) (node (lf 134706416615636) (lf 1062968266563715080) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 14698127515) (lf 954852741669879836) (lf 990899676335603760) (lf 14698127515)) (node (lf 8120639543) (lf 7600833263271384809500) (lf 8120639543) (lf 8120639543)) (node (lf 1810525) (lf 1062954527366152242) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131196) (lf 8707754992490189996044) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 270365) (lf 954870335869190202) (lf 7748515317645549535288) (lf 270365)) (node (lf 1564855) (lf 783720901215895596) (lf 1564855) (lf 1564855)) (node (lf 16443613413) (lf 134154914881624) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 7305793440084505690132) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 286725) (lf 3522847) (lf 8117450179329202356244) (lf 286725)) (node (lf 1319069) (lf 102265521111098) (lf 1098986073566511160) (lf 1319069)) (node (lf 1441222253529727008) (lf 8855256905078282829868) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 7047274567) (lf 1062977062656868447) (lf 7047274567) (lf 7047274567))) (node (node (lf 7453250302387237781643) (lf 3277139) (lf 882808885621522468) (lf 7453250302387237781643)) (node (lf 129204361732267) (lf 7600761199080276983824) (lf 8560262136579375169606) (lf 129204361732267)) (node (lf 14832672909) (lf 1080980466855444564) (lf 14832672909) (lf 14832672909)) (node (lf 16980517101) (lf 107756703318024) (lf 16980517101) (lf 16980517101))) (node (node (lf 5570453523) (lf 734172510832263184) (lf 972870983906361386) (lf 5570453523)) (node (lf 7583703087) (lf 774704900767711256) (lf 7583703087) (lf 7583703087)) (node (lf 134704470319301) (lf 105014500835364) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147495) (lf 134155988697096) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698373275) (lf 981891931620196380) (lf 108857020432432) (lf 14698373275)) (node (lf 466985) (lf 774704905868115996) (lf 466985) (lf 466985)) (node (lf 1567303803656110108) (lf 972882535221231672) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 1056891) (lf 1044912086343876620) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1597579) (lf 3457325) (lf 1098993767732101140) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 981901277938794580) (lf 1099008063799394360) (lf 88859811120682653817520134)) (node (lf 14295801989) (lf 1080958476622889004) (lf 14295801989) (lf 14295801989)) (node (lf 7584161893) (lf 1062926485121237000) (lf 7584161893) (lf 7584161893))) (node (node (lf 86321394720901) (lf 3342685) (lf 1044943972181000228) (lf 86321394720901)) (node (lf 33538124898341) (lf 756683910288834576) (lf 1044956066809086032) (lf 33538124898341)) (node (lf 131405532717255) (lf 107764957872136) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943823) (lf 945853783786012680) (lf 16040943823) (lf 16040943823))) (node (node (lf 1946361877) (lf 981891930814890000) (lf 1098986072626987050) (lf 1946361877)) (node (lf 102816619585683) (lf 963864884028997656) (lf 102816619585683) (lf 102816619585683)) (node (lf 9002984002601856041108) (lf 16375341092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 113643749955258445145505848) (lf 972854491231846412) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 103914386186389) (lf 837764099630121004) (lf 134154914824240) (lf 103914386186389)) (node (lf 32439015923739) (lf 8855401011470265925660) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832803997) (lf 945863680263340100) (lf 14832803997) (lf 14832803997)) (node (lf 2056431) (lf 134150350995476) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221601413) (lf 3391803) (lf 882798990016725028) (lf 13221601413)) (node (lf 22542605918217) (lf 1080983764853276707) (lf 1044938474622943292) (lf 22542605918217)) (node (lf 7047094343) (lf 954858786567913518) (lf 7047094343) (lf 7047094343)) (node (lf 8255283307) (lf 1044916484389896200) (lf 8255283307) (lf 8255283307))) (node (node (lf 3154239495) (lf 3441009) (lf 1044956066809085988) (lf 3154239495)) (node (lf 90673421238059478307651596) (lf 8043564121643404345360) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102157552558725185994768402) (lf 860268902083624972) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 111225898279995991730552880) (lf 103359462211592) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 3691192343) (lf 113260637044760) (lf 972875381952888880) (lf 3691192343)) (node (lf 4094107669) (lf 102262634922008) (lf 4094107669) (lf 4094107669)) (node (lf 1108003719927611542) (lf 1062954526829281322) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16846119099) (lf 882782497342357516) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117414155484147122316) (lf 927848737299611694) (lf 7969876243231931924530) (lf 8117414155484147122316)) (node (lf 1548349) (lf 783718702192640040) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 111063492853834) (lf 942187) (lf 942187)) (node (lf 3195139) (lf 1062930883168043028) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2751668233) (lf 3342663) (lf 129749620228132) (lf 2751668233)) (node (lf 57727649128457) (lf 774698303697911824) (lf 1044942872669454404) (lf 57727649128457)) (node (lf 12175328519692063694914) (lf 8043735292514105196622) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68726792478765) (lf 16374857736) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 44533509398537) (lf 3391869) (lf 8560118003799113007142) (lf 44533509398537)) (node (lf 11142328842871013425166) (lf 9298086833846011674640) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 48933972369477) (lf 134153237528588) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880275) (lf 111056043720712) (lf 16577880275) (lf 16577880275))) (node (node (lf 84628054252196339615170568) (lf 878296495806578716) (lf 891816085010481200) (lf 84628054252196339615170568)) (node (lf 135802102669479) (lf 6862945485923151052828) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961242) (lf 860288695843356722) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067049149) (lf 8707691942095406694412) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1564833) (lf 927848737836482614) (lf 1099005864373452850) (lf 1564833)) (node (lf 68723570745373) (lf 8855419032465845207080) (lf 68723570745373) (lf 68723570745373)) (node (lf 8929278100447367282850) (lf 129749620613200) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440913) (lf 1098979474080727060) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 7969885233938512265236) (lf 77978150488493595035746308)) (node (lf 319523) (lf 954876383787122766) (lf 1098987173078155320) (lf 319523)) (node (lf 565315) (lf 9297996777246626889772) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 666609712007053320) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740957921293) (lf 3408215) (lf 990895278289027108) (lf 24740957921293)) (node (lf 129205167055019) (lf 8855139796094808195088) (lf 1099005865715630150) (lf 129205167055019)) (node (lf 120959836651660) (lf 9298140915524447191126) (lf 120959836651660) (lf 120959836651660)) (node (lf 139104127590573) (lf 115454224236552) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161191059) (lf 878296495001272336) (lf 7231925411090868355114) (lf 14161191059)) (node (lf 7583703085) (lf 85769960259608) (lf 7583703085) (lf 7583703085)) (node (lf 134705007239381) (lf 105015708942372) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577880279) (lf 6789068428839538032652) (lf 16577880279) (lf 16577880279))) (node (node (lf 51129505521677) (lf 1135014318951071772) (lf 1062958370958917680) (lf 51129505521677)) (node (lf 8120639513) (lf 7822203199355556839452) (lf 8120639513) (lf 8120639513)) (node (lf 16980353243) (lf 909832140706365500) (lf 16980353243) (lf 16980353243)) (node (lf 1007735) (lf 8707836057283482812428) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1089541) (lf 3506479) (lf 8707908119275567382548) (lf 1089541)) (node (lf 100616656707719) (lf 1080980466318344259) (lf 8560172059089269456956) (lf 100616656707719)) (node (lf 98531217821735768159698950) (lf 7822239238048180518958) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032745) (lf 765693303332175880) (lf 8121032745) (lf 8121032745))) (node (node (lf 11611021453) (lf 3260771) (lf 1044946171204288548) (lf 11611021453)) (node (lf 59927477723179) (lf 7600833256674315042832) (lf 134155988697168) (lf 59927477723179)) (node (lf 113813011087502) (lf 111063492804616) (lf 113813011087502) (lf 113813011087502)) (node (lf 16040714415) (lf 1062947375842476040) (lf 16040714415) (lf 16040714415))) (node (node (lf 5704491029) (lf 107212048367632) (lf 909820588586516522) (lf 5704491029)) (node (lf 837769598262853778) (lf 819750793317302296) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 65426780905495) (lf 134153237741606) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389615707) (lf 6936723446222775697420) (lf 8389615707) (lf 8389615707))) (node (node (lf 88521223348365) (lf 963877534184423468) (lf 134156257165360) (lf 88521223348365)) (node (lf 103916399648939) (lf 6420241649148895789096) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 1062957277017636932) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 7231889370199221420052) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 972870983906312228) (lf 4764803079)) (node (lf 57727649128487) (lf 119857707155546) (lf 8560262131081817030716) (lf 57727649128487)) (node (lf 7047012361) (lf 9298122879135705120814) (lf 7047012361) (lf 7047012361)) (node (lf 16040960235) (lf 93461307228168) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745239183) (lf 3539313) (lf 134156257165348) (lf 11745239183)) (node (lf 130304812884109) (lf 7822239221555506102288) (lf 130304812884109) (lf 130304812884109)) (node (lf 120410953392339) (lf 860285394758287372) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153054011731837160) (lf 134153035546632) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14429642899) (lf 117660831105048) (lf 846777889042399280) (lf 14429642899)) (node (lf 1387141674337452052) (lf 963886874261880856) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 48934106603545) (lf 105015977410608) (lf 48934106603545) (lf 48934106603545)) (node (lf 70926889492541) (lf 972854491231944716) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 270351) (lf 963877534318641198) (lf 1098986073163857970) (lf 270351)) (node (lf 8389107771) (lf 7600896320263237877800) (lf 8389107771) (lf 8389107771)) (node (lf 1990885) (lf 1044946177043005514) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 7969795161945964691476) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2885787659) (lf 3342667) (lf 97861903990820) (lf 2885787659)) (node (lf 127555698237606) (lf 927820693310210064) (lf 8560262135479863541828) (lf 127555698237606)) (node (lf 99740291233317385788735498) (lf 8855401038958056620110) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110016824881924623630630956) (lf 91264834125832) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 82209907429036952849072140) (lf 3539325) (lf 7969876236634862157862) (lf 82209907429036952849072140)) (node (lf 131403384971407) (lf 954842293893496848) (lf 131403384971407) (lf 131403384971407)) (node (lf 46734814781461) (lf 105013292957716) (lf 46734814781461) (lf 46734814781461)) (node (lf 16309182643) (lf 120952453726216) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946378259) (lf 878297595318222876) (lf 1044938474622779440) (lf 1946378259)) (node (lf 9076653869361651925158) (lf 8043537106642709839900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855819) (lf 891817741525762098) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224653501) (lf 7453331359479384997900) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1237135) (lf 981891933365026870) (lf 846777890384609336) (lf 1237135)) (node (lf 139100905906333) (lf 1134999473396580392) (lf 139100905906333) (lf 139100905906333)) (node (lf 7047258149) (lf 1044950569250971730) (lf 7047258149) (lf 7047258149)) (node (lf 3375385) (lf 846758099175309332) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 8560199058696801173524) (lf 1335429)) (node (lf 1400995) (lf 981897981551394894) (lf 134152767275064) (lf 1400995)) (node (lf 1614019) (lf 8043735273822407524396) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 801717702841434120) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887652997286160605194) (lf 3539287) (lf 891820483057057828) (lf 9887652997286160605194)) (node (lf 8633859947400709554314) (lf 6420223621556246741008) (lf 1098993771355979850) (lf 8633859947400709554314)) (node (lf 129757137633420) (lf 105015709261880) (lf 129757137633420) (lf 129757137633420)) (node (lf 1957999) (lf 129749620228104) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 837759150552727568) (lf 846770193803214890) (lf 14161240211)) (node (lf 62125695639569) (lf 927833887449874456) (lf 62125695639569) (lf 62125695639569)) (node (lf 134704738771093) (lf 111063492804644) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577650871) (lf 1098959682334261260) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569869) (lf 837761900606865448) (lf 120952453726256) (lf 51131384569869)) (node (lf 12416630952) (lf 9297942725255005323292) (lf 12416630952) (lf 12416630952)) (node (lf 14832853149) (lf 1044940129527726140) (lf 14832853149) (lf 14832853149)) (node (lf 974943) (lf 801722100888141844) (lf 974943) (lf 974943)))) (node (node (node (lf 4630585349) (lf 3162419) (lf 828753594659684388) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 1135023667417153620) (lf 7969885255928744820796) (lf 6715398561535624495238)) (node (lf 1035941177349128326) (lf 9297978763947629002798) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131957033582820) (lf 846758097832804360) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11611119757) (lf 3178861) (lf 127550328799268) (lf 11611119757)) (node (lf 59926672416805) (lf 8855211853688846254096) (lf 1099005866520936530) (lf 59926672416805)) (node (lf 7583965263) (lf 115455096930312) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695761) (lf 891813885987192840) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 954848892909928580) (lf 92369915805720) (lf 1062942977796210730) (lf 954848892909928580)) (node (lf 8929061901273685835922) (lf 981880382318559256) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804250415315) (lf 882798991828877354) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599027) (lf 7231889365801174908940) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914386137229) (lf 1080971124496269356) (lf 8560118010396182773810) (lf 103914386137229)) (node (lf 138001394393259) (lf 8043555127638289121320) (lf 138001394393259) (lf 138001394393259)) (node (lf 17181671640) (lf 108864469598278) (lf 17181671640) (lf 17181671640)) (node (lf 1056893) (lf 846758097833033748) (lf 1056893) (lf 1056893)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 97859890708516) (lf 11208417415)) (node (lf 31339370061861) (lf 131952335061104) (lf 1099008064067829820) (lf 31339370061861)) (node (lf 7047159877) (lf 1080959576134516782) (lf 7047159877) (lf 7047159877)) (node (lf 16040943819) (lf 107756703219720) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222791) (lf 3424633) (lf 846767993437683750) (lf 11745222791)) (node (lf 1062952877763674252) (lf 9297978747454954586128) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 133605361377491) (lf 882782499154460684) (lf 133605361377491) (lf 133605361377491)) (node (lf 140753663525096) (lf 1044942872669356040) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 963870385950048390) (lf 10939727896) (lf 101160438923312) (lf 963870385950048390)) (node (lf 30239992635415) (lf 981902372551442456) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901717) (lf 111063492804656) (lf 8120901717) (lf 8120901717)) (node (lf 14020102025499227422780) (lf 7231925394598193938444) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 778267) (lf 95665565057059) (lf 1098989371698790450) (lf 778267)) (node (lf 499757) (lf 8855274917277769089064) (lf 499757) (lf 499757)) (node (lf 1990887) (lf 115461539381328) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 7231952420594004721684) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10403029131) (lf 3457359) (lf 134152364376100) (lf 10403029131)) (node (lf 15570763945) (lf 1080943082922508304) (lf 8707908145663846449220) (lf 15570763945)) (node (lf 8634058124478159274122) (lf 9298140911126400680014) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314358828) (lf 93461709930504) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 87970662170764) (lf 3441023) (lf 134151559315494) (lf 87970662170764)) (node (lf 1071961176664227982) (lf 963849493148254224) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995510293) (lf 882810540257738772) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135041812513980628) (lf 1062964968028782600) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10537361555) (lf 878304192388087836) (lf 107757508788272) (lf 10537361555)) (node (lf 1515577) (lf 6420241642551826022428) (lf 1515577) (lf 1515577)) (node (lf 1126020867820241050) (lf 990896933328093234) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 139104664395965) (lf 882782498147827724) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1318945) (lf 927843788759089210) (lf 1098981675519934520) (lf 1318945)) (node (lf 1135011022429847708) (lf 7822203208151649861676) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 15906709733) (lf 1044953867785855064) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 8560136008302017871892) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 1044916484390387732) (lf 1335431)) (node (lf 56628003266567) (lf 1135020366734786638) (lf 1098997068682952760) (lf 56628003266567)) (node (lf 1613893) (lf 8043744281021662281772) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 891789696731021320) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731940491) (lf 3539291) (lf 1062957271447273508) (lf 9731940491)) (node (lf 26941055131685) (lf 7822176171160722800656) (lf 990910671452045392) (lf 26941055131685)) (node (lf 100949364644900102929465414) (lf 12818087944) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194347) (lf 882803388063301640) (lf 16175194347) (lf 16175194347))) (node (node (lf 15944596496403) (lf 954870333050617872) (lf 1098981674580410410) (lf 15944596496403)) (node (lf 3959873587) (lf 783720896249823256) (lf 3959873587) (lf 3959873587)) (node (lf 134704470204565) (lf 120959097602084) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872528070710259417176) (lf 846753699786424332) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 85837127663781805736280076) (lf 1135014319756378152) (lf 990907372917112880) (lf 85837127663781805736280076)) (node (lf 12416630952) (lf 8855364982673246896156) (lf 12416630952) (lf 12416630952)) (node (lf 2072797) (lf 909834889686761540) (lf 2072797) (lf 2072797)) (node (lf 2105591) (lf 81369229459476) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483200005) (lf 3408183) (lf 134151558971428) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 1080981571400237142) (lf 909830484191166524) (lf 8486322024707295297670)) (node (lf 5973270597) (lf 8855364992568851546158) (lf 5973270597) (lf 5973270597)) (node (lf 131957033582760) (lf 81369229328392) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1140973575) (lf 3342701) (lf 134154512121892) (lf 1140973575)) (node (lf 33538124849165) (lf 6862972500923845558288) (lf 1099005867192025180) (lf 33538124849165)) (node (lf 1513271052884099088) (lf 127550328922120) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 62129454063665) (lf 1062950674377408520) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 116558702747780) (lf 107214061027352) (lf 828760191729549360) (lf 116558702747780)) (node (lf 4094058533) (lf 954863182198259736) (lf 4094058533) (lf 4094058533)) (node (lf 1108004270019068102) (lf 972882534281707562) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16846315739) (lf 8707628891700623392780) (lf 16846315739) (lf 16846315739))) (node (node (lf 6936696433977169445004) (lf 1135014320024813612) (lf 7969840214434912895026) (lf 6936696433977169445004)) (node (lf 9224227824150620029098) (lf 7600842277067709333544) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17181638816) (lf 1044943972181205062) (lf 17181638816) (lf 17181638816)) (node (lf 17249050865) (lf 945837291111579668) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1677795335) (lf 3227973) (lf 108856349163556) (lf 1677795335)) (node (lf 57728185999397) (lf 138549404860536) (lf 1098987173883461700) (lf 57728185999397)) (node (lf 5973352457) (lf 8855392020763685584954) (lf 5973352457) (lf 5973352457)) (node (lf 15772246187) (lf 118753161674760) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187857) (lf 3539321) (lf 6936777503711955402790) (lf 1187857)) (node (lf 26941189349415) (lf 7822347307946563190800) (lf 26941189349415) (lf 26941189349415)) (node (lf 8929206032956583854226) (lf 76972189941772) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577896691) (lf 972886377069330440) (lf 16577896691) (lf 16577896691))) (node (node (lf 48932092846101) (lf 756694358065217564) (lf 1044936275599491120) (lf 48932092846101)) (node (lf 101717107957927) (lf 131949449314328) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384981) (lf 127556167467056) (lf 14564384981) (lf 14564384981)) (node (lf 139105067245805) (lf 7231952416195958210572) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10551960966120767406094) (lf 1135002774548742190) (lf 1098997068280299570) (lf 10551960966120767406094)) (node (lf 8389107757) (lf 8855392010868080934952) (lf 8389107757) (lf 8389107757)) (node (lf 1925315) (lf 120952655151184) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 7969822183543728963604) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13624270987) (lf 3293521) (lf 101160438923300) (lf 13624270987)) (node (lf 90068884478223274941366282) (lf 6346382602065745772560) (lf 1044943972181082182) (lf 90068884478223274941366282)) (node (lf 15906611403) (lf 8855401042256591503444) (lf 15906611403) (lf 15906611403)) (node (lf 15906726061) (lf 1062942977795899400) (lf 15906726061) (lf 15906726061))) (node (node (lf 10738606220) (lf 89619861889040) (lf 846770192460939306) (lf 10738606220)) (node (lf 62125695688749) (lf 9298140877041540218896) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704738771155) (lf 1044940126843371540) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135041812513980628) (lf 134154914824200) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12550627475) (lf 954870333855924252) (lf 1044942872669356080) (lf 12550627475)) (node (lf 3825655849) (lf 7822194192156302082076) (lf 3825655849) (lf 3825655849)) (node (lf 68725718605909) (lf 134153237839922) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345000124) (lf 1098987170125365260) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2214797329) (lf 963872585778118714) (lf 7969876246530466807864) (lf 2214797329)) (node (lf 1564847) (lf 9297942734051098345516) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 1044956072647655516) (lf 15906676933) (lf 15906676933)) (node (lf 3522845) (lf 7453367392674450538516) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 548869) (lf 3178789) (lf 8560172037099036901396) (lf 548869)) (node (lf 1319057) (lf 1135009371618508858) (lf 891813886658396216) (lf 1319057)) (node (lf 1441222253529661472) (lf 819749698234925100) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 7047274535) (lf 134155989409896) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 3293523) (lf 891816085010481188) (lf 1155085)) (node (lf 102815948431499) (lf 7822122127965194256400) (lf 1098997069622476870) (lf 102815948431499)) (node (lf 15906414733) (lf 9298239993616737894484) (lf 15906414733) (lf 15906414733)) (node (lf 139104396091565) (lf 108856349163528) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10134659219) (lf 878287698908119056) (lf 1044928579018031146) (lf 10134659219)) (node (lf 62125695688721) (lf 783712100156669976) (lf 62125695688721) (lf 62125695688721)) (node (lf 117112149942421) (lf 105014769303588) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147479) (lf 134156257165320) (lf 8121147479) (lf 8121147479))) (node (node (lf 8043618171440365453450) (lf 1080953531236483100) (lf 972886377069330480) (lf 8043618171440365453450)) (node (lf 466969) (lf 9297933718055750565916) (lf 466969) (lf 466969)) (node (lf 1567320846287716380) (lf 1044940129259290680) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1056887) (lf 1062926485121794060) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1335443) (lf 3359023) (lf 8560262109091584475156) (lf 1335443)) (node (lf 100617059377319) (lf 981901280086278228) (lf 7305793462074738245692) (lf 100617059377319)) (node (lf 1026937276495052932) (lf 9298239971626505338924) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121032805) (lf 134149813927944) (lf 8121032805) (lf 8121032805))) (node (node (lf 9731940485) (lf 3318163) (lf 1062958370958917668) (lf 9731940485)) (node (lf 24741897609229) (lf 9297915697060171284496) (lf 1062970465587003472) (lf 24741897609229)) (node (lf 113813078204559) (lf 107758515421192) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943791) (lf 972875381952888840) (lf 16040943791) (lf 16040943791))) (node (node (lf 46731190542357) (lf 1080953530431176720) (lf 891806190077001770) (lf 46731190542357)) (node (lf 133603213631667) (lf 1080958476085461016) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002017000365523092) (lf 860285396503117862) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872528070709319761976) (lf 1044912086343516172) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 121506572230805) (lf 927836092177694764) (lf 134155183292464) (lf 121506572230805)) (node (lf 67623924949035) (lf 981870488727535644) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980353181) (lf 972885278027612228) (lf 16980353181) (lf 16980353181)) (node (lf 2056383) (lf 6936723450620822208532) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13221666949) (lf 3473723) (lf 891806189405683748) (lf 13221666949)) (node (lf 57727112241189) (lf 1080983768276009050) (lf 1062952873400860732) (lf 57727112241189)) (node (lf 5436399625) (lf 9298113871936450363438) (lf 5436399625) (lf 5436399625)) (node (lf 7315742795) (lf 1062930883167813640) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301985295) (lf 3457393) (lf 134155183292452) (lf 5301985295)) (node (lf 103915460059277) (lf 8855220860888101011472) (lf 103915460059277) (lf 103915460059277)) (node (lf 102158438002440724053245970) (lf 105012755988492) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507192107241) (lf 972880879511109640) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5838675991) (lf 113262784528408) (lf 1044932977064558640) (lf 5838675991)) (node (lf 3825508373) (lf 963883575726948376) (lf 3825508373) (lf 3825508373)) (node (lf 1777753) (lf 134153237774378) (lf 1777753) (lf 1777753)) (node (lf 9298289549712696230074) (lf 891789696731316236) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8117414157133615890572) (lf 954858789453594670) (lf 8117450195821876772914) (lf 8117414157133615890572)) (node (lf 499771) (lf 9297942731852075089960) (lf 499771) (lf 499771)) (node (lf 106994141370981130044981282) (lf 111057050402890) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 134150351093780) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79790579942186610048679940) (lf 3162443) (lf 16374956068) (lf 79790579942186610048679940)) (node (lf 57728185999369) (lf 783705503086870544) (lf 1062957271447371844) (lf 57728185999369)) (node (lf 12175256455500754599946) (lf 8855392031758801862734) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727060930661) (lf 91262686642184) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 82208726765350394861289480) (lf 3416479) (lf 8707709970787567370278) (lf 82208726765350394861289480)) (node (lf 11142328842320922066958) (lf 7896161305839299887120) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 48933972369429) (lf 134149814607884) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880243) (lf 1062960569982205960) (lf 16577880243) (lf 16577880243))) (node (node (lf 84628054252200188107210760) (lf 783712100156727324) (lf 103359462211632) (lf 84628054252200188107210760)) (node (lf 100617327796375) (lf 7600815248872875294748) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357895706) (lf 860290894866645042) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719085) (lf 1098979473543856140) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1269911) (lf 954863187500105782) (lf 1099008063396741170) (lf 1269911)) (node (lf 103916399599773) (lf 981877085797302312) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876069) (lf 16376127568) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 7231970434992514236436) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 8560181044298291658772) (lf 1106053)) (node (lf 352291) (lf 963883580894396494) (lf 972878680488017976) (lf 352291)) (node (lf 581699) (lf 8043708252224643252268) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 76968229961736) (lf 16577798375) (lf 16577798375))) (node (node (lf 24740957888517) (lf 3424599) (lf 1044938474622779428) (lf 24740957888517)) (node (lf 129205167022219) (lf 702640714760290320) (lf 972888576092667978) (lf 129205167022219)) (node (lf 129755929673868) (lf 1080983765390327898) (lf 129755929673868) (lf 129755929673868)) (node (lf 15906676909) (lf 118753161773064) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013723795) (lf 783715955024183312) (lf 6936804527508742930474) (lf 12013723795)) (node (lf 62125695672337) (lf 774711497837576216) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510599237781) (lf 105015977410596) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880247) (lf 6936642381429482881036) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537050976269) (lf 774711505823563816) (lf 134153706717232) (lf 33537050976269)) (node (lf 3825541145) (lf 8043564128240474112028) (lf 3825541145) (lf 3825541145)) (node (lf 14832853149) (lf 105015977574460) (lf 14832853149) (lf 14832853149)) (node (lf 1007727) (lf 1098999264753451020) (lf 1007727) (lf 1007727)))) (node (node (node (lf 872488965) (lf 3522863) (lf 1099005862360186900) (lf 872488965)) (node (lf 127005875314855) (lf 1080980471888609364) (lf 8707746011679214305340) (lf 127005875314855)) (node (lf 127008023109831) (lf 7896026214343152943150) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205487820840) (lf 81367081844744) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 95118293049477) (lf 3309923) (lf 115454224498724) (lf 95118293049477)) (node (lf 59926403964941) (lf 7822194185559232315408) (lf 134156257165392) (lf 59926403964941)) (node (lf 130855776895118) (lf 111057050353672) (lf 130855776895118) (lf 130855776895118)) (node (lf 8855513644349823500462) (lf 134152364376072) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117108525670547) (lf 1134996725959720976) (lf 972870983906623530) (lf 117108525670547)) (node (lf 1089973376620322978) (lf 837765192095219736) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 103367511432038939215151126) (lf 105014769352746) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615675) (lf 765688905688498188) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914654638229) (lf 981879287706239020) (lf 6936804531906789441586) (lf 103914654638229)) (node (lf 103916399648923) (lf 6715389554328785485864) (lf 103916399648923) (lf 103916399648923)) (node (lf 17248788697) (lf 134153573490756) (lf 17248788697) (lf 17248788697)) (node (lf 1153058960071049406) (lf 1098971777499217940) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 1044928579017981988) (lf 4765048839)) (node (lf 31338833174537) (lf 119859854639194) (lf 8707836083671761879100) (lf 31338833174537)) (node (lf 5973352517) (lf 8855419035764380090414) (lf 5973352517) (lf 5973352517)) (node (lf 16846266603) (lf 3221520392) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892722831) (lf 3252619) (lf 6936741474914936373286) (lf 13892722831)) (node (lf 103365704237196) (lf 7896026197850478526480) (lf 103365704237196) (lf 103365704237196)) (node (lf 133605092925651) (lf 860288693293219852) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507124990184) (lf 891820483057057800) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12282159239) (lf 119859854393368) (lf 882806686598234160) (lf 12282159239)) (node (lf 1387141674337337364) (lf 981901273039798296) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 8120901719) (lf 103360468844592) (lf 8120901719) (lf 8120901719)) (node (lf 68726792364093) (lf 990868890009862156) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 778273) (lf 981880387217866798) (lf 7969885250431186681906) (lf 778273)) (node (lf 4094124061) (lf 7822257249148155150376) (lf 4094124061) (lf 4094124061)) (node (lf 1876163) (lf 1044946171204460618) (lf 1876163) (lf 1876163)) (node (lf 3318163) (lf 8560090972305744085012) (lf 3318163) (lf 3318163)))) (node (node (node (lf 5033271307) (lf 3359055) (lf 972875381952888868) (lf 5033271307)) (node (lf 15570641062) (lf 954842291477086224) (lf 8707836088069808390212) (lf 15570641062)) (node (lf 14698537163) (lf 963883578008715342) (lf 14698537163) (lf 14698537163)) (node (lf 13429734148749317144620) (lf 1044926379994693640) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 82209907429036952849072136) (lf 3359103) (lf 1098986072358551590) (lf 82209907429036952849072136)) (node (lf 855780147877691534) (lf 9298113855443775946768) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133264076869) (lf 860285395295158292) (lf 51133264076869) (lf 51133264076869)) (node (lf 9224480056519836713138) (lf 127550328799240) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3959660571) (lf 819744752848519196) (lf 1062952873400696880) (lf 3959660571)) (node (lf 9076653869361651925142) (lf 8855193845887406506012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855771) (lf 105015306485810) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224522429) (lf 846753701128798220) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1564823) (lf 1080963977066709046) (lf 8117414170323392626744) (lf 1564823)) (node (lf 103916332482716) (lf 6715398563727063498796) (lf 103916332482716) (lf 103916332482716)) (node (lf 7315693637) (lf 134154513014866) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 7748479269057321205780) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 1098989369685524500) (lf 1597573)) (node (lf 1466531) (lf 1080977171206242382) (lf 8117513249515194957880) (lf 1466531)) (node (lf 1630403) (lf 8855392013067104190508) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 828739301008310280) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887652997285959254020) (lf 3359067) (lf 107757508788260) (lf 9887652997285959254020)) (node (lf 8633913990596238000266) (lf 6715371526736136437776) (lf 1098999268914200650) (lf 8633913990596238000266)) (node (lf 1695823) (lf 105012755791880) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 16374956040) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161436819) (lf 927831143100301328) (lf 8117414162626811232298) (lf 14161436819)) (node (lf 7583703057) (lf 954855485616750616) (lf 7583703057) (lf 7583703057)) (node (lf 134705007206597) (lf 12818448420) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440295513) (lf 765688905285795852) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 85835946946058649289785356) (lf 927833893154439208) (lf 127550328799280) (lf 85835946946058649289785356)) (node (lf 12416630952) (lf 8855274910680699322396) (lf 12416630952) (lf 12416630952)) (node (lf 1810645) (lf 1062954528037240892) (lf 1810645) (lf 1810645)) (node (lf 909407) (lf 828743699055018004) (lf 909407) (lf 909407)))) (node (node (node (lf 1409392645) (lf 3277107) (lf 846767993437601828) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 981902377450422358) (lf 8560181066288524214332) (lf 8486322024707362447522)) (node (lf 1035945575395639430) (lf 8855274920576303972398) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080992019110461608) (lf 882786895388639240) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 6346382602072256233604) (lf 3244397) (lf 129749620490276) (lf 6346382602072256233604)) (node (lf 33538393350157) (lf 774698308798349328) (lf 1098999269853724760) (lf 33538393350157)) (node (lf 5436465169) (lf 118753631862792) (lf 5436465169) (lf 5436465169)) (node (lf 62129722695729) (lf 101160438923272) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 116558702747794) (lf 94568939094040) (lf 134151827750954) (lf 116558702747794)) (node (lf 4094107699) (lf 1080959575597105176) (lf 4094107699) (lf 4094107699)) (node (lf 119311441748119) (lf 891817740988891178) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599019) (lf 7305676342096147333132) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572181645) (lf 94568939716652) (lf 1098979476093993010) (lf 121506572181645)) (node (lf 102816351084699) (lf 8855211866882985787432) (lf 102816351084699) (lf 102816351084699)) (node (lf 14765719712) (lf 108858027147334) (lf 14765719712) (lf 14765719712)) (node (lf 8658034801) (lf 882786895388868628) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 101158828245028) (lf 13355901063)) (node (lf 26940786647049) (lf 131954482544752) (lf 891820483728162884) (lf 26940786647049)) (node (lf 5973254153) (lf 9298239972726016966702) (lf 5973254153) (lf 5973254153)) (node (lf 16040943787) (lf 108856349065224) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706439) (lf 3449251) (lf 891803990382477350) (lf 13892706439)) (node (lf 1062952877763674252) (lf 7896044212248988041232) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 133605092909203) (lf 891817738975625228) (lf 133605092909203) (lf 133605092909203)) (node (lf 1990771) (lf 1062957271447273480) (lf 1990771) (lf 1990771))) (node (node (lf 18143619751945) (lf 13087211544) (lf 945857082320945200) (lf 18143619751945)) (node (lf 65424633258023) (lf 117655797940248) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973385241) (lf 12818448432) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672121417788) (lf 801717704855011340) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 188431) (lf 95668451344430) (lf 1044932977064804402) (lf 188431)) (node (lf 499741) (lf 837761897721184296) (lf 499741) (lf 499741)) (node (lf 1892547) (lf 115455096930384) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 7305739396888977145876) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11476770955) (lf 3490127) (lf 846777889042399268) (lf 11476770955)) (node (lf 1400875) (lf 79172890460176) (lf 1099005865581412420) (lf 1400875)) (node (lf 14832722117) (lf 1080977168320561230) (lf 14832722117) (lf 14832722117)) (node (lf 139104396091627) (lf 846770192460890120) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731948684) (lf 3473791) (lf 1099005863568146470) (lf 9731948684)) (node (lf 8781505959233624260750) (lf 9298122862643030704144) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544200349672429731860) (lf 105013293219860) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 138554908754148) (lf 134154512121864) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10537361547) (lf 927831143905607708) (lf 945863679390810160) (lf 10537361547)) (node (lf 466999) (lf 6715389547731715719196) (lf 466999) (lf 466999)) (node (lf 1126020867820175514) (lf 1044940128856637490) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 139104127525053) (lf 8707745985290935238668) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2214830105) (lf 927848738104918074) (lf 7305793459875714990136) (lf 2214830105)) (node (lf 138551150084252) (lf 7895990184446622285868) (lf 138551150084252) (lf 138551150084252)) (node (lf 16443580645) (lf 1062968272133914712) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 8707709960891962720276) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597575) (lf 3326251) (lf 1062930883168305172) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 1135020368882270286) (lf 1098999267706241080) (lf 88858040197222780681601030)) (node (lf 6778691653) (lf 8855401020266358947884) (lf 6778691653) (lf 6778691653)) (node (lf 9076870068535266164902) (lf 909804095508938760) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293049483) (lf 3178845) (lf 134153572483108) (lf 95118293049483)) (node (lf 33538393350187) (lf 7895963147455695224848) (lf 1044953867785797712) (lf 33538393350187)) (node (lf 100949364644900102929465358) (lf 105014769303560) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 891810587452260360) (lf 16175194343) (lf 16175194343))) (node (node (lf 1677893651) (lf 963859940119330832) (lf 882798990822244394) (lf 1677893651)) (node (lf 3959840787) (lf 819749693805658136) (lf 3959840787) (lf 3959840787)) (node (lf 9003002018649834406084) (lf 127556167467044) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13872528070710259417144) (lf 882782497342259212) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 85837127663780156267462668) (lf 783720904101576748) (lf 134154512121904) (lf 85837127663780156267462668)) (node (lf 1515688) (lf 8855392004271011168284) (lf 1515688) (lf 1515688)) (node (lf 1810589) (lf 909834883244310596) (lf 1810589) (lf 1810589)) (node (lf 2105583) (lf 972858889278357524) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 93461709930532) (lf 4630683653)) (node (lf 1384489) (lf 117660831383638) (lf 8560199080687033729084) (lf 1384489)) (node (lf 7047012421) (lf 927837188803641390) (lf 7047012421) (lf 7047012421)) (node (lf 131957033566376) (lf 945837291111350280) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 3154255887) (lf 3285391) (lf 1044953867785797668) (lf 3154255887)) (node (lf 59927477723173) (lf 7600842263873569800208) (lf 1099008066215313500) (lf 59927477723173)) (node (lf 1728595) (lf 129749620613128) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991999184976) (lf 134152767078408) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1237015) (lf 107214597963800) (lf 846774590507466800) (lf 1237015)) (node (lf 4094058517) (lf 981884780365135896) (lf 4094058517) (lf 4094058517)) (node (lf 972895731106496662) (lf 990896932791222314) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16846315707) (lf 801717702841729036) (lf 16846315707) (lf 16846315707))) (node (node (lf 8117288054694580748428) (lf 819750800632234030) (lf 8560136024794692288562) (lf 8117288054694580748428)) (node (lf 9224227824150620029082) (lf 7822203205952626606120) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 1062958376529264710) (lf 843877) (lf 843877)) (node (lf 2105597) (lf 972858889278455828) (lf 2105597) (lf 2105597)))) (node (node (node (lf 22541666230281) (lf 3260741) (lf 5369102372) (lf 22541666230281)) (node (lf 57727112224777) (lf 138551552344184) (lf 909834882237677636) (lf 57727112224777)) (node (lf 7047094281) (lf 8043744288718243676218) (lf 7047094281) (lf 7047094281)) (node (lf 9224444023324234301610) (lf 120952453365768) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175837705) (lf 3187075) (lf 1098976176753754150) (lf 26939175837705)) (node (lf 26941189316623) (lf 8043708236831480463376) (lf 26941189316623) (lf 26941189316623)) (node (lf 8929206034056095482002) (lf 972882532268441612) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 1044943972181000200) (lf 16846332147) (lf 16846332147))) (node (node (lf 48932092846089) (lf 774704900767768604) (lf 1062950674377408560) (lf 48932092846089)) (node (lf 101717107957911) (lf 1135039055815114776) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564376788) (lf 129755190755376) (lf 14564376788) (lf 14564376788)) (node (lf 139105067245789) (lf 7305739392490930634764) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319067) (lf 1135014320159031342) (lf 8560280139982768406578) (lf 1319067)) (node (lf 8389107741) (lf 954855488033030184) (lf 8389107741) (lf 8389107741)) (node (lf 1925283) (lf 127556167467088) (lf 1925283) (lf 1925283)) (node (lf 3326221) (lf 8117396136133673811988) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11476885643) (lf 3162451) (lf 1044936275599491108) (lf 11476885643)) (node (lf 90068884532266470469812234) (lf 6420169578360718196752) (lf 1062958370958999622) (lf 90068884532266470469812234)) (node (lf 14832722061) (lf 963886876543598676) (lf 14832722061) (lf 14832722061)) (node (lf 139104396091621) (lf 97859890708488) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1204243) (lf 113260637044803) (lf 882798990016774186) (lf 1204243)) (node (lf 3288719401) (lf 1080943083460100112) (lf 3288719401) (lf 3288719401)) (node (lf 119311307530389) (lf 1062954525352886292) (lf 119311307530389) (lf 119311307530389)) (node (lf 138554908639444) (lf 1062970465587003400) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 14698111123) (lf 963859940924637212) (lf 1062957271447273520) (lf 14698111123)) (node (lf 3825655833) (lf 7895981168451274506268) (lf 3825655833) (lf 3825655833)) (node (lf 51133398294557) (lf 846777891391242296) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513899808129212) (lf 909804095912099852) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 270361) (lf 981886984287633466) (lf 8117450199120411656248) (lf 270361)) (node (lf 4094107697) (lf 7822239236948668891180) (lf 4094107697) (lf 4094107697)) (node (lf 16443547845) (lf 1062970471157170268) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 882786896194338836) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p36913 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8da11ec21304790a5e10a8296865b085c1964331842e0cc226fc41b09bd08d61098234886f105c21b436b87f60daa1b7c3fb06dd0cd610b8334865f085c1974333842e0cca14cc215053110e620b8438886b105c21a4431882e10c2219c4170865137620d84dca5ef1a8497b53f9882e4fe29dbc215276d4d4e10b9352a65b0fec996436384260d8aa03c5f70ded501607d805104711fbe46b87eea807043409d54018baa1bda449c8a9112520fe46b883ea7ff1a8c36653fd85020eea9fdc6770cfe17929fcc0590c3a10e29fbc0d501a200aa9facfc122d6063c7a744db8836136a9f9c3fd019a4c6a9f8c1fb07964fbe0b7819aa7db17d431d47fd90b21ff29f5c19b058606629f4c1730e6613042b253e78e760ef29f2c6130c754f8e34f869d0bc9235646b88d4a7c3184c31b53dfa01649c4273926aa7bb40ac93984ed25654f6e3ce87a30ef1136e37684daa7b305dc04f81bca7af1ef4343877aa4973fe492584ed2461136e08b84daa7ab1ef49ac93cf0bc94f4e20c865d0bc90efe1fc83be903f212c40f53d1821a13729e7c61b0c2e1eba9e6c28107794f2e15c82c31e314f2620d810d09b54f1e39d83bea6b31ef49ac53c58836136a3eac8a70fa94f0e20b861108694f0692e9261093249a2460c2130c2608da413c6c51182209a9dfc0bf05c94ef610183eb0b4e4ee21e0c3f907814eee1fc873b07814ee60bc81c2a76f19740418296a76b1ec43aa53b3840602a407c42f587fa0bd29d5d3ab04fd4ec69d88f3d1e660a8c7b94f3da58a0a7c79e53b19e5e3d0c1568f52a75f0bc49d6c6ab0d4e179213fc20f00da09fa9d5c8b30fad4ea69d48e8101c23d029d4c0e301ca385a9d3cfb31d02056c8ac53a587f21b7c37183c2a74700ec9cf53a1841e01c413f539f8bde1082430c8a710c14e762fd87730ded4e6e3ba93998a1a1be29cbc59f0b753c0678084eb1ded4e562e985d50e8d4be630e92f8a72704b40cd5391819e12ba9c7c699060e02fc17148c391ca239c461538d8d3219a4361538b8f6a10129c4c06d26854e1e2fa909ca70b3b4435d8e84a707416c35d9096a703081c9b2537f82be056c7ea483580e209f207ec8df106903de07e81e301ed4df684f85f124f14dee95785ef24d14de608b84dea6ef105c02980d908714dd61ae92f8a6e700ac980832906dd4dc6981802b02ea07ca9b7c84d26db23c4413536b83ca07c407a47f791ce1fda9b4c8c110dd4d9e39b87350bc94d9606680faa1b3417c86c82451d154d8e32a86ae8473084c11c52f984264be29b0c5f70c6d4d7e0b88566a5cf0364973535d8e6605cc1d4535b87f21d0c9acc69d0f5d4d5e2cd85b8a6ab0fe43a287aea6a71bb408b8330838f1b7437d41c5838a077c0e3533f8b8e4cfc339535190121f4e47087d2a69f1a8c368532fa65e486c2fb921ca69b1ef43bc532fa65e48729a5c219269319c49a3c8b710154d1644588f10fd94d0e01780e101254d062e3933f916a237c455533d8d6e19ba99dc6b52673191c33753378c920abc3375335816e068c0d681f2a6670ecc0f9533190ba22de46788b6835306a40f9532f8bfe47f4228920ea65b1c540a9836ea6571bac3a28332a6531c540a9854090cf219c46f87d6a64f064404c532582ce4c8e39293218fe222a446d531f8a2a04da98ec6a10da14c6e35182f49c4b0514384835b0e4a20ec47888d0827b1ce42ba4137827a004c09b46d58daa0ad41598e248dab383c15d8e628ceb01dc05b43638c2609a41b18055047519c633a85c10ce11b3e367879f0da94c4e3238672a617042408381f2a5cf1ab425742f387fa0bca3c1c6ad09651e063c0879b0f05205e10b92e6800f001c00093128fa31f4440b4819a616206298cc7990d8a23bc460c8f111814c5e46f8866a62b121c85b48b391be2062002c0050002192413e4885816e008409947cb8f9622123e3c7c7116520de3e58836a627191c234531190d2233c441530f8f9e2072986c8672617237c45a481391c2204a435c5f70bf2427a177c3fd05dd1f3e3e7886a9037204c470881aa613144c21353079e3e17e4793481191be2042213c415084d4c1608684ff02751f9e46487e6a60705340a8802aa603053c0a5802aa5ff05ec2ba52fd817e0c0c07752fb8da217d436952f980b208ea97bc46f095d4bd642188f111c51bfe08583308df31bfc2e686f897970e241bb838517952d061c48377070e2d02979d2f11e5e0b0488452f1856a0acc14e8f3ca5df3c6483282af207d4bb6860906105763c92975d0cd20ce0aec79552e98d7a1aec91052e782161b8c19852e583c2079c0e1401f8426007c2eb823ca5c7078c0f481c2a5c313a490c52df86ba0e6296dc45b245908661058218a5b3084c2ea832704794b4696c92df25b546ee96891bb066e0d0c83651bba3760ce484452dfa1260ce48e052d9a5b20cdc1a19074a5bb45841a19066a59f1e843cd8179077d274e96789d3060624a296dd1f525b3420c19e91b6a5af0c1418b8abca5ab4b5435d86b522d94b568b786bd24a54b4e1c3838912ad4b468d9907d067a47b2967c305062e2442966c7a12597014402a81f2a5930c1418b8ac8a58f010c09d502389ca13bc8114f09a58e4b2401780331e114b269638e2900723832963c031006e00f470752c585860ae41568f2ea5870ab415c82bf207d) (ReplayFast.packedGroup 6 0x11bca875517825a40aa9acc7b303f219a40469358a8ff51fc43955158ffe21e2a89c1490e164d7aa88c7fb0335543e3cd879f0aee07a4257550d91da0672a85c23906e154264768754aa0f010c05b550585060bcaa81c1e90aed540604382d2a9fb089c17882ef0f5253f2a7fc22705ea53f60f68370a9f7133499454f98c3a016421b53fd81b24ff20b6c7df10c5048e091816ca9ef0814a4954b787f252daa7ac46f272153ce0f480faa9e3197425754ef8d0e1b42a76c51d084d53ae0858138a5c7167c97154e9830a0efaa73c5cb0bb61beaa72c5a3026d538e24485baa9c3101ca6fc19d29bb1fec42a54dba2ce466415f905ea9b3459c7a582bd20bd535e2cf93b8a5fb1f0497e54d58f7a1a1c9a7545d8f4a5172a69c0a526e152560b79494a9a305d40bb802aa92b0f4ca4a54cf815a0b62a66c14502cd532e3c9853090031f9c4004871913221c23f5c62b00c61faaa64c175025e0702a63c79d0f461dfaa62c67329871f7c45e54c18f7e1cec3bf54bf90de127aa5ec27921f952ee38687aea9731a6c24f54b78e7e0efca5ac6e70f5d52ce34d82e2a96311548b154af8f3e0bd2a4dc179293552b63e78802a95700ec04b54a98e860f02a53c7390b1a1dfaa52c3df0f6a101aa51c0bf060603b2a50c68905b1527e2ce877ea93b0a04168549b85025174a4cc7a50781525e0b794958e5e0eaaa49c7c10b7552463298292a91f17fc213548d85663ce2a45c7b5290d52263e09396a90f101ca42c757290722fc4275481844e0dc40f6931aa8ff223c298541d8f7e5072a3ec06101dd51ee0588131037d0c3e046830ea8f30bbc17a86a7052d0c3e18780bf04f203b49c7936d0fc1510e3df9442a8ef1014a078166a8eb4c041b85473818e1282a38c7450af151be093816282db05b40cd546d859a03daa35c70b029214c2a34c6890d9d519e06084a1089a1b12a32cf231e720a747a55463880e506c076545f8e7e517aa30c0cb01f5517e0be832b0785516e34c830528b5517614082f2a8b7508446686c2a8b3225c3fa5457815a03daa2ac475091d23b63fe88eca8a7081c06780faa8a30b0479c544f82e61ccc1d5544d9e760b0489c544b82e6159aa24c29905a5511e13b82d2a76703349d954458d42033c98e80f9090212baa21c207287951063098238a87f051c0b3543d8b3a16eaa1dc611095550e634b849ea86f018c07754358cc21252a19c1e901e950c60b88581285f1cb42b3542d909623aaa15d3470ce54e5e1029396a85311bca13c1850e8a15daa12c1270335508e3d48542a84307eca0fc7bb080d50762d3940ca8371fa442a5419819a502a97bc0cf25ed505e2fb863aa82b231c36254138d2e10ac25048cd90ae2332a08c2070b75503e3f88854a81b08142dd456582e21cb42608564a8171a8c17953fd8d5a0bca9f4c5f90c2218ea3f5c0ef0fd61b129eac7cb10bd4f363968564a797230c3ab53af84a6418a40fc0ab037d201640f8804a73f051c0b1538d8a1e04da9c4c00d10054dce2fa8636a6bf0774458535981da1b0c3f5c7eb11994cd635086caa64f030407752fd8d124d3a79ec6a305e1389608b86ed066523ee45f875a91f3084c9ea48f780864cd247ac3fb26e523c61fe93ae91cf0adc79e48e58f664e32470c037264d237e1c18e2491af0fe49fe48cf8b524fa2464c73726b122a615f93ca914f0ff49e6489b881a4e7a41ac64b106921661579388898f16a49af427b841e09ea13ec20f04f911b6208846c88d3080497e4225841a0892110c20d0441088e1068222843f083410f4323882211a2108c2110645108620684208827104c263442d881e10b2261c4130985132e20984ca898b104c26245678b52159a24fc5ad093d1ffe42c87fe90af216442b482f90b220ba3f9c8590fe51fae42c87ea83bb22a40ee47fb91521fea43bc8a910ed212e454889a8fd322a43f447f191521fc2407c84b101d1f7e42587de801b229c006487d914e21f23eec8a70fb9221e4538886918f23244634875919221d2415c8c91055209646488249073235c41c488f91ae223a45fc8e711c922664738898908b239c422482391ce208a456c8f111591f3647887cc912f23c444b488b91e2222a437c8f110dd210e4788842907723c441d48a3917e228a450c8cf114121a646788689067233c41947db919e1f6a43dc8e110f520c647088309157237c45547c391be1f0a43fc8df10fd1e6647b879891e723ec3cc48ef91e61e62458c8f90f3122be47a8798915b23bc3cc45c7915a171a455c8ab0b8d201645885c6900722bc2e341dd90060772400c80103b91ffe40281dc8f9b1ffc0ee400d8f9a00323e4c7c900191f163e2800c8f871f0c00645698b5215a22b2c5a90ac914be2d5852e8a6316ac29844a38b5a128a24ec5ad093912862d684a088cf1044233446b882211aa232c41108c9132620984c8a04713cc81153e787f24f9a9e9c21527a54f1e1fc93c6a77b02ac9de53d188364f429c3c5f9270d4dd630e9374a743192c9d053798dda4de29abc20526ad4cae10b932aa6370ff498d54098bf24c22178c3fd05e10bde1fe82f6852308541484295842a0a52149c215052511d620c84748dff085c37f436d87f60db21b8c3fb06e10dce1fd837289b3106c26c43c387f20f0a1dec3f907790eee1fc83ba8477084c11d42378426)) (q (ReplayFast.packedGroup 6 0x3e43698c9f19ae336c66c95f319961af424c83031879327e3d68d810f42330436981f103ca03e423c865f1932344c65d85ed1a0a57c41fc83fd195a097cafc8219101a1f74b018093193e01a4af64c9f99763414af88d37089a327a32fccc1083a344c6828d990cbe35126cccd05053636a468982b3054e34ba660ccbb1a0a57c4b118cc09a8b341414d8da91a2633241548d448cbf121c23d865f1a8933066cc84451b4132666898033008200b464c8ca529da33026f1cd05197657c46df8dbb888a378a65dcd811976360468295f11b76111c6ef482780da201c406880b11661f7445b827d01264d0c33786730d32037c3d98827277d325e64b8035005e334a64bcca50076325a68bc5e91a0a1adc337829b05460aec6d48cc89a27360468f8d052be2344c2228d16abf71f5c98b8322995b07c43d684b1195232846588cad0d7a038c24c8ae09b033414af88d811a2632742238d169b03360468283fb07fa230413495fa9a8b341414d8da91a8a35446af8d2f090e0a9c6654d459a0a0a6c6d482b3053a588466484871a8957eeb0695fb19e20d046b255fb868e587a64cc03d2bf63262a04c6e1278937062fb8511084d36061fd8d0507fa184c11e800f1b025024af89629198237042258df8ac53006c007851d0271589e1bf8aaa9b03588c68283fb07fa23041348d111b0236bc40b83391ad1588eb1396231a09589e68295f12c4b11042298db4ac4757c4654843b1961588614d829d1b5234cab0fc3392c1a33bab0ec2d9059e57b63298298900b192c40293a09b530fe41fd83fd052657b414845eb9b5217b42f58d109b5336a42f98d1eac370c0c5d6489190ea2242b0cc147022a585e9908162ab9317ecae456158ad61362b09c5d5046d58462ed86f6ac1f003c00d8138ac1b0fe41fd83fd2c170cbc19685d52c13006c11e560787f20fec6d795d91ad1581603b8298ac0701b4049465f8f4e0fe43d683fb07fa0a6cb0185d30cbe08f400c8290ac070fe41fe829b056a0aa41498d2eac030fe41fe95ff8cba020c14c55fd8c960c8aafdc033006233a2afcc0df01c2355a9a8d351043157de2d680c703b957d61c08a68abe71eb43d086d303e212c46708cd719b2332c24c86bd15c157c61fd83fd2bdf187402c823cabdb174c00c823cabd7201c406880b262e1f7445b8323012612e433755e380de578aaf4c0710c9611aaaf3c06f012d57964308420abc720343ee8096abc31b8437a433587f20fec08b86ed0669577e02394088cdb22dc33655dd87f20ff43e34d2787f20ff4a484d059a4e3412aedc1b507dd4cf62f4933cabb31b8c19755d780da025a696c021027134a63ed880a9a4f34b469383392ba634a2aeac04729d9574e1fd8398aba317e421355cf8dc257362fb86faab9706dc96355c98ee21bf2ae3c77707e51f1e03b82908c5f20243e3880b116e17b415a86b70cde170c31755c58a664f22ae1c5332b83184421b55bf821a04e2a76c5ff29d934b61fc83fb065e1b8c69655bd8e9206241f955bb808e109aadcc77307e14f4637093d0ab6f0fec1ca55b587b24e2aad9c72f115956c641d884cab5f1eec100831728c5135e2ea843509ad56b610a821305e1135e26b8544a96b1baca5a55ab8e5e1d5aa82c02b27ee5412ad4c1f90339569e3e09410ab4b1bc437993acab470bcc17a828504561792ad0c7070a9e1c72acfc69909760c1c362559d840e1f042de54b9818e52e2acdc0ab0406070aaccc1850e8a15d2acbc0c9019600aaa1ec7bf2879506ea0d8408ab2b05bcac9c72f075156462ce87bf0d220fa43bf558f8e260dcaac6c2050b71562e2cb85b886b71c2c0a4835aa92f0f9413c9496ab13096c8315587ab0e562483f825722b95626132825f20ad561e7408ebb04b239423fcc8c70ff156161c181450e120d6a7a8cf5105820aec8314f519ea20ad47935583ab063d0415a8f1aab070b0415d9056ab033d941599080aaff43248d482b31f2155f63148beca5db4bb4abe82c1056a3d32abed1a305663e32abdc1530a89045638387208223045408881f298c31cbc3968c60aaf307fc1ec87b52aef0e1c202557587f205e40f955738b1e16eaab8c179078131deab884b7097631daab8caff096a2b8aab7c5a50162109424a556d8f361cfc3a192fb0bc9533603094ccaad71694a3d817500550bde11382f6a9e30a5435294f0aad302ac07b55678d5a03642585565854e3422ab1d0591e860a9c87e5561879209e4a27555f835e4c2aaaed52b25a1556e1d59557080d55661d59557908a213aaaac0772aa7194c14a544b852a01ec03b80f8904b1ccca25482184f20f241628821104a4db442982e30f12101aaa8c3ed0d22553e05a82d8aa9b1b8c37d463f82e215fc9c9463d8c7a172431f554b81aa08c417a4801900203b2aa4c4cd0a8154dea9b817f0659551e2fd86f6aa8b012c112551d8d5a5472aa1c2ef03da0dcaaa0c06102cd54de9a99537065d54fe32d8296aa7b04940fb819aaa771cb43ab55398fe22102a9bc6eb0ae954d60308e96aa670bbc1459300aa630c949fb552f816a0f9c9dc417582ea04bc0df552d863a4d72a95c10b065954a60a98542aa4f030405f8c3eaa4b137c293552380c23a52a65c86f1116532c2505521a7ee0bd2a8fc41b083215caa8ec0d905e9546e97393b727f9546600d8132aa1f) (q (ReplayFast.packedGroup 6 0x35be0208d6eab2b0f4caca55c589fe5712ac8c73b2b2155ce1029572a94b07eca5253a3881a4e8a41ac20f106955561659554a7a314249e856bf85620a7488a56bd81c6039470756bb87ee05e41e14263ab0e09541318e60ad7301b4324827cad6f4c2c09d55298e2a54a2b5ac60d0c1e1ebab59c70906b15ac61f382812b715abe03b807305e55ab624380f6ad5708142db56a99c82111c80656a7868e3992b52c7a90f4a1bbc9f156a388ea122ab50c5d70b9e18d2b4cc73d2d315a7e02b8432ad3b5a74229844724b15a7676e843b1da55a6e0f381e1037d5a660bd84d50b2a15d226bc01b029a135ab4bc65508e95a5630a8434ad271eb43d481510a865a4602981f2ab1308b41b8506f84c2099cac44fcd818e1a6c2514f9fa0de3f3419e8f9ea0df0d2419f906ea6df0c0c200936f277d5a3e09c81bead1b080c06581f2acff5a34b479681089a59fab47d68d1dbe3b442228ed4ad1b5a3cb40968d2cfd5a3e76f8ecead1b5a0422f9256904f1924413568ba16a111c852567facfe4992b40c4532d015a26b44843f08764ab2b44d28d08a24a02303c60704455a1e810834123b15a168e8834120215a0e8f28341205d5a0622c844124f959fe22f844724b53b7e76f8eef087e3b6a76fc45108763b7a9a8c24526a2019ab3ec65f048a0904650567ba96a0ccab3cc0cf03e559de0ff8162aaf755ec0a984fd0a8525364a5894d0bc959d60fd820103fe2982b39c31d0699519e34b80c110aa214c3f48877118e519c07756718d4a1792b37c58b08de543c2dd81df03c615dc3d284aeacdb19a43d986c2acd7030425c8697094159a603b8296accf1e7c3d2877881f3081c07c5665836a01dc1639506acc71b8c37b566191162342b2fc10b027559760078426acb706d4a83565980360cc2b2bc077052959560da92c6aca706e409b5651870e593e0b1964da81e1012b25c021027559261ae8234ac8f1a141fb5645821604cab21c0390bda0acc12c8218ac8317b410c563f8ca60a5aa8ad515093d58f6023963b8bfa109ab1cc6530d2558de2b184c8ac6b1b8cb19c10b066505b615795d702da226a38ec71d2c63235445747c98f9221a46d9446b8c8e220c3e5886910be11ac000889aac5f191c2b18464ac5b004c2e68426ac57020c32e8474ac531b8c1995623803202dab10d4830ea5587e1d683f0ac1b006423a5607875a0fbab00c6910ef134160208d04abf30dcc1cc54b3818e52caafbd41508111f6e3ed87c8abe71eec2015415a82a214aaf8d4830ea94de620d9378abdb1efc2d0958cabd71c1c0a387b90726102442887ef111e23540b395e58a62113439255b98e8a06141e054878f6a1cb4a4354ed8c8e34de2f78d36a867077ca1954e186ba4b6419853d5809e088a9c4c845075137be03786472bd5378e44188a10b09375614a85d30471371613290669b7f038404c4dbb80de024a6dac17b0af136ce03786470645204e32482af04fd1f1640987c49b530d741984d7b80de191c9c44d758e2a55ea6b7c0390066386a40ac223063220cc40a4ccf999a0ce4ae98cce9acf0fec11f83949acb4f542104d318482086268bc3f90372359a680c0410be6108267ac7b919e71014678cd530e4133161fc95b890c733a465688631ad20d0467a486399e633a46568863199a0d046624cef8f9a2132431c86319e233bc27a8d751ade35f2678c3412ba60ce46784ceb83f65382431ccff10c633ac67f83411a6133fe16395dc90c733fc4318d7c99ff218c1a08d0090c717cc02083f91a2e33bc2108863101e36a414d82a907e21dcc67f4d179aca0d041fc8d171af5132608284c89b5317cc02083fb04320ce411f839719e1359615483410be601041fd842110c6203c10c8347047e0e5c6b24d6f87f206ec6b3c77507e5132636d84c899e733a46568d6f1ace0d046794da1abee22c26ccc5fb0df935be6748cad1add36266568d81867a35a26b7c33d069233ba6b6c6490ce5354e42b88dc9a8b1ee42044ce9995a33a4ae98d0c9a73176c37a4d178ee60b341f84ce99a16331c68b8ce90cbe0d4c1fc83fb07fa0cdc68781b507de0b1c6838d0905ba0e246194d178676342a689c811044532b665683f907f657646914cad863632b42f99606995b330464f8d13195a345a66dc6490cdd32b619a8cad09da33646f74cad995a0fe41fd834719b534de21093310cdd32b61fd839719b2010411f8d63195a086414d829d2bba351a68bccd91a01344e66c8ce49a0b32b410c4cdbabb2362266cc3f907f6576266bc6490ce60f4c9d04cc187f20feca954cbb843609aa656d5e51019327e18d9606987b0b0410c465f8cbe3414af88c3d2c1a35b264cd3470cdd30f665d84451a0a197cb068d6e8cbf344c65d85ed04163264660865f187a011423d8c9f081e18146568219100e335c2228dc50c8e22ac36d8de71baa17fc282842699af32ec64f8cc1187a121c6dd4c9f998230f423d84870cbe32646898cbb0bda3414af88dbf1b6a36cc35a86470cde22f4407821904be32a261ec65f1932344c65d85ed1a0a57c461e8cad0432327c4058d53116e345c32486471a6e58046d94cad9976344c12c825f1941327e65d8c3d0cbe326468985ed0432202c45b84451aae345c32486471a7258046e24c3d9bc6330465d8d811a0a57c43d681f10f4207941fe84790962) (ReplayFast.packedGroup 6 0xd04816577382e25434a9d5771888244a2bb7c12502c15db672483411d5d3aae7558e44aed7510c6135769a8860fdabb3d7032dd5067e0cf81c903415d9601e8218aeaf04ac0b44eab86823aaa0b4c72711b61fc40b2c16903960592ba9c1d103355cae0928ff8add75d1cb758bb706222ad2b93cb0115d6545c54656cf886a03541775693a93e0164b67536f83760fda983c7b928ed4886983936f244209ac13a85f90b965d4cb49972b25d15a4e175975708a65c9a974c30d2d25484e97492130d6e4842baac0550475092613082491c9548869b797032e8d2d362a785551699480e90192209e535d54794547783fe51dab93d72721395d8e1858afeaec3427415d8f1eaebf0aec853575d96322fa42a98be0ae8f0c34ba3575b819a03e2ba5d0b705763c8ab95c5f90b9603dcb2b97572e9a5cac229972785464112b8bc5930ef142c6858971708ba113c72a5717a12e115c72c50b19cba42c42299098ad7b0c34b5e56d7830a0f0a983d703260d5af618482f91785527e02c8238a707392c1268e60a60f4dbca4f93072d7910e6356974b08714c1e9c197270c7a09a42fc86210b925a4c35696d72dbe0aec9e18439001e5c5c36a92ed08ae4c1ab5ed49f26de4e0cb9396bd2eb62bfc53a975d0ab6397422f90bead7b527c9b785cb2eb609bcb5e975d8b965d4c13756bd81ca5af41759756aeb74e0cba35759a1820a8c8265383ae4e4e0c04a53238e124c8ca664f29a0a20a8479456bdad7a0394b2b97579cc60a8c726486b8bee21ac2298e64aeab0aec1518f16aea742dcba682bb05d6595c79155b18f7207fcad8574da16e0a8c8245727861a5a4cba3879f2e9a17dcb939397287a0fdaba8c1ff2e9f5d3c20257259cb25c9484b574f9aa61c92ba6c6ad04de08a417596952d9b5b34151904f2092117c726574ba786003cb8b56f58f4a1e7cb7a5727840a16c4b93571d83d25c74177453b80ae14ec21b5749875e0ccaa99c4372cfd54c6a9881ed2a6554c63d687a903e654c41b9569386160be45634439ad2651e421c574786160c24551574591aa1c82b97d2ad26ef1adc95744398d5a1eb421c937700325cbab9ec6b724cd5cc6b9e9730ae870c74b59570b8f4a1e7cb855741a53e1adc95056938d5a5a4aa3cc6ad0f5a14ecb4a801901aa51e2b9ec6bd0d7640b2b98d01f0d6e4072b83c12b069d4dbeb98936f2e7a09d42fc8c252e0e3944b9fd07908a641f2b9ecbb7164e0e3c0328e50ae771ec439057398e1205149af57379e46037c72c5623801e588a9b7c3752e62527c1e2936f0c42309459387b903fe156c202885111aa1c9a9b7d49f2e620e7c137821b06ea0f142e585c90f4a1a541cc92df044e1abc5fc936f156a033c07b80fb2cae077c10183c307dd5cd61c48377180d41ee83c907b1ca15cce1d69668adfb010cb7e5731812a5cac35d85f721714cc6998889aae5f015ca3cd47926660bbab96ce6308a642dab49d6950862006406a969328f20ecc177481b9036088ab93d66707ed4e0e2fc96d70d764e0ab6fd7272dbe395421e8e56adbf112c22b9094a70739649c1845721615b5e9c396df1cc50256b6b809521915b5e35b96d6ae5717dc86657298aba10c2b66d0c92d9a398ab78d6f11cc95c9e72e90990882428ab92c441214156c6ac295b1080941ee220907aae470c145fd5703840e172c2e493812e055b963db96e4ae4300c472a571f840e16f2b8ec3b300fe51e2b8dc85708095c6642888d50e3d5c5e0f181b30cea0bbab8ac42b0a615c4e18b8a64975b0c141898bacae23058cb87c1d1032d5c363168bb6ae1716743bc570988be059ab83c38d164d5c1618b8aae81e707b4079570381f6033c3575203a406116475e5701862e2adab7fcf8701be3bc2b7ec1b511095bee01080b6adeb168c3bc56f3860a0c5c55456e7862e2ae2b62c4531ca5527ea4f96e72de617dc84782b92dea17dcb62908eadf304ac5be56f78fba36eab7ad6f30bee0252b79d0cb10d6399422990b8ade3110485440998e121c9204ac6bb2169000604c800101295bbe8428e532ddb114c84456eb862e0c4c54956e988a64912b73d49f219a17dc8645631ac621c92b72c7090d7e1c94b71c8d511895b8606682eeadbf115c86056dd87120e1c5ae56db97d20e4c58c56d9871247d2b6bc6bd216d5b5617586ae981b0f641e38c0cada70e1c59456c9ad922edab68c0cd040603eaa4fd49f2da65b4415c8451210a17fc84956d1ada217fc22f8e64ada31af4b6296d0ada75b4c2ff90ccada7114484e56c5ac325b12b68c45121095b3e3569694ad9b113485356cbad960ae415b8f28ad973c7415d9090ad9318a45dc56c797760f7c5b0549fa112527c15c90b6a93f1e943cf949f216e1adc84496c587b2309ab61d26908b23bcab60c07f05295a0685b82b9211158663d2879f293d4d460199350a8cf12eca33480588222012af5c5532c315416ad69504ab474eb4ad1482185f22082ab6c7a52ad9518e100946291eb178447a536f84024dba667ccad199d55fe2a795ea9b7f00bc6df462f84b218ba7a8cf512afd53360fe94cca8b71eeca2d55178b06545a76fd6811dbd30f601c8c3ca62717bc989533b8bd24ceaa4dc3e7293551ee2d2947aa9470804a515413896a504a2b2c57f0ac9239617e88e4ad730abcb5c5589829e5622abdc7152af5)))) (q (q (ReplayFast.packedGroup 6 0x2c7435185cb2fa217dc363863311f55f6639681712faf1d54975c8ed033523eebe2857b25d61ec41ee81ff11f65f32beac14728ed5f4e89a829d216d4bae15a92eaafa35ecc01657cf88c652e2be6c3dd07264e2abe5c8d5117e5e8a975d2eb0546595c82957c9889a1282be3c30905f22c42a3fc42b0e1651fabe2c30905f22f12be1c29d056a44e258ec02d25e200b458e86a317720bfc5fd56c784b2090473756898f6255e41ec88faa40f4844903843f23f12c7658e92f100595446b449277088a497258ed61b005a1a8cbd686cf0c42569cace85472a2252242cb87b1163a0bfc1c7806516ea5f0c5fa5511961e0e4c2bd87492912162c2cb96c72a215f0e0938168aa231ec45878b6117662ed40fb8127104e05c4a8888da963b2c3c17f8b1caf8302ac24a57bf84ca092c12b903aac3700b4b0d92f18c665eca794d2f11e515ef637996f4af770be453357b982f616542bb534580c24d12bdbc30317f91f6e1818b1c812f1f6c04b57b5ac2e1c82bd9c6810d9d586e01686a31553586cbd9830905fe2aa2bd9d61b15260be454a561b86220c2cb0d57b182a60dcabd7c2571f415eb6340802caf574ab412c90b8af535a0c854844d2f4914be0a4852eaf4f04940958b9eadf30494b7c5683ad06432ab43d68721715e96bb68e64ae872b4456c81452e855e8e3a9878d0e413cc6bd18f1b053a3cc2bd1c2b305424102bd0c2a11e3d5b9631496e4af3f10c4b3f579d9c423e1422c8f74adc71afcb718726af37077c2ba547fa8fe1282bccc30b14e95e5e2ad855719095e5615882b71e495e4e1019678a68b051cbbc934502cd5e462cb85b4ade74ba4b79578f829a1372b47c02102ee5a3abb3d68924d100b60169766aef3156c0a39778af135e2413282591cb15e360f38372af170514b595789a16a095c77757878f4a1e7c1e283db0efa1684546577988565a163838530a1535a14854577184de089cb8ec39904e95c0e2c68576adff075c250402d805a17d42fe96ff04de08a435696952cfd5bfeb81964da5d25bcc43a8ab4975b5de4b5e8bad05fe2fe2ac2c459089a4252a9cce59212e116485a5531963a0c1459353d5861a0be459b532183fe04941eb964d02c9488608981f291f723ec4274c218aa23082893c74f243d43e6bc3826e805b1744b81802c885b182c21648f785ba20d224ec16704434c84390402da4425d9c01682210d5a4ba424e487985ba43ca24ec49d156a1ab443ac30317f121cea9c958484434884bb3802d0b9617243578221056a4bc415991268443172c2e486af24425d9c016849d156a304447b85f72e160884613479982a60dc2110cc250f6217e42fb8621096e03042d682db047e179c34a8d6f0432201c406880b1022218445b93d504d60dd443c866f0b86191c322849f10e621d446a8799104e1c2444d822121dd21e61008d6f0432201c40884b7018243e48ed84a110f2215cada53d5984a188410d82272a62301247bd2212ece00b49ea849d156a304425b85cb0b921abc16d9767047e48842f3827504de0bac47b8c3d01be201c73d88b32d714f5624e8ab5182212dcb7f51338a1e594a689cd13100d127624e82b525e20acc97491278daa0bac13785f91eee114c7c348278aaa1c9a24ec49d0bce08fc41385f91ade086440388110bee5bcc356978505b64f54893826b21ea44cc77953d58432201c45996b91f11127641386212de61ab4bc286952e021edc35f88cb10ee17e424e5133ade60b6c025821f06a20e62413c5e72de61ab4bc293d50d6e09bc10d82eb047e3bbc7c291330066209c61e4aad862e2ab224ed2ab2dfe123c2148aad08c612729eac23f1f0e4f54b7f9776800b001433951278d5a0bac1149695224d4f5613782eb226a1af489d52aba7aa3bc293fcef12556113493f466d8cda202a21cc6490cde001645a88bd1166203c0028218805b5d9c910802d25d21ab414e82b5087209d413585f905d608a473e91232d2a5dc221cc29d056a0ac4974879f08724e5cb8e826f0bee5c2c1fb9254ae3b09a4175913b08be39f221cc5c91de2491c89a82eb04de17e421c93d5a4ce110493f51db8c164f52016d767005a2ad41818bf923b609d413586210436089c6128c050f7254c6bc08b26a3b72ad404388f78d5a30445938375096e0304100869500c203a43f287e10fde21bc25084290856307c47b8eeb02ca15740958c1691ef1e7c3d485470a8620ee0f085bc805b5bcc35697852ece00b413a826b0bee089cb9a9214805b5d9c91097890b965c0413785f7107617e4b7986ad2f0a0b6c11f85cf0bce17243d6839906a243d447b96fd08725c74b43835f03e60bb489391db074254c40168219100e22cc408827b0b8608828edc3ef07e206ecb3348f7ade61ab4bc287a50f3e1decb7383d9249120ee31487b706ea5bcc35697850f5a1e940fa81df03c2078c177966900ee23dcbc591db10765c4abc5c7a906e60eb48108349249120ee2ad8709028a1c9446888dd1076215c1ac831b080a0f141df5789ade65e1e1138398af0b12ec25a8aacaf0747e475b8441240d449e88f9127088239eabc0c55b11bd5dfe225927ca3b70c5c5555027a04e0d048ed574982265d22bbec1fb07be4e2abbdc899109d5de6b5e8bad176d5dde01c91e32c055dd601c800123c734a410c4ead9c8e0d04756502da3c6) (q (ReplayFast.packedGroup 6 0x608e186830b124d24a6186830b125160562bd8526aa87085410982172a85604ead386cf3017122407b580787ae18fabffc7a92b124cb40a996952fca1512bedc7730df95d9e43b8854aa2339b412b9038a8975a1cbd28447215150360fd83d708092366a8897668d7f121c3674221842609aa0b1c2210f3e058c35f97050fb51afe0b186bf164e08843ed88d929122c1246cc2070d3a512cad3857b16522c8c3d288d8a72707ec1ef938b1643354cb9d48d983f61ee41c4812d07ae1014428885510721fec1a6980727260c6c590816b0785058e110879f02c62364b828ab691b308840b186bf184a2adc46c940d29122e12a06cc19070e607ca218c2890eb1e7c2cd940c82c7058ca4486bf04421e7c43a97f315695ede2ea85db0d5d2ace45f93b482c7058c1c4879f2e0a2acabb5c7b92fb55d4e09283d718052aceba9822115661e7cbb585990f7216d42a3855d2c9e4c840a3806115615dae11097b70ab607dcada884f117e214446a83df0f625e8c39186610c421b3aba9c6bf04421e7c43a9705156957960a387070ab607fc3dc83df271651dc428888f11aa5792601c1f72ea61012559d7ff14f9058ec05822102c65ffc486d44314f9058ec05944302c60e640fb96f9026e0e24110802d17ea15643dc890d07ae6084c0989651fa615ec2bf86e107de5664601490d8df6604a0b1d80b0712510c0b148f983c216ea0b1c1f72df25dac34f869d044200b43d2879f17ea15643dc88f9080a214442a87ef0ff6058c0b281d1028e066c0cb857b0afe037c559890d15621354342959907de1dfac05d76b0d3e1a74110802d0f4a602a5facbf506062ababdbd7b71571602e1c483f7026e5be437c8ff91fca30341cc981507b2602abb5c6bf044221d45c18393182e2ad42ac981f2ed560860ff83d72c9e10140e888550ff64e4ac0fc12703fe0f7c2c1938b2ea7214442a87ef0ff65d4a476c19b11da4ed2c0ed6950a89606e23f80f6b00b0b747d44965828a1c24bda48f996f20f1434e87a5302a23e41eb896491f31eb43d287a927c623e410a821730092de61eb83c716f160661ef872f02de52543a981970be25ddac0bc36f06da053c11c5815864e5b061de96c1077d604e09b96f91fc960460c08294b01f07b407d580d8f4a1ea41939805b00a0dca9b1c7a5099a35d42b8861508de4d8ac05c9bb137a1792c04c39319e255e23edc7db14c95ffe1818b74899f133c2a057d78b065f5abf5c69f0c751afe35f879f2e0a1afc3cf97f30d7e510cbff86b1005a5fec5918b05026e1be409697eab00f05bc1e79392b00b079c1e157ff8d7e1ac411097ff0baa176ca2986aeb0071bc43bc58018c521c92bffc79f0d7e5fcc35f94430f3e1afc01686f72e0a00b435897fb2df204dcbf5c6b120621adcbf557fd808604cabfdc64d0d252fce1828bf2aff316940e257f78426085c1b657f58cae595aba9d75302c515962d585650e5a23be44c88eeafd740bcbefc60d0c695bce1828b74ace318a43915479860a2fd24dac6a92ce11afe11086a78d625bca110d3810d461afc0168221164e1a8c61286a3156a1ab460889b1136a4eb41c986a7183e4d162a981fd26891a9e35686ab0f5216862ae97ea84431a8c35f8ab5182e1a8c35f8b270d461afc612855903fa0e4c1108c1f028e1c1c35342218d461afc1c985a10d5a00b44d889b5275a5f7c35587a9044126b65c183df184d08864d68c05028a07f42ac8c11018216b411094cd2fd2309c3f684d52bda1f3461181711705168635186bf0b422c9a58ec4b71639168635186bf184a151c0fe85a1183e051c38383930d4d16860fe85470d461afc01697df0f5201841108c270b4230141c18709028a1a9e3dc97f08b43151c35189b1136a4eb435386ab0f4a1e7c3d4822702a61e641b983750f724c84bf286e31706151410285a128f21df2110c7b12fea30141c1870904425332bfac22702a61e641b983752af20f6418d812b10a220e41a657f38b3e5042bf6c3872c9d5c162cb94108d7f4e0435f48d991b22ca42ab8c1891b3156c46c4aadab4a5bd235fd7130d7e5c0246cc55516451afe2ad97132e021edc314802d0d561a9cbf686ad155a1a8c31a97852fbe1ea41c486bf2e0a5f6c46c8317156123662ae88d90732486abedd7db2ef123662ae89ac8d7f0e243db86290f4a1e7c34a97570e46018446e88d910ae231c0ff95790d7e1014b738661078a0f5c3bf85a114f9593e0ff964eafe304acbda49ad844e054c99486ed06e5268e20d8417135a35d44d1564f824a0f5cb2757ef844e09babf6c31712195fae26797e98a8214f40a88434afcf106c20b853cafcb085c20d86ed0bc95f8e4db89b90bc9504e43b941281330e0404c57e18b1615c2befc6a327025baabeed0a50882426abedc70711162344392570d8c525c32b70c21504265b82bd6d6f9164604b458247278dc21bea391c7270f0e1c8abacc7750df12436486890b0bc9098e13182612b0d2ade55b830317f55d36bac974caf1f0f343978754ac37150cbc7853c91f701ec14a402d805a510cb0d402d91f600b435183090c665eb43674309afb60be41848bc6afb72ff417f8bbaafa743c416e912eafa34a7c931843f24f55f0e2bc81e70a895d6615a97d2a8ff5f0cbac4b1d829251fa47dc8fb005a2c7435192f12f8d23ee016961b2b4e) (ReplayFast.packedGroup 6 0x16f40f081df0d3a1a8423f86330d8e09a41ba860d0c42021c01687a50f5201742ad839930a657e410b97e50af20ca416894df07e61dd4b8554df8d4260341f494df27c50ca61ba862121e25814ac8984e80bb1e7cc2685bd03c21a8434e86330d6209a43069843005a0a6c11f87a912562a3c49693e30732614cafc90f106522bd421881252ffa1544b54805cb09b6134c2198a7b122156cc46584db0866234c26985d00c23bf2c52c06126416136c21984d3119622e0fd988ab1472b1c53f87bb31430494b2781d1306d6136c21989106ea1e7c2da857b31420c14c268a8cb1432b1c53f87bb2ea56256c21989106ea627cc4a8147060a2a343dc964eb13f2b1c53f8ac30f76611ac4ec6c73081626ec4b9899b12a2b0ac4bc303062e3122c4ac30515e5624e1818b38b1236244964830318a962469648afeb11b623418b830514cd623ea068a8cb11b29d41818b36b1170f5cba758898e125d3abe9ce252c6a148293dc3172f4d43c61cc879f0f5a1e94b5a87a9042a195c03b98650bca0c9cba881e72bf140660f08370902b3bac80c920e80bb3bac93d90f12fa6018402e860b1029621e1f9980d0731600e3d2879f300562160e1850f0379620eace8c410abd5f0e3d287a92f85620631986830d9d61fe1c0893eb0fb045c6ba587b873209b2910c10f24410a1e1438084b0f31eec202587780fe6192c3ac7b9080961ce8ec833d21715b8e31487b72dc561c637d8778b0df491c35b9244b0db61b435e86b71de161b677786bb1e0561ae3718330b0d3033c256574f8f725d3aba8c7a5058e0efcc32574187ce58ca94fc7b92ea13b7694f974108be111476e57419df2111c94252b9ae821af435d92b8b0cf0644bba5027a04e42faafcc2692bf131fe63f845508c23b0263fd22d08ae3b225abd24d245611647634b4d969a15442ad855718fd2d365a68b530a922d5ac32c6570531618eb4e8eeb24c6110493d529f9dd64a7c226927ab0c33bac9318459253d617e96f826ea033056480c585d8bee5f7ac2dc5f92fbd51260089448b0b3185421858578196053c02d583d8b9260f2c2ac01d0032003c116930100b5614e3d497e90a865f94b4a80592bf209aac28d58911e9537ec27894f1266255c0b894deb09f613c4c089892ed625e2c27d84d14be1ed4ba9584d8f725d4ac25c3c707ae0f645cc580f83c2603aa6fc7b929bd612616982d907ce0a62c23c1472c9d611610a82d283430f5ca0694dd0341610ea2b802cb08317d4bef583f8f5a1e943cf96b52fbe60f62e586aeb0731bccb3356d987b25b62c1bc1fb07ae5034a6e8196a9bf07ec1eb94df281960ce1eb83c7172d60b6c16830530630f5c1ec8b94b05b0f5c1ec8baa80eb0f0c1f9407380ea01cc0f957f382260ebc196571b890616eab7fc05308695b36383842b2dfe14c2b2ac65705294f560869654a2535b3414e82b5227644a42268e7c966b01fc0f94929ae36225215dc2b5223500b60b1892905764f540b18929057600b43cf97f32b4e510cb8294890b162cd2bf9c2f916712cd617c8b3b16622c1c59a83d503f604b447654f383be53cabe6c21b05cd5afe0868132ad4b5afc844829f2091314e28684f92d492e3e37c8b8e8577058c17c82ba971f04dc7fc43e5870660b215dc02d057624a4c1883e52fe62e421f2c2bb306224a41f28b8f18ad0f9615d9831005a24a43cf83e52e0a310a1f2c16307ca60c449482bb18aa1ec40fb802d0f3e160c09397d9189e162ca084c418b36569a15dc2bb171f510c01642bb805a24a415d8b8f29122e4a5c7cc590f3e0e1cace97050a8e607c62240f383c203ca15dc2bb005a24a40b195a7291215ec2c58b95171e1ec40ff83dd2f9a1cb4af842bb805a24a40b1879f2b4e56742a382ba98070e4caf242bb8af65c142c582bb188e314c3dc839318050aee0fb87b107ca5eec62097cd02e2215442787fb117e0aec0ce57bb872660f2016c92902c600b497ac30b2f7500b649498330059244697a95aa805b058c17c816325d254ec01698371222243c56593e303fe0e4cbe68851111e522453f9839158260f62ac981eb0734ba43508abf0d3e1ea42d09779158560de1858162b067058c494953b25d20e4c0ff87b907aa101442888d50d0a608e367855b0c421c8abc3c6852e1554ee17c830b159130be26a96a498572aec6159345185d23b6396858102e223b215dc2bb2a755d8e20d959914a52b860f0836e9253058c351892930620c2c9c08a74925360cca21983330621a8c35586ad02c600b43d497631252608c9d6838d061607fc3dc8ae1306e56942d0978715e61014bbc889310a960de351983102c660cc016982312524eb435187a50f3e16741858aeb2ec6156cc1c8af9306e60ee2af85b4b0731ee4185838d180650745464c0387b6049c2bf8c02b06f6094c1ac1df287960ce9c0802d0d4660c435586ad02c61ea4bb1892930464eb41c6830b0f7207fc5708b012f9a0f74428884f111e20e446a88bf0ab65de457985a115d65cec3c68753056a5c1abf8c1470e0e15641c697f0918b231446a8722ac2f1c1c0a396170e4960c61868162afe71e7cbf9582f8f3e4e5ac16c7b103ee1564093896489a716242699598b05716642dd546f83ee51bac14c2a320855606ac19580b04f1e943cf877b09121df2c12c4d50b2615d2ba2c7092e89))) (q (ReplayFast.packedGroup 6 0x1741f181ff024a23b418297bb158a312c2c49362907b4e2441e42dfb0866234615989105be0f142ad81ff2be923d6488949485bf610c0169891311a30ac1cc82df1afe62341c19743026e23d2ba1c7a50f3e166456a4d7fb0866244c468c2b07320b7c18b95730ab61ec4384980885bf610c615814531220e0c3d287b903fe5ef4c478a8d158e214442683d7107e56c46bf978b2e860b7c3e6831b02d60efabded843312230ac2ad83830f725d14428809eaed716643be55f58e120e0cba78621070656c410d987a985730acafa4a8387ae0f1c541572787c623b20d0c12503414dc62cc97bd30064f8a00fd371003e51a4016570f879a0f7c54155f98d7a1aec96055e58f6208041c495b51aa604529b8c02d016a4dc2abdc34920414dc6c219891010e62349b8855b13a530b6030816493a70e343dc8c2c8d1b1ee44e987a50f3e16643bf877d0de257ac34698990c2a55eaa3bc31728ed55ce1818c56a8ef0c0c6215371b0866244043988d159a156cc4687b931462ceeb3a8b3a98a72bac625c305158130d67e991af068241da619c4350a891a36326868d0bc930b618b830331422e42615c31731292cee182988f151a2154092964f07ae1fecb874ad58d221dfa569d8ab125927361818b92927b0c0c62c491982165ff247ac31706062e441eb81251fa5027ea06805d860a29fa00fc9190f52017400f95890c66027cafc89cd005a1a843d497f7127a23d24e6c7a92fee00b4c5588f49233027c02e984331226174c46838d00c23afa04fc05d0f52007cac4860d0c42610c04f86332bf22b3435087a92fee00b44e6891911eb23d49f148f98f525fdc3cf836f18a623e247ad7f7014602cc47a409fb0862b3430686350b9a610cc20985d307e624402e87a9003e5624c46855b265e6244c46855b0f72274c3d497f7010e00b43d687a50f3e2b4c996855d15aa2cb46ba84a9013e628cb9383050ef22bac546857b3041027e057809f040a4dc2596c11709b92b56c4687a50f3e55ccc5197172e4d2b4ec48988d0ab61ee4c4d855f0e0e5bd4c04969c959f3afc2209204959b0e1c1c48a76950349a494084411de5271637c9214803f1834c21879f138a18cc00f8547139a16d4a6f859d06062a042ad8b3295032b3cc4949cd8d421ea44e6855b1206240419493e2939b1a843d48a77125a24ac2a8855727c62bd42d08aec803f271435086330d8e00b43d2879f003e16742da85bb0ef2077c05180b31b82122cb4b813d0dc206ae27e86fa803f183402e8b41138a18cc4e68a81138a1a8434e86c700ba1834016879f0f52007c0d586330c1a188456a8b2c95031a8434a87a9315e62ac62593e30b420c0c37c8c3f096e48524e6c79f005a610c4e286a1139a1a7431986c700ba183431087a9003e2a040d5c0af013e0814a6f94f70b3606ec0d5855f05a20854b02975126064d4c2a296ff2ae92a06878967515022b324e6cb4114ee2b4c58181450f6a593c05a8a8e938b01743109843311a6244bb597ff2be924f6181893d138a27341c99344965b1834310830304022ccc5838b2d16762e261ef870907025d3a56ad8430ab60c0c56a83930d421ea4bff8c2b137e2e249f183df0b4230b256ad7ff18692b3e1818b93186631641bf814500c21ed41ef94770aa25aa2566d27b311229a2540c3930ab61a843d497ff12262b5454093e32bca0f7c56785a115995ffe3dc97e599765e0200fc01f04d55dae1c9855b062e0c0c3dc9323186110b6027842cabf31834319869d0d425ffaafad84d15a149ee93d83932be949ee53b837f15a5017601680b500b943c61ec83d71521017693d805d005a5dac2ae90f1058e57e2616c2010f720c0cc3a974f10a21c2446a8827185957e6350869d0c661b1c134860d0f520e64bf28153082e10d4afc801d2a9a4f8cb859886959b1ee40ff98752e9e214438488d5104e2b32c5bca77151e2c0cc0f8aeca1e35dac93d869d0c661b1c01690f105a162ce181820130ea2c1c1ef8b3ab1570c0c4ed50f18c1a1ea487884172fc95dae93d86330d8e0174134802d0abe62ac16898b3316e5dac9f158b78f3e1ea410b95f90b2e23e2c5ac5970a4d312e1819527186630fc58e8c4ab167621c37896f4b1571b1cc55976b883210542cb848a9233248448c892d2ed6240ac58c1df0b7562be18189d6b15b0c0c49e58ab8c6643c2bf2c39902a635d4bf295f8b1530c144935895860630c2c26c305157549ee01680b524f56016c028faea4f7188402e984130ba6134c21989106ea6234030970b03fa151cc169853312e157493d81371c91614e383974eae2307dc0929710b09b151c1ba808730866244c4698950aba628cb859727826e0c1454697270f7215ecba9405d805a02d402e569d95960c1458054df840a16f202ec60d309a18cc02e94df31265a741818b338d421ea449e893b27c615542a78b310b422ccaa6fc05d309a18cc30694df0ab65a76306984d0c661e7c2de81e10d3a16d435087a930a657e42188217309e4f8c37192a3090a5a72c27c41530c5537e35094df0aa20c0cb54c6a10f52275c4ed8c4b27c6155c2d08c44a9bf0c0c61f8061096e3baa02ec79f309a16f40f086a10d3a18cc1ba860d0c42610c3d4805d14ee240c530890127c60ca4c298a710e0e622a194c5550a9e29bc2d08a7080bb1e7cc2685b50af6) (q (ReplayFast.packedGroup 6 0x45f421d918a989745d48c2843f232d30be9619109054a4192616c2ab258a4422605d0fd22de0aa482c4b958f765054a104b8f82de33aa5c5d20708a211148fb49658706259259dcf7322360a9c8484b3383fe0e4cc2949d393a62e0c1e48b96960718a43624af78bda273257ac7bb08112b9e1c9987e95a71eec3614abf888a11448b94a858f761b02541c7bb0d822334a0f49d387b60f2c60549cd854e5dda4b6d3e730224f1a4b5c0ad091d241e140817907ce0f0247cc28107d20b423abd2eb0ead20f605680f88b4317ecb3145259d7e037c7b344a1907a5aca194c1d10751027e18b9572803f027ca44801e81d3134cabc401f805a007c074809f0d0e611434e84a10a4a62b49b888f906521682292c4a1005a007c074809f0d0e611434e8329289223e429289cd060625b2292c01f013e03a4016868709421a74194944911f2611414d81250a4a007c04f802d0d0e1a742d0d44912d5149635884e126e2106420a8029026601847068e3b1c8e38dc04594ec894300b400f80e9013e1a1cc229843053608fc5668329094229844818a7714d64dc4b3a87b907ae61d40b78a6f10a221342aa812d107223544219837069e1c8439185ed0f1a5ddc1d544a18652610c016801f01d2027c3438acd308a1a8434a81ff0a4a156c2508a7f120e2a14541987526e2031c4288855150e1fbc46a887702560594391845f2f9112862ad81ff0d0e1a842d083c5094127369b8896b884e259e2ce849489431a543dc98752c9e4c844288855109a075c46a887726da1c8c310845f089a0b4c13784a104ee086c1738abe8b431a1cb0c4525805a027c07486870d3a007c1949449308a610c56993710b3a1254c408426865300b404f80e90d0e0fa44e940e9813e00b434488f901d20ca4c49809f0d9e1884181869f16660e24c5984d39aa61c8a194d84301d2298453c83df2cea29dc3d889011206027c350869f0d3a1ea456695b510a2213c46a88bf11f21794194973b022a1e3453893b50b42160c537419b8ab653320b4c55b185903a60b49843013e066c4e686a10d2a07f41c983030f722e544b3896b171603041ec95790ab6018425b885110aa213cc0493070fde23543f48877117e1c0c38281410286059439180e9093e5e8c09486271af5066e3cf8a8f15222b3487895790f72214442788d5117e066c33096892f4615ec2a385b4833755e442888d5304505a604f802d0d12066c1c689d3078a027c269819b0ab600b429287b128d21884092872302d2236c06f87fb0fe25c424e9c02d003e0b6249ecf6101be3ada341c3930ab66292292c09f0336134c350869f0d3a1ea41c983030f7260c44ee89df15f25034626885110aa1fbc3fd92f10bca168462385592642037cb8844d38336027c00f9843047e1a0c47c87b121e22b3401697bb127a0fcc29284d311db1a24c2245258836005c20a80290bc2247409986f715f214942ae892089a707dc9c5885110725eec3d886a10d3e1a743d485e5024a2be41a688ed0636134c2d086f9185e2ba2269cae709a62bc249ec02d0536274c49e8ae3842a0b3a4e9c0170052178409986f72e5524f63d4869d0d3e1a843d881f72716213c45f884d108621543fd88511072179449e812515f22e3c1a785a130322b5a49ec69f0d3a17940fb938b10a220e43d886a10f4a1ea40928af9171e0d3447685a1063653a457848f9a5e2027a341d84321e22b340cd81f7013e1a8434f869d0f5224bc4988acb15ca1ee4c3a80c7024a2be44288855109a2bdc41c87fb26da1a0c2f285a10df22bbc1a69807063630bc57e4683813e007c01686950f5218cc341971d05b20b4c0a983f304ee0eb4be683728337027cc21802d0f3e1ea4569819b315e24f41ba8b4113a60fccc4093e3064e4cb41b781e10b7a23e42af49d395c6027a49ed843127a1ed40cd9843013e00b4350893d13a612dc1f198812a4e07dc34a8303080a215443b84a10d3e018421596a926412b8e00f8ae295db05146774ae3a94200b20cdd843159a610c04f86a113a62b24063893d07be1ed449585ad15a607dc016879f0f52101442a87fb31024f8c0928aed15ea2b8c2de85b50af6066c0f081710a82135457d4aed83ee051cb2781dd0a8e15340b885b515da162457d4ae38a8e1574c5b49d395c60c0c61f493d927a2c0a112c6950942127c21484632f85013e0278224922357fc169409fb05e027a16fc20529ad027e4889843311a624404f82df071a1ee41818b9115f2625c59d8c430ab24c8406f89d2967716649c44911862e027a16fd843311a027cc4882df062e55ccc1687b1071a07f41818b91024a2be4bdd88ed312e310c6258c4e8d1b160ca12409fb0866234c4882df005a0a6c11f86950f7207fc4888acd013e623c5468ac710a2215442683d7107223543fd936d0d1a2bac2ac97072c9e2cec39181d70c4217b413797772f991a36c219891311a1ee45668af931320494016868d15b24fc42bd938895f3154cc23468d824a249c1f4868c813f610c4888af925ae0174c468125159a62443dc809f060a214442a88d50ff64fc42bd8d7f27122b042ac9670a7131e7c9b1c55d0b6935fec4d8553313d2be6ac8802c9223610cc4681ff31221ee416f969d159a2444546982d2f76049457588ed2bd62be4c4c8c4b8aba53ea488c1ff0f72017409295eb3132) (ReplayFast.packedGroup 6 0x156c99158d78616635ac7ac05931e963ce3e086a10b76078c25857dda59608f2ac2d8f32b0a5f72c7ac61d086963ce7308e55087e395ac78c7110a8563bebd2844b215154fe1da953eb1db1a8c98d98e7b1ce0bc2c75c5d30b9618ea374d4b5065d1b9637486e50f5d63a638687af0dd21512c73c0d1052d047e08f8066b1cb4f0c30896ff00b24c6ac71c61304756386c6e82f0b1bf1b7c36e87aeb1bb09a49f258db840233c2c6cc73b0785635e10098d587ba101aa1bc311040212dca1b58d3825e04c49fb4d859b0a07cac68c5f50c69633e20481d710a21fbcaa046c38d2e12e436158c78402631ac66c7070aa61c92c65c5990b6963266dd88671b65631ea0d80eeb18b0c5c57a58c38d4263063e086d299e31c1c3dc8cf108115a160a385532d0955060fe9540b17f503c57a46c58f261b12c5ec057086d4c861c39320b1770114ae858a18b921734bf4961b09ba006c21a4d7f9afe3a3c8d0845922f12f0ec508bc306062a8ac5cd1a5234e13bc8c04c53a8ee314a6bfcd7f08c2115474258b78ca211d2c59c43130b262be30c87aeb15b5ad431a58718b96176cc3858abb10218f2c52c61304d524464888492a41b1244b1d848c959f2b3c90658a388824602c50c317060a2a52c4fd4f905ea1ab4c2c58718e6e61c2c4ccaa5062e2fa2c4bc2011cdd231631488c51605625610084069a5334a4aeb546784021eeca33840696071edc58158938baa1beac47c5f70c6a1754ae656cd912621dcb6658898bf634e43495887883210542ee85cf0d26122ac40c26b30ff184c31a587b8baa18d2c29d41d0df12abe557984d862e0c2c60b584795fe0c2c6124aaf95d60c3455752b5a56a49dac21c7070a9e5c52c20c5d52dfd5ba6b7491a6a2ef13d48bb583f8b92174c3495831897256baaf8c43100a710dc02984aea33b2f7c3148bdc9f8345ec8ce84ed1f8112861f686910f010d661ec87b52be255e20e5c64f0d2507260e581c909410ca6428884d107e210c1948358b05f1e943cd86ccb057168c3c05823816a0712c10c08705a9606696a9166aab71e943cd86d0908b0e7c1b6482985f20f2413c87bb0d3220a417181cd03a6556a414c82926da211442683ab0392507ac08d4b3297221dc41658038c6218cc9b346398c2218e2bffc2690c795f3612b8c3caf93191c15a933ca50f4aec2269286a5e706440ca8fb4a40f105c9794bab879a2eaa5c5d2071716480421d920aa58b3ca496256a98cae5aa2281c1b70a055c0e3df982aa213198488444cf8e1a133ab6ac7392e0551ce34d947289af1c3426b4c3d8be230f23ccc7150f31527e30e949eaa2b16b4a8a4cd7855a335a3f5c4bb0fd55a4e30b9692a9d31b1ca745451871e0e445a952f38c2a1792977d1a50e3646aa59dd13b16754b16977944d25e60a9c7a94f87a8a25b547c382a7216d28f651e8a4b098228ba89dd2c52f913e46864913b1f215f2689c8f1d05523cca89cc2c1227149f693e92570892499293ec455087a49f21dbc07f076e044c0c357c3a49a114491557bf887a1154227927caf7b183435757a3a7be13cc2729024af174edc246577782ce5d2ea078400ae871e943d485452e57079c2ba571d854e445295ad2b509da40bab0cd6191f495c4601f80411f395ba67e384f523013e3617f8313188531fe7c68c7eadab514489a50db8c2e08da466c8cd15e9392e72590daad8f2c641828b10ad53185cb6a5451ad520aa4a2856a99e460abc82455fd97720e045d7557f961e0e4c5dc544da5de0aa49795139855e0b0c8214f8da89a41341578f2498ff44e47c682a721812a1663f8b56919b23345424e6f9cde507a9c1c06502cd4396316862b190941fe316862b16b940ee0ff957e9cdf23345694e6780e257f2278c4e709e24aca725d7bf2d8e4e0a133cbbf060a2f7212ec25b1ccd0946133825d1cc2392c1288e5084bb40ec12e82431cdd40eeb548eba84cf41fc133824f04b640ea83fd0e5206a094c83f50e584be091487256b38c2e08e2b54c2471cd15a2690284ed24313bde7248ed909da3bdab0cc4ed217911ae23584c8a75f441415491a28a07010c2819402a1b7436c74996191c9d436e86d93af2065436e12f824521b5593e749825d1c9d586612f82471ccd57d674a8e4f055239d2883d10722ea57d47425107a20e57d421d8e86a20f441c74555f5888e114c8b95573a1a63a041229056aa4f549c22e844f1d09549e745845722e95096a129192a9f746641549102a9db461c747844d234153a63069372a2fb45f4745919708b245d28bed17d08a2117c742517d9d26114c8be54d7b01e53cc07d96792dfd4d460259350971f0f2c5c750e3a1c653a4a6b8e58a9d3093c12d9038a1c7438c83e82451d6d535e1218e6ca42347e475b84592421533680384531c895316a628ec91d82114476254c5a942117c22c9228a9435ba4916513b854e44eaa26c2a9289951261759654a84b3a3c2299178a82b400c0ac91fca1af139477b404d809a012c86b5389858250aa978cf1f08823c82596c6ed16594bae01e8e36a5871924157806d298a024a884c5ef26f9441e2209184a203453c8a884411d0143c6ba582b51f0e0accba54c2fa0be0b047a54c0b985e302a6bfce9308ae45f26bdd063220e0aa48d44cef9e52058a626d0ff0552416a625d05d0552440255fcc4b157e))))) (q (q (q (ReplayFast.packedGroup 6 0x1564bda44a7aa1a1d52236caf1321e11b425484a710f6543c3b485910df92bc6254846d10f6543c3b49398895311b43ce887b09522bc457d8b55195e2cfc2bc4b558aba32ba57dc46d0f7e20ea578c4a908da1e5c2d481cf0b561f0457d8c890d9612ec3148af1119a033c186883d18392bee23687bf0f82129c3ce887b15f61bd42ae8b3f196e369c2178634967f157428285171b72150257dcc9510f51b2e3ca81cf0f161ad435d8b3e895312a42d4838716b512a636585a916b6129c236887b0b521f043df8c8f0952643c25d86f515f62d3e2cb86dd840e16da254c46d0b521f0464787bf1922129c43d85470b5e15745a786f50976607c2ff85fb15f65f045d344a788da1efc43d84a90dc6129c2a386dd0aba1be236ec7950b52073c3c585ab191a322c5aa8caf19e512a623687c1094e12a436e4b558b5216ac1e283df079a2e8c9678c5e8e831d54a4198748dbb16ac2d485cd0baa2d542d585a91912322c31a855b0c5237d2254c46d0f8221ec37085cd0baa1e7c3ce85410c6a07840f685b7095e11dc6d344a790f61b84236879f0f3611bc25584a7095d11b665c8597095211b42d485ab2cde31ea254ccb908da21ec254850d190512a6b378cb9197a165c06e846d10f616a43a086a10b3a1b742544cbd997221ec65e85170a1a15e265ec46d0b5232f4b8f8cbe997b11b4641d66f169f16a46418b4f0a8e1e540e781d90f164c941c9845f093932e623685a90b6a504465e855d197232feb378ae8997332f42da855d0a8e11b43ca85a9039e07643c5966f169e320c0308cb8997b16d42a394110f2a16a40e781d90f1616acb378af116aa01846458cb987261272657c5a90b560e4c5aa446d88da1384c1d859d195d32d61c09392995f21ec27086f8895312a437a4cab830a1d141df41a1870e0682352c3df0d491b2e2d485ab191512a62fd85f70d9511b623681e309c221ec2dd84a9195617fc23b859d2bc26422655c4a91936329c21d8caa9937114c2238d9a895311b40f185bd0b7607c4270887b095214e4c6f87af0ebe1bd464ac5ff0bee188a59fd719081120ee37c887a88db59bc23646a58b065424346446d9492138443d846d107612bc25686a50d42105c59f85ff084e00542f24b3f90f66174311ccc30c4520ee43d84e108da2924c85883a961317dc37a4a498d5210bc2584a459b7a11446fd483b89c211b443d8cc32b9a188e65e8daa88db20ec236887b0c46291452498de948b16a443d86e10d4263fc64781e1097616ecc0d8afa8c471e2c0ec81cf0b521e5443d86e10dc6151c5228a4931be1a8425298ff30ba07842dd86232f6a2d6431484771b79188e1c6862294930fecae98b411929291609585a9272e04b4584462386ea4cb41bd8b3e88db4b9c25786a10b9a5f7c64d85a9196a29145248c8f08be189c311846d0dae32bc32394ad08c911b62e697df1936117c2368cbe993721ec37086e30dae338a236c87b0b9a5f7c65a85a9191e1b8437186d708a2117c3168c9b17ca35ac00f846c996b21ec37086e30dae338c35a84510d7a117c65f8c9b1ad611b62368cd499371b842e684e1084e120c65a8047197213ac64d4cd58b5216ac6cf8da519aa0414265931108cd11b62d485ab1a86121c6cf8da51a6a0414265931108d9350eaaa8d6099c716a42d58dcf1af237b408284cb110621a4232846d08ce38146a1955519c520ee43d966f32221ea4b0d86e110761502b0dc7a90d4a138443d961b0af217fc2138015240d6446270887b095e12c436e842f0af2642e20c85ff084e0054c8546ddb1be1b8436e81ef0a81643e43d85ff0bee369ec878da708b636aac87c451089e37d26dcc1e10b6d05fe0bf802a996f32dc6d3843b1b7132de221844f1b3515e62bc8da708a632da2bcc45d089e329a253c1e9094e15e2991c38326455216a428404b21b1efc2ce85b4b1971efcc65590b88e21792c84c4ab095a1ea40f68544aa0712ac25687a52a0551c60c29470b1631efcc585907808603d2c58c58d31625b523a0cae90976320239ec73d0e821792c82c6a1095d4c962ae85470b5263e46418b4f07264c94030945315d136f66de843b1b55640e06784b089b31b9426c5901afbe18d430884b0a64b1e540e781d90f164c92c7fc7a9094a1512c7cc5ad0b5215746324cbd88a632f2b25c015004e04d29c6c0112c95382e307870d0bc938263de86d09c07011c28384269bf711146cd4cc388a2330a6f8c8a30b09374e02284269b871884369446d8b5a16a4038864b08d936c63df971e9a4b129cb7f4ce78c9250aa48cc1b51231119e2d685a908cd330e22f8ca6910306dc9c644658b5a16a4323846488cf01bc233487b90f636c42298cc290f763e468185ad1986117c223845d006238246e18dfb0bf21844c7f800f008a10dc6738d250a6603846f8887b020613ac701848308ee382c6e982c1319121ee2fc85ad110221ec25e86b10c6963fe2d4842731fe138427d850b3202339ac7fd8ff1c1616b42d4842708f6138427d8dd31be2191c2329311020564067018df11bc706446f18102898b06442c241038b5216ac08184c4b1ff16b42d485fd090e109c673848308f213847018dd3032201bc2c298fd88ce4c5c44f58fb8f8216d2c7cccc308be114c22e8e091b62577c6fd44a18b4e1282698c5f31a6163deaff84aea647) (q (ReplayFast.packedGroup 6 0x11d26b0c2ff06222b0203dc65300f5356e07196029aa30b24aa94d439f420cfc8384d3d86260bfc1888ac69a731ef43694d358d46007a699c2d900ee0b42694c79d0f521b4a03dd63f052601ec17a4d1b9c4a4cb2689c0cd05e930b6067990491871a1436847518ca60b2cb3446c18ea2230c36048e7878a4ec44738c2c91530f1445482b12d9522a64549065057a3d4a688c1630d9933fe67f8a9300ca299267fc06300c22c3a67dc7152f6133ce8a583411f8d2e9e5d3909e8ad715ac5964ce78b321efc2dc4ce38baa173431a422385ba088a66fccdf06820d248e04cdf9ff20cf47e84cd5844e0bd2669c7070a9e6002667c3cb2841331e1c1855b2dc9330e2c09772881b172c69c421d86260c5c5534005843a37dc68d840d1b26001466f8cff1a7a197c6ec8d5b08730aa42f8824105ba1aec21c4005800a356a455c5172eb1001610e8df71a360b0401c80050cbe0fe41fe8241187a201c40688b30fba32fc69e95ff2bce372210ec7a103ca08742dc4005881a364c1fc818907e60fbc00286911bed00162068d9307f206241f7829b07e61d2432f88ab1a3617c46618cdf19fe34f46ad82dd04820012661cd1b0be2330c1fc840d1b2606241f988ab1be60fbc14d874903de07c40f281eb07f606443398cfb117a54ac4078d73187a0ce46b38d84998b147409b4cc3881a364c1fc818907e61dd46fc4cbf85ba5ae2455c3f907fa19243238d3d2bfe3722206cdf9081a33ec19f8cd91ae5087610e848304f5103668d83f907f654ac19e8d72843b08746fb841d081a32fc66f88ab10c532fe10e8df7081a226469e8df90ee6346c020865f07f20a9c1f981891ab634a4698440d9a3610346b9833d1b2522ae1fc82cd2bb511ae0dc95c6881b33646fc421d87f20fec6fc821d2bb235ca10ecd1b043a021c20e886308d634f415480410bde07bc1fc81f103ca07ac19e83391b2636140da83f31ace1d246738218843b11ac69e86490bde103432f8cdf00760abc03688ab0312575c10e87d6915711ac69e8cdf1a360cf46c9806d055e00ec32485ef081a197c65f821d9166204cb5c820d06420c7c455821d0f8532fe1fc88b51ada1d241f9446b88d6364c19e8d1a88d70ff41fc95ff1bf2198420e8cff08d632f43ba849288d70ff41fc95ff19fe11ac0f281eb0b3e06fa65ec3f907e511ae6e48df90f4e07ac68b85771be64f446f5856309d211aa65cc5d50b9a18ea65bc7c10d121b4207cc0cd01f232be3e095a709121b42652c4e1026e5ba241ec317097239ba392c0cd107907360a98715265a0dcc113839e81e34c2c09c40eb81d6073407846c58f6e214442988d5118e1b1439247ff828a1ffa64fc65f193a092c6844c9b8f6a05c42c08cea992f0304c184c95873e0dc2648c3cb284205bcaac4c8f85f602fc0764c8db1ea54a2645d83f26e5322634a802d05c5320e86d88c10da531ee2e485d50df907261e881c898eb0a4459ac07b166931ce12182451d01097612e90d2861f07e41874c71ad123f92637cb2d1ae931ae6678cc698cb1234c5b849498bf0b0c78d4c1d8cd2521a5d3d1cd0682402a5d1c6bb26712e6e30898d096bb0e3c5ae4b5b8bb2174431b4b558ba6172c31a4adf8b3e5aaa522d529293e1e62446c3fd0f821a8c3d747c587120f641a645bfa7c61b32111c7c5044509ee6a8865f194a092c0258b55195a35a42df8dad148a34cc324888d15be0a6c68885f10066086440388b3102209ec18e821e96ab291456f85bf2a012d1e06f8092948b35445228cd3168e037c6524b47968e354432f82411a212d262f88c9918792d1e5228cd307fa0fe4aff8d9d15be0a6c2df8dad1a2230f401c8b3fadee2032522cd1119fe29146c54adf8b7e0fe456f93b72bba123a56fc5bf1b5a3544699888d05460fec1fe8bef07f22fc464f831d1ad116fe6a883f907fa16fc56f8d271a66223414f83c717e12bc6010801102652b7e68885bf07f20ff456f8d330ca60a640108d8107f20fec1964adf9a220f1413b82cf148b021c6c445bf9aa2197c6c588991a662234652804b0496291414d82cd19a6325c2df8d10948b362c6628dae91330b24693488d8cbe0b74699487ba5e63c2c0c98f429077083c03687c290371ed41c4938b10a25f2c42745bf80da20ec2e085bf103609f241dc2190f2a201c2e188b304f91e5668982188f232c640928b6e83931cbc18e837b0e120ca49c5837b063a0722365d49f01b263d231fc57d119d188e2bf863f28b2233a254c899111911b61fe86ab0f5d02a610180a9038507669f186d283ab16ac3c581d9039e16a42d6879508da07543118c6b31f22d2463986cb17360e4c25446cb8b5a188c23685a903aa16ac635855d30a621ea311c6cb0c4620ea365c1d50d96188c43d8739287a077cc1281830a661becae685ff14891b2e311855f03a9188e0ea854708da21ec3ca85ad039e07643c585ab0aba14446378b470726127464d86230af3184421841d590f615e40ea858b15f617fc2db81df15e21a9637085050de9075643d857908da1e442d685a903aa073c3c586cb0a2e31942ce859f18ea2e6c3528b488d9716b423685a90f22073c3c585b72d5616d41038b4917361f043df8adf18e631c463a831707260f7c20486cb2c412bee3df858d0b692bc62ba879b0b69060e2c6813c82ff060c0bf44a9824e) (ReplayFast.packedGroup 6 0x49c33288371ffe12647fe483788764082332c417202117762ee859d14be162c527872d2e7a15ec52b83df03f619944dc8669061a522a332c5dd2e7a07ec2ce8a5f07be19942c58a4f0e5a15ec52b841508321c944b589db0cc20c14a4546658bba5cf42c58a4f0b3a297c396857b14ae105420c892d03f21994247866107be0c5ca4546658bba5cf4496858b149e05c42ce8a5f2bda15ec52b808707be0c5c67545dd94ae02a451884150832122c246802514be540441e930b125a262418b83df0b0645aa012c025002e5074a218691016d171e03088550fd211a2054c0a90bba105420b944328b2171a2eec5a30151171eb50967e822b105c20d8707200102a608a85dd137a297c4ad838d200a17842e786f70a4200a420a841b0f72171c0ff898d0b36149c08d96512cee0f141e387ef141221440bc8409015224c418b83030622296c4ef899d1a6a241c14088d70f460bc419892df2901177608a8a5f12b60e3480285e10b9e1bdc290841508361ee42e381ff07aa2634b28811b2045100e79897c0828343ec82b82a922bd045696985e10b9e1bdc08a89570f6a100a08ac521028217842e786f70f62177438395e5022a602448188dd10ae5034bd189328bbb1484b7285e10b9e17742eb86650aba2532332c3d90f62148420a84193012171c0ff878d1b42206c3a086610af64e4a0a0c9390f6a4b4c1ec85cf0bc21bdc0a08957080755e442887ef0806171e2908029082a005c20d81892ea604ccc0a440389c2148420a841b13125dccb7485270aba046c51f81472ced05063da85210282102cb9d88dd10ae503420198d7061a31044a9440b8bc2173c2ee85d7082e106c3838709129a35d449f41418f6a14842058415083655e40ff980910a2213440d878d0e061c1438487ef1072210c332910906b215ec293811b2cee0d3c1a681d10282082c15485c7075620dc10849398f6a14842f085cf0bba175c49c97e313466022be0d0fb20ae0a9c7a057b5a9121a4abd8c0cd19a91fae18a87eaaf47166caf355ed8f661ec452b4a398b5616a451c4c419266310448155e7ab4e5402aacc417083261a2a80c4150832123405698869287106420d8942a95b1f0436853ef87a64fba4f2c417083627946ba8a1093471c1c38489a2a04716942935005882e106c0a381452bcd400638495e69b43105c20d87070e1252b24c0c69b1b41155651c8d7513d914862a384170836148429f81e10aaa5f9c3ce85b8907b105420c848b310e0b3424645498d2e20f2290c5550a8e17842e785dd0bae15244a685212bda556451f8559144514862aa85470052105400b841b0a4215244c085dd0bae173c2f0894d0aaa00a420a80170836288c09a81272046401427190008a9315542a397a32a021522bd1c5550a8e57b4aac8548af2b1ed4c63525b88b6496a9d7c42b28e515262a88549129115569d785970aaa25229d7c5970aaa4ebabb9ca310b3626222aac5570aaa255abb3c3df2a7a5374abc573d8b3e2622b9cc72d0f6a1d52a3fc30b011a33aa9d7c55b14614416a3f93af20c13ceeb9c8f3b05664412b9cc29d054e3d326b2c0410be63594b1b571982f20eea942d7d10876114494257018b5616a42654d058be63412b7bc34920515ba620a841b0b4a147a64cc0330be2326410c56e5882e613a249c51b09255b8e2f98218809f182c027561b882a106c9389611a05213b495855e793e635d4521544d8cc25132aedc5472f45571e20a84190b3e4c2c2465373882e10649b940f98d4603e24b8c975131a07244b8494f99e6419a4a1c94f28e2250aad5c3650f5d55662f085cf082a106c37b851eaa1b296c5048a1f14a6297c4ad89f30d2e1edc0b985ad01821ccc0fe9738aa0300a420a801708361482a56c9711aea2602438d43910e2131aa2cd489004a105400b84190916123434480b6a84304b4beb452182661482253c3d302de1cbc3d98583094d4f461e995aaa763165499244b38d5a105c20c80d909654e4e05a8492a6e71a84255532582f6547a7a9cf5312f941c620b84190d2a1a5c2598a0c9ea741c40558f53010e05e44fd81e9123a1e0c20b8419283a53dc2568a35145e28341e698308f07105c20c80bf01821e0a985d48925e702d4c4352cf93d235d45114783941a1e0c4e452758f7e1df2869d55726b941c60148017027207127a9c029002e04e410281c09e1758a47128113027938162ae8ce69bf718a40ff83930e465b8c46e874f10ae4e2a6fcd795211537de1888a7c9beb485485c8343249137ce84f9205068e402a6f6ccdf1f4a0cfc83a456d8f5e15b46ec4deb85920fda6ecc6e509b9373eaff84929b931b443698dbd8c224fb2143c181050d36e681084ed253536be2c984748103020423a464d8c9a193c3d7499192120c0c4c84dad805a344a6c0c3131b0136ae1a192509b4f1a3c33e85e49b4b2f5c1e68bec9b3f0c445804d85a75a179432982f298c75e9c0968b0a9757361458c4b9797562e5c1ef8c6297570f2c5d54d9d836e5aaa251d7670945366e2e596109b272a341818b909b17045c9944d898b6e16d40f1879f05e5206666d8819106936161888a749b03298c18b8b189af335e435e973c9af3499435d92749ae76264189831115fd35aec23830d2e0135a6575831117b9181e96a986e84fb0a8c16e86490c0e002413e4d678ba6))) (q (ReplayFast.packedGroup 6 0x65c3fb884f2aed235e1f6887a9163085c10a83c527ce0f1c4e0487b842a1a44168483d824a24ea41bc2170eb7337c8494555830a15523acc75b0f0a1d623ffc42b29951e0e1df83bb0cb6595a3a5d8cd2cc25a123a0c4f509da485a390d3df2bb6584231fd8630bc318fc2f0844f087a3b6a31fc5e11d9e110c76845e18896117422b92568bbb13bc271926a8baf21ec9fa45cf9ede490c0c88fec8aab085c10a87450785148669e8bc2898335a418b8313153912ceb3a840089371eecafb441b9b022eaa20cc4191d8211349164419888210fc764441780c2631a12eceb304ba3ad220ac2c72a7d0f96740915d089a454212ec43b1d6d04d634482d0822b31cc12e40a98f4a1df2014c7e900c211a2012c38931b5005e01281152b8e263424d863f0bc2173c05486f50052005c4ad8135024e408208ac49b022a12cc2c18419082a12cc2bd88d709820f9431f81150bba105c20d8a4b12661a5c6ba8943198e27b220ac5e10b9e02a437a863f093615f495485e10b9e02a437a863f093600a420a80170836167c934929b09da04d481044c1896615ec24d857d0e96160c2ee87b107ca16b408a852111ae10642aa8a4b0d2e18a438e44198832106ca3893b112e912ce24d863f0bc2173c05486f5096600a420a801708364aa4934929b0b3e13b409a88368967105c94043e5882e106420d83e5321224ca1f2c49b0c7e17842e780a90dea04542ee84150bae105c20c841b13ee51c494d88d9142a130431a8a1129120f9224dc63f022a17740548419083623e44fd8a3528e21ec451385a90e5a126c50684b32ab24dcc4e4891d145e0c1c34c86292631126e31f80a9083217842e786f525261c8431f85dd015228d43d8841b083204544fd9471144e1cb42d488f90bc2173c37a8521082e4a0424d843f0e391c8605484190bc2173c37a8415082e4f0231fc0a90c7e28d420b841908361c846ba990913d228344a481450e8225f42cf9489107a3d4a3a0c0a90836106408a89fb28e2289c39685dd0f6223e40ea817103ee260425a84b7139228bc07c891c8e4302a431f841708321c84506937330d228bc25d891c8e4302a425a84b7145e24742af959c8c7f17842e780a90dea1c8431f8741087613b40548029002e105c09a90108e831c8420b85e10b9e02a437a841b08764a0a31fc7210c7e17842e780a90dea105c20c841b0b3e0814a7b85bb0f3e12ac3a08499250613a49444741822a27dca9798868e431c842cf87210c7e17842e780a90dea105420b841908364c9493993c124d6158c50a848d26e64bca390c63f0bc2173c05486f50e421d043c18415083649cc9358563130a160cbb147838bc2173c05486f5022a10545048a010afa49ca3a0c5e10b9e02a437a8115082a105c20c841b28e2540c9e089f68e4317842e780a90dea105420d926b082a17842e780a90dea106420b93c10bba162c1f2874109822854aac93730e4224923a0c4150832105c9e08a112ab24dcc4908721897628f21f2c4170832106c295990913ca287c4bc83e5128d18fe2f085cf01521bd420a841924c217842e780a90dea106c20c929509d218fc2cf85e10b9e02a437a8029002e106420d929509da04d480b463f88324a5a2b8c73b07d24f5a297c70907021c82205c7a30ef9045620580250152105c20d89330b3e52246ba95e7022a24b44a44115804a102c2cf95e7082e106c4998d752762177408a872f079a2b9c297820103fe240a297c7b10a4210143a088510afa23542aa973a88171774054840b12fa17842e780250dea0e842908029002e105c20d813b2c3625c46ba855e895314bc254863e822b105c20d81151aea24ca08ac5dd004a02a451a840b131a15c44f993b114a604541d0859f2912579ca868930822b16a408a8521082e106420d84b326e6277c52d87830f6e22c4449852f3212290a3c1c69b0d32287c9b98a5a8ae3106420d87290e6636d4529440b8bba009420587830f7215c23c1c41908361ca439997e114a515c62ee8025081602a451a8571022a105c20c841b0f06287c25993732cde277c52d99091472294c34c88ef14851e0e2ee8025081602a451a8571022a05bc3c18a5b11ae162c52987ff13be1a8c07c83cb126251fc65b89bc8fff16b40b7841708361a6c06388f31162212c4678a431aea27cc4ad81f70ffd1e0e2d685dd004a102c0548a350ae20454290841708361a5c47988b10fe6212c3c189312bce162c52988cf148635d44f9895b07064014a3747838b5a1774012840b022a1a5c0b781f901824d7c802895a8ae3045429084170832106c2bd857f14a6547c2b8966f2bce235c0f387a30e52287c4988a5b0a8a16b434b84b90f6e290cb6688b0881700942ee80a9082e106420d872f0f62102c2bd85810b06579c46b8a2711f22474517951f0ae259bc0f381e90f4628343c190710a8a16b445894131445102e1e985dd0f621cbc3aa88eb0ff623a446a816f0a4254f4969840b0e4123be47788ce926702a4290855f2dc924b62ee80a9123a28bc4f487b70c524c8a47cc5dd0152105c20d88f8804b105420c859d091a0094245452f898214ba47cc7070e124b3a2aac41708361c1c38485548ccb1a4447c45dd815217842e785dd11ae167437a866491af569ca2c46658bba52244c49373143602a45188029082a005c20c8957026a) (q (ReplayFast.packedGroup 6 0x262c0fd840110aa155452885a9125a27c40b5898b03f604d40138213002a25640998145024a07741708fa6927714b409a82f9042e08544a38279140e15541dd892d02f229440b589f1131616a40fd8377127621542004947842a443c52e839312b1250e2c0953c927f04d405f840910aa25440a281dd03aa105a477c853118e21543f48135042a2b4c47794a2927704d410b8213042a0ddc8d790e1221e0d5417081dc91f31ed4c4a94a5120914b610b821511f226ec49d852d07be0eec0bc896091f3009c00a893f11f2262c1eb813312b2049409a8213042a3ed47d582dd1f4d24fe1ec893b826a178c2e88213042a1bdc8b890e905ba447249cc135042e084c10a910b227e0b7486e493383aa3642498c03b2bad24b610b8213042a0ef41dd87a32f19248686790370552439a487cb5b1c9523be330982091d725cc0468914913b02dc41b483d810e24b23abc0b530890d5e1d3835506ae4d7a35cc0230bbe123c6d784948c4763641f74565a0da41f419d8f9c8a9324541e589048a5b0f344d244a9895225841e589a489530f241ed8972894f33ec2af43d3840215220a4c3cd312904d609a8213042a56b417781490b3e0aee0f1879f0b75052609a95ad0f3e085410982ef03c616ec09a96e12b5a084ca8e82151e7a0bbc05c81e30f52550c15d821703d21e941e181ed0f3e1a542f18027003a008c00a857b0b7a151ca1e858b09ba1d5c311883d07a6021c05b848905a20f140a48a21148227f44bf84a71475052609a96e12b5a084ca8e82151e7a0bbc05c81e30f52550c15d821703d21e941e18695029227fc2b28972829316b409a96e12b5a084ca8e82151e7a0bbc05c81e30f52550c15d86950952262c52c89f114a207e40b784b90a5a1c2c0a4873310021ae49af44a98b5a04d4ad687a92a86085410982ef01721a5479e872f09522894515897b13ce05cc3d981f92a2512a609a95ad0f52550c10982151e7a12a44c18a47094f07e425344a9919e12a40b9889d12de1ff4ad4483d925e244c48a8923123612a448f4623943a278c5058a0f13ea12a450943d387a6188c4b78973130625ec254898a8c47188c4ff856593c227e45018a070e161ecc2b246238ba2177c10a883d0cc21a4c16783c50a5a27bc5238a59095228aa296c1f90a5a28cc3118a508a5b05bc0fc85ad0e5e1ecc9e888eb11c621dc0ee88ad0a5a59aa41ec215258a61144d789bb134226a4254c70b09510f4e5108a4113fa25fc51d8a370e5a0f4c3d9816f03f250823abc7a930390aee3cf958b0d2a174410985470aba5f7c725826f1332265c4848b1d132504d609a8547321a0aea09ac83d12d21d5c15d8921026a267ca21890f011a23bc4e884bb1e9523be15d9443121e16744908135133e00742e885d9042a005434289671f0e31fc21384b70aba270c21b98f2907b507415d47578576248409a899f042a0c34794868513a10aee15d89dd124204d44cf85d10bbe176410a948913a21a4c4eb86350cd218a47c842bb93ba24c415d883d026a267c4b483f50aaa273c2c087570f8227441868c1c8eaf04d44cf883d0f6a273c0b8858128fe243c49089310bc6009c10a97052822271c26e87571e52529442788bf11dd1d5e2c081710e5a1ed410a86610906330ca43875705420acc82584ed2089248649882bb026a24cc49c89210aaa0fd249cc135002a008c4999443016d24cea0e80ab121e24c44ee8921126220f409a899f291259bc4e889c30cd21522498c1ff127524864ee89cf026a267c498866913a25224490896892631ed44988087107a04d44cf8cc312d202ac487830b2a4624ea498c087057620f409a8661126227743da893312d20fd40fd85551986273a499c9310ba2177c09a97b4926324c4a0e8968926304d415d876d0912008c00a8189282202da48ed71d1edd0e961a08196857720f409a899f042a20dc1d28c0b123a0a7415d491d842a60a48484837842a20dc45889039e3a0a8482148b1853a0acc7994837842a558a1d2c83d026a267c10b85d10bbe0854043883713a21a4c3dd830d12da43f489f905913820e94a0e896912060d04c1b483d826a0f544cf4837906e52244b44837826a008c00a8189016e1224ad34135842a20dc09a88370d12611448e89dd010e22c44b48925138205bc1e281fb126221543fd883d032d24c648183c5116225a40fd987513ad24764588749123924b63309844923b27744b483f3124215544e748e98fee213c20048b1a91220de458883711d212844b448e9907a0f5c0fd89d10f76240c202884d108620dc49289c102de24741d4872911d1249610b821507d24f9a48ec3d703f627443dd8903080a21543fd8837042e084c9f8831d0af626fc3df88e90f460dcc09f81e10b7224ec2a397ec91d30f5c0fd89d10f76240c20288550ff64fc42bd883711621efcb0048d78e721df241bc8b113ba235c4b483df11d221543fd8921139e15544e083f3123a046c41b492182e21604bb3893a923b0f7c0fd816f032e021c57148d791ae240e1c3893a91af240c42888d513ba235c4e089d10f76085c10989d7039226fc67d8cd31395240e47489dc91f302d457148b19162178c2e886f691df1604b9c48e9aaf224ea46bc217042a0f9cb8c48b193a2235c4b4887b07d21dcc4e0816f11621eec49d88e9010e6112474c1fb024a) (ReplayFast.packedGroup 6 0x279e00b8da693cb005ca90473d802e1cf24f1c0171c1516fe00b85be82ff005c0bf41d9802e07624f0c01731a5277e00b94d293bb005ca6849db802e600a4ebc01728e9274600b9370939f005cc2a49b5802e26d24e5c0171559272600b95a4938f005ca8249c3802e565a4e0c0172b4526fe00b956a937b005c9d649bb802e55b24dcc01727f526de00b93e291e3005c47849ab802e4d9a4d4c0172601268e00b93028057005c01545e5802e17924d0c6292b41267e4cf829d2919267e82482a11e45267617582d319dd266615982b51eed264eb458e60931b07fcbbb44a98952123a4c5c57518c926263d286d2930f07ac3d7489d8ab22272162c2010589261618b946682931ed40a4498389d235924c0c3c51bd925fe1ef8c9a92fb0904639497b8f6e334a4bcc0411a6125d6060943690f71ee443d484980ee2122416c5e3105925ce02096e292e359f464f496f8d4633524b5c2013189105603b841492d3075467c496783aa35624b0c1d51b45256e0ea8cb292af07546f0495383aa37724a6c1d51a5525260ea8d70928f075469d494183aa346249fc1d519b924ee0ea8de4927307546e3492d83aa375a490c1d51bd123e60ea8db691eb07546ed48ef802e0b6c09a93f691d71604bec437b86f65d1244ec38d2ead21ee1c98af88d1b07dc34641a183fe0682424d7512fe9211e1c9929e906f0e24c45482d8e1e6142415c7b53011209e1c3975290471ed4bc74821871a5c1a402c7b1104d1f361c993068707083c402419b8706066a3acc68512cd159e0fd98068a930dfcad840998f720262254c4950b2a11d21d3c1152066415c1278e4e870353ec82f4357826a0c0cc54813486ab085c1098145028e264c67d899885c33cbc1528f18858b0c0c20441ab8356507416241ab858a510c1d381ab00460054170889d12c106ae17081aa8653009c00a813285f3049448041ab8356085c10a82c527ce008c00a82f91216152444e42f9a8860b120d5c3a701ba085c10a82c527ce008c00a82e1016e0ca417081ab074e0d540b885a903f2085c10a82c527ce0be410b821306ae268467d89ab028e24da1abc145126d0d5606e8023002a0a6c05b8356835706ac1d380dd0046005417080b7058a0d541ab89af0d0a14b21abc1f9026a02fc10a808d227620821aac2c5042e08549f38329906e269217cc135060602fc3e681dd109a20b4c4a87890f720b8c5028279136d06ae09a8303074e07e405f82c5042e08549f38213035633ec19482f9140628ec0b785ab06ae1f34426835486af085c1098cfb1476051c4a842f9842e084c67d8135060607e405f82c50f7e08549f385e3004e1eeca0f8851109a12a446a936d271e0be43e6816b02de27fc39c858d027a1df49e284fd15f50be609a8699042e084c67d8215058a4f9c09f836b06e60dd438088ad05f2281410b8215058a4f9c1ab4329842e084c0d58cfb026a0c0c1d381f9017e0b1410a93e70b5205c419486990f76507c4288855109a23540ee813f06d60dcc1ba8701115a1ccc502835799a627f2194c13506060ca41aad8950f722952194c217042a0b149f38a03026a2134421956105c226c20d5c13506060e9c0fc80bf042e085416293e7042606ac2d4817106ae280c4f78a550e661ee41c08709312a215419481dd06aa43521abc1710b5204d418181f9017e085c10a82c527ce507c42a81dd06ae27840a2894086af04d41818699283e21349b693bf271e210c3dd85a9017e55849ae8357134212ec47741ab874e0b142b384a90b3a04d40fc83a70606507c426936d271e1eec34c82c50f7e085c10a93e7035629344ff89eb0e1209e445689af0e522b520d5c2c50f7e178c2e887390efa2bec2dd81df035604f22b3c135060607e41628217042a4f9c50189ef14aa05bc3dc8381127d14b63df94a6895304d41818d4e874f085c10a82c527ce0b8425442f9874e24e2170c87b058b008c00a852d053624b42b3889d0ace0b142bd8921125a0b8429681352b4e1d6413c89731406281417c81fb0d3219a43148a828eb317442ef852d05361a4c2b38921125a0b8410a904322360ad43348a03130e5254aab94a48acf14b414d85d10bbe5ed4296813505f2085460542c5826a14b417c82c5125a167c8b542c5924224b42968135042a0b144b982f929790b162b3892d05c214b409a82f9294a2134427936d1086208ca4b82c50eb20aa42c5908c8eb314b409a82f905c2529442788bf125a1d6417042c58ace2484496852d053604d42e885df042a445ca5989f51056446c162869325ee23aa415c92105c214b414d8023042a0054334913b140602dc23f8c2c8acf248449682e10a5a04d410a856711ea14b4170892d124224ec2b3c135130625cc17c872d04f255840b988291092211c4218987109620ac4268567296623e42318c2d12ed23d64ff87b505f209e447a8b8f0582410a49dc171125a0b842968135042a1ed417c81fb19d644e4a434921842a24b429682131276251c490892d0a5a08544a4904322360ad46054949826a14b410a82dd1815251e10b82150776077c1de879b29c524ee49688370a5924b617083dd0a590b862968217042a0b841e483db140e5c644c542e18a5a04d42f185d1042a0b8450382790dee4472170c52d026a0be410a90fd12760dd4296813505f2085c10a83bb02f2)))) (q (q (ReplayFast.packedGroup 6 0x1044106807104450e9633c86d0872f1464b2943218bf60c821c1d88d0256314a1abc00f2a310d5605580b52c990ca615a825719310c86329877305921a4a104c1ff04110c3e26e86e10e6a1df2074c38d01d10bf63de94ee844319e434085e4829b527ca94408b8c1a17e4c2c8435099e5972044c9f7029a14fa00ec5f72cc5003600680890d42088400e89f50da50076110801d042e084c3ce82fd108a022a17ec13505b60d52110c2fd0732088217ec213042e33ec17e826f0c42022400e81ab078a0c3c4958901123e156c599430f83560f14187806112aa252c10087070a9e5d3a187c1ab042e009c00a97a5026606e4a7b42fd86ea088217dc7392e2d0be63eb95d68413051cb28419782e2250a044c213032e02244878908832f08240cb895485cb33ec1cc42098112082213cc5532fa908261ab801d073e08241c691608413084c4878934832f0d5c00e953482472d041cc916081170e5c5e59160804712ec24d401d803a0d5c011800c80531604500401d801a178c00e85d10bb2008c37d86f73196157428884370c6a2afa011c6a10356178c2e8939d1c121bda006c0230052003450f94890046048c045800d0f8204d41818027002a1a2425b82090276282c09681968413165c2da89451432157443d8a0e832f178c10b8f930d9e5734679408b8046022c00641238356085c10a83f707de60d4c6c40ed827a11d2045c4b712ed008e0768905004604d42f180270ba2084c10a80150dee24040998125300a022a076c0292912249a011c9170046246c0d583c531965c0c480855d03ea24ac48f87b92ef20e4c49440238052249c34284e10f7a00742e880230bbe176400a941d0b3a10d421386b92cfe122c05b84750e72441c3bc89b1282d00a600684bb096a245a006c00d01da04d418381ab078a1eecc4a898510aa00a44a240898ba2084c2ec863504dd003600680ed0d6206ac09a8905122e022449783eb07da0d5c48a890b04f220a4c0887290e66118cbdc892281131ac41ab81350d3206ac1e28089121619a473781ff1201022609a86990112214c4638ad30cc21d5a044d57912010036076800d0112245c48a85ad0246065c49787b3026a1a6410488d105ca244c0e4892a85cb085c1098cfb123e2404495827f8aa61c1c1c6973a8413085c10988432b66565418e891319f6247c383892a832f05bc47e8189026a1a6435881ab078a085c104874906ae07ec1948b950f76516c20382f90bd2215442687fb10ee4db40cb94b928e652cc325860525864cfc01c83211f29048e09a82fd04f252cc9b6884d199d0226076800d011207e409a80bf060e048c13f82fb01dd09fe09a86990bc617442ef85d90fd2232c58197e2824707e409a83070d3202341878c8f0fd2232c5818a04811303b409a80bf060e1a640d583c50111022e0928fc68113625c41e95ae801b03b40d583c5001a02240458925130a2872045c0ed001a02240d583c5011626144d3408b81da003404481f9026a0c1c2aa81ab078a023464787e30fee022c5288171032e04944ac408b8046062400a80b703560f1410b8215074902260c486b103560f1409a8023042a005449783e9016e242c1ab944d28b500360768555074204d434c81ab078a00340448307017e4d6420b81710e5a160449b808b2a7902263d981ab078a04d4491890b0e5a160433493cb11c9003607687b30aaa0e8409a86990d6206ac1e2829b06ae07ec0068917124616b406381710e5a1604a43840710e2199c42a884d109621dc9b688ad279a51cca598609011100362aa81ab078a00342c08985142500361d0800c81171ecc0d583c52a11022636c8382801b04d405f87b30d3206ac1e28209312e56bcc4a86630112022c42a884d0ff61fa443b936d024611a49c782e5009609fc40e800d081e59ac47f4417934a15544d742fb80c224da076c0ed05f60d5c493813503560f144a883870b8e12ca076c2fb042e105c07683292286417c1a08fba81db03b40118015136202dc09a8215133e0c0c48540ed826a0b6c076835585fe2642076c21321b206ac076868707d204d450180bf12ba265c4ca81f90b5a1a6c0b788010b3a124449a846306aa5452400ca0312ba07e409a80bf010e20041aa893481db04d450180bf03560f1410b8023042a005405b8a1712ba265c4c781f9011a03b43f087e326da1fdca598279132a0e96c6c816b1e320e9479f4a1784264362501c21321b2242220bc2fb082d26c669a8cb6882f17442f186f7042e0ca4b4342fb83560bec1f68135291225444938a5906ae02fc3da8387082d0beea448927142e26c417d808714350bee09a94891362249c17d8951035617442ef8215258a1a4c1f58a0304f2018473a4a1f896e285a50dc135017e0bec0d583c528c6528c3da87e114b24db41f594b304f2280a50ac5fb2fb5207e2ca817b103d28462fa869280af015cb484a0d8f660e243a994832be52826041865d05291e260768789297e1f8240fc203103d281e06b802a940305c49e6977b2ef927fea4f89fda5ce63d24fdc2b301be00cc59f97cc93f31424ae749f78a7a54a4386833093eb17642e8863a93e73bec93784532541221e44388ba93e3566423f947093df1794464863493db16242ae85b903c255224f5c047021a141c09c46158c2a62ba4f4c389164256d200bc0171b09) (q (ReplayFast.packedGroup 6 0xa8c502951d1206194c0d5829b2112394c229845d088e280c8428df9210e1a4c24193c30c221efc00789ab1b821df2502c2b12d960ffc4fb8e5314070ac4b6582a32112114c2239085210e280623c89fda5ce63921ffc2b1211e2814158c9fd056a0ac41ff8a0293fb0ac41ff82b5140127d623d89fc82ab05540f9499f8a922b421ffc2a307fe27d44cf8a230d9228cc51ad31b03c6538a519c6c90bea1d4435186530356184c2f294b703be538a505d23708b23b0a4cfc2a313ea1a8c1ff865305660ac40d5829b14664fccc76931b2a3a3cb414581e90482288c2fa86c9133e52dc2f2860f0c224d54c5b8a0b06162a6a519c2a305620acc7b78e1908a6111c7b48f6b08f227f2511c2a313ea286e35198c093eb0a8c14d89f5019a286c4fb82b11446121ca624a2385465d6c4fa432b86561792509c25904ae3b224fac3ff0ca60ac4151829b13ea121c5098a23298928c617a8a2f83c650f2515d2331d8a11049144a1393ee27d424382b1298927d61ff865305460a6c4fa8a13144717d43498a1da87a078c50dc02d05e9284e4fa829b04de5baa4fac2b3056227d47b889f78bea61fa4fac2b305620a8c4fa8f6908f23dbc97398f5088a3daa4fac2b30562116470c48b18ece637a1ffc2b1053a22c2151ca1b07fe0a8cb6589f50572398cb96909d008a4c5422e90c11b8243324fac3ff05465b2c50d8e532dda4214022908908ba422c6e0909285470ffc1519555090e5a9450e89f713e926ee0d589ba93eb0ffc15184872aaa2874b6296a485470a8c50d83ff0536240c50989f501ee2aa2151ca23054527de14f89f68547286c1ff829b2d960a8c14f82b914564142151c3ff2d96286c14d90910546410c515cb552cad288e50d83ff0bea28ac14f8a232aaa121c7268a1d0882289c8234a2b943617d41ff8e53144655542438a1d0882421c513c6110c69288e14d80f72c99286e1ff8a1b14460ae4512d0c91cc6117c85b4a2387fe2886502908e943f393422390469207240c14f82b71e2d286e1ff8a1b2aaa121cb528a1d08a2423c14f904e943b421414f904494370ffc4d7c9af140a0adc791845f1c1d2816844845f1ca526be84782b71e4d0ffe4d783ff05620ad4501cecb056628147b943ff85620ffc07b9555053a280a1ffc9af05660ad415883ff1ee63b2c502d24708ba114c927922f008a370492a43ff935e0a7415883ff05362aa4b26826913ea22c64588a039cee121c501911093eb1b1caa9865300f601fc4cf49af935e0ad415889f52aaa2806923925308be3b2a4fac9af056a0a741588a01223526be15882b31ee23dbc15882b308be38624d2c35d2bdd241628a86f887ff2694135829b140a26bc48283ff13e9286622b908a942f11648474905940a0ffc15a89af2aaa3b2c50c890504d60a6caaa8a16920b0a6c03b8904943328144d7955504ea1b3cb5e49af81ee0a6c50283ff135e09d41358a1914265b2c4face532112114c223908513ea421a50cc29b14260ad41598f731d960a6c5098a17a48e114c223922f247227d6022805913e9284e30981ab2aa6194c2fa801900fe0a4c2f292d90e7e0efa507d4892c99282e7b68f6b09323dba4fad65700ee174c4fa8290940b0ffc502904305460a848488f1d090e5bba502c3ff053a0ad4458911b090e444473b84532229280e22996a494034464243911108a25a924ddc9bb078127de2298e4c933f06ac31885f50d9252dc2f243ff87fe267a4fac1ab005608f40be83250f0526be14d8aa8934b26944cfc99f05620a7c15c82b720824204aaa8f1a934f042c01549a5af8a0e34be3499fa0ee0a7415a82b3221e47ccaaa8f5a932f1d3c8b849958bfe1a924c8c991025604b4530499194de0494543487990f246624c7d3ab2c05261e1018179037d25de4d5877892cb1a5c5ca495d868e419a4acc73d11d10a3e192828f005525568788c2f233125460f581e5037d252ec1f8634928b18c411049438146124404182d2926f1e743d486d0926b62442a7989a925f0d1c85c492b86e2183c31a49298e9e4aba493cc4b231924960b182f5295a5932491d5812b06457a48dc5f126724d1c10c45c18566170248ac2b31235170648d85c11229247e2f890309237038c48bc03923c6242a48ac0e300de57ec48549139a6a52b2487c5970a45242e01c8dba92130b043238b48920b63ac14a43a58d3a0e92480c30317810e06ba6838091ff5194043899f20be0a9c88148fda96a0cc2474c65908e915be2b789868aef1cf42bb48e5a0c23efc1a09144919715445bf48ad9c4a509c9bc4845893263220c0c181005520f61a48fc690531ebc3bc8cbc903b40a41a091dc900320041a383391f9520067ed834123651fde0c0817d00551f8e0178b468eaf3b1c22092348e6749f4be846d9a9ae441a35cc14b02311a6e34c830716050ef6b5d83bc8d0f4f4c329848e8d030a2c0c0949905e5192e2fa86388ba3174412b82591e0918de1d68e248c131efc2ce85b88c0b045c3768da889bf563c0a584de8bc7146cae545dfa0564094274900a8bb307ec1c3976e8ba3419c8d5825f1d2d171ec3d86f484c70dd483782632c9d15562ac8964899f07ec1eb88e90acd105e02b843480171aec19440038016000c049440f84261d743b3867b279e17921f5ca09284d088e9a39338841b17542e6863680e3) (ReplayFast.packedGroup 6 0x1b24a7b85bb1a361a146f54d31801a2512695c29f053628dc2438017010e34acb7e88629a570a6c51b8a2b15520a7c3648017091255542dd8d1b8c621b1c364800d03be06cc667868504420fd4a5a83c29a33105479e4cf9891263ea664c1ed06c60bd214fca2b053e332431e4ceb80c22a92659d7a5103a1174b4344d58b16515215ac4d52d2d0a7e00b829b19663ca4675802d14560a7c13482f501a20354a8e93c303da332451b800d16aa0a5c67c82b49a0f123c24a858b2c5532ce00b8ceb053600b4515829f04d20bc417a81ed199228dc5aa96691966003467cc5f9051b0a341cc4cb399d60a6c0168a2b053e09a4178801719922d54b3483ad146e0bd406a951d278607b4b57965b001a0e6465985f705190a7e6648a3719d609ac10d8227053d33ce1d6832f0bb659a2146c28d075a33be51c837299d7332451b92e89497637c5254ce99ca2114c83c4cdd82f20fc2669c00f2785333e31986310f46276c52983f4993f327c1354cc98536331e01694ac9987080c1fa4cbd96e64d3a65ac5f3221243323a1c5f70ec262b239fc3c30e7e1d0a36ac5f731be1bda15ac2b50da932ce8548ba708825e9264fc6132fb91db62fa98d1307e1db43b198ac993703244df4a37aad228da647cd8b265931fe30898f094a70fe43d7935b14a5150e3d581ef0a8531ce1108b2194aa52ea4f9c9f316423b5c2278ef09643115c22e926694bb2974759844f1d6d297622b845d23f126668fe920f08a63ae215ac99908822c844cc844125e20ad47bd4a5b94b6297421d88fe98c74ccc63a429d8536349c631829d054233a2631cd07056633224efc09b13bd2eae32d8baa8e8b1d14b6b4a5b94b60a741598f3698971ef43664c418bf6366c3494c2f8d1619ec51c4b95b1be551a515ca2b172a1b3a60ec7c10d992f0e092972697834cb4a7c4a5d94ba0a741598f3497570ed41494ba18dca4f125caca2b0d0a005c14d83f7291228aa5c7c3c307e92dce3de83f693131e6c4c44b5baf4e318c5a84b479a364ca259fc057086d2be63df87ae945728ac9748af901ed2c86159975e95f7596421a4af995f228ac97496bd29e609bc13a839916420d74117821b0cbe005c14d8afb22526364a6b820307dd2bee14d827504de005c20a87bf15f52c8600b829b16412be614d8a2b15f2005a590c7630eda2bea58ed60906612c0e3848cb495f7086c32f8365005a1eba57cc35507ed290e3b28a4295cf28e43d74ae380a208ea52fc061154528ae5158a5f0f824ffa515c29b2ee25baca21829b2ee228acb754ad5808e4c22569c29b07ed2ab610d854894bf297cbb8829b0d0a510cb754a8385d20dca52fc01705360fdcbb88a1b2da25baa044d35301112976bd0904494b73c84150904694b313d42ef4a5781c60394707829d1c2129563278a538e7e1792388d4bb0e221792528d1cb0682402240ec81d2185293ea4483f6949b0ed41f84a4b8dca149a3a1c7430bc9291e7be8f790882389a2c9d62b0b261252088c1112789290e3b787ae8ceb06ec33a4a41aace58aa51fd21f09ea481251ec615086928ee51d90071c8a11048074a3b9476116421f8e38947738dc2268ffa94731c4c38785e48cb319643d74a3785365da400b499993325d82185cf61056641f214fc29b1ad60c2c14f4a2b853628ac00b4a35974e5e9422c9682946701ec1784a2bada20fda09ec13d18c9289e79d8f25054241324cfc55902560592186c77707ed0c2e00b83c506160c344cf413585b604d41fe829713464cca0aad55f035e06940aa43b3876601fcb1f4a258ec61db43d74a239456288c761843b1d81288e2238453244d28764ed877e9417385c7ae84411ebd280e0f281f101f527f607d81f129ad27de285849085730ae476489f71d890ae615c9237088e491215cc2b913ef111422f8ec293eb47c4758845f23d9106620c8a0b244d0ae62269232856f078ca5742a385463dba158c0770f060a42151c0e301be3b1214fc30d2f31005e4fa829f05460adc158974704de005c15c8e5308a6111c84290870bf2289a00bc0170562398c2298447270e289c85349f5802e0ac4b4042a385460a7c14d8dac853f0a7c15bc0170d9e0adc15882a313ee0ae4729908908a6111c84289f5210d27de3678e63216e114c223909d214e27d623d89fc853f005c15182b705620a7c4fb82b91ca642242298447210a27d484349f78c26398c85b8453270e18d214fc0170562289415c8a20802f0a8c00b82b7053e27dc3648a3493ef0a7c2fa8017056e0a8c14d89f705e25fecc2e982693ef17d450e9638853f0adc24382b1140907060f481e30381005e15b848705620a8c50185f50c2627dc36489f12dde1b2415186a307fa184c0d5822131be52d415b85f505620a7c511801705d2414a511c2b705461a8cb57829b2a0e26024fbc9f714052816a9c8a051caa117c84d4a0588a2114c7304a03856e121c151848125ce63d4b3f40178d4606aca0580170ea205e4a5b49f1835603344f8801694030f741ed8ba093e31a8ca0c94f3296e1d424d7c0770cba4edc4f8847492070f6c1ee8b7287ff1e94c2e877c856f240c1ff82b705625b2c1518f23135e3c7c7078a03088e28047904a0385620ffc15b89031c1e3c8cb65844717363c824d7c2b107fe0adc79184531c1d240e15889ae87ff0ac4b6583ff0bea))) (q (ReplayFast.packedGroup 6 0x569c10380f90f8250143098dc69baf510c6eb839f0c620a7c1cc83fb2b4e081c07b848529ae615c9b781ab1bb636845114ddbb106026cc3e8cfa9baf569c3e08dc69b0307fc40dc3d9103535c608a90571ca2092c81a4d4fa476111c7664a3bab0a28ec1a4841892fb1a8c86d4115822a25f412b82551cd120761d8832e861335c46c0881c814b0c241fd829f014a1a7c0b1820701ee353c36c4c83ad26441a052ccaf01ed026e04d80a500552fbe1d8967a971300b4c6049df82a2277a184d443047e0e74a44829f2b3a03e43e08547190609443108dd705fe0c245fd8b7517de07ec5c44dd7847e0a7c1be839d01f21f0464195729b8f0a7c36786d302c6120c8be4db7b1be5732603cc07183136d63de8d390d0a36be3d2877e98531ee43da8c289b4f11147714da3ab3602aca194da187b20f5c5c34d1b9d8e493422f9240993758842034c0796522e14c0f8c28949b293468d845d088e48d2526cec52482112c91946238a8e5672127c62307ed090e32f8a4d049e090c64e4ad3888e42521bec39106fa301a526c65f1946091468649f187220e3c59449bb843608dc497c65f279d0c2e67d949f1ae905360a68cfa853f0a7c34280f7053e005c2439107053e03dc569830b13e255544978a0329e61844a6b89bb040629324f8c6c90bea4fcc30989f0925f2b4c00b8e8301ee0a7c243892f22c515ce2268e5882ff05fc2b941e783ce02144d440f58156080c9b580f3286603d4b468c9a9b231184743426384c6561a37ad8df0de91cce3998d91250a4964222926c9b235efc221925a9b1763a4c7885e49b0b5c142af4983a29e454c8ad913d22ae260c82b4d71a30a45d421e919295a703dc0558d7115a53606227844322e535c6342829f853e1b3a6b4cfa109d643126b2d2111ab3356422f84532401356675984511d75353e24295a6855b353c72682ad1ca5353e15482bf1ced330e28886f898eb0eb46618c749a77117c72b4d31888a111c7304d2ba4fe34ac945845f1dc134ae22284471e05346e76184431d8d32f600b94fa853f0a7c65e801707022e3c2238453124e4fa447fc01711fd32f614f98eb053603dcb2b93f327ca17e4b688cbd002e346c695845322c6416c15f917e9a57005c7278e95057e3a0a68dc01729b5346632d8292949b0f6c5264ce9857a3d92667c2bf05823d6a664d14d20ae0afc8af4c8da2c6115c7414c4d802e332c6af82c11a1130b66468cfa97330e2458d4b3ba2da3a0c22c916291cf239c59d48ff91fe45fa5c7c0172be92c8682c916d04be3a0a52dd32d1681295e00c93c2949b0f241ee8b98925f114c8b3429f853e0c2e367830b01ed0a7e14f80f7090e18c45018017040e1b6214fc29b149a09a49f9892f002e302c14f80f6949b09ac07b892f002e0f548b38e83149a114c8b14a4d88f630b4c7a844722c928de00b8d2f054a3422515c01729b10b8600b8a2b05c20af4155903e85c3005c17043c38536349c1e14a2b802e558a513c017229a3d0415e9056941719dc33f89ab15cd22a600b88a920b23d0c160916e925f03dc14d80ab2ed123fe00b8c4c903b45e421d91868283005c0a0446d8f7a19fc0ec43c3802e34bcab28cca8617121c00b917c85170dbc145879d0f524bea14fd7f5295905564979020802f0554515829f146e005c14d92e907fa1db2159d38d2cb50a36bf481ed095d0a2e51c836e82ab0a7c00b815508da28ac364829b051620749fe940b31ca078cb8d8a5a851705542368a2b146e23fc515829f002e055436385f5146e003414d828d053628ac51b800d053e055431885f50ca617941e18a2708da09ac14582272bbe2d041858a0b056633a2145c29b145628dc006829f02aa18c42fa86530bca0f0c00b83b3144e11b413582290c7e011cb1d868507ee0fc40d7828b137d289e0aa829f145617d400b829b144e20749f28f3c944f055451b8a2b08da289c47fcf3d04d2089c47f8f3114ae49ea525c1e30b75289e14d8a2b146e003414f81550c6217d432985e507861b241fe86c731be52d4a25428d84d233241468a32903b20743b18a4c903b0ff4387c6c92d6a4fb21e1c3fd0d8e1b242fa98e501b2546c590989e853b3bdc2298ef7088e4972110d8ef1039055651b8a2b05362aa4a9d846d053e003400b92f50ab605541e195df053a1c3c42386310d8e1b243428221296a16eca7b81df199e2e3a423ca0909191c3e68c894487870a6c236829f002e0f0c0f581e507f21c3c24181bf14951c3e236829d053d0f0e3878a3705362aa4515829f0d8e1b240068017144e120c42394b529ee16ec66781df0786292e34283f4944f28dc14d8aa914564bd4a9d855b02aa0a7c36386c9001a005c4238d191496157ca7b8a269a331b1c364859f0b2e333ca5d855e944f333ca5d4847946e0a6c5548a2b1a620a7a387ca3705362aa451592f52a76156c318829f0d8e1b242fa800d0c42005c1e2949114a61c044234155945618c4236829f0d8e1b242fa8a37001a005c14d80051a32289c3299553292223ec5d585e5002200640108a5329761c3c0aa81329a330014236829f146e28ac14d8a270d8e1b242fa800d0ca6554c47d8a090bca004400c84af31be1b949e1863f2c76120c291446d9a3634ac515829f0d9217d400b93ed27ca183c68c846c9a370a6c00b8a37053e28ac69583fd0912) (q (ReplayFast.packedGroup 6 0x4f4ca5b93b6816f0dac00b8903016e05046bf9025070a100a1b5c0b7002e17d431e94e927da4f943e08dc90c1e16f4c7d81e106e22f2c2419100828335c467c8f24816f005c05b81411ea24bb42308ce8828302dc00b8c21120618f4c7587c1028217e496293e50c765ad41da98ed1755050600b8de8816f005c4818c8b0282322c81f8263008a01dc61080b70cea081cc07971f1b6253cc9c08bcb18ea0dac9668dd4a07f322c6bf503795be0fda645c63d0f8240dc2de414184c644146bd8b8f1916050281bc205321a0fda05bc077016d19d6367915922ba457c8aa86b517d22c647438559274e14745ee40b78cea5aac05b5025a04a40d63df87770b6940962fe96391b57120cc7d4d71890e35fa664d8f52049240e56f990d1205289e3b885b49207289c1318017120645b48b48e83229a322e38d815f1635289e6648c8b0d9216d42448a2699930e1466448359b564872249c51d0925158e96e9170874f158c41a425b8962035ca204249a0be3a2c12d9154822b0e9c6b88115049124f69d4893d22a940ceb5a85e4a05328e41b850258f3210c4b4f861906e13be6c3090251df21144769502588be114c9364e5d9cba1134851502394c60e4c552501b94720db27dfd817118133a674a8e4f0582384a667d4271659317e62f8fbf19d2420262fcfbf199e317a361c6c326d259aa80ac01731a92bd60ff8af4a01f0c6c9964b13870e2c4a804d2cb2881401628493289ffb3ff475c5003a6524be429e853f0c365d52800c457087a3ad211aca45046a527c11b815131e13ff667f8bb902c65c3431e921a9ff72c6c3148b189f9f033447d43c182260f026d5cdab21853f2e91083329993005c6644fbf9eb641dc16091f2944f0e145134fbd936a12aa7d0cfa120053e9e1a091b89f4342641a091c49d9f176c7674f9fae3e143ca084f918b2e12527c6d1d7068242d27c3c5a309293df6be1844f25b53deeb0c909e9eef0d7c1d781f29303427c19e91cc8eb726043ad4f7387be2df27b8ce11211d164e2c9848e9edb1d9c3ae8ae69ed706ac0da964a9b5b058c6d68bac9ed31ad47e241a9836606a2796d1931e5a46827b2c5c928013d7e19997b72cf53d76b63831305fe2cda610c3fb1796352a52cd6eb26362aa22efd3dd14b2177a594c7bf0df12c4e1bb8b12964b2c946108b28964b153c2ad8b249ea717ec326875d0d253ca61698f2905b13cfe7db84e91f7925764ae91609e770d2479d416d82da43ea79dc341227d23ae0ff88ea9e6f1a4416982d907d257fa79ac6e30df93cce0958fe49e63415c7d983412279196632a86589e2f0a6c78b4f2d8d6a468a4aec95d1f8d0e161c28b99870e2e62794c28107e53c9e6eb83329e4b643464548eb824a23aa6c5d4231b151e3e3c7948a95cf0fec5734f21a4863e0c0c7901a86fb0df4afe46878ba6172c3434b5dadb60e445ae42679f1a099a78dc5970a513c5e50492c489ab135424a4f0389d24ac277dc5ed2ee93b861e18a2505c13b3e2e686929d0f4bbc8b04e69936a12c2731c9bd05e909e63dc82789c2f28e44eb4e119c220d2419e8fce9c2346fc1a08ff49c173f0c8318341228d132643f84c89b4342b48e98341202920d641a930f2bd10a3e10a828e924f005c493440f8d16103a13cc39304f100962a580248aab1ec42aa4cf183fe33c26bdc0171af52de61ea8b7899e70f546d04675858e19d24cfc2c719e525161c6899e8d3712ec34d409981322512297c7b90a5d26863db89a093cb56b44f24d11802e34420b6c03b02d9302e00b8c0a9c13005cb364dfb802e4cf24e0cdf9138123c66fc88f08633005c18c481d8dd62072340c0d10d0125e600b897887670b241d94099813200326fcd6e1001924be10d892e9bdb156c6fd46c18f661b026f5c1ff2ca133c62a58cf0903317bc40c4d5b87b651fa150c2a11ab52d261608b489bd3549ca124de589fa57824f8c3491fc90a264f8957e82fb05f41444de19f6e416c1a091409ac349bc84c90ed24c610e48904bbf9ac22efa343c5db0d0d05560aa9214977f2a741818bbe8b23123c23a859109292f0e0fb8bc29093212403a82d086df0dbcbfb89a89bbb0b4c6eb829894b313ac52c926a9bb73adc12b907c9baf0b4c1d682d89b8f2f7c1c98b169b770dac1b882171471275ebfb89d696a70e241c38b52995f112c8fb4c29a3fa3ae4220920898131b942a04c0787d20a625ffd077229a095c758428983560a241e04b1fa3d247b421d91ea937336eca61933891bb07ec46e48ed865a135c19748dd8f6a52120cfd4dd033d215e7cf8ff121160d048de467f8f6a58849c546238f621c7a195ce9708ae4602144c28906560efa14fc9a30a8101fe03f82988133026405688ec82c7515c04c40f987125b4a052c67f0f7a26e44d594ba8133510c07c829f0f825c143118dd729120294ace8d85040e51145d78dc72e6a301c3108c29163e07fc5ff809911ba03dc42b8caf02c610225ffcc0916ee5eec5ff4b1f96562c7c5818b049b8f0fec3e082072b3a1e6438a932d0aba35d41098613280a2cb437686330e7a26dc3d74bafa8c24f0a052cdd704ea371c6eb826d014a0a7c5878bb918522ebc0b198c0975f188c14f8dd7014a0e4c0ff8d2922aa10248ae88510fde603c1b88baf028a5c22388c7110f5d375e6eb8ddb04d2604a6edcdd71b8f) (ReplayFast.packedGroup 6 0x5f402395df15be09a40999645020e0e64ac7863483034a1c77e417d82fa01fc02390a90a262b7c1648691001a060413750a9ac7a01fa0bec07f090e120c2fe817ca08b08a4854417d84de011cadd851315be05f24e3c229138d05f609980210b6a0e643cd8227045e05f2803d8f525ce41da15bc5b5056e16da5d4d84b050260b2253c4a707310ec61b083b10f5d034e06984b0893b1c240a2849c974b2c2c5d2903b175135be1fc832c99530a0c4774b9ba00e0d048e4417d82fa587203fd45700fd291e8c798a31d2d263e137839e8fe700cc033472ba0a657ba03fc7f300fe2e6c883407f8fe601fcc4e85f50c6a183c3088ca9144a17842ea82c91962188416683c5053619841ba9891273a291c540872301c62b4c46987b91ade22fcb4e87530e561cbc4c79125087644aa658c5f5313a6382439c873033501fe34887f30c7a17d45aa86350baa1844511910700fe60b43f985f50c6a17543488b550c7a01fc3088a23313a09a41788281309532a613d8cb10876114c6544cb184f658946585041a46248ec2208ecc8fe70dd4867917d0d2206c42a3967f08526244820855d31361c1c3f950418df225ee8208895a08a11442298f04813f027cb4e4109821207123f9d891311a626c0a38531112a222c3f988d12a8225ecb9d8b00a0a74ff482950dbb13e035406c8432a1ab23c4a2f88eea19f43e41cf50c99ffe407422c8e3ca0a7414cc7a85c92d9d43160e6839880ff167c05a8205059e4b8c4e0807ea1831574a924caf81ca038c70d4057835a015a151c2a3195d42d612582411cb142b60c981951e2537163ae8767315917462e890cb1b8a39927bcced901be3de2477c8ef05dd42a617589c6a14f414ca4f50a3a32a3e0c06f8eeca13b38bc1a08e7ea13708142cf952e80ff070c9dc807ea1333f04275917689bf17549bc84de821304e408481c2a12b00d401f8e28815f02bc015508786ba582a83cc33f1e76415283bd4f9265257ba1e3c3c716c941c61b2839881af12b425580d72d6541be29984daa0db14cc9fc5053a7fa63d4478984105dd414622c8e8aa09f07a4826c1e3037906061cc835d045a08bc1f9868f13ce1cfca2f8180a0975e2482f919704be3a2a77cc8ef05e506c677c81b1209611542308ed0a09706c493284571ddd39ce2ad854f14e1091e1238e72a08f166cb554e739e0a091487b424784be091c73950459db2117c93b4a078dda147a357c6af0f5d034e0698a06a08701442585041ad864ab2054c79f0151102e3ce840a9dab61cc92441b188ba113c22d8ed4834f06c40d381f2a07f0d248054d2d802234b2357c92f0d5d40f64d5877ca04754ac37f86eb2ae126a64d4837289b314cc26c4f918d8a2bd22eed57d17d513962ee84e49e074cac97f45dd8bba3c0c9384f438f3a3d0a272d2b724e613949594f438f461ea43884f33838a4ee4b194f1788b24aea129ce652196094c81e4e55a4a2477419e90c29c331e8c3d487ab0e2136d630a85e49ae34924abd90b89a0f1924323911285470a8c07180e51c3132be7a1916701c23a0a50ec7bd1439318e99886709853004cb7d4ad398522b4c72a4c298876114c72b4aef91f6318a26bc10b2cf5097612e827309ad2ba62cb855e89af0e14614418789ae105c21a8019030d2a1e5438ae90b022bba614c25d1ac921262ce8db484bb09ac1c288490f821b1c6e481630d12440400b8cff04b927466579022909321244e887c1263a341c1694b8988a65e9250ec163001a2872424c84904d62e24614811513a221243e086d10c1a2e24a0b855f269e4c7449b8163001a522405180b313463c5c6b88bbf1e66297278bd305258e151400d96949bab00b436849d184d627444248b8918532f2c5d5c7990abd2e666ea86d093a309ac4e8848f0f82058c08a934f127a3c5c54949d18f824c74a4481632c461f049e186d1005a44022b6c5350ad924965d58c28909309ac3e085970b76078c0f081df1f22122c03c8a630aba522408a8163001a2e6449b86d12ab64c749a7837113a26164b4b857522024d4c00b884912494096582837f16ed4006b138a649ffb449c9124c9b8f6a326a7f2c64706513d467278e75054e384a792c43b1dc539c673882dd1cf9375698e96969b8f29ec1ef8aa6947f28fc7f242b582c6003415a89b69b635474b154d71a29e3a04229915498ff192469b41e783da079a4f0c1e313c206fa604c73b07dd015e09781a300ae00aa5c4cb890d9d2c4637886f30bc9298e3e0979094bb2c44531499994ba26625c4c0b7171217e46044b89816e4bf45c4949f0c7d2e2663f8b89179531fe3e0931d0b6a24dc2cb858b18fe4cbcc508b4c98ff02dc604d7eb196d278e63f85e513c6302267cd4511b8d32be1c7839114ed322e9a48c3c98eb17e49f24c219d5e0ce47324baba00232bc75947578eae48aa588c30316212e263cc89370c7e0dc430898bc961f0c0c5e2426184aa098472c490381660122336c5f92b7515e63238c9880a7014c2bc44038cda086205bc4030c7a02dc1318bb9176e18a448144038806058c05b828919fe2e2474044038f82058c20180b70bea4f942de828919fe078c52c8e808807100c13180b717720a24587855b1ff9240e5dc8289161e156c90d46758c563092201c63d0f821b4405b816319fe00b41448e8086d73adc0ad8fda8283)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1574b7c8168864707540168b850d2a2c142ad8393118907565c2802d0f5a1e7c34a896312be07548d98b7b0d421ab45c18b7509761edc3148a7d040e5c7ca0894431b0a162c2a3857b170e2e04396871d0d821c1438487030cc6199c5bb880302a61f3cb3c816b237a236c468884b26da50bc7338323018632228decb850f3e46cc5bd86a1170612ec53e971f0a8e18a458283930e4546ce25b84b5236546e6a298b7a8fff030499387ff0fc146ce5c1816314f946be27f95bea33b010c07b5199afee0db437185e4a31b0b24b1c518ba29e341482b45c78bee171a8c3d1811a0a419a6d7c79f1b5d45e62748d0093db162426689ed0b721e8cbcd46e98f5e0d84374517780720862828d05122e945ce016917c8b4f169c0e25043abde410c11e5147802e156c3ed4df7802e37da852d1471cfe097c82a4df79bee2d827fcccff0cea3a4a7cfc7bf0b3a1a2c81e4a23944611242308ee29aa339748528e609a0f547435695aa981f40ec5f04a23a51a112c78248fb95e235420bfc8fb01ee05fcc07804301565914134813707320dcc3ce8f9e91f703dc05580ad02fe510c09b83f719e62d3c28994c486cb305c3148c1882ff0d940bf80f7015a0ac60b185f52886252a0bfc0f706ca45cc05394cf047e081c07d936529e60e641589443015633cc10380fb01964d94a29816316aa2ebc47d8a23090a1b740558cf324aa029c04381ab08f61214c5d84fb02fe49246838ff922ee303c8338e83096a32628bbc1630a6e04948ac517381ee510c0558f2fa8ae0fda1b2c0f701560d94797826e95f301dca78436584de53cc056917307320d741b283ef049e1cec03b944915f145cec2f875b015a0fda4fbc9f7091d45be3c6973a9b4f45bc22f8da6a2df4a342238f0498273bcc956844d2501303e6098b7b12fe303a8b3d0b9255e0b047c451658f7637aa888c55d1659267e4cf872aa14b112c8524d91a22211246c851278d6e0c6229bc017224d044629b8110932f265c8d65119a2323eda8acc01702c654c2892c0172249455617d88e90ef145462d381c2a28b0834ae650b5a16a54428a0c1e930ee63da89fc5f1271230f289dc79d2e3d181e3039818a2731cec3bdc7bf0ef536a61ae96131b5144ae5698a81159e308419c912988a64732872d0e5233931be637932c993f327c13a47c78cea4572158c1ab1816270c15883250f8d449eb798b82a24b51e460b512188be488a65accb526f944768ff87411fbd30263bc8c090f01446e2e4989282271b8c08951199f86116471751179cca0cf475751138362570431f4fa79f4e4212646cc8d22d13dc622c91c69aa335441274e11a09240e416e905e9acf359c2184801923a58e22b2c8010ac919d6b64970d0ce9350e7088d431ee13d4e3d1879b1ea54446749844b23151b1631486c49cbb397423084491cad443e0eb80e689a30084268829e811354a40444ab7802e2ada51bca371a9940de19e8fb0a06b40d481b4cd5805a3354b264f45844e54724c0c98124613cee016964d07fa1eba6b7cfb51e76416247ecd6f11f92fd600b8bf49b6b19346da4ddb9d0a03847a246f58bf61bd2130c4eb23f5092612482611bb5442e7798f8901be466a884c68900fd441682f916706923eea881d13d229a0cfc7d94a8b8afa2a2a851c2012836039a7a7c2ff1585388e8518e231e9d440612c82651c5143f63448132a1ef0d0c9024a0b87f6282a13ec24d04f92b4e5699724a1e355744f850158f7e5daa731cdf91cc52fbe3cd8bee99e30e4c6784c0d87aa30327b9c7b52029313628d97588caf0f0c62642ed8cae0bb24d3c217134d1b6650186d8826b04d414a4a0b8f7a282a3a1c76b0e850ffe3cf83fe941b0f645064bef8f4a2fba236c46d0d9d20b6416822f13cd306eb738c26982b27c4b2292d0940327c437f92d083cf079c81448dd98362df460a8a010b022372500ca011ee5430e8b38f4b032a46520c9cf5b032a064c78649dd93ba070a7e9cd2d02ee6212790c131025e00aa1e0c33107820cba2e7c5cf1e413d6e7e991ef03223d6a711c0e501c6388a79cd2e1240925b60168a332c992476329896d2921235e01682f12c990aae0ae815f1c79044e198832f02264eea152c2ab054a24722c6c7bf0b1a235a176c2ed11f50af61138798854b0af41528f3885573c8c82482ab211108c6aa582310f52275a4f8c9f12186424c1a28fa493e347d44f890829c331e7470c471ba5461c6c90a50ed84c64f8408a471b8e364ab2861c34706863fe21c6d891071a62325cbd2512dee430a56dcb9709765c3c56d83cb1521346e8768d1a915b22b429142bb89560aec25650ed88b6117476450e7895e12b43548436999f333c71250e188be3a5a856d84b057104ce099839e81af4b9ca4f80d6826704cc856807f0bfa09bc31a861121c12ea68b6916708be3a0a099d0ad0d2204cc1648ba899635d240df4ba984de188465898a7013e62340749890826704cc03f848330461a4424385fd21ce18d416786111752353c6b850e7a15a09ba56ecaeb096a2b72870d19b21bb463c2238e96a15b09a409990a9a5be3ee6b41968708be5e92797d2df0eb500a625f80289ceb38bc7e1844d1f71367e73a8f2f01c2440a50fca1f2091173e85685ce843b08746cf8bea9e9f3a440708f4e82fb408494d84eb255104ce1cf807f0bfa) (ReplayFast.packedGroup 6 0x17944ed843716f61b242dd81e50d8e637c375875a886f17d40b1800d0c621b242dd81e50d8e1ebc146855d29ee577c1ab8af1086e63cc4ac868900ae12325bdc68907e92dde0e2807a910b1454050d853026d015e02188850d9a06b400680a10086015c28781b52992144c27f9397283a53dc3cd879f25fe034cb3f8b5512965a8a5bacbbb132f265c8d34b739e72487a439c7c12b191f5e32f821b07f6577c1ce825c8d9b2d841fd8bcb16c256dc3eb8d8710e61eb43d083fd1946352c22c852104f6121c366487396c256dc1fd8bcb015a197c10d83fd11b6352a3ebc8730f421f5a439cb610f4e1e841fe95df10e618f25b0d5d3161332ec32f4b059ffa47d253ec513026d28be2ab981e8cef17ec33b8dc493c71444c5d494b8bea252a4efd85d0bee1b844db49bb82f2408c1dd496fa1b6559a256c4ab05da12b24b1c271016d243601c82a72c05229e324934119b51f66a2e88a68e1b021c16c428db1f60a3448686310d8e11f424180530c7d0a36c7d890d0fb21b2436385f502c6003404c867908fa1b94386828c8a7b53e4ab39042851b0a3429e495f9e8614f2486cdab1b7a18fa3ecc6c90faf07942de428d8c22014c14689e28fa700b44f247c384c6184c08a46cb8bfe14446e943638a3a53aa120c611041717dc31a415f89fe4f22090c63d27ca097208fc0470a2653aa048d1d90122479422f8eae81233abc8ec91291d5e25bc75791d92252057c86f804b20ea09147e891d906c6475404891e1090a120c7ac91e701c20b0408f40919fa20d8c8ea841102be437c0259075048a0904270803d23b2082cc5d8f5901c201bc0c880910fae1f643e187d302421fca1b1c15f21be41d412291d908f211ec1b142418482452a1b1c4771eb2479c8f080e10be20b04c33424182be437c83a801704820d8c68291cc86c73f440af90df20ea090400b91d91d5e0394025836323aa047c7ac848723ce191c005411f882200f4105806f12161f5c3ec87c30fa6047a1b1c15f21be3abc8ec80e520ea090400b847b1eb211e48f385f126a20494bba42cb8be2005c111897883530b2c829415f9d5e057c4dd91e482bf452c0d48f5902be3aba0d4ceaf121a35f44af91d131ea258c1b18269293e4be4365969305e606a420a82c71a0e2dcc31e496392be474402c8613086e24348a58017236e4cb439582c72e692436757890d23ce121c4b1490da382452c00b90750be224348e6848523b23abc8f086bb0066095c3a7934a921b243475749bb88be47620afc15f12c74734486c45323b1057e0af91e701be41d412b890d12c63f444b7d5df23ba11748ec4963a36e0d1c83a490d8bea005c13493e102c61a24549415f81be41d412b8017006617c4be69775101a202c0c487d50fba218441980930012019c0af91b704d2258c16d83190d625ffa0afd075006605647e8813709c2226c0af890d2399258ea4f91d112bf111c8ec490d8cda144c8ee48ed8c9237ea46fc8df1e0a3b6422a8efc91bf237c22b8f1691bf49dc230927091b736b455448cb9c4a35d4476483da2e220f483348c5a596638a458d2f911b122762fb850d111e2c22448c1c70f5d12860379313298652aa1f6c0b509420fb22d3c9bd30c91286aea84a087db0fb42d3488f8ed21d7cc6f90328e3f1ee438f488b8402039a439c3fb2ba626ec12e486fa07e48c2201c5f10805201665881c49007174c2e594e712ed1fb610d865f0ec2539c3574111822207ca0b6d15f1e8205b48a747e58356277c97247e18072578c8bb47cfabae530c6b6478785c2175c03d471da2d252c48b6470b84ea02da33bc7bd0bee1d7433b86c7116240ca360d3532b3254da333d51d31c914de85a90d88a630c5c25d8322893b04cc0e54429805a5a5418442c5843654720eac3170d8a25aa03dcb05093a2dd403d8b7f028e075429b8a7d070e199c36095410fda1fbc44588510a625c54162842916f61ed42588a2f170d1b0603d88ca8ccf0e1c24e8b7500f62dfc29b8a7d0f0e0b1442887ef0cc7051c2a895408a6f12745ba807b16fe051c0ea816317062e1431487b70a6e2decc81842907261d2a29bd843096a22449d7449d870e01ec5bf8551093a29f40a395410fda222c86d9567170a5de45bd449d83fe01ec5bf8163170612745b0838f06262bd442887ef028e15449c1449d80f62dfc0a381d51a26089c10d8b77204a1544385835b1082224cb8a91b880f72e140ea855b0cc6199c002853702c61f0453e8df706062dd436080d501b212745bb8715185a54a411387af2786414c1dc807b1a2112761c987b902c629f40fe80610ab61272360c16314fa07544b782f516ee086c43945378cc6156c5c1862917061edc0ea85368ccf198c2ad81d50cce2e0c3db86290a6f14dc18b831314fa2d84689821b044e237c5bb466782c629f403087c10aba2df40ea86d30c421ee444e46638cc61b045c3866716fa157438e8a6317051c7625d8b4f14f91b063608b8309762432360c7bf03aa230a333c7b903fe0e4c204885111aa156c0ea88052ce21884c608b828cc7198c1918a7c8cc7156c0b18b830c520e4c7c8432383fa01842ad87b90726633cc6341d58d2a00b45c281d506462e0c0b186a10d4629f45bd8b75160a01840fe93270fca1f843f7888f26da21bc0cd9779277e51cc5bb8b7f043610a43cc952906ea)) (q (ReplayFast.packedGroup 6 0xfcc0c4893093f309ec4b8801707f627e4682839907f634345848bca93f309ec1fd84e92ba627e45a08d82800b09ec6ae80171826381c68b8dfd1a3e25c468284ef110a0012609cd1f19fa381c66c83411aed301e6358bef8d9a218a409c3f903ca07ac0de984a8ff307e499b96b9102624c46b685830f664fbc3fc959e9777184c7df4b878a6650221d3ce7d1dfe3bd41d38ee6853f386414f47278a0a1c9a43cd135252221e495383a725311586384963089e3058c58c44c98ac213220c6c18d09e213ac9584afd831e35323a3d0c9299a432422f874694834edc5048cab14812a465438a910afe2bf2018c4ab1f3a00c472c4b859c1219a43d993ca93df1b8c10b85f713de1bda5c1d3652809169e10a85a6970317bc99c44d18026134250ec0a5143929666d68a5896ff1efc17d4b7d8f824c724f6c55d13d92dee3d38bee830f17540c348eb87c623aa591c23f21d915b62b68ba08a87150c6c54aed9dc24b1252ac5bf1b9127760d589dc9473435c77e4a33878a41e215ac6a10569014e3088052932717ec7b6491da66a1a846db48018aba2d3a329c65305b11b0e66495288ca7247c16745bf8da610ae05286d0873760bc0b1800d0f7a1de437885be85db3644a76429593520e6a091c2950246349c329868b042a38643df875d0f5e29542ae83ff283a1bec01683210dc604dc400891d039a2d0488142958d16295410a8993052a26f409186f10abd0a564c982ed005a0ffc2ce8a550ca6555414a8a090032439cb548123283a247c3308321263e09bc2eb8e4b16ce2dbc53d8b6b08561eec36149938b3a29544c995551412157c09185110919264e09190db07fe1efc3458a551a4e194c10a875d1eda22445a083990a222e2a47dcc2918c90e76888937882470ffc3458653042a048c51c839c8f47369c6094573932615cc6988d3a8ae715cc8504445888a482c2238eba888b111422f8eb4873b0e645a0891f04ea5bac8b041238f7e167452a83ff073a1df448f8f3b0f46157c57683ad11f6073409148fb8ca6555414a8a0914651e8e48f859d0f7e29541ff839d1e761df4a1e81df283a15741f783ad0f4623ec4a747a38efa0eb469387af0d1608544de86ad0dde62cc27d967e873b16743458653042a1e8c3d287350e761d8c4d58293276e58fc57692e700321574219861f045608cc1ce8a0096073e3c03384eb1f152bbe8638fa509d642f21ffcd270eda0ffa576c751276e58fc519c01124190ffe2ce87bf1a4e0ffcc6886132d6a1cec5198aec94ab643452a4aed9a4e524439d96b531a129563298a112c7217f40d84a5382fe0e5248fd381123d28de3a8978a9457620413a49fba5b21794117833092b3173c515807a8327064c7ad8f63031e3f7a48fd55501ed226632982c911322bba486c9a90731200619085fb07320e7cbf7985f10011866c7a826c8a7f150429f86190869237657889a68bb307fc1eb974b0bb11e1e243807e8e973a4c07091968e8f39142288e36895700cc01e8e3c885f1aa425781e3095610bc3a38b4d0b2e16da3a3c6a9049612ac30886ea8e7b18a43a546eba326468422f8e8e8dab41f468291f88b8b0b6460382d284971aa425586110c3a4e44973824b04de2aa2186c1c10912413a125c6a909564e44973824b0c2251a4290424b8d5212ac308861d04dd063627892b680cf019c810418b85823412033c0670dd6402a034ce6710ce2432033d02100d239242fc80670c6a1844223901080d31b5472440679c92019c186900a80cf39247e3873d1e2a037c0178017049640c43588d031f4a095c48f97cd100e203440580fd0faa1f7441988b706320b6c3a3902b06522734bba8003012619c42e286411f5e062c0c6800900d201ac14c829500ce0e846eb809104222bb4abc47479f8e092c818873d1e2a39247d289fb08ee405a39ecfa51c923f1c12b80170496247c0198219101622dc81886b10e7a4ce480b473d8e7a11ec805430d88a64082125cfc7061a08fc724824b04ca3ea4817861327d90c361868f15090e1cf4805430d8d12392418686d58daa40ba186c08702c60c347e39021002e038c549473d8dd6408237ac2db20ed1bae2298e488dab117c81046c9867202421e1c1c50f0d0296186848901490c36052828d0132143c09b859f014902663428689014a0a34241854702c652241e186c701321b24a4480a50d120c34a5a98df0eb50f0e1fe83fb07f209ec43183c307ea01ec36a845319422adc0718ab916062aaa36accf7031e363a21bc017146d05060f481e3037d029631885f50d8e1b24146866102c600342dd94f703be079421b855f014a1bd437586890daa19440a085e50e221b94394873d08f212041708747164630641c988dc8e8f04dc2ef46d5a9ee1b242dd81e103c6079414684370abe1a2431886c702c612bc36a9623013210d4c7446d58d8e1b242dd81e3095e058c00685f503be18c42bb81e103ca0a3421b855f014a1b542fa864f14aa1d1cc748cd324191bae36485bb03ca10dc31894f70d121b1c3648163001a0a342af80a50bea31cc1fa46d58cf21c4221bc6c90b7607943638163001a10dc3d186eb12b21b540b1800d0d9216ec0f284370dd617d43638679013228e4a5a839925a1256633b90148dd753dc3449646886f1b242dd81e529ee18c42fa86c702c600343268a530f5e) (q (ReplayFast.packedGroup 6 0x19a33ac511291d0a2667f867505123aea32fc005166a0a6232bc1fd28f918e6c738e62881f0014207428f851e52a22f5c35b1082224c3f8946b089a50fa155c2ab1029178e0d886390c7d175e002960f01b603c22e3c01720c60afc8d4452b8022008423544ad802212b2265c3e7293902be102859b27b2532405781c4895b0084654446b938e279221ec2071c090be641d82f8886f55e4a078944883f1444c7d44139152175c5bb44118cc20b443b08e9687fb5ebc72243fb8bf6084c37185a10bca1d743b3892e837b612c0de8cf287f3042c2f143538eae0d4c225843d1d810d4e91384571d85096eab38a090959014e350956704b5000e0298ff71f323fb40018feb0c8e38d40058fb480070cdc7f3847b1e1e38d47cc80531fee000cbe68fb4800720343ee80531fee3fb442c8fab1f320b042f880391bde3fac07080031b7e201c43f83371fce0d4c7fa85f908ba3fc42238fe90c224f4c36b83f9001e370403343f986a63fd419b8fe72b82570c2958fef0826132c2bf84771fe50d4e1a98fec84fb22cc408827c8777097429043a38552336a1a9c45f1c69014e71a835308f23fac7f684871e1e17f47da845f08ba111c7fa8ff11fd2014c213800f1f324f0c12b84970b81014e2ae989d00a50cde19b8fec86a73fb47f3833788a638d219ac0472c890bb61a18337068a3e5216ac28121a90b3e0b18bbf13622fd2148c0610fe21fa48879540833f06241c38125033e12ca13dc4b70976319a139c3172949090e2c0872d1566213a10acb290b7507c603f8c4083df07f4c5f954083cb0fa489c41bd85020eec0f487d882331ff444440c982c60a6c0de8fcf16aa005c0648e4f20be117c83140c9853606f47e785cb0ba603340648291042a005c06781ed03c607a436c8dd32dfe01141768d2b1386144c27d82bf02320eb415c41bd87022e3c0de8b8f0702033c0f18baf088e249a0dec45f1af5026613a826f134a093a036c41100de1f22002c00503e207941fe806d16c203ec290406d80da1eb43d086d280db02640b180050f5a1e8465b806d1ba90266002865f043607c40f283fb07fa03ec290839904d5001632b80052baa358a002c099000a09ec22c8ca0813307bcae980050c42197c10d83fd04e609749b5852080db197c10d83fd11b60294b264005800a01b404c81bd1a8207bc67083fd07f257fc6e689711a3e17ac48a8dde837b06f412181ef07fa0fe4aff82cf1b1a334413d89711a1e17cc48a8d8e859f0b3c16c869110250b3e9b5865f04360ff416c87d70a4201fc1354243837a0b3c0f7c08717dd06f650183fd0cbe086c46d87ad0f4210acb26409980da001413d83f907fa353469795ff1aaa0264a4895dd0526357c66586410bde0b0c4b88d090fc20f7c89f409981321b340de81eba2120b620decd4d0132352c66083371a91026604c91090e1a218a04cc29b01320cd4431409987fa0fe4aff8d5504f6218c68482430be61f82036c06d03de09dc002865f04360fe40f281eb07fa218c21b8087037a0b3c03d833505ba236c5f883cb1b2a365c9b580992c9901b60f78277000a09ec1fc86cd12e210dc16782d51aba35346848ccb1abe1f5c2f98973139a01b440687dd295606244e984bb1aad0b56366865f07f207940f583fd05ba2fc416a83cb079a01ec8a88bfc85ab1b341fe8d951b2e4dac3eb964c83df1984002827706a61b3447382d5023609ec32f83f907fa25c420f82dd17e207bc6568cd1074633320f7c3f907fa197c16e8bf10bde00ec3d381ef1a1e0f343e7441f8cc2001413b88e704f634243d38cca86a7198413b800504f607940f582d110c6302c04381bd00f607bc19acafd19d907be32f83f907fa0b7465f8bf111660f2c40389791a1d0016002846b0f5607bc0f283fd10c6021c9b587f9105222643448d3d00fe1a442e38353066a107cc5a8c52883f218c13d841f1a46351c4e680e31bcd0d4e1fe83fb185634f44318087002e09ec1fc83f306a606244a885f30fc211f46e845c790521fe4344869119b2218c043936b002e09ec1fd83fd1a7a30ac03f83531a0a13842e348298ff2218c04383f907fa0b4caff8863010e123a3fcc863010e4dac1fe964d0f5a1e8432f821b0b7e236a3d5c46b0caf33b432b8cd91ac5195e6a483411a1111ae002846b07fa07940f787ab1abe226469786cd199609ec68485f312e200ec32b8219101a1f7449881890fae33046a483f907de0fcc19c807f0ee645823d5c27b000a11ac68485f312e21b34665803b0cae086440588b702360fe41fe87a71a5e57fc6aa87e12b7a4c4a3d3c5f30076086440688612746202c45b87dd100e22cc4e687f9126111ae36687a707f21e841fe89f908d615ec3d587d70ef224441f847d7814a1f5c14647ab8f421b349b587ab0f4e3cec235857b07f20ff4414807f122120a6366936b07fa2c2429043538cbe342c1a98d0c88d727e43668ce513f220a470083f908d520a613d89f912e2005c36683f907fa32d441481b907de0fcc16987492bfe304c6908d15262601bc45d87dd0fc63272609c017180f3414270965290531e9c1fc87ad0f421eac1fe88290ef234740c483f10fc20b4caff8dca93f3005c366827b0cbe0fe41fe8c4d180e27e468e8979100e203445987dd182637fc65f8dcf1a7d304e0f783f903ca0ff444c87731a7e) (ReplayFast.packedGroup 6 0x109c00987bf0d22599c3f08fb882df50745bf816f0b190826a0e859d0f7e1fc4187970b02df1a441f740ff845618e204cca4b1cd101c6bc38d38809b420c018c067004b0d040484023850a510c006941d0b3a1efc01280231ba6109c008801300621e043bc966712ee1cdc39d87e107de50f40f0958f04661712018c2850046507409b8025288600342ce87bf0d2219ec3428c2f024616ec0ef81e30062640400686651ae21d8c41d83ef2f7a26f4038980c80631e8c3df859d0b76078c0f081df0d0a008ca218691155e0a140918025001a30bc23c8427001e507409b8dd300621aac1124031878620ec04c96931929008e0129443001a16743df8425004630bc2da85bb0aba144c0f08031009a53e4042c98f06e101363df859d0b76078c0f081df0d22510c0068c2f0d0a121c23c867b050a507415d804d0efa0fbc0388c9519de581c1928085139e00aa038cae70d5e185cb5489bd064e1cfa026c691288600346178487050a50742ce87a50ec626ac30f822f12b20e7c1c2844480631efc2ce85bb03c616d4289869128861a14243863d0eda048c66a83c2804700941429443001a16743df877912ee1cdc3888611004615740a9854280475074a21800d004a10942ce93db0f7e1de439d8735050a25dcb3387370a9208bc03882890e2218444ed862106ea08fc3c083ef0c061ca41e282fb0e92137c0b785230a8e03fc05182c713520bc418d82090046111c026803084136244c468b33313503fe2ce8781283a1efc3bc873b07de0bec16984911b623cda038d63315e226a2027c0df11c100c614d835108f6028c16385b510f23ef44d482f12bbe210401880ff00e217c410c88071016204445b804f1ada4342038ca1f2072419c03890aa82df1efca21800d050a10942ce93db2cce1de439b873b12ee152411787110c2208fc3c0941d07de0a6c1a88ee31462082423d82c70b6a577c1d3816f1cc90e9e74a8e71074d05be14d8749082205bc01e84ab1c5610e471642098b3a1e04a0e87bf0ef21cec1f787370b8a00845788b7b2f4905be2f88219100e202c40888b7009e19cc3238e6a8047008c104869b00c204942599165109a051c421816f15ad1a6e259884d10a6210c463816f165e2d1434d8a6a82df05bc1d4420984122d645a190d309650826030812515fe1ee41048af280472e94b3a8731161a2c1c53086290d32008a398c061151e1ee439e8a888e23510c2ce96670f7e0a140068977084a1de49ed87370e761524117826e8a9300341cf83850512184c30e8233305e14841f242899c2e0db401087e0804b1524142941d28860e641448dd3026e109c00880250d222abc4ae40258a920a145919443001a50742ce87bf0f021de44bb8803078a1cec1f785c50e6200922a4c7bf2f0e230a144c399084a2d041429443001a50742ce87bf182a0f148b080170a920a244d5881d0e221cc6115826a8e2335cc31e841b0ab648742ae851321b65ea2144c7790fb21a44bb882888a93152465d85208a9330acc46854931211aae35582f28ccb09ec56e44b99e02019a0c6c18d00cd0a16345859d0f7e17fc3bc87810972105414284908acf507409b42858d1616743df85ff0ef21e0425c84150e7650741f782851e6d12e6345859d0bfe1efc3bc873b283a17e4bd996670846510c2dd81e305e604dc2ff85f9097214841378275210e3ee225cc5ff0bf20fb2202cbd917ba325c54e43eda33643848d542eba58a3fe2142c5f92f6617fc211941d026e510cbb8839f12ba5dc4260841b0256019a112d2e70869009697e87250d220b4c142866507da37e43c88567080a00944b58aa0804b1eec2ce87bf04020c5c203885510ee0bac5b48b6d16e21ce4b378b7f004a2d9c2ff81c70e4e2dac06084b9044a1e9a175c31704ee1d2464887290e621de42ff81c722361e9c175839f23322f2c82b915f227e3d022b3c7bb0d220fb45e78a9916ca07e418b840710aa1fec43b831717ae1efc012856717a22f4c39c966f16fe2f342ff8727018212e411287108f231a441f6874905362a8c3c88b19026e01847068e47191638a24b5cb7f0bfe1c9cc1a8182880b1a44169827707da513c202869105a609dca278843109a0fb41c2987912d607ec53d491d8afe45aa202c843109a2fa45b787b903f62d742024005800a24724afc00514a5254600289ee928b0014bc94677800a19da498c005166922460028890911f0014447489d800a2272387c0050e1d249e002895e918b001446247e5800a1f920bfc00502fd1ba600286e8922300147bb48db800a341a464c005193d0ec600283b0917700146da46af800a1aba26cc00509b1069e00281a68adb00142b644d7800a135a0c3c005030d22660028db6912700148044889800a2e82431c0051f9521660028f52908300147af4659800a196241dc00514491c460028710905300145214743800a1d0a409c005167d1ff60028b948edb00143b647f9800a28f220bc005082d185600286148c9b001432647f1800a3762078c00501e11f86002967a8fb30014c564073800a01ca372c0050dc91f5e00298de8f930014b5b47af800a5ad23d6c0052abd1eae00288c88f4f00143d741f3800a07ca3d0c4612efd04460028110899b5524266972a8eaf00140b1800d269a2324588470d9902321c4bf8b9e8db313d403346cd825a)))) (q (q (ReplayFast.packedGroup 6 0x1caa0cac8f502a3256c22b896102a200ec24289530b5a121c23d842d127624e4b17931103b505464b481950a922582081c10311f1043610294028137043402194031ed6068c0d6809b138605440f941cf8066091410c4103839e040c216c9210bfe00ec6e985051259040e08188f50076073c1fcc0450cea24820e7c1cf12c1040e08184e309ce25a4216854507f1040e081842d910621a40e7803b0b5a10b424384851276254c23d962f127110b62258ca68207073c490810312d257544b043f9807624844a483f912a50b0e2fd87670cf618542f2418fa23610d2037c9ed0f3a133201dc06f124200ec4b4818f0a360b0c4a486e32b9a10b44ab42c3831e248401d8969189a24cc19e8940832b115c4ad418f807625a403789210b5216ac0c7893b05860654499843f128224b4680885b10fe130c36b939c832b0b0c4a9806f127e16a40ca8466887f14243708a148587254c03784e9125a13bc47a803b12d2248437095c511f2073e220895a831f01bc20e9434807724fc037803b0b5211f449d818f12a613d4269889a831f01bc0c78957039e115447a41cf88fa063c4ab82c311f224840e7892d0a0201bc370841d0a66585424742c3887e01ba0c7c921039e24b4280893f00de11f449d85ef0dc200ec2fb95e10e921d7c3b487750f5e06ac49985e5031e0b0c3e784a1128e197449c447d9242073c49686e108fa1404ae4447d927e01bc2d4895309ea0644233c4ab0b0910b622c895a839f24fc03784ed0206220c3e588691142217c9d1893b0b52119c49c847d098a254a037c93f12422584aea85ff085a25a44ab8587084e256c26089410026113447a825f11f22e1c496806f12a6120c23b81cf127501be27581910b5201bc2c28939114a11e44078c3d1275161e49085a909c2145c28289531bc624b2260c95b08c2255a216c92112c2130423c85ff2baa24fc23b896912ce254c49d80170322180c2c386350c7a1844309823f11f2253421688650fa21f7c8ed83070001180e4b38017127611dc4a986b10b0f24842ff85a90c0616142c384e109d61d2430fd5e11259180e49085ff113e228c43f88b903b619c449687490d49130649f84c11271073e49c81cf128113363cd84cc83b713ac08141cf8b5a36cc98b88b510da203c3ef8797039e076c3c585f1058230f448587eb267117162c7817b040a06fa2a4d5d51241151636d81052e01137e23f89388957228c42f84aa885b16b42d5842c80df01bc2d685a931fa137a260c967002e130226fc5a90989134e42f81911be113064ad806f08ce219c3f144ab9a022502232c465261a2e0221cc01704ae0862003c5f10d7603940718e1f1c3a191c24c866f116a22f498b880f000e0862208d6f1213d099e13384c105b608ca1d3c07f05b10bae69a85be83ab31141198ac1166207542988c42859f049403341d5988a08cc56081d5187612dc59882cf0645075662282eb03aa310c3e08411074e0f641eb8c47283a2e32208c6a11b850e9e1198ac1040231141c484d330e90dde3148e9283ab08cc56084bb188a0e240ea430f8c42392a175c55b1661032606480fa84674e0411942e1870e0ddc59e428982fe09aa142c3d707aa01ea119cb31188a156c0b18c430c52510c0748c4681e3641c078422b82c605fc31e42258df2019a0e3c7bd1131064e3b981ab0ced03b62f8942b0431008e01182850e4e0014348859d0f7e16d42dd8511038e078437d87d70d9619d42af8491001e1514c7f9694800b1efc2ce81930b76077c01185b50a221a1414286cb0cea124400880050e4e539c0764193b21a008c33a8011001e14440c9855f0d965754142954d288600342ce87bf2236071c393839913561e9c79d8d7519f61fe4252944907861dcc2484193804616743df81930d9616d20c9c0232baa08940c987730ec20a14a21941d0f7e64342888891311e08cc138822a846700b496282752f5a429c73a422badd60baa112c02303261d8414287bf321a14444488193321a08940118285288600b428887731ba661741388ff9070a248a112c023044a51240088674844b1efc01187610a220a14448419380460a14a21800d283a16743df82250246531c3bf8daf0e6e1cec4d58d192cd20a5c00886752baa02dc11582891682317c0c9807a844b0a14a21800d283a16743df822504661dfc33d84870b760b840f081e300f609ac08a902900e2430c549837d275108ce1128023050a510c006941d0b3a1e9442c873b0e7226ac1788c0b2c9a01ec13580b70f8614445d98bb1176a0f2c48e42258046510c006941d0b3a1efc112877f125e19ec243840f16220b843eb86e3026e03e40169102844b008c1429443001a167442c89ab0c260894023804504ea5bac2094225850a510c00689ab0c261c2c33a802280e300b4179964c8047008c27082850f7e167403884270026507409b822518121a143ec87a50e761d8c3f0875a844b008c270859d00e21efc1428427002262eca21800d0d221de44bb87350c2202648aa849082df22dc99d407180e2507401184e1026e0a14a21859d0f7e374c0b7873b2b221df43bc8479024616d42dd98b103be093c1ce8b03097205f4070899100cd082657388fc82df008c2708285084e004ca0e81370b3a1efc0b7820915de08941f780a90fc2337a112c59d283a008c2708137050a) (q (ReplayFast.packedGroup 6 0x29405882bf0702114c5c742bf800e0294040848b026a0a6c5048007026a005c31991070cce637426f895c826b04d42649066836702c40408e5f08a642ca09ac23f016225cc4068861000e04d4682917909921384523842d233d04d604084c9234d02c60528007016213248bf40b189920afa03bc6f90c66379416380770102001c05286312cae0fdc24580b12ade06cc4d7822705d204d429e42bf8102001c3198631047e1ac48bd905b1d0a17c4019840323020afc64c82190c92202c87f88b70ce21d3c2029162857f0294003905b080646040b188ff057e458cb3282eb1bc110160b1966520b617c400686b1101622dc202866b0e92598c6f044058c8217943718de08807001c1dbc08108090ebe0b1800d0d621d24588864108050bae040801d010a2872160c0171a090ad601992ea810313240404187a4d249742238ed88103001c8838631014a02045be97288103001c31980a50c62058c00687c116fa16c417585bf126e556c34e89b70b1652242ce86f901020ad49e184310a66105c0c396230dde0edc1d782d0856b001c3e082eb220d02062478081082e441a003c5ab000e0ad416084c91d210b0615a80070c6618c416093c30862003c2ae8426858313248ca84472311001e21595df0c66029411f86b1090a142c23b8427001e4f0c16080070ada14d44aa80e1088e3d1a2b6c0e501be5cdc7f28f7e8a6b14d407091910af2417a29acf490af23c62003c5050a6a191c2b680071c262d24727456d9c422d2472c400781c6001c70745359c3e3b940718e8885833c24052823f0d620b04282856d0c8e14d472b8b491c3915b62648e888a6b246c70788451cb10b06784823f0d62132429a905d1e8e460c16085f1137114d629a8447232114d632384471e962d2482f442b856a0294215802309921be48d6442b8a22142c95f42b58a6a577c052823f0d6210ac15a847b1e0e3a5c0338e651dd2005c2f8822384465d9215ac42b1c4e0ad474b80e31de510ae288842a856b0294aef82b50a6a15ec0b187c10b76008ca7b82eb2ab6077c7178e8d0aea13ac54385111d2d14d6052863108561f0498e85110992466c2239729231d10ae3e0857b056a62ec3198427001e004421580a50d425a5424896972e86157a15ac57b0c6602943188163001a13ecc5d84270022004c3e0853509220ad42af45358ada22243f885770a6a15ba2d5c0a516f916a61a380668b0f190469b44df8f820bac05284df16fa63d4aef91068b0b248c8c5456186ae08f22a4c0570a8b30a49634505802e33a2280ca630cd9137e531866d099b37a4264cd35098b1f042df447384d218c4052893712a20e641b98cfb03c22ba4a4940b1814a24dc12e86310bee4e6c4a88495091602c43d58d9a816301e49cd893702c600342f286e108e602c4486447387ee0fbc3de9599173110160528494838f029431881c70f5234d4202895120ae44f43ba833d2299101611f8163001a17dc69a89b70d42277c82b915b22ae1b8c89e84053176260c8a7807922f213a4b4b84c910b5101682b85f122b6248c24a8f4122ee577c4068fb3127a1f7447043c7838e1be21d8d85d16aa338c44e405d862e01721b4c311161d0d861e282ef04a20c4cc1942efadd65274290425187ae0f1a10bc021064a0a620cac36106d209aa0a5c5ff0a221bea042c773010a1dac3ba9410810b008c00287750929001600280850ed61b8c10b86f3136e1b42042c0050dc65734bd986fa800b50740a583e918520eb40438775000a4b1c12884730bee02149fe94292c9a2cb40ca81d505de09bc7258bdf0712392c5d98bdf17ba2a7447f8d7b0f6e02fc22c90a285df50740a583e918520eb404293fd08e617dc2e486e30662588c1ae82750471021623985f704a250740a583e91852001496386e306620eb404387750ed61d841e2808506ba0da43f694fd1e7602dc1318405032a41b455f40858bee0fa461492c70dc60cc41d680870eea1dac1e28e4b010a11f417883b10e2a593413693c5032a1012042c5f70f5260f417781ed010911ce002954c84a31314002c14b07d2001412840ed806603b2128c6f30dc650740a583e918520cc4b1187750ed61d8410b848b00f20944b75847316222b9c903860d157d11ce239847109bd094610b86f30dc60cc43b5825106d2089c32c89fa84a31d0c137414b80465074371833318520b1c14d80210eea3c2c1978e252c6a1dac3b0848b1732052c23e86e906d21c4c178826b0a4206549b08251070a462a0a5d41d0dc60ccc61482c70eea122c7858021042e0cbc0a5801b0f521954b4b84a5136a1aa458893fd0bee133400f8abe89bf11d43fc8b552cfd135e3a38a0506925312269c0112d1d13361cf911b2a1513162ff8dd28987452483283411f8900ee01d8560898300ecad944ab807622ba0eec03b03b9128601d88f288fb1dac3b087a688cf09d4838826e88cb35bc51990371f250dbe4d3836e887f1cec26b43f98d0a5baa0cad0991e7e3f020a8c22d1351040e55c8061165500ee490803b02a2040c0ca89e312c1040e1fc8151020624842fb86110c6a505c05286b10076259c49d8953002e119426f43f99282054408186111242505c11f85f70c6a259c00b82eb1a0a1ef427084e90c3d05464ad815111ea255c1fc845912c10fe61fc803a885b14cc2af41db9782) (ReplayFast.packedGroup 6 0x1c3c0de802d0e921b4c388871312261f0443987fd07ee33cc92847138da61ec4387801701f218e41cc87490e261c9c03d83f719e607dc09292512bd6000c80286e08e4f411c389c70f0da61c4400b87490df25aac1e14711802e1d2438886f90b3e0f0ebd683c28e231ec42bd859b104e01ea387c55b0da7132432dc017184a35ac9c09722899313240de4297802e1b4c55540d1a70206f4016839919aa089c0e6871501a20bc43d3865b052d1ba600b9713164d1b860de802d002e307c1eb8305062e2fdc55897b11a262ab460046d79eca082a369c31718091abe00b8c1a847317542e6823919dd1aae1a08e2e8d53338ca0345c7802e171c8b646a5823615ec0c88b768d433dbc844924515ee445234dc003186a0d1c19d906a86c7011c1b146679d16199c8c9869b08c2465a34ec5192b751a6e34d86788c7717e431d469b8cce3a2c2fc9193089618ec8c246798cce45d48c984571d1519de2fb98aa8cd717fc39346678cee466c28a851109c219ac82586668cd719dc8cd85110cd519de8cd867701423eea33bc6790bee19da33cd19720a217fc33bd05f068255348a146738416008c63d466b8856441a333d17520be3eec882834122861b8c042939d1b36341414d89552e6632f21b5c6110a750aae40a82ab06d5100e3ae84028cbb17d4035465998de27fc3cc4655af5a04dc01741758b3605d2320cd730ab6106a31cc6391d7115de2bb98d08c7318e490d932f241e111c904863b8c2201aa31cc45f241d18ce30f8631a42a2574318801b31c608fc30986330c6b17e40354633802e18cc7288d051d6518ce22992048c63187c01786330bf218c2319c61f09c200bc00984270c635a2408b804c8c3f184c1054261a23a1d0413046038c2601aa2f7c45724091106026844108964814aef921c8b83264418b8b5a8b7f06940d781f28b7b0804060878928c516260209094807f00fc01e972080df162403745ad8ba6172c0354187830e2a021f5c5950e8a54bc1f545abaf4e04dc0014587a72a1eba2bcc7af00d515dec52863c8aeb1ee43da8c9288270b640de84128adf4ddc8cd43838706019a2b6c2c70379150ea758ed48a7b006c9e24535a1b65812285c34900cd14061ae899e89bf396c22f90ba899b1efc51344c38bea09d225eca871522160c54544a3af0a12dc60844a1a4f612ecb6e44998f0206f45ba44738bf2616ca1d8634885b298c31e400992f64abc95697ab1f1200e48b396410c5e202c45b97c9252611dc004855b25464aa440687dd1de610b4027818914fa019a216d2af0be2459c7c48ef32216095cbba4009a2ce3e24bd58039255a590440687d50fba3e24779910b0fc600243f943fd8f820a349a743f999fe3a0a0f4c1e913c10ee600b87da852f0ee414b40e1905e1282017cfdb005e3c342168fd507fa019c4f18fdd08ba38ca035c635000a18ea017ce331f2e0fe47f08fb3085a3f5412b802f0be2019c7f184791fb2170424c842b1fad00be7d98257002e0384017842d1faa10e42238915101a202c7ec87dd10fa22dc23c8fe30d764d0c6df866f0ce201ac32181fb07be4e2c25184bc885b114c719442b8c22082a202c76b0fad100e3b387a687fb38cc7f083f988be3f6a105c20b000a505a0e7c5f1039d0f1e37c83c3826e019a1bec63d04c506f60de816327022eb20ded6eb198e5bac3e0839f07f25bac33c802d0da64bec554801719724f9431d8a550e1e18e452c8f3d0c1e0ed40f181ed07720dc42dd939706fa120c0de8b1e876f0edc2d48ebe876f3944b538e28875f44041fe4187830e114c7924377828e07f40308376873700143428c4b30720e6a1d2c0050d9d0dde25b87fe868b136c3cc9352862b1ac411f863d062a018c1bb42eb95ca0c5c63c42c1951a2c0453a8c0315e50afea0e813a809f005c02741c787ee0f0a0d9c00504dd04d6671963281e3267400f40b1826e080c07840a5840233d2045cf1f1e220d047aa4005800a133404580050a01022e26480b1026a06cc5a680050f8216f40f086330c6202940b1800d16fa0e942df85e50a865a54045801909a904d60028633016204d4a9341b3800a298a09aca631ba502c600291a50d62029400291a3047e18c431980b1026a41847a68163001a2d2432085e50dc6239209acdd3090a556c49b8757234a598c47240b1800a37a2040c2d900ef0b4c1f381b91b9d001e1f98dd707ed001600383b705d602c403b8041080604d404080a50c6208fc0b181b306820d1c15f8a1d000a071c89e8017075d0afe03b81b3068e0d0415f8135016218ccb31856508a63a620d9c077057e04d40588633047e0d1437c966309c20b040d94345816201dc0208403057e04d404080a50c6208fc0b18a1d000a06cc00b8d35075e0f1a0d9cfb306723ec203bc403057e04d405886330c62058c00686b1212a0bac1a280171a6a0f1c2708405026a18cc15f82eb068a34d41e384e1002e02c484a84030bde1ac4b318d9b0aca06cc2108c7f10ba22dc338874f08a601da202c58716210d1682b8f9306760d1482a838120b101de09a8e4d00ee394a201c42b057e04d40588633014a08fc1758405080510ae15f8135010202940b183c70df234d450e8005098510162708d05002e3f141a3915e880742047d1833b068a41cc8488381810a598a175c47302690afe4428135826a))) (q (ReplayFast.packedGroup 6 0xa6443890e508c627dc5a7439b84e6514c552427397d20f7c03084bb04e6261442a8bdb0fd2212cb37846917ce2f14a18846325cd07be3148ffb283a177406e85470aae411c87240dd81ba35cc1c384bb00c25e540eb81ee866f0d5c02988dc854b297c58c4299a94a0f7ca6e868c8193032407b42978b9e0714152807a84a31174749423987e250741f7420d8be24aba0d2d0f3226a23dc948416f82de202a0a6c63909e600ba050c34706860cda03bc407283e15d2029c29b002a011c02180a1029a014c16c820d226608e403b81a504a108e602380150086014c050820d029a0a6c0098239047e09a40028ce31e4e129c270918684a332948c34239873e0282106c015008e37a20d2c23f073d01de0508053219e010c16c804700ed014e02980a0829b02840239109002a011c442814d1eca082c6bf414d80860b6462682d301420044a0e83e90ec21dac09b839f0de21bcc1cd85a70fb2119c23e40a1834a053413580430206004c0088dd7065a3c9c11380a0834b053413a826b0c260054105818e829b06940218103002a011c009800f0c7a32e412e8f2731c64cb41064103808e06940a68102841b5704883414d834a17d40a698aa834b011c00a917c831f45843649066829b001413a413583da2a0a079c39f0a1209ba050c5db1bb9014e0239108802b011c02980a12212010c02980150142011c008800f05b2125489981b905a60b640798dd7050204d40d8911304d233ea09ac14d222503ce343849507e60a642c987650ede236a029c0f30142011c021801300a604d465c81031e4d04d609a86cf0d12028209ac053008603dc07980a1008e148409a967f20a60a04b1a897a826b03cc05080430026083479396330bea0a049f088f080a7010c07b80f3002a011c99680530a42436c09a4053802a4cb4023825d29f259fc00a932d008e0974a7c80f300860044c75810300a6164421b41358c7a35cc1c48b8a820717d409040f384ea0014135861331a2028402180150022011c135822704ea184c10585ad1bba02c699694f9225500560508043001e00541cc826b04ea184c002823d020619740588f28802b0e5411c801501e6148200ac18f008e00545e58924802b0284021813505a60a0416c800f25f254740d280150ed61d843fc4015802a004400783f31e421be20d2cbcb008e063c31c85ef1d7d063e11c80a1008604d416980470026003c5e581a525f204548ce85210502547419693c3031e14945518a99152e480c18e86b72369063e0078515031d06965e582390142010c09a82d30026003c0d298e3022a46742908281065a094428a914484a33afc2928a99152e0c7422091b0847304d4023800f072a09744be98e3183904d61ca800f008e04d412e92f931c606965e58047171504d6023800f026a638c11d92f9052e1ccc2e485d50c36185c20185150df904d60798521008e028403f8115026a414c17894e916262e2a09ac0f30a42011c050807f022a02c414082c904a243c409a864b263e2a1209ac63d083103cea2b80a0816302840238043002a00440078f21283a04d40d2865301e650cc05893b3128a080c0dc808100fe23245e582671eba155c31c863d171610ccb7f85330dc104d609a80150022003c79080a1008e010c11c83a700fe594c24a42398142011c021827504d6184c11398d1010104d6a0e80150022003c79080a1008e010c09a865301e650cc9d9894504060f9c040807f199208e446c88930bea24aa11cc0150026003c20696290472366209ac39f002a00440078f21283a106c0508047026a104463d820b070e2e2a208c04711b22b3c208820d06861b24ba09040826b148405080470026414c86d8281265a58a409a897a834b507400a8011001e3c8405080470c4e0e545e585210da6414c0d282810df243c20d2c6270a42011c00a8011001e3c841ca8bcb04ce507420d85570c721b4c86d8533037206940d785672a3a105c370cc7b16e51b4e5c5988f159d159e1ca92f90acd189e02380430da606e431384948da70284023804305b20e9c26146278142011c03f84c3898628aa2b3cbcb118a2e2a14bd8e31161040e2b3827504d6184c02380430cba3e1a050c1bd02060014050919d0dd2188400b813100f607ec08d80f91ad61ee414b8cd503c60d942ad86af2c2e189a14bc1bd020600148ce8d6b0f721ba431083992fca0a5a313ce050dc114260bf820b28863d92081c0a1037a011c13a826f02064e040bf88850a1241dc3994103837a09bc13a8017014204c403d802d002a0e64867822f2c9a189c0de8275219e2adc8a383b9002e0d9408187b92641189e5058c4a8143189c0508137283a1b4c8678a0e8da706f400286af06ca1ba2050c627037a02840bf4627808603dc0de8275000a09acb268227052e086c3108d6b0f725e0437444a98d92485221bc1371a5a12a21b2c3d90e921c4400b870f0da6132439587270aba1be407c87b10e2606240de823f0e5255e4074885106ca189c3f78839086e04ac0b4882108be019cbba81b51f111cae369870f0e0e20aa394c70f09921cac0ff87288e571b4c00b80f9037a1d2437c91f52af203a4428862906ca1fbc095816902fe2ad2394c711002e1b4c38784c90aba1c9c38389e88e4f307c31480e88e27005c03d83f719e607dc09295eb00061b842ae81368e23) (q (ReplayFast.packedGroup 6 0x2c64a0e8b6f01720f5c13c443986162a8c5f580b908722f84bae95e488732fac0d0857b00de15745f296ab0b022dba0d0c59706162a8c71181a116de02d40de84388343165c05c87b906162a8c711808703422c6221cc30b054a3a42185c43901720c2c5ee880108cd0c2e27884e101722d74185941d17d60e7c37c812b005e5b640da80f6861702e4a21830a88831104a5244a3af0a00a202ec05d1b25127e96b8c3706062b6221ec5330a7a570a203c01529d50fe60de83f8873724dcaad888c86ff00141cf4009a17200243334379a55a199c87a827d226d0b1635b82bd802e029214cc1ab20790a162df8356841f10c421985d50a7907de308865c830b183c32e40d19e8a2d02060c5fb13261a4a014cb2700520a6460f4029964e00a406080cd8b361574b5540c1805250746138c1707b200a4a0e8c270f6a07fc052840710a2213c46a88bf018230941c993b50ab245ba060c029283a309c3da80a503fe101c426936d10a2235410289b30afa308c0bd966f182230941c985592e761c8c297878d0e061c146028c9b02a617a40f9820f29662fe40668ab509460c8a014c07b03ee030461389ad005230141bf80d1145e305a068c0d1014a529442a884b12fe1604a439431010e1984231839a805330940608c2700f60e4cbdd8c170aba01bc9948029184503460378c22818303042ae98ca81830304602837907321952060c2850b561c5460b87bf00f607dc05283ef070e100439d84cf10aa1e9c61188770d2a0614b6a846328862ad4b378c11018212dc24f40a5805a0b140528b27057a307c38a84c7050a13443df87a701a21cecb2683ef087a16aa15ecb27053307fc61287070aa612aa052cc25014a593414c81ff057a12fc60f8707095721ec4f484aa897f30941c482bd0c720294b2682990aba12fc32a42bd814a593414c8c250aa6156460f8801182d029661282c5037a0af460f854f037a0b140169381156a0804a7f8701184a0e244f48c27283a0a1405242c587320b12268cc2706ca2c9a162cb27098e30141bf865506fe01ec1628c1f0aba18e42ad8c24858b07ec6128c03184e510c3dc855106fe2ad4b269323268a17ac1628c10898f2c9c25fd41d06ca309a255c07b283a309a254c66705a606f2253c4a92171119e0b18c0f09e11106bbd94308873515c0de427d8c9237ec13e88b4886f082c7b2860f0c1a11f220cc8d509550c2e0b184f116de5eec5f541ad82fe0e7a0d1c269121906066ce809b8302026c2af4181830202d402b4181836a06dc0d1959a813702d404d80ab00ad026e44281b5036e068c0d6804329d610640c0809b03e605fc066830b12bd106602194eb283a02d40da81a308321e0c2538c0d29125ffc5078ba88833010ca7590c4882f28e476c441185a206d4169440d8b96109a201c02b045227921eec13713220a14001418d89ca58f40c643b98e861aa21d3c2990dd10e8e04386a4832f0f8c0cb437785320ee2118c00f04610da62f883a2830307840c04175840a05d219dc5110ce50c160198438856b010415a4299a7024562013c02709a109ce011875880df1574037420f841e229a0fcd0c10a5107be7e98af0833f1b24902419d870e17620ccc5f7111d06060f687e4828f06ac7cf41198a8e3542088ca23030103d66578dda81bb0c447a7404d80ce024419d804c818f3d9c3648f2a817304645f480b9060a2f146b98725037902e60cc811917da031c05c83dd1b4a426c5dc40b98232031c2cf811917d202e431e8147248a07bc6d18aa48173046431e814717d21eec1e280f517be06645f680c70312081458d81ff0aae101c06e8855154a21dc2cf80ab28225aac3cd879f0abe06742be8be702f653d4bdc92ff2d322f6c2318111017250e20cecf83254a06743348efb216506763c78e6e8333051c0cc40f5828e03d40ccc0230cf103d608c8be9018e2c6c5f690470a8e0374552899b01e9051e08c8be9097612d4552945317b5046608c948916e104660cc8bed07be051c5dc818902c62a9497e8369023106660a38bb90312058c552959125fa2f5c1b483cb0231051e0c4801707b6046608c8163154a298c2cb85470aba2c6c0a381bd25fa0da20a3cbe3028e058c675948916e22a941bb898d17b60dd4b3798f317ce53e41d3825d00462fb208ccb7117be058c55281190af6160c2bf949317da2f9c0ef86850a5a008cb6a966f092a0f142318bdb010e12dc2de411997be2dc458d8127023205c45f383c70b16058c342852d004612541e28087033d04665ef8b711636049c3e08163154a07e40cc8be70b16524c2da81df0a8e0a645f686850a5a008c0c18495078a12fc043819d023213da0cccbdf16e22c6c0938163154a07e41398bed0d0a008c2ce87590916021c23181990fea225c26388250f0a2f5c6ad9591177109ce5ef8b711636049c3a483c6818f2fb45b88be904e62c6c063840328ae196a201cb1b07be100c5ed966f074e2f9a201c4b512c90e9ea52885510960f7c0fd81710b02521ca18897f05321984231808717be0e6e2cb849084e72fa45528d730976199a063cb7117da09cc5528be907362f6c25a80c717ce162c1d3938117890e9e1ef945b060a198433494a51772215405688772f9e1242063cbe90d2e12d41398aa507be05c42c0872d170a2ee439280ad178a516c18280c70cc2) (ReplayFast.packedGroup 6 0x754642979706f60c8c40d87cd18b6613433081d1039a0c6c265959318b900de03b8aeb00be51dc01b405fa83a321c03b8aeb04f659bc640872d16a232141c98adf0abe5e5c9cb879f00c2017c093820504020364ab38a490a7655d40f98c5d02d60f34c3a87cd109a05144218c5b075609dc17b4037990a2d441c9807715d608046428d4510aa212c42887ef14522d440478c812f2e01840cd832302d255041488c5b096e199408d8101006e04fc0e88143010e03140118c8701ce01b46c040e78046321c03b8b5100be049c7a2808715d628b4220942f173e15ec1028141037e55d48a08d9f1ea20be2062ce81002212542cf8b5a811f2d4403b8aeb190a59bc13d832280ef515c03b408d870e2d4203bc08d283a023410180ab00ee05ec2ca81c304660b6c892802916a207fc6438f7307e221349b6885510ee214441c8203015605ec2ca81c3078a207c08d823305b62d441f594292b32509c18d8c6713d6118c1c3834b29663f34a5c82a7088e10ec70d408d80ee00a45a881ff04660b6c5cf9443190e3dcc4268843292e31740468a090b16509a046c077046600a45cf9443190e2d440ff8f73109a210ca4b8c5d07ee56e203bc077288632045cf817100520f6c11982db224a2d440ff8a29190e1c347b984410b02023c42a884d290e1fec9b682af27d652cc08e806d028603140ee4077990208cc16d91250052080c055859f00ee31749de89872772046c1e28b5103fe321c7b9884d26da214441c83870f6a08cc642979713d2206c6f5834f0f26075c15482e280ef2d440ff823307925584421884d288601da02fc38f00be2e7c07f8133011a1f9c429977c80bf2bac02f838f062208fc100941d190e1ed4204885110aa1fbc3f48adf0a8e059c0eb80e721ca18f40a380111d75051e575813312ea319c043805f028e14140144147871e0c441008b9f283a321c3da8409109a210c42a884b10a21fbc02f829b173e50746438205010e28b484d859f2cde317463085b7092232041e6854708c605cc2b4944f2b2626340b28105028600dc17c4133871e2bac04687b507be5df442788bf12ea319cb378c810b021cb43aa40ff871e2bac188820101fe1f9c42983d7080103fe575805f0622222c0eb819c811b2bac643808d182e1a44043859d0046125203ec4870bfa120cadd81c4802301f4a44807d0d1201f43428011073e01f400291730989004603e839f000a34a44c48163001a17f424387c1098a286c0ec864d005a120c2da8ad5038e595414980110032109c33a81b309f64b643774075864201d203fc4fb0a66083a03ec07d301601fc03e82070b6e510c1cf817f28ae1444c44407f80fa0e7ca2181f102fd01f603e80ff00fe1a440998cc315bd04ce03e839f0bf60c2c07f878700fe1a4424184792baa00344ca8cc30b6e16d437c96631eca0e640ef81e103c61e743cf84250d724ca41b995f1045a00ac14383f3215903fe07f802300fa1dcca0e839f061617eca1e81df026655349e38b79298904ce42c839f0616003437882c32cfd03fe620807d80fa17f42438023090611e487e849d0d2658e4bfd983f1d9e03fcb1e8427001e004c09181330b5a1e8a099c43525ce59340e3412395be4e5cbdc969b0282157c3ce84dd095e30ca07fc07d004643f424380ff00fa008c87e83f7073e01f42fe802321fa58e434985ad090e08fc679826f05460ae435094f90aba346a07fc20515be144c1f040d3878a10e43be407d873201fc069815301fe051c03e894b026501f60a3812301fe151c0698153073e01f403f83750cc21efca0e868b0b3a0a642c6877d026e0f74117958f0e7610e4001839d12da2d6c2ef84b307a619943628c68828f034c38a807f0eda051c3df87631e7645f20a3c07f0246034c0a983f7040a0fc4aba983f2dfe1db4b3f412380fe0034091897a826753146798c0d040a0b7caba809b0619048e2fa894b03ee338c3df859d013103fe069952903ee06c2069c07d00fe157c81a807d169a157c03f80d315be0f0c1ea8b5681a70e7c03e855f00fe09a41a681f707fe235c184407d8b2e01fc00680ff307e3b3c09981232dfa40d41cc83f107ee12342ae815f02f208149cb812f02625664409879b0f3e034c4c5962b00fa24441de413380fe03fc7678123001a04ccc1f865d19e65312099c597073e08149cb8adf0262026c4ee81ef07321e747998150824701fc07f983f0cba3b3c78d855d024659bcbcf41239e3615742cb81f9003654ca07fc133024603fc3b181330f7e00341cc8c2f0d1650741f780230eda50f40ef824f064e22ecb3f40ff8b321384099941d0b1a405420580a90e6a008c345814709561cd439d864f073e08fc07f843908cd12ae0118599283a30a4c86805703f1119eb26829320b2458c5768d0488732de439d8cf2844b1d2411243e18b4a06fc66e97f887a3392c05c42b3836a0aca1a6c28d12950c2e00281930d510a963908b5284f30b4c46b41fda55e3e2485c89092525049e0938b1903422f7413c8bc906162a8c0fe812b0aaa02e213cc12703422f7458c812b06162a8c0fe82790f6a55e41c3885110720d3418d80b9073e5fc49968be084f3049c1f183d107c22dbc5ea909b176d049e5f581a1283a04dc58c8bdd16de049c1c3839f005d06860d0857b08721efc13c936317c109e61858439054a))))) (q (q (q (ReplayFast.packedGroup 6 0x6ceaea92a30c7606cc77941d992524aa20d6c42d2ba10446088839f035904460ec85190b6e078428385b50f3a1504a7c81ad04d2575408841d9abaa199c2038ed4835b57546fa40098066068c0ee81ad2baa4a8c023851303b2575400481b52cbe129a004d5df0a265754023963b001107660f295df0a2604dc0da81d883cb07940d6c1f10a8e06b4aea82030e3506b6aea8203035a199c00886cf219e629a0f8c1f5040607c20fac2032baa00440d686cf03ea199a101c5f90c0507d6867989083e309d405c41dd834600cc0ee81f503e2070c23086670d9e09bcc36812683e357542a381c3002207c20fac1c32baa4ab20f8c71b04da02e20f7c5e9216d077601981e50a2607740e195d52c7a4abc333800904da15b41bc41dd83ba0796aea92a283bb070c28981370302076600888850011074637f84a68387070c0e881d9072e03dc0ee95df31f603620eed5df056d076648c81b5198a129a0e8c26b0387577c07381c32545071e79483f683870e7c33389eb0c76039c0bf8005001a577c2fc866d0b5a146449382b7126906ce2259280835317e4c6e41a3847e00cc8258c750a6d057e02989a68067057c84b803306860ce49349229238617dc1c04167a93e0eea0afd1f9038600ce019946902ce00cc333815f034635e400891f920a60b249148343212d068e0d4815f24ca199c0d1823f1eea0b6c84b9643101620cc18c80df1da106a601981b3058e48a484b815f050249943338167035235e40d1823f24ce17a416d8ed1060a202c419912700c22d0c1e583cd161650745af41b382ce414c0af41a38346199a0afd09702be48a40d9834323f106ce0af9229212e06cc1a48ffe836700cc0d9815f05b248a40c0803300a6425c19e96452385057e84b81b30066057c24a848f05a657fc6eb91c3068249a46268ffe82bf425c0d9926702ce057c0e389a5238649a40d88341110a3ffa0e3c033058e447c932866704fa43aa0d9c01102bf09d40af80d88347049c12c909682cf3b4492b844b089a498c932808d24d1057ea2b8032827f132433340338066199c0de81a302ce499a019c667037a04fc002964d0cce06f484b803324ce17c4768815f101622dc00b81b3223e35b43a48807116603dc055807b038e11fc92f8cd7274248a41d083f4838f49a404686dc8067199c0198613037a0014c6841b3827e199c0de8005036617d4b1c859d02d506ce09f8a09091e16b4b2b415f860a17c4934830b24cd04fe0198667037a089c1348b4123f100ce33381bd047e00b400b90eb0366425c09f82db2a3a0bd40f181ed01aa057c00880e726f63b4402580330f2a182c9e1925682bf425c33391f9068e3ffc00a815f0672470a09fc667037a06cc09f80052c99070e0739268827f04fc14441b38cce06f40d192670357004413641a38cc2199c93286cf0589066ec2582d5305905ce2da85b70f3a2b82084c01717e5026ea1697388103138409b8d2d2c9a014c04081f50bae167c084408189c204dca0e809f31221ec4b2681731a5a014ca75812b0aaa5fc4615989b26524cb4008809b01021034c24405f82561384290964d0336027cc48801f071a0e0c01780110732068c02f849e83475074b3a805d02560f3c001847d0e2a626c3dc97f0833b53e4b3f419b8256066627082248213507404f812b09c208941aa84e12c9a014c102810907ce127c69694eb2c1e4e5c10a879d01220c74615836f00221244238984882e7014cadf417188ae18e20b5d555108d059e008827482cb18e401784e72431057e08589a7126223ba0a8c1812ff9053e03383491cc9051e00882d88287257448c818e827f039c13541338bb61b7c37196c08133598c6cd8098824316d42db879d2031047600280e7011a09741fe8bba82031bdcc2586df077d03fe38f8d531a89039e2d680e7035617dc035860d1eca066488d98dd002202343df94c10b720e640f0958f00465f4a073c37f07710316130802e8133406c5a0408d818a0c2c002808d001a0ec419d8495091601e42d6809908ea039c3a1852c81330314002808d001a0ec467182410bee02643df86a881cf031400286a8807f00fc7cd40c58676031206cc5210ccd03162fb863d06fe0482047ce3706823a72046c08d02c619da046c0c502c6023c00885f7086e06ac0468495014e027406c94c701ce4f8414a40e78356068a06cc1630d510316a21801c811f1444c47408da8864e6203bc07706763adc03b8639088618ec75a40779d6e3acc21d842b1d6901460288284809317d43098635030e023cc7a92e720a60124163847f0f01012603b808f044e061c82998f525ce020c356826904260314024808d08050316aa894e50929023e0c394f900ee09a4af7808f07d24cb4712871500da338cb19895d003e20a42ef852728ae314a047c2d905a216b40f29604811b2d0431840778c7a01b603680050c261974105807729aa32e42d688c12882053c00d857102c60034199839f051501de00281bd00da1ef49f285f90da20014641406d800a09cc03687bd0da2295417e8487037a441a036c2730d8e1a7c1059667090a0dfc12e405f87d2530201bc08d190a017c42887ef16a201dc575803716b605a202fc7b9006e50345cf403796a201dc5758061283a321c3da8201006e0f64abc838710a2215442687ef0fd2210c331846918fa) (q (ReplayFast.packedGroup 6 0x5c4463190b6832304342bd8191032500d62bd8193006a064604698fa806b00d4086c0011be900d601d857b0002064c03e813f05361ac407381d9021a341485b8e59006a318a086c57b0326039c01c804309c213a494d810d292500ee01d80410cce095c77940418326039c124403b8326092407390b8807301f409f82d90003064c020811d2172064c020811d03ce01f409f829b007608340d19177101a1f7401c81a50322442c00040398082064c08e8039255101060e7807d00823bc40c9807d08ae4a840fec08d255d01060e78217027e199c163803903261ac40fe80411cf6115c897808d226d01060208193027e0a6c358864918fe0ca4277824483fb3bb40fe9130842f073c20e82138326084c85841cf8072073cc7d41fd8c920ca20e7c1a3006604fc1638193011a11ec0d290b9027e0a6c03e86b1041a5d9440588b7039e4aba0d2c00900cd00e601c8241027e00e433382c7042e17cc0fe8305100e202c45988b708fe17cc20e807d027e0e9414d86b1039e4aac4ff81a483fb07f40c982459dd6023477941fd8072199c10b81fd00fa1ac42a382451de238f4004847f083a3b9416585e11cda140c80342458072121422b8032848312140194039842e07f40c9807d027e0a6c35881e7023a00ec01c820d0066068c0048219203e202c45b933908ee404a10bc1fd032601f41d28f9d001210741208217023a091424795ff075a0e7c253424580fa0e94254424183fa3e74004807d216e04fc163847f2092107403e813f074a0a6c3588245215507f603e813f074a0a6c35881fd058e199c242847f0066090485b90ab2092091640c82db1c22527c56942418326090477980e7068e01da120c0330be6064c09f829b00fa1ac4182880b116e073c957808d13e507f60c9811d00fa1ac41208033034611dc0fe42418326047401d90b883b3076492441cfa6720da489640d781ae3b7201dc193023a001401d841d042e01f40f380671de64abc0c384571972527c95190f5048a062c27084ed087a4a6a01dc41d042e01f435881e703261884002811d1de6459c957818708ae527c951825d21ea0dd412281cf169202e4403880b092a170c3228643102222dc89995450ce249243a6803a83df17b40f7422f80fa4d3a10bc07d0735070e1558a5c823b001433381bd0bee01f416c838101ce001404683fd00fa24dc08e8bbb038615920fac0110929079e0fa8f8103ce02347c441e783ce1074bce41f583ce115c71041e79f1204447898f2303ea039c0f341f59f0a07d47c084611c4107d60888f231eea3c4c7c485110bfe55341a08f5683cf0d1c7b041c5815a199a0d0c07d0da1064e03e86ce82ef01f41d24109802213340bb963b0212004c371840f17560cc20bbc1932cfd048e01088fa80fb048cc7d828d00fa120cb3f41238d121a14091801104ea08ba091c011000a02340de81232bbe2572091c005037a01f488340d78f423b6c2248eee80fb035c002807c81af07dc342822e80fb01f4008861880fb07dcc6140698046048c034842500fa00441fb8c41182901a609184250bfa048c0348c7701ae004451540d7802218f406b8e4b31ea11144e8831516b9035e0d084b509762a6a034c1230bfa01f42438479001a4b9c24b867d002205dc8c68a2b01ae14840f384a120ae454c7a0893d00d243ea0bbc01114562c8c29081a102ee12ec4e84177a29a24f46e341238bfa042479a963d002227c424185fd00fa121c23c801107e6509c5158011041e2c8c1c28127042e487a03ec4790bfa004409181770906109c03e810900260f9c7128f03065a5aac2af8a2b0cb105de2418123090e11e400685fd0022411c102817515aa14442dd81bf038a19f4212879f02ee0ecc77c81092fe625740f381f50a41048e24385fd02462b7c1028ad507c1048e241983f1d9e17f40e597fb090e11e4b1e8427001e004c091422f80221f04344939719e60fdc1c289f4842f12f40f284bb1dde3e1406f874a82130044117804d042e1a6c3b986f9045e004410b869b009a1444084877309060c842db96ab03be0fcc9d2939c845f57542fe8ad5045e120c084801125a20904a3682c9031e09d46c4852084830044385422f841e04262fe801102120a3456a808d0099089610b869a8213004408482252baa4b42112c10913d634a44c48163001a51a4aea86ef08da293a084c011009a085c34d81090a2e004410b869b009a107c084421785da00bc1a4833f20d10426008804d0ee61be2067cf8d203902b69c080f702c6005c05681bd005a00a41bb80cf0a12085cc818109096a089431f82ab045b10740884225819e02b400b8163005200b410b9903021212d40de8509011a129c0aa89191be9085e067861102b3081c4fe40cf815a00b40de815904de63d406784af0902085c0568159037a09bcc7a80cf005a12bc23d81b115f2005c0b1802930da35e422c8275037a09bca79817f134a22141278d4282b302b41bb801702c600a401681bd320659fc76f8109090e12d4c3681112e6205640ad921325721b2c0bf421782c60d5210ad2fd037905e614083e702f2526c4dd904c8427023485c420f802215da0fac011105907c610b8f2683cb18a431580b88233397408c90be83bb2d3431c41b3805a199a088c0090066011caea81110a26150a088d5d51bea0e7c0d9811104dd) (ReplayFast.packedGroup 6 0x7fe18b826083cf000403e84b7269e4c745de414585ae151c09382bf037a02e41cf83850f6e0c5c0f3821d283a098409297ed10f600bc0a2827b066e073413841e783fe03a435b881a806b0afc1408127007600e41d186bd00221d4422c8625006a47a41c382d6806b005c01a8479247a0a8c48b81e68747181c09342658072099401d439d83020cda145c78d0cfd00161bf8004820f114c9184005abbe0e742878495073a16b400295df04ba184c0218057016a5ff4b228357020e0a2c11d439da91204da1cdcf690ccd0ad60968002807f162415a803e859f0cf47e44123a9c2421a086c2af059e0172039c0730219036603980d8813301cc091400d801a02620b3c07302cd0206039808080bf01cc02f42b380e60aca1cbc073314d09e60398278871f01cc2a4438d80e60fe2060c00d01810e0e0068402870301cc251437b80e61aba1bcc07307050dde0398ada86e701cc2e0436f80e619020f4c00d03d10da603988d685d701cc175436180e659921aac07306c10bbe03982ee858301cc1604209801a0822038c07300e10b0e00682c2869f01cc33240af801a02ba1a6c0732ce90a7e006829e869700343fb405d80e6017210ec0730439015e0398056867f00344d4433b801a249a194c07319a9037603980dc864701cc1c6409f80e6027a190c0731ce50c760398c28862b01cc52e430d801a2c42184c0731b8d0bf6039900085f301cc5df42f7801a30ba145c00d05150bb60398d7285c701ccb2642d780e6106a16ac00d13cd0b2e0398aae857f01cc29042b980e6314a15bc07315990ac6039989a855f01ccc4642ad80e66242154c00d13950a9e03986a6853300344e4429580e6541a149c00d137d0a460398c76851b00344d140db80e6036a144c07325910a1e0398a6e850b01cc53a427d80e62af2015c00d005509ee0398a9e84e701cc54a427180e62a5a130c07314f5093e0398a64849301cc56c424580e629aa120c00d0bc908ce0398ac4845b01cc53f422b80e62aea10bc0731595084e0398ae4841b01cc536420780e629e20fec0731585073e0398a66838b01cc56441c380e629c20bfc07314d1058e0398a7682b301cc553415780e62a320a1c07314c103ee0398afe81ef01cc56840f380e62c02065c073158d03260398a72801b0034039d56900e502b667984390efd01cea218f2f01ee50443cd820700e64e0407980c9073201cc36e817f110a0d740568464819303ec065807300220324a79980f038a058c5c196491126174c1df865f05a233cc96a802881e703cc03940f781ee050c056848522f9050e03980e7045502ae27c843c814f050c2b1409da106097c911407380e6027430e8158813b02740398275040602b4883409da8ae01cc10394f326ca224ca4f81bd070a0f92039c09d00e61384c07879906e2157c89d409d81ee515c0e2809d090e0ac41388bcb1ab102760569457040e058c13580c9179618f43e34073815601cc13880f7014e027467c970517961e744eb4073822a07140b1807301ee02ac138812728ae258c0ab84870a22489435a922282af3594055c16304d618f2039d45700e6045413582b1040e03245d9407382ae0454103896304e202b45d980f7301e03ec064804300e6032c24384890156120498289a71305055e1358115037a2ecc08a8b17005e08cc0b180370d32081c0e280c91d02198422f81571199053674383d08073394c0a68ec100723b14766808d089e3b1a0a6c0391d9a039c758814d03230d1c001403980723b14a628d1b0d963b3201cc1c31d8a0644a62803905b1070e0c9803b1d8a0644a6280391d960b1474141bb8326049a01cc91f00710646a628ec503223b2c0d2d6ad0071064673b8ec5055a19247668191007617b435a866f117a203cbb295d5000506465098e82829b394c02385f906723a6c76686e30216147415f86fc827f01b40c9411d811a0ff2086c1810a89029603e931c814315349cf408789c23402034c1bb07850106230803a806b00d484580a11ca500d601a8f1d0d96424a01ace53010e010484884830bfa2b5401a4041a112010401d80870cc21ad445482d920b2064c0524041811a424a01ad08d002200d4842811d143100d603e908900d2247c01a80a1211500d60018f1d0082004403e811d210a422422f8069021a00d208eca17021b02344f840a188ba4222020c8e705ae0e8a01dc0350326491401d925300d2531201dc03b0cc2064c764908f22da171c303802906520b64323847b247d00eea508ec8807301f40344035815a45b2000c039006a00040c9807d074a556c49b82490a6e2234309823706ba3b5201cc041006b00ec01c819300fa0e9401a816301ce064408e403b806a00040c9813f053600cc1098d050072039c04680a1029900e601a80011ae100d6000813f00fa0b6401d822d032600e4046813f0066010c01a80010536043445e880f12e642cc2878542821b000409f829b00fa1ac45c0867103b211fc949403b80fa064c0fe8039845a01f44f9822d006600e423f813f05361ac401d8b81117a203c4b990b080774a3c22b8ee4807308b40198035253a115c7764035806a04440c9807d074a00d401981a30072058c01d810d0323278c33383fd038500ee000819301ce35c201ac57b0002064c03e813f05361ac401d80350322039c0ec86d91a0a))) (q (ReplayFast.packedGroup 6 0x20b3c1bd000a414c163828100d905960b38423032605943e0857882cf079c0f0817704ba059c0b2888d293e441a0f3d8bb0d7d07860bb8215000901b603692d083bb06045788294839f0a2cb9d407780ee3ada0b7c5e902de086203bcebf039e3acc0d28ebd00ee3aec35a81bb84ea098c0dd41cf9d7e01dc75d84511d6d072e19591a483671e4c24d41ad85924ff4010418da88e513a02fc05f055d061683f8ffa82e70604963416b80fa1db203bc0e700ed01262fb804880330064118416780fa24da00fc01f0009059603e955a827b0f7c12141218aa6585a08fc2651641044e6108ebe821f0d2c1474101865206f206cd4c5090a1b2c3c040d186fe064a038cf7123bd00360878101053601c403a801101a217ec0468cc30df213842ae86d5033a0032068c0d900e2008403e81130cce0344191411380e2004490a40d980e2008403a801101b25474ab394f90aba0e144e240d980fa01c406c410f80fa004411f837c820301f4620807d129601c403a801102aa129c08f897a80e3040403e8f65021e01c2080c1010bea059a080c07d0202043eb6e84bb056d04060d2812080e30694008865d1ac90086080807d00420a4403881a500ea151c008810f056e48142298ebe821f01f433084bb096e080440d8c788203008403881a500ea004404685a11eca1be42ae810f08622e2a060c09901e612dc63c4099897612d41094071804250740d280750b3a1a44a1e81df00e20e3c09b8af109fe04f2038d43d03c60264008869100fa01344f880c100e2257204cc7bf00220084a0e81a500ea17ec3b987710eba16ec0f0931f0d22089437182c30cf6103c04c81011b760a640b581128213004496841038dc61d7416140c18eee0eb40118a36804300842fe85f50b9a172408480112cfe332457d402182120084060807500fa00440aa811f02ca28ac1c240c18ee61682054c9f1015210fc3be4021804203042fe85f5020601f4767983f021205cc198801b086a59fa0b9c0c10bfa17d40088cc92cfd0306060807502e62b546b84173820601f47678109039658e41e080111992252cb3f4021820604242ce81730e6a1cec1999633004258fc14b941d063905ce93a80c18206042403a807d0dc621642d082c3020214440d980998b4219eca0e876702e601f442c85fb0182082436080988207040c0848075002237d404686e309ae14443488d9882e701d4371850d2b91040e084801102e6040ca7541738d1e01d428a816780ea01f40088a2b16460e140a2916082cb004409081f72f0504860088d64821f00445a08cc92cfe19740c2861306d9042603a80112376129c2b287731209040608481ce80eb01d406bc07d041d01d606b807511bd035e03a80d700220694253407582ce1a4403e85fb0dee338c36f86f9021e035c008859715be16dc5a081df00ea04048f681a51ef9043e06b80110df2165c0b940d78242035c19885d530d601f4008865d021e09b47258bcb017218e41b78e86821f048406b83310baa0044c35865d0b9a0cb403e8a2b0e162b8c11b949b0319035e03e80110986035c00d81210476174c9a9810b1796400c00883fb02ca243c0ee40d78022043c00d801302424d4c0f381ed03f6069424b853f086609ac0d680d683cf006c010801302424d4c328847903ce1a3c14f911283f7042c008801302424d4c0f681a52c76438c24182ab0a461b8c13580b7162a10bc16a41e78022079c05b41ed836200440f681f7124907b60908bcb03cf0044135418d80fa004413a8337070a18e41b7895c8243004409087bf0c1219ec17b81ed03c20fec1b841218242168456f818d0b2e079c0d88011034a141c0aa41e78a3e0cd4291418d95be00440f381ed002206343618c8f168e4ca4a87832709b9063600884db031a07720f6c0110b6a537c2cb81e78b16120c09b8b2d0e424ca40ee41218cba16b40088613030a0dc40f081e700fa338c0f688630c7a07dc044830b213604842cb8483068a2d3409b82a50c7107765a981dc83cf01f43048a10839f01f4c444167802202dc185870a8273014c09c413f9a66057a06ed73107363f0a036c9f121e2005411889a6800b0e7c09f816706020c1c093807d0d9e04fc0b38301060e049c03680dd00fa32e4a038a0113e2001406e813f02ce0c0405c8835148a153c13d416783ce02e40e780dd057e01b41518167011a5b620b3c1cf057e01b40f380dd03f60c240b3863b1499059e06e816706a507eea4482be83cf0bfc09f41cf83260afa09fc0dd039e0afc0f381c503f60e4409f821707b22ffa0fdc1e7038a0afc0e780dd0c5a07ec10b837f07b200ea0fdc06d1091079e18881cf84e60afc3e081e681bb0afca44826106220984138828d038a0e2c17c82170f625034428883f11aa0e7c0e7822b0e1214bc3118547049a0c3c1ad823501b9073e0e2838b042e07ec3d8940d10a20e7c41c81cf024a57ac3e2900f01b90be609f82be851b0bfc130427184c20bfc1164261857e09c40de8261283a0f9c146426196c60c0c130428da9120fca138c0b9057e0e7c17c813f05461ec40c4807d16fa0c541a68385024a57ac017827b002a09c45788357051a157429f42f9857e062417c812d027e0f1a151cbc70606056213dc90104f5045e302811711dd09c600a96be83ff07fc093403584ca00d210ecdb90065) (q (ReplayFast.packedGroup 6 0x1fc2888513255a07bc2b7929321724abc111806680ff0114213801f0002121c2ff972f083a0004088847b090a00dc0be8ccf2d0d007e2fc8099050a007c05a808d0bf2577c00081a9048635c416388f10219007e0118106800302bc23d801f00fe08d4973800080ff030414b401f8d9603041f680b5003e008c23d813501ae094c09b80c1018e121424380b108be037c03f84b881bf03043d140d7816a008c063847b25ce0894041811a803f121401180c1018e11ec24385110aba0a5c09a80d705764b9c125801f2be1035e10780b10d7a097425b81f703d2300c0d340c1818e11ec2428045090e02342fc80d70f0202d4133863b040603044cb819b1a9d031e02280c7058e02d436580df2bbe17e401183f3040643540868114826b0304973809e81bf037c36583ed018e02d4041810c81bf037c137847b0d964b9cc7a87a281bf121c36583ed2bf2174409340c781ae1b2c06340d7815e11ec1338000818f02bc01484872bf20fb2058d2bd00761d3c96040af802e0a6202ad41d02020152054d41d263e01560548136809b035c309820b040616b41218269009a089c11a80b100a307c4169404d802e035c1218269009a0cbc0e08dd72e69013613482430c26082c500804d018e02bc11e805500a102be309820b01ae080c65a8243044e0b6c134823f015e01dc06f9225026a0c6435d814083830cc437f8632828307440aa413580ee20c440483052e7d02be1138b40801f166c10294c910ea11ac0078053015d04a6256958d0f3a1e7caa582f105ea04d40af81c1058e050204bc129012d0786008827503c206f414cc299021345f4084811504a3008c66141098cce0a6408482510dd50a6614c80e70cce055c31d90dc85330a646f4829f8bf2099214cc073011a257214bc6cb07d90a560f2812685231294b069694851f4ae4796400180020e0201ac0010069017e000805e828b00040a2410d80020432146c0010ced02060008080833700040cd428b80020e5a01bc001006d049e000812684f3000413c4285800228aa13dc001058900a60008028830b00040c2427380020e9a138c00106f109b6000836884cf00042394265800262aa130c00105dd097600082c084a700041a7424d8002178a02ec00100b90926000990084870004671409f8002027a11dc00105d908d600082e28463000416b422f80025ffa115c0010595089600082b8842b00041574213800260ca107c00105210826000828483ff000412441fb80022cda0fbc001169507b60008c4883d3000463641e78002315207dc00101f503de00080f681e7000407940cb8002032a0ecc001186d06de0008b90834f00045ce41a5800230c2098c00118ad04be0008c4e8203040409b888501ce14740d84101b0a604c4097851b0a3a060444280112b1a0e643cf839f02020b641f3846b082257fc2494101800206046f4810103d20b8a0d0c6672356116c8d240c1800203020c3d1ab0002098c13a81270cce06940b2c6b502c9042622f845b1d1d01ee45482d9021201ec1f18187107a04dc0548cf2830f00041bd84390ef505de340838282130b64a0e82df181902a600080a9283a168c3df8023181201d401087630d1615742bc896f05c645f2054d82b002204243df85990151045608a8157a302068474b411587da3a5c33384470c76463a076c157059a0b1c000829b073e03b4591826300920452076c001070a0e7c03b874901da00140a282a905e6078c67340ed82ca43ec82b864901d9055e3488001305650740ab82d106aa0e7c33b803482af60ac37984e100020a6c1cf83851646008c8c5412d8002099c033812d02ee0004189831102ad05de00081fe82cf000402e86cd05710486000837282370004c1682b500b903c60788404820f00041bd8365074d015e02b80838106044420e8073110a25ea041c88500e6225405a8a7c80e7059c06b95df00e6020c0bb849481070234aef8083030e06d409b83570aba5702041c88101060266000863c810701cc05a8001011a035c3c08083013e01cc00a834d01325ffc60a409980020abc310811b04d60dd41ce82ad0f62048417282b08107000406b808d0f0201cc16895df0502020c135951d03020e7408382eb1daa000404c84b701e5041e000878103b20ddc0838038810700041688281011a34ccbff806c80e7000400b80d7011a06f415e808300ae0acc039838f04d650740db837b05c60764582822709760bf2041c0d72bbe125489980012bbe123c01681bd002a0b8c0d3810b1df2020c1c141a78002577c24a848f002a02340d382792ffe4b420d3c50f148218441b58d25034e16c43e441e18d2200320c9d17101230cf4048416783263a5c0b381a12301059e74b95df02ce46aa0c9d5d5011a45f20bbd13305b1059674a8165034245fc0c991a32bbe05da0d0c4530ccd05960b291a902ce3a520b2c16501ce46b20c9c45d0ccd05de8d4816788be199a0b2d15f1f8a0d1c832411d8b524332077ca3b110a1cca052c459007501f6123825280031f040528177032616b43e0800100fa08bc0d080050d3e18d426a8a57220d034688b8038817b02f407740a780721174229922a80030344000819302ca0974309820b014d00060bb838500ee059412e8177000a1a8cb578193023a0b6c35893e50bce059c83d8257060a202c419831901ca) (ReplayFast.packedGroup 6 0x14c4006409780de0e1c0068af510a223540e2855b2ce102061eb806f070e003457a88550ff6008404081c518b2065c628966f130a30fa040c02100de04941c3800d15ea21443f7808102d2085a040c06f10f604945e197bb03aa019c0378387001a2bd4086885080df003400782151672080425d80a280c301840c4800d062e0804057872f079a05244288855109a1fbc3f488430cae03ac05e81d303ae02ec1d48387063e025c0b0406783fa01bc119400d801a0084098400d8196080406081fb022206dc03383c507ce041c39783872af2214442687ef10722354421800d03aa04ac050967306b207b40d2857d025e02d4b4c966f013500363a4800d07ce041c1e281fb03ce09fc0f6806f025e02d40c64067822206dc0fd806703ce55e442888d504fe03340f6406783f61d240ea81e70ab21be4040812b00ce015c928411183f61ed4065811100c20a2c9904111819604440db802102621ed40f3868303f504462cf80c1283a04c405a820121362b7c08381fb03ce151c1e681490726214442788d5117e04440ea81cf104633c429786610afa07b40d28491025e5a64237809a822307ec2ae903b03d9028e3148389014504363f78168820f2cbc13e81d90a6230e2081c0e71ca903fe41a805713e101fe3ad935300fd00be31c8057005d03b620880b681b70b6caff40138026037a044c021020d004e00980e70519004e2fc82650b5a090c31d80ed01b617e4008808904420ccc1978e250026109c29184850b46169416c81c700a10226008863b01da036c11080ed01b602246eb98bb090a11ec45640ed853e037c000808d01b617e400882d305b218ec31a8243004203b42bc83b50b0e17141f940ed802216bc2d9944b100a001a06fc021020e0a6206dc20301b618ec2fc8e032bbe57542d6833b0042041c0578b252349036e14f8243015217e431a860f00221a74023839912860cfa054c0112c660e746eb408381060d0c84f84571cc9020e01c8457246102061ec813080e70f6410b405780ae0a64054810680af036c02b807304e9015e0408011010644cc02b849481030a6428995df219e020202bc18100ae04da041c01101060b6206dc39f01320a641318144816700840064081844a020410a4041808200e2051c1b301fd019628590ca80b7018c032800e8057008406c80df07e60fdc1d680b30146246496f839906be0c9401588ef021a036c2db81e302ae068431d805a81bf036405a802125be587c136811481b700040ab40d9873e0e641ae80e704dd035e1cf8099030a4572069c3411d4d03261a08ea2818f067c84f40c588b211847d040ad823a489203fcf7b0a16492a007c2090f76003c0a1807f0192058c15b940d027a02b203fc07f015b0084103407f8412162c007814302c618a403f81c306421c1c41b407f801e050c03782870e9204dc37c9516801f0084103820907b2003c0b182b72be6214446a96710a8e2b7a007c021040e0f64139821504620314064800f050e02b403f857d048a5ce447188432a5a4d740bf831b0399003e01082070b36058c00793570f36241c12281c902fe089c094400f8042081c0b182090f66003c2ae83e7038609144d0870711a2234c45f805e818b08c410a82730042081c102817b2d6209140628287018e058c3d281c90a5605fcaa580b50525031601080c5040d031e2c792ff2d6209140bd8021040e08140b181c902fe089c094947b016a46bc0df40c582c601fc05682450e5e07240bf80c52cde1384b4c80b501350316104824f04e619a4506409b82f608140a981f30b1e1714269960f2c66073406d407f815a091439783d904121ecc0e181630e0e026c064966f041a0adc34b841900fd026e2be809b119d02b684d80af049d01fe383854b2e7501e637986f11381017e39784c10d661d4a024c29d0439008e316829480431efca0e80230b3a6434a1e81e300fe122c24a80790092157401096671812455407684b129f2017c29380d70036570c137405f81061252010d90d00921574011859d00fe12542458079004250f40ef87bf09fa1d840c1805f0c2a359c238830c80bf008cc86808d2cfd0126011859d00fe122c010943d03c6077cc8687bf283a02b4c38805f009202343b0967f0a6614e40c182910f4d0126c388495091601e43bc96671812455439a841505e6292412082250c020124063826b0131017ea0e81370046167403f8495091601e4a1e81e3321a1efc02f966705f645542ef84d90961017ec8680ad0b3a507409b80230042023404280d3018a431402f8298818b04dc06285332cfd034e1ba8a5a818f0a6c1cf823f230d02b62af990c80ff0084348816b03c10086a1e81e303be64342ce80230f7e507403f855d015a008434880c701a61cec9dd93c70efa040c12d40d396f202bc1c6819d035502b6c86859d004612543c0808d01b2008c2ce849500fe14b424580790f7e1dfc474943d03c636bc2588737321a1574a608535283a0b44056407f8b3a1efca0e813701be000c03f8daf0f02530444c80dd042501fe345869101a62de421c807f02661bea06fd41d02420a6206bc5990f7e2dfcb7a85270dca07e2063c5f5049102c605780b100510306057802881631af40b2407f8bf600843568890803f59fc04696de802f484c0dd40018002199c20e8001034611ec2438017003e)))) (q (q (ReplayFast.packedGroup 6 0x244002c043000e004c00c8007001e121c021801307da06f4002804b04c20b4400e81810042612c01a40058086001c009800f07da0e14243801700260fb40de82c7000a00040228117016a121419b85230259003e0218007001e00cc37185ff06c6052c03a84130a2e5532019c0b3015e001c009803305b201ec02394eb023e146424c400f8086001c009800f0033015404d400f8086001c0098061030e06f400281ad05a6375c141800f2a5600640af40618086001c009805580c20e52025c0070002001c009850b00822e5a021c0070026617c13a402d865a58b4197400f80260edc2d4912102a9002e05f80c30125001e003802d001e0404073800b047e392c08f937506920ebc73a400b80be00b400780e70202004400580072fde5764a4e808900e5003e0168007001e010c02a804b037a01f202ac50b107a095c01c404380be003e007802d0022002c16d8007047e09a4021810b009601f400a87d28097042c0a881ea808732d4057803f0a1621bc10c8039100e204487484570096087c5cb835100fe010a007c5d1001e017a019c50b107a047c01d92550d6e049a007c02d0022002c00397ef04de08a40078057027e54ac0ee868100f6269c00a871c805b002c003806900aa01d401680b71a660b44140809b00da158a016c00700d2015403a800b04d608a4113802d102e61ac0338632805b27c42b190f1021604fc00a802d02ed00761c28077013a017a005c01d000a002c003803301ce01f641e8057039500ce00e800b00fa042c0808da9006501f600e8005000e01ce59d8349223100ce123805e803b0074270800b0022001c01980e700e6042c02b840702e601ec646407381ce138413881568067002c003826f134a03bc46c401d80160074080810b0022001c019815100f500ce057823f1a0a001c00e8057014e00ca00ec23f0016001c00e804301ce142c4378b9708ae00e2021c0af011a3414437401d8016001c13789a51475003e2859231014a00e2005c007001e002c003941d04ea015403a954f046a00742b1400b800e002c007c0050136158a005c00704ea015403a826b0c2608fc00586e30bee2c7412081952b12003cb1a813f021e08d40218137015e13842c283431a0a458a007c067001e05c403b400b800e08fc05789f10016158c0858973002a203409d8861010d01562a3808d01fd002e87b9230800f001c1cc80550016001ca9583ad26a6205c02b807500e606240da81b902f2147c272822b05c205b2039c00b000e4d4c40b8057026e165c28f4055800e0e6400580072fe61bfc40b805700e623240d7805480e7175411b80051972053202ac00b000e1bfc2ea856104d5001e003805506ba017c04c8e4a80ab001c0058057016e0cdc0058057016e014ca758075037203b404d8072800f002c02b8007283a06e402a8f45044e09ac1af807d0b7e587c06a842905e101560058007037208fc057805700aa040403e82353172461a03ec10100ae042c0548a07027101560058007035e065402b807504d656241b38055001606e40da941d031202bc02b807500fa587c11a80f9317205b202ac15f12621042003c00b010a015c03a8919066e01540034085801604dc270800b047e02bc02b807512320cdcb22801501f21612030c35d00c1002e00580d90016021404dc05f04c61f0ca0b408580fa002a007c00f042a3edc1a3914e80fb0214371940704e901a613a826300bd00ae019845d1ac1003e04d80771da6057471b400b801e014400580af0056165c034400b82ae002c11f804984ae096404c8f04801701440ab800f12060b1c05a80af001634142708167022e414c024400b815e00fc0288011196a0864403881102ae3b6404f8033045e43bc025839906a2087caa282dd0b86002c89140519be60edc2298154801f0284007801100a201f40ab8099047e09a405782790c6e1c84682405180fa003c00dc157048616b41178099002209e41d68239065e0ccc0288f4500364f0c465855f004205d4794407d91be02bc050800f25be2364051845900fa138483792b48147028c03ec07d1a09028e270906f1ded02860079181002232d476c8305100e204412b809f045e16b412190ef009609e41d68239065e0d4402882db043d027e76c927708be00ca04bc0230475020612b825500ed003e059800f014232d4057803f0432203443080811a01003e050809712ba027c04d8f79001d027e65a803f015e027c10c40a1847e0264131409781660edc2d4895d015a095c90280971ecd02060408494813f3a1476b8e1b101620cc40687dd015e00cc2479385054203d40148e790632375c06d409783162b3c22c8a3f18e2025c911409ba6fe505204bc6ed01550206270848f0ad636e42298ef680e718dc28f406f9e620ce41a38fb080cf0d0c0c8400380060d247d34003859e000a030ce4b00bf017c01080b900c205642ad802301d1018605c805f0a62049a02fc231070a035a02ec0fb01ee03cc0e481fe801b00343dd806f00c20c5c15382890042027c0399579109a213c45f806700ba426c083872f00be4ed43a987930d7637b2033c06100de008404f800d051255e442888d504fe0c5c3dd88eb2f76019c0ea406180de00340408061045a14c45c94061804201bc00680af012e026c5fd89d513b2316484d84bb00c2041a04dc09700de) (q (ReplayFast.packedGroup 5 0x4f5420b40118062040402b801108ae114c9514011801200c408080170006004493b826900ae46041b0802a8013004400b80310202015c0048f0724f2114c783845725450026018823f002e015c08081cb002a002476c8e2703161384adf8416801308fc05780170062015c0808035180e00249384035802e07d2019c457234900c600b80050066039c01840338006001400e8b9b08a6033a00cc005129e039c705401780061074009801700ae040478292bb0013117400440178026000c00880af000a382c00e80190be2005c182880b08f622dc0678ba31b41005e0018013000a5a0c705826f0016005c8134019800a40b200bc013003a001422e80ce8017004466180f10295000e002800b003200cc002800308b2005a019c057020200a64c080d108ae395200cc00b0c42001400c80010052040400380411ca900a60058019002e0014000846110ad00660058011000a051c00c81010326001c13d92548033002c3108147000a1194bb88234801700fc00580190c42040446f4019801600fc014804308aa0062014c0050189002e01f841d00160404004845f08b63bf2007c01105a60ba482287ad0042071a005c03f0c420044057800b005202c406e828f0cce00cc0ad8272801700fc02286210016121423d82c721f219ac2f68621002202bc007834101ba012c01a8019007238b47218e3b19b6138c4439636801f02bc11f8005008e00d47188ea1006600f40b7400b8c42004416990f9015e08fc7849641101622dc40380fd04ee00fc022866b0c4209bc2f6801100160d040278035003238bc01c86b726721b6c0828e3b2bfe0e8410883512bde1124007404f807e0114025c66b0c4209bc226846120ee4032005c00d015e08fc7849641101622dc40687dd0c4209bc10d8005009600d400c8e7f1c2a37ec005862f0c86191417387190e2e0382025c66b008f18841378005089a118483b91ce807f1884023804b007e433c11a403f847e011c01f404b80ae00146f08459213900fe057862100ae012c9cd803f2c82202c45b880d10c217b4008804f058e01541a0806108b2108401a8e2d033235b2030c0051bc229444768fac80ab00fc2f6800500c2116402a4061800a378452888ed2219013e310804f0682015c3a3404f815e015c01f9641101a21842f68005009e010c02ace311d5213d4210404f815e015c01f9641101a1f74310800508b201c46f0808b009e3f22025c0051469011e02b8251008b00140184043800a023a01cc0051c7e0d047524035800a3ab2019c005019238f200ec0051d55006600280d31c81005e002803906920cf4718400f800a38e41a08e9e800f) (ReplayFast.packedGroup 4 0x53e430e800b200e1bd401b93291a4a004400f805c802b00e413a826f007e3ee4a7c8059007a02cc169835d1bae0054197802d0dce009a021c02b08c2006201ac013006900f602b90a904dd005619680430021003e01e80e501c60052006c00f0019007e03c800c8007000c00f404580060462021c2db024501060018e10807f000c2b9403d80065cda01dd053001900e60018a04806b000c858403380060252018c00310d500be0018ad28057000c83140258006416a00ec00320c100660018e4e802f000c73040158006383a008c281001900260018a21029e01942308b96800b000c00284df0012117c71484eb1cbd00260018d68800b000c7ce90af09d642ca001c00300120014040805e800b0054004801100ae005c0018005031e17dc1264017802a004402b8d7e802b002400880132baa061a008c009000a01ba004c009000600440808049002204040048e9704be46ac009918100ae00ca008c0090022039c00a825704b2007200ac01101ce001400c90a504be1aaa008c005129e095cbb640098006017a003c05b00bd000e0018275002609ac30f80050d92009408980c708ae00ba001c00500060024003801301ce2604068875b00ae115c0814007800a350c01d8101000d0026057823f002e00c402b81010012004476c8d0509c2))) (q (ReplayFast.packedGroup 3 0x6c44f5800a8007000c0008057008a004c31f4003800a000c0008009009a09a40da8361066e076a004c00100ae014c13a81b113d61bd401d82c7001900160008057006a09ba001c00100ae007400180250026010a001c00100ae007422786668003000400980050856000a002c005006a0002002c00100260014134802f0c2201ac00480311ae1002605980130012003c017861100d60b1c01d80310081003e009801b05b100265d38b892d0d0016000801300a1000613a8039000a0004137803f001219ac005c47b200d002601f8cb30a020022002c03904ea02cc084803305b20b4c00a88ab0cd609bc01f800f000a) (q (ReplayFast.packedGroup 1 0x264015829503ca008c07d80630031000601080030002015c002801304861b5c00480a90051002607f80831331001600180b305b2000402b826f008a) (ReplayFast.packedGroup 0 0xdf0006000404c8007002d000e00080970002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36913 : (runProg 6 (evenMask 217) (s36913,get4 s36913 0) p36913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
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
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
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
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h36 h58 h68 h76 h82 h88 h90 h96 h100 h102 h104 h112 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s36913 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3464,Z7131,(R u1 Z4 1)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4496,Z7649,(R u32 (R u15 Z766 15) 32)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5346,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R Z2593 u82 82),(R Z6698 u58 58),(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u65 Z238 65),Z3699,(R Z7236 u82 82),(R u65 Z238 65)⟩,⟨Z1051,Z4755,(R (R Z7781 u58 58) u104 104),Z1051⟩,⟨(R u102 Z1960 102),Z5844,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2791 102),(R (R Z6794 u68 68) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3974 u76 76),(R Z7402 u88 88),(R u1 Z408 1)⟩,⟨Z1188,Z4902,Z1188,Z1188⟩,⟨Z2168,(R Z6166 u58 58),Z2168,Z2168⟩,⟨Z3018,(R (R Z6880 u58 58) u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z658 79),Z4168,(R (R Z7530 u58 58) u88 88),(R u79 Z658 79)⟩,⟨(R u32 Z1401 32),Z5083,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2358,Z6454,Z2358,Z2358⟩,⟨Z3228,(R Z7017 u104 104),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3527,(R (R Z7157 u58 58) u104 104),(R u65 Z28 65)⟩,⟨Z939,Z4650,Z7685,Z939⟩,⟨(R Z1737 u38 38),(R Z5406 u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2647,(R (R Z6724 u68 68) u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u102 Z282 102),Z3745,(R (R Z7258 u82 82) u104 104),(R u102 Z282 102)⟩,⟨Z1079,Z4779,(R Z7825 u104 104),Z1079⟩,⟨Z2002,(R (R Z5974 u68 68) u88 88),Z2002,Z2002⟩,⟨(R u127 Z2840 127),(R Z6810 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z463,Z4028,Z7448,Z463⟩,⟨(R u26 Z1242 26),(R Z4940 u76 76),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2184,(R Z6226 u82 82),Z2184,Z2184⟩,⟨(R Z3094 u58 58),(R Z6908 u82 82),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z697,Z4262,(R Z7558 u88 88),Z697⟩,⟨Z1447,Z5177,Z1447,Z1447⟩,⟨(R u112 Z2390 112),(R Z6542 u104 104),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 Z3252 127),(R Z7050 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3578,(R Z7190 u82 82),(R u1 Z45 1)⟩,⟨Z971,Z4690,(R Z7713 u104 104),Z971⟩,⟨(R u36 Z1822 36),Z5489,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2700,(R Z6743 u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u15 Z309 15),Z3826,(R Z7285 u82 82),(R u15 Z309 15)⟩,⟨Z1095,Z4806,(R Z7852 u58 58),Z1095⟩,⟨Z2084,(R (R Z6026 u58 58) u68 68),Z2084,Z2084⟩,⟨Z2881,(R Z6829 u68 68),Z2881,Z2881⟩⟩,⟨⟨(R u15 Z513 15),(R Z4074 u76 76),(R Z7491 u88 88),(R u15 Z513 15)⟩,⟨(R u26 Z1296 26),(R (R Z4989 u76 76) u124 124),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2238 u111 111),Z6338,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3164 127),(R Z6947 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z720,Z4322,(R Z7587 u58 58),Z720⟩,⟨Z1497,Z5216,Z1497,Z1497⟩,⟨(R u49 Z2510 49),(R Z6598 u58 58),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7091 u88 88),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3639,(R (R Z7210 u82 82) u88 88),(R u36 Z159 36)⟩,⟨Z987,(R Z4733 u76 76),(R Z7747 u58 58),Z987⟩,⟨(R u36 Z1838 36),Z5699,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2753,(R (R Z6761 u68 68) u82 82),Z2753,Z2753⟩⟩,⟨⟨Z366,Z3868,Z7332,Z366⟩,⟨Z1141,Z4880,Z1141,Z1141⟩,⟨Z2136,Z6090,Z2136,Z2136⟩,⟨(R u113 Z2946 113),(R Z6854 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z586,Z4126,(R (R Z7511 u58 58) u88 88),Z586⟩,⟨Z1371,Z5057,Z1371,Z1371⟩,⟨Z2295,(R Z6395 u88 88),Z2295,Z2295⟩,⟨Z3210,(R Z6975 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z743 79),Z4422,(R Z7629 u58 58),(R u79 Z743 79)⟩,⟨(R u26 Z1518 26),Z5300,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2537 113),(R Z6643 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3392,Z7115,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3489,Z7135,(R u1 Z8 1)⟩,⟨Z811,Z4512,Z7655,Z811⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5351,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u49 Z2608 49),(R Z6707 u58 58),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z249,Z3715,(R (R Z7241 u82 82) u104 104),Z249⟩,⟨Z1058,Z4762,(R Z7793 u58 58),Z1058⟩,⟨(R u102 Z1970 102),Z5854,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2795 102),(R (R Z6798 u68 68) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u65 Z437 65),Z3982,(R Z7409 u88 88),(R u65 Z437 65)⟩,⟨(R u32 Z1193 32),(R Z4916 u76 76),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2172,(R (R Z6178 u82 82) u88 88),Z2172,Z2172⟩,⟨(R u63 Z3025 63),(R Z6884 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z671,(R Z4184 u124 124),(R Z7535 u88 88),Z671⟩,⟨(R u32 (R u26 Z1407 26) 32),Z5089,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R u112 Z2375 112),(R Z6490 u58 58),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u63 Z3234 63),(R (R Z7021 u58 58) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3538,(R Z7166 u58 58),(R u65 Z32 65)⟩,⟨Z949,Z4661,(R Z7690 u104 104),Z949⟩,⟨Z1765,(R Z5417 u124 124),Z1765,Z1765⟩,⟨(R u36 Z2664 36),(R (R Z6731 u68 68) u82 82),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z287,Z3763,(R (R Z7264 u58 58) u82 82),Z287⟩,⟨Z1083,Z4784,(R (R Z7829 u58 58) u104 104),Z1083⟩,⟨Z2022,(R Z5994 u68 68),Z2022,Z2022⟩,⟨(R u127 Z2849 127),(R Z6814 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u26 Z473 26),Z4040,Z7459,(R u26 Z473 26)⟩,⟨Z1277,(R (R Z4950 u76 76) u124 124),Z1277,Z1277⟩,⟨Z2188,Z6246,Z2188,Z2188⟩,⟨Z3124,(R Z6915 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z705,Z4286,(R Z7564 u88 88),Z705⟩,⟨(R Z1470 u31 31),(R Z5190 u124 124),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6558,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),(R Z7067 u58 58),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3595,(R (R Z7195 u82 82) u104 104),(R (R Z87 u68 68) u82 82)⟩,⟨Z975,Z4699,(R (R Z7717 u58 58) u104 104),Z975⟩,⟨(R u36 Z1826 36),Z5496,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2707 49),(R (R Z6747 u58 58) u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3830,(R Z7290 u82 82),(R u79 Z328 79)⟩,⟨Z1111,(R Z4811 u124 124),Z1111,Z1111⟩,⟨Z2108,Z6042,Z2108,Z2108⟩,⟨Z2896,(R Z6836 u68 68),Z2896,Z2896⟩⟩,⟨⟨(R u15 Z531 15),(R Z4096 u76 76),(R Z7499 u88 88),(R u15 Z531 15)⟩,⟨(R u26 Z1305 26),(R Z5031 u76 76),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u36 Z2244 36),(R Z6350 u88 88),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3177,(R Z6951 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z726 15),Z4344,Z7594,(R u15 Z726 15)⟩,⟨(R u32 Z1502 32),Z5244,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 Z2525 113),Z6610,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3321,Z7097,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z194,Z3665,(R Z7215 u82 82),Z194⟩,⟨Z1005,(R Z4738 u76 76),(R (R Z7753 u58 58) u104 104),Z1005⟩,⟨(R Z1894 u38 38),(R Z5821 u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2768,(R Z6767 u68 68),Z2768,Z2768⟩⟩,⟨⟨Z375,Z3876,(R Z7352 u58 58),Z375⟩,⟨Z1167,Z4884,Z1167,Z1167⟩,⟨Z2141,(R Z6102 u82 82),Z2141,Z2141⟩,⟨(R u113 Z2955 113),(R (R Z6862 u58 58) u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z591,Z4130,(R Z7517 u88 88),Z591⟩,⟨Z1382,Z5066,Z1382,Z1382⟩,⟨Z2321,Z6410,Z2321,Z2321⟩,⟨Z3215,Z6982,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z748 79),Z4444,Z7633,(R u79 Z748 79)⟩,⟨Z1535,(R Z5310 u124 124),Z1535,Z1535⟩,⟨(R u49 Z2542 49),(R (R Z6651 u58 58) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3397,Z7119,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R Z7144 u58 58),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4628,(R Z7670 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5394,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),(R Z6716 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3721,(R Z7246 u82 82),(R Z269 u38 38)⟩,⟨Z1070,Z4767,(R Z7801 u104 104),Z1070⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5868 u124 124),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u102 Z2799 102),(R (R Z6802 u68 68) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z447 65),Z3992,Z7434,(R u65 Z447 65)⟩,⟨(R u32 Z1199 32),(R Z4922 u76 76),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2176,(R Z6194 u82 82),Z2176,Z2176⟩,⟨(R u127 Z3061 127),Z6891,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z689,Z4194,(R (R Z7539 u88 88) u104 104),Z689⟩,⟨(R u32 Z1412 32),Z5099,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u102 Z2379 102),(R Z6507 u104 104),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3239 63),Z7034,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,(R Z7172 u58 58),(R u1 Z37 1)⟩,⟨Z960,(R Z4668 u124 124),(R Z7696 u58 58),Z960⟩,⟨(R Z1812 u100 100),Z5440,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2680,(R Z6735 u68 68),Z2680,Z2680⟩⟩,⟨⟨(R u102 Z291 102),Z3774,(R (R Z7273 u82 82) u104 104),(R u102 Z291 102)⟩,⟨Z1087,Z4793,(R Z7836 u58 58),Z1087⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z6002 u68 68) u104 104),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2859,(R Z6818 u68 68),Z2859,Z2859⟩⟩,⟨⟨Z503,Z4048,(R Z7470 u104 104),Z503⟩,⟨(R Z1285 u90 90),(R Z4959 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2214,Z6298,Z2214,Z2214⟩,⟨(R u63 Z3139 63),Z6934,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z710,Z4302,Z7569,Z710⟩,⟨Z1480,Z5196,Z1480,Z1480⟩,⟨(R u112 Z2493 112),(R Z6567 u58 58),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨(R u63 Z3265 63),(R Z7082 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R Z7200 u82 82),(R u65 Z126 65)⟩,⟨Z979,Z4706,(R Z7726 u58 58),Z979⟩,⟨(R u36 Z1830 36),(R Z5501 u124 124),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2732 113),(R (R Z6752 u68 68) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3858,(R Z7300 u104 104),(R u79 Z340 79)⟩,⟨(R (R Z1124 u82 82) u88 88),Z4835,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2113,Z6058,Z2113,Z2113⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6841 u68 68) u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4110 u76 76),(R Z7503 u88 88),(R u79 Z556 79)⟩,⟨Z1341,(R Z5039 u76 76),Z1341,Z1341⟩,⟨(R u36 Z2251 36),(R Z6362 u88 88),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R Z3198 u58 58),(R Z6956 u88 88),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u15 Z731 15),Z4358,(R Z7604 u58 58),(R u15 Z731 15)⟩,⟨(R u26 Z1507 26),Z5252,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2529 113),(R Z6626 u58 58),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3328,(R Z7106 u58 58),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3682,(R Z7224 u82 82),(R u1 Z213 1)⟩,⟨(R (R Z1020 u68 68) u82 82),(R Z4745 u76 76),(R Z7762 u58 58),(R (R Z1020 u68 68) u82 82)⟩,⟨(R u102 Z1900 102),Z5829,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2777 u38 38),(R Z6777 u68 68),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z379,Z3881,(R Z7378 u104 104),Z379⟩,⟨(R Z1177 u88 88),Z4889,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2149,Z6122,Z2149,Z2149⟩,⟨Z2997,(R (R Z6867 u68 68) u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z622 15),Z4140,(R (R Z7521 u58 58) u88 88),(R u15 Z622 15)⟩,⟨Z1392,(R Z5071 u124 124),Z1392,Z1392⟩,⟨(R Z2342 u111 111),(R Z6423 u104 104),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3220,Z6989,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z754 79),Z4466,Z7640,(R u79 Z754 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5315,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2548 49),(R Z6671 u58 58),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3437,Z7123,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,(R Z7153 u104 104),(R u65 Z24 65)⟩,⟨Z887,(R Z4642 u124 124),(R Z7677 u58 58),Z887⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5401 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6720 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3735,(R Z7252 u82 82),(R Z273 u38 38)⟩,⟨Z1075,Z4772,(R Z7821 u104 104),Z1075⟩,⟨Z1978,(R Z5958 u68 68),Z1978,Z1978⟩,⟨(R u63 Z2815 63),(R Z6806 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z455,Z4020,Z7441,Z455⟩,⟨Z1205,(R Z4934 u76 76),Z1205,Z1205⟩,⟨Z2180,(R (R Z6207 u82 82) u104 104),Z2180,Z2180⟩,⟨Z3088,(R (R Z6903 u82 82) u88 88),Z3088,Z3088⟩⟩,⟨⟨Z693,Z4230,(R (R Z7550 u88 88) u104 104),Z693⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),Z5137,(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R u112 Z2386 112),Z6534,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7042 u82 82),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,(R (R Z7181 u82 82) u104 104),(R u1 Z41 1)⟩,⟨Z966,Z4676,Z7703,Z966⟩,⟨Z1817,(R Z5452 u124 124),Z1817,Z1817⟩,⟨(R Z2696 u100 100),(R Z6739 u68 68),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z300,Z3814,(R (R (R Z7277 u58 58) u82 82) u104 104),Z300⟩,⟨Z1091,Z4798,Z7846,Z1091⟩,⟨Z2040,(R Z6015 u68 68),Z2040,Z2040⟩,⟨Z2874,(R Z6824 u68 68),Z2874,Z2874⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4060 u76 76),Z7481,(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1290 26),(R (R Z4964 u76 76) u124 124),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2223,(R Z6322 u104 104),Z2223,Z2223⟩,⟨(R u127 Z3153 127),(R Z6939 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z716,(R Z4308 u124 124),Z7578,Z716⟩,⟨Z1491,(R Z5206 u124 124),Z1491,Z1491⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6583,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7086 u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R (R Z7204 u82 82) u88 88),(R u65 Z130 65)⟩,⟨Z983,Z4726,Z7736,Z983⟩,⟨(R u36 Z1834 36),(R Z5508 u124 124),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2743 113),(R (R (R Z6757 u68 68) u82 82) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3862,(R (R Z7313 u88 88) u104 104),(R u79 Z346 79)⟩,⟨(R (R Z1128 u82 82) u88 88),Z4846,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2130,Z6070,Z2130,Z2130⟩,⟨(R u49 Z2926 49),(R (R Z6847 u58 58) u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z579,(R Z4118 u76 76),(R Z7507 u88 88),Z579⟩,⟨(R Z1364 u31 31),(R Z5048 u76 76),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2258,(R (R Z6375 u88 88) u104 104),Z2258,Z2258⟩,⟨(R Z3202 u58 58),(R Z6970 u58 58),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4363 u124 124),(R (R Z7617 u58 58) u104 104),(R u15 Z737 15)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z5285,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u113 Z2533 113),(R Z6634 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3373,Z7110,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3688,(R Z7228 u82 82),(R u65 Z227 65)⟩,⟨Z1025,(R Z4750 u76 76),(R Z7768 u58 58),Z1025⟩,⟨(R u102 Z1956 102),Z5836,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2782 102),(R Z6783 u68 68),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3885,(R Z7397 u58 58),(R (R Z403 u88 88) u104 104)⟩,⟨(R u32 Z1184 32),Z4895,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2163,(R Z6143 u104 104),Z2163,Z2163⟩,⟨(R (R Z3014 u90 90) u124 124),(R Z6875 u68 68),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z647 79),Z4160,(R Z7526 u88 88),(R u79 Z647 79)⟩,⟨(R u26 Z1397 26),Z5076,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2347 u111 111),Z6439,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3224,(R Z7000 u58 58),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z760 15),Z4486,(R Z7645 u104 104),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5324,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),(R Z6686 u58 58),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3455,(R Z7127 u58 58),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,Z7132,(R u1 Z5 1)⟩,⟨(R u79 Z786 79),Z4502,Z7650,(R u79 Z786 79)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z5347,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨Z2594,(R Z6699 u58 58),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z239 65),Z3701,(R (R Z7237 u58 58) u82 82),(R u65 Z239 65)⟩,⟨Z1052,Z4756,(R Z7786 u58 58),Z1052⟩,⟨(R u102 Z1967 102),(R Z5845 u124 124),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2792,(R (R Z6795 u68 68) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u1 Z415 1),(R Z3976 u76 76),(R (R Z7404 u88 88) u104 104),(R u1 Z415 1)⟩,⟨(R u32 Z1190 32),(R Z4903 u124 124),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2169,(R Z6167 u58 58),Z2169,Z2169⟩,⟨(R u63 Z3019 63),(R Z6881 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4170,(R Z7531 u88 88),(R u79 Z659 79)⟩,⟨Z1404,Z5085,Z1404,Z1404⟩,⟨Z2367,Z6470,Z2367,Z2367⟩,⟨Z3229,(R Z7018 u104 104),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3528,Z7159,(R u65 Z29 65)⟩,⟨Z940,Z4652,(R Z7686 u58 58),Z940⟩,⟨(R u102 Z1755 102),Z5409,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u36 Z2655 36),(R Z6727 u68 68),(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u102 Z283 102),Z3746,(R Z7260 u82 82),(R u102 Z283 102)⟩,⟨Z1080,Z4781,(R (R Z7826 u58 58) u104 104),Z1080⟩,⟨Z2003,(R Z5982 u68 68),Z2003,Z2003⟩,⟨(R u127 Z2841 127),(R (R Z6811 u68 68) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u26 Z465 26),Z4030,Z7451,(R u26 Z465 26)⟩,⟨Z1261,(R Z4945 u76 76),Z1261,Z1261⟩,⟨Z2185,(R (R Z6230 u58 58) u82 82),Z2185,Z2185⟩,⟨(R Z3095 u58 58),(R (R Z6910 u82 82) u104 104),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z702,Z4264,(R Z7559 u88 88),Z702⟩,⟨Z1452,Z5178,Z1452,Z1452⟩,⟨(R u102 Z2391 102),(R Z6543 u104 104),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3253 127),(R Z7051 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R Z7191 u82 82),(R u65 Z66 65)⟩,⟨Z972,Z4692,(R Z7714 u104 104),Z972⟩,⟨(R u36 Z1823 36),Z5491,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2701 49),(R Z6744 u68 68),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3827,(R (R Z7286 u58 58) u82 82),(R u15 Z314 15)⟩,⟨Z1096,Z4807,Z1096,Z1096⟩,⟨Z2104,(R (R Z6027 u58 58) u68 68),Z2104,Z2104⟩,⟨Z2883,(R Z6830 u68 68),Z2883,Z2883⟩⟩,⟨⟨(R u15 Z517 15),(R Z4076 u76 76),(R (R Z7494 u88 88) u104 104),(R u15 Z517 15)⟩,⟨(R u26 Z1299 26),(R Z4999 u76 76),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2240 u111 111),Z6339,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3165 127),(R Z6948 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z721,Z4338,(R Z7590 u104 104),Z721⟩,⟨Z1499,Z5219,Z1499,Z1499⟩,⟨(R u49 Z2514 49),(R Z6599 u58 58),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,(R Z7092 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3641,(R (R Z7212 u82 82) u88 88),(R u36 Z160 36)⟩,⟨Z988,(R Z4734 u76 76),(R Z7749 u104 104),Z988⟩,⟨Z1871,Z5706,Z1871,Z1871⟩,⟨Z2755,(R (R Z6762 u68 68) u82 82),Z2755,Z2755⟩⟩,⟨⟨Z369,Z3873,(R Z7336 u104 104),Z369⟩,⟨(R Z1153 u31 31),(R Z4881 u124 124),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2137,Z6091,Z2137,Z2137⟩,⟨(R u113 Z2947 113),(R (R Z6855 u58 58) u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z588,Z4127,(R Z7512 u88 88),Z588⟩,⟨Z1375,Z5058,Z1375,Z1375⟩,⟨Z2300,(R (R Z6398 u58 58) u88 88),Z2300,Z2300⟩,⟨Z3212,Z6978,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z744 79),Z4438,Z7630,(R u79 Z744 79)⟩,⟨(R u26 Z1519 26),(R Z5301 u124 124),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2538 113),(R Z6646 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3393,Z7116,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,(R Z7136 u58 58),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4622,Z7657,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1659,Z5360,Z1659,Z1659⟩,⟨(R u49 Z2610 49),(R Z6711 u58 58),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z258,Z3716,(R Z7243 u82 82),Z258⟩,⟨Z1063,Z4763,Z7794,Z1063⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5855 u124 124),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u102 Z2796 102),(R (R (R Z6799 u68 68) u88 88) u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z440 65),Z3986,Z7412,(R u65 Z440 65)⟩,⟨(R u32 Z1196 32),(R Z4918 u76 76),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2173,(R Z6182 u82 82),Z2173,Z2173⟩,⟨(R u63 Z3037 63),(R Z6887 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z680,Z4186,(R Z7536 u88 88),Z680⟩,⟨(R u26 Z1409 26),Z5094,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u112 (R u102 Z2376 102) 112),Z6494,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨(R u63 Z3235 63),(R Z7026 u58 58),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,(R Z7169 u58 58),(R u65 Z34 65)⟩,⟨Z950,Z4662,Z7692,Z950⟩,⟨(R u36 Z1770 36),Z5435,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u36 Z2666 36),(R Z6732 u68 68),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u102 Z288 102),Z3765,(R (R Z7265 u82 82) u104 104),(R u102 Z288 102)⟩,⟨Z1084,Z4786,(R Z7830 u104 104),Z1084⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5995 u68 68),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u127 Z2850 127),(R Z6815 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4042 u124 124),(R Z7460 u58 58),(R u26 Z475 26)⟩,⟨Z1280,(R Z4951 u76 76),Z1280,Z1280⟩,⟨Z2189,(R Z6267 u104 104),Z2189,Z2189⟩,⟨(R u63 Z3126 63),(R (R Z6916 u58 58) u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z706,Z4290,(R (R Z7565 u58 58) u88 88),Z706⟩,⟨(R Z1471 u31 31),Z5191,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6559,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),Z7071,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R Z7196 u82 82),(R u1 Z91 1)⟩,⟨Z976,Z4700,(R Z7722 u58 58),Z976⟩,⟨(R u36 Z1827 36),(R Z5497 u124 124),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u49 Z2719 49),(R (R Z6748 u68 68) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3831,(R (R Z7291 u58 58) u82 82),(R u79 Z331 79)⟩,⟨Z1112,Z4812,Z1112,Z1112⟩,⟨Z2109,(R Z6046 u88 88),Z2109,Z2109⟩,⟨(R Z2906 u104 104),(R Z6837 u68 68),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4098 u76 76),(R (R Z7500 u58 58) u88 88),(R u79 Z550 79)⟩,⟨(R u26 Z1309 26),(R Z5033 u76 76),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2245,(R Z6354 u88 88),Z2245,Z2245⟩,⟨Z3185,(R (R Z6952 u88 88) u104 104),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z727 15),Z4346,Z7595,(R u15 Z727 15)⟩,⟨(R u32 Z1503 32),(R Z5245 u124 124),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2526 113),Z6614,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,(R Z7100 u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3668,(R Z7216 u82 82),(R u1 Z195 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z4739 u76 76),(R Z7758 u58 58),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R Z1896 u38 38),Z5823,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2774 u38 38),(R Z6771 u68 68),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z376,Z3878,(R Z7355 u104 104),Z376⟩,⟨Z1168,Z4886,Z1168,Z1168⟩,⟨Z2143,Z6110,Z2143,Z2143⟩,⟨(R u113 Z2956 113),(R (R Z6864 u68 68) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z618,Z4131,(R Z7518 u88 88),Z618⟩,⟨Z1388,Z5067,Z1388,Z1388⟩,⟨Z2326,Z6411,Z2326,Z2326⟩,⟨Z3216,Z6983,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z749 79),Z4450,Z7634,(R u79 Z749 79)⟩,⟨Z1536,Z5311,Z1536,Z1536⟩,⟨(R u49 Z2544 49),Z6654,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3399,Z7120,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R Z7145 u104 104),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4630,(R Z7671 u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5396,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),(R (R Z6717 u68 68) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3722,(R (R Z7247 u58 58) u82 82),(R Z270 u38 38)⟩,⟨Z1071,Z4768,(R (R Z7802 u58 58) u104 104),Z1071⟩,⟨(R u102 Z1975 102),(R Z5872 u124 124),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2801,(R (R Z6803 u68 68) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z449 65),Z3998,Z7436,(R u65 Z449 65)⟩,⟨(R u32 Z1200 32),(R Z4924 u76 76),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2177,(R Z6198 u82 82),Z2177,Z2177⟩,⟨(R u127 Z3062 127),(R Z6894 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z690,Z4202,(R (R Z7547 u88 88) u104 104),Z690⟩,⟨(R u32 Z1413 32),(R Z5100 u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u102 Z2382 102),Z6514,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3241 63),(R (R Z7039 u82 82) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,(R (R Z7174 u82 82) u88 88),(R u1 Z38 1)⟩,⟨Z961,Z4670,(R Z7698 u104 104),Z961⟩,⟨(R Z1813 u100 100),(R Z5441 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2686,(R Z6736 u68 68),Z2686,Z2686⟩⟩,⟨⟨(R u102 Z292 102),Z3794,(R (R Z7274 u82 82) u104 104),(R u102 Z292 102)⟩,⟨Z1088,Z4794,(R Z7839 u58 58),Z1088⟩,⟨(R Z2029 u111 111),(R (R Z6003 u68 68) u104 104),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2863,(R Z6819 u68 68),Z2863,Z2863⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4052 u76 76),(R Z7471 u104 104),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1286 u90 90),(R Z4960 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2217,Z6310,Z2217,Z2217⟩,⟨(R u63 Z3140 63),Z6935,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z711,Z4303,(R Z7571 u104 104),Z711⟩,⟨Z1481,Z5201,Z1481,Z1481⟩,⟨(R u112 Z2499 112),Z6570,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R u63 Z3266 63),(R Z7083 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R (R Z7201 u58 58) u82 82),(R u65 Z127 65)⟩,⟨Z980,Z4708,Z7730,Z980⟩,⟨(R u36 Z1831 36),Z5502,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2733 113),(R (R Z6753 u68 68) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3859,(R Z7308 u88 88),(R u79 Z341 79)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4836 u124 124),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2115,Z6062,Z2115,Z2115⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6843 u68 68),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4112 u76 76),(R Z7504 u88 88),(R u79 Z557 79)⟩,⟨Z1343,(R (R Z5040 u76 76) u124 124),Z1343,Z1343⟩,⟨Z2252,(R Z6366 u88 88),Z2252,Z2252⟩,⟨(R Z3199 u58 58),(R Z6957 u88 88),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u15 Z732 15),Z4360,Z7609,(R u15 Z732 15)⟩,⟨Z1510,Z5253,Z1510,Z1510⟩,⟨(R u113 Z2530 113),(R Z6627 u58 58),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,Z7107,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3683,(R Z7225 u82 82),(R u65 Z221 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z4746 u76 76),(R Z7765 u58 58),(R (R Z1021 u68 68) u88 88)⟩,⟨(R u102 Z1905 102),(R Z5830 u124 124),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2778 u38 38),(R (R Z6778 u58 58) u68 68),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3882,(R Z7381 u104 104),(R (R Z400 u68 68) u88 88)⟩,⟨(R Z1179 u88 88),Z4891,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2151,Z6126,Z2151,Z2151⟩,⟨Z3008,(R (R (R Z6868 u58 58) u68 68) u104 104),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z634 15),Z4142,(R Z7522 u88 88),(R u15 Z634 15)⟩,⟨Z1393,Z5072,Z1393,Z1393⟩,⟨(R Z2343 u111 111),Z6430,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3221,Z6990,Z3221,Z3221⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4468,Z7641,(R (R u79 Z757 79) u111 111)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5319,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2551 49),Z6674,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3439,Z7124,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R Z7154 u104 104),(R u65 Z25 65)⟩,⟨Z917,(R Z4644 u124 124),Z7679,Z917⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5402,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6721 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z275,Z3739,(R Z7254 u82 82),Z275⟩,⟨Z1076,Z4776,(R (R Z7822 u58 58) u104 104),Z1076⟩,⟨Z1989,(R Z5959 u68 68),Z1989,Z1989⟩,⟨(R u63 Z2826 63),(R Z6807 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z459,Z4022,Z7442,Z459⟩,⟨Z1235,(R (R Z4935 u76 76) u124 124),Z1235,Z1235⟩,⟨Z2181,(R Z6214 u82 82),Z2181,Z2181⟩,⟨Z3091,(R Z6905 u82 82),Z3091,Z3091⟩⟩,⟨⟨Z694,(R Z4246 u124 124),(R (R (R Z7551 u58 58) u88 88) u104 104),Z694⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z5167,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u112 Z2387 112),Z6535,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u127 Z3248 127),(R Z7043 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,(R Z7185 u82 82),(R u1 Z42 1)⟩,⟨Z967,Z4682,(R Z7704 u58 58),Z967⟩,⟨(R u36 Z1819 36),Z5481,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z6740 u68 68),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨(R u15 Z302 15),Z3816,(R Z7280 u82 82),(R u15 Z302 15)⟩,⟨Z1092,Z4800,(R Z7847 u58 58),Z1092⟩,⟨(R u36 Z2049 36),(R Z6018 u68 68),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2875,(R Z6826 u68 68),Z2875,Z2875⟩⟩,⟨⟨(R Z510 u90 90),(R Z4062 u76 76),Z7486,(R Z510 u90 90)⟩,⟨(R u26 Z1291 26),(R Z4965 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2224,(R Z6323 u104 104),Z2224,Z2224⟩,⟨(R u127 Z3154 127),Z6941,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z717,Z4310,(R Z7581 u104 104),Z717⟩,⟨Z1494,Z5207,Z1494,Z1494⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6590,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z7088 u88 88) u104 104),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3632,(R (R Z7205 u82 82) u88 88),(R Z139 u68 68)⟩,⟨Z984,Z4728,Z7738,Z984⟩,⟨(R u36 Z1835 36),Z5635,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2744 113),(R (R Z6758 u68 68) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z349,Z3863,(R Z7317 u88 88),Z349⟩,⟨Z1129,Z4848,Z1129,Z1129⟩,⟨Z2133,(R Z6074 u104 104),Z2133,Z2133⟩,⟨(R u49 Z2932 49),(R (R Z6849 u68 68) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z580,(R Z4120 u76 76),(R Z7508 u88 88),Z580⟩,⟨(R Z1366 u31 31),(R (R Z5049 u76 76) u124 124),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u36 Z2262 36),(R Z6382 u88 88),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R Z3203 u58 58),Z6971,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4364 u124 124),Z7624,(R u15 Z739 15)⟩,⟨(R u32 Z1514 32),(R Z5290 u124 124),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2534 113),(R Z6635 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,(R Z7111 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3690,(R Z7229 u82 82),(R u65 Z232 65)⟩,⟨Z1045,Z4751,(R Z7777 u104 104),Z1045⟩,⟨(R u102 Z1957 102),Z5838,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2787 102),(R (R Z6786 u68 68) u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z3886,(R Z7399 u88 88),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1185,(R Z4896 u124 124),Z1185,Z1185⟩,⟨Z2164,Z6150,Z2164,Z2164⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z6876 u68 68),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z648 79),Z4162,(R Z7527 u88 88),(R u79 Z648 79)⟩,⟨(R u26 Z1398 26),Z5080,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2348,Z6442,Z2348,Z2348⟩,⟨Z3225,Z7007,Z3225,Z3225⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4488,Z7646,(R u32 (R u15 Z761 15) 32)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5325 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2572 113),(R Z6687 u58 58),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3456,Z7128,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3467,Z7133,(R u1 Z6 1)⟩,⟨(R u112 (R u79 Z788 79) 112),(R Z4506 u124 124),(R Z7651 u58 58),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5349,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2597 49),Z6703,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z244,Z3703,(R Z7238 u82 82),Z244⟩,⟨Z1053,Z4760,Z7788,Z1053⟩,⟨(R u102 Z1968 102),(R Z5850 u124 124),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u102 Z2793 102),(R (R Z6796 u68 68) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z426 1),Z3978,(R Z7406 u88 88),(R u1 Z426 1)⟩,⟨(R u32 Z1191 32),(R Z4905 u76 76),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2170,(R Z6170 u82 82),Z2170,Z2170⟩,⟨(R u63 Z3023 63),(R (R Z6882 u58 58) u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4172,(R (R Z7532 u88 88) u104 104),(R u79 Z660 79)⟩,⟨(R u32 (R u26 Z1405 26) 32),(R Z5086 u124 124),(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R (R Z2370 u38 38) u48 48),Z6474,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u63 Z3232 63),(R Z7019 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3531,(R Z7162 u58 58),(R u65 Z30 65)⟩,⟨Z941,Z4654,(R Z7687 u58 58),Z941⟩,⟨(R u102 Z1756 102),(R Z5415 u124 124),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u36 Z2659 36),(R Z6729 u68 68),(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨Z284,Z3749,(R Z7262 u82 82),Z284⟩,⟨Z1081,(R Z4782 u124 124),(R Z7827 u104 104),Z1081⟩,⟨Z2015,(R Z5990 u68 68),Z2015,Z2015⟩,⟨(R u127 Z2846 127),(R Z6812 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u26 Z471 26),Z4032,(R Z7452 u58 58),(R u26 Z471 26)⟩,⟨Z1273,(R Z4946 u76 76),Z1273,Z1273⟩,⟨Z2186,(R (R Z6231 u58 58) u82 82),Z2186,Z2186⟩,⟨Z3096,(R Z6912 u82 82),Z3096,Z3096⟩⟩,⟨⟨Z703,Z4266,(R (R Z7560 u58 58) u88 88),Z703⟩,⟨Z1464,Z5180,Z1464,Z1464⟩,⟨(R u102 Z2392 102),Z6547,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3254 127),(R (R Z7052 u58 58) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,(R Z7192 u82 82),(R u65 Z68 65)⟩,⟨Z973,Z4697,(R Z7715 u104 104),Z973⟩,⟨(R u36 Z1824 36),(R Z5492 u124 124),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2705 49),(R Z6745 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3828,(R Z7287 u82 82),(R u15 Z317 15)⟩,⟨Z1100,Z4808,Z1100,Z1100⟩,⟨Z2105,Z6030,Z2105,Z2105⟩,⟨Z2884,(R (R Z6832 u68 68) u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u15 Z518 15),(R Z4090 u76 76),(R Z7496 u88 88),(R u15 Z518 15)⟩,⟨(R u26 Z1300 26),(R (R Z5000 u76 76) u124 124),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2241 u111 111),Z6342,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3166 127),(R Z6949 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z722,Z4340,Z7592,Z722⟩,⟨Z1500,(R Z5220 u124 124),Z1500,Z1500⟩,⟨(R u49 Z2518 49),(R Z6602 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3319,(R Z7093 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3651,(R (R Z7213 u82 82) u88 88),(R u36 Z161 36)⟩,⟨Z989,(R Z4735 u76 76),(R Z7751 u104 104),Z989⟩,⟨(R Z1892 u38 38),Z5818,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2762,(R (R (R Z6763 u58 58) u68 68) u82 82),Z2762,Z2762⟩⟩,⟨⟨Z372,Z3874,Z7340,Z372⟩,⟨(R Z1154 u31 31),Z4882,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2138,(R Z6098 u58 58),Z2138,Z2138⟩,⟨(R u113 Z2952 113),(R (R Z6856 u68 68) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z589,Z4128,(R Z7513 u88 88),Z589⟩,⟨Z1376,Z5061,Z1376,Z1376⟩,⟨Z2318,Z6402,Z2318,Z2318⟩,⟨Z3213,Z6980,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z745 79),Z4440,(R Z7631 u58 58),(R u79 Z745 79)⟩,⟨Z1520,Z5304,Z1520,Z1520⟩,⟨(R u113 Z2540 113),(R Z6647 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3394,(R Z7117 u58 58),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,Z7140,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4624,(R Z7659 u58 58),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5362,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2621 113),(R Z6713 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z261,Z3718,(R Z7244 u82 82),Z261⟩,⟨Z1064,Z4765,(R Z7795 u58 58),Z1064⟩,⟨(R (R u102 Z1972 102) u104 104),Z5856,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2797,(R (R Z6800 u68 68) u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z441 65),Z3988,Z7413,(R u65 Z441 65)⟩,⟨(R u32 Z1197 32),(R (R Z4919 u76 76) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2174,(R Z6186 u82 82),Z2174,Z2174⟩,⟨(R u127 Z3056 127),Z6889,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z686,Z4188,(R Z7537 u88 88),Z686⟩,⟨(R u26 Z1410 26),Z5095,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u112 Z2377 112),Z6502,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3237 63),Z7029,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z35,Z3542,Z7170,Z35⟩,⟨Z951,Z4663,Z7694,Z951⟩,⟨Z1791,Z5436,Z1791,Z1791⟩,⟨(R u36 Z2667 36),(R Z6733 u68 68),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u102 Z289 102),Z3771,(R Z7269 u82 82),(R u102 Z289 102)⟩,⟨Z1085,Z4791,(R (R Z7831 u58 58) u104 104),Z1085⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5998 u68 68),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u127 Z2852 127),(R Z6816 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4044 u124 124),(R Z7461 u104 104),(R u26 Z478 26)⟩,⟨(R Z1282 u90 90),(R Z4953 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2209,(R Z6290 u58 58),Z2209,Z2209⟩,⟨(R u63 Z3127 63),Z6921,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z708,Z4292,(R (R Z7566 u58 58) u88 88),Z708⟩,⟨Z1478,Z5193,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6562,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),Z7072,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,(R Z7197 u82 82),(R u1 Z92 1)⟩,⟨Z977,(R Z4702 u124 124),Z7724,Z977⟩,⟨(R u36 Z1828 36),Z5498,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2727 113),(R (R Z6749 u68 68) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3832,(R (R Z7292 u58 58) u82 82),(R u79 Z334 79)⟩,⟨Z1122,Z4831,Z1122,Z1122⟩,⟨Z2110,Z6050,Z2110,Z2110⟩,⟨(R Z2907 u88 88),(R (R Z6838 u58 58) u68 68),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4100 u76 76),(R Z7501 u88 88),(R u79 Z551 79)⟩,⟨(R (R u26 Z1311 26) u58 58),(R Z5036 u76 76),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2246,(R Z6358 u88 88),Z2246,Z2246⟩,⟨Z3192,(R Z6954 u88 88),Z3192,Z3192⟩⟩,⟨⟨(R u15 Z728 15),Z4348,(R Z7596 u58 58),(R u15 Z728 15)⟩,⟨(R u32 Z1504 32),Z5250,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2527 113),Z6618,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,Z7102,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3670,(R (R Z7220 u82 82) u104 104),(R u1 Z200 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4743 u76 76),Z7760,(R (R Z1018 u82 82) u88 88)⟩,⟨Z1897,Z5825,Z1897,Z1897⟩,⟨Z2775,(R (R Z6772 u68 68) u104 104),Z2775,Z2775⟩⟩,⟨⟨Z377,Z3879,Z7357,Z377⟩,⟨Z1171,(R Z4887 u124 124),Z1171,Z1171⟩,⟨Z2145,(R Z6114 u88 88),Z2145,Z2145⟩,⟨(R u113 Z2958 113),(R (R Z6865 u68 68) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z619 15),Z4132,(R Z7519 u88 88),(R u15 Z619 15)⟩,⟨Z1389,Z5068,Z1389,Z1389⟩,⟨Z2338,Z6414,Z2338,Z2338⟩,⟨Z3218,Z6984,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z751 79),Z4452,(R Z7636 u104 104),(R u79 Z751 79)⟩,⟨Z1546,(R Z5312 u124 124),Z1546,Z1546⟩,⟨(R u49 Z2545 49),Z6663,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3432,(R Z7121 u104 104),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,Z7149,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4632,(R (R Z7672 u58 58) u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5398,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6718 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3724,(R Z7248 u82 82),(R Z271 u38 38)⟩,⟨Z1072,Z4769,(R Z7807 u58 58),Z1072⟩,⟨(R (R u102 Z1976 102) u104 104),Z5907,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2806,(R (R Z6804 u68 68) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z450 65),Z4002,(R Z7437 u104 104),(R u65 Z450 65)⟩,⟨Z1201,(R Z4929 u76 76),Z1201,Z1201⟩,⟨Z2178,(R Z6202 u82 82),Z2178,Z2178⟩,⟨(R u127 Z3063 127),(R Z6900 u58 58),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z691,Z4206,(R (R Z7548 u88 88) u104 104),Z691⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5101,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u102 Z2383 102),Z6522,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3242 63),(R Z7040 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3553,(R Z7176 u82 82),(R u1 Z39 1)⟩,⟨Z964,Z4672,Z7700,Z964⟩,⟨(R Z1814 u100 100),Z5442,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z6737 u68 68),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R u102 Z293 102),Z3810,(R (R Z7275 u82 82) u104 104),(R u102 Z293 102)⟩,⟨Z1089,Z4796,(R Z7841 u58 58),Z1089⟩,⟨(R u36 Z2036 36),(R Z6007 u68 68),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2871,(R Z6820 u68 68),Z2871,Z2871⟩⟩,⟨⟨(R Z507 u76 76),(R Z4054 u76 76),(R Z7472 u104 104),(R Z507 u76 76)⟩,⟨Z1287,(R Z4961 u76 76),Z1287,Z1287⟩,⟨Z2218,Z6311,Z2218,Z2218⟩,⟨(R u127 Z3151 127),Z6936,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z714,Z4304,Z7575,Z714⟩,⟨Z1482,Z5203,Z1482,Z1482⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z6574 u104 104),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7084 u88 88),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,(R (R Z7202 u82 82) u88 88),(R u65 Z128 65)⟩,⟨Z981,(R Z4722 u124 124),(R Z7732 u58 58),Z981⟩,⟨(R u36 Z1832 36),(R Z5506 u124 124),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2738 113),(R (R Z6754 u68 68) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3860,(R Z7309 u88 88),(R u79 Z343 79)⟩,⟨(R Z1126 u88 88),Z4837,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2121,Z6063,Z2121,Z2121⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6845 u68 68),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4114 u76 76) u124 124),(R (R Z7505 u88 88) u104 104),(R Z562 u76 76)⟩,⟨Z1355,(R Z5042 u76 76),Z1355,Z1355⟩,⟨(R u36 Z2256 36),(R Z6370 u88 88),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R Z3200 u58 58),Z6961,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4361 u124 124),(R Z7611 u58 58),(R u15 Z734 15)⟩,⟨(R u32 (R u26 Z1511 26) 32),Z5255,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u113 Z2531 113),(R Z6630 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,Z7108,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3684,(R (R Z7226 u58 58) u82 82),(R u65 Z225 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R Z4748 u76 76),Z7766,(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z1923,Z5831,Z1923,Z1923⟩,⟨(R Z2779 u38 38),(R (R Z6779 u68 68) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3883,(R (R Z7382 u58 58) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R Z1180 u88 88),(R Z4892 u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2154,Z6130,Z2154,Z2154⟩,⟨(R Z3012 u124 124),(R Z6872 u68 68),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u79 Z645 79),Z4144,(R (R Z7524 u88 88) u104 104),(R u79 Z645 79)⟩,⟨Z1394,Z5073,Z1394,Z1394⟩,⟨(R Z2344 u111 111),Z6434,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3222,(R Z6994 u104 104),Z3222,Z3222⟩⟩,⟨⟨Z758,Z4482,(R Z7642 u58 58),Z758⟩,⟨(R Z1550 u96 96),Z5320,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2568 113),Z6679,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3451,Z7125,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,(R Z7155 u104 104),(R u65 Z26 65)⟩,⟨Z936,Z4646,(R Z7681 u58 58),Z936⟩,⟨Z1712,Z5403,Z1712,Z1712⟩,⟨(R u113 Z2636 113),(R Z6722 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3741,(R Z7255 u82 82),(R u102 Z277 102)⟩,⟨Z1077,Z4777,(R Z7823 u104 104),Z1077⟩,⟨Z1998,(R (R Z5962 u68 68) u82 82),Z1998,Z1998⟩,⟨(R u127 Z2834 127),(R Z6808 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z460,Z4024,(R Z7443 u58 58),Z460⟩,⟨(R u26 Z1236 26),(R Z4937 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2182,(R Z6218 u82 82),Z2182,Z2182⟩,⟨(R Z3092 u58 58),(R Z6906 u82 82),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨Z695,Z4252,(R Z7553 u88 88),Z695⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),Z5169,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u112 (R u102 Z2388 102) 112),Z6538,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨(R u127 Z3249 127),(R (R Z7046 u82 82) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3574,(R (R Z7187 u58 58) u82 82),(R u1 Z43 1)⟩,⟨Z969,Z4684,(R Z7705 u104 104),Z969⟩,⟨(R u36 Z1820 36),Z5485,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z6741 u68 68) u104 104),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R u15 Z305 15),Z3817,(R (R Z7282 u58 58) u82 82),(R u15 Z305 15)⟩,⟨Z1093,Z4801,(R Z7850 u58 58),Z1093⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z6019 u68 68),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨Z2878,(R Z6827 u68 68),Z2878,Z2878⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4064 u76 76),(R Z7489 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1293 26),(R Z4984 u76 76),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2236 u111 111),Z6330,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3162 127),Z6944,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z718,Z4312,Z7583,Z718⟩,⟨Z1495,Z5214,Z1495,Z1495⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6591,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u127 Z3292 127),(R Z7089 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3635,(R (R Z7206 u82 82) u88 88),(R u36 Z150 36)⟩,⟨Z985,(R Z4730 u124 124),(R Z7740 u58 58),Z985⟩,⟨(R u36 Z1836 36),Z5690,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u113 Z2745 113),(R (R Z6759 u68 68) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z353,Z3864,Z7321,Z353⟩,⟨Z1130,Z4876,Z1130,Z1130⟩,⟨Z2134,(R Z6075 u104 104),Z2134,Z2134⟩,⟨(R u113 Z2940 113),(R Z6851 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z581,Z4122,(R Z7509 u88 88),Z581⟩,⟨Z1369,(R (R Z5054 u76 76) u124 124),Z1369,Z1369⟩,⟨(R u112 Z2269 112),(R Z6390 u88 88),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3208,Z6972,Z3208,Z3208⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4366,(R Z7626 u58 58),(R (R u15 Z741 15) u31 31)⟩,⟨(R u32 Z1515 32),Z5295,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2535 113),(R Z6639 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3378,Z7113,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3694,(R (R Z7231 u82 82) u104 104),(R u65 Z233 65)⟩,⟨Z1046,Z4752,(R Z7779 u104 104),Z1046⟩,⟨(R u102 Z1958 102),Z5840,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2789 102),(R Z6791 u68 68),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z3895,(R Z7400 u88 88),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1186,Z4897,Z1186,Z1186⟩,⟨Z2165,Z6158,Z2165,Z2165⟩,⟨(R Z3016 u90 90),(R (R Z6877 u58 58) u68 68),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z656 79),Z4164,(R Z7528 u88 88),(R u79 Z656 79)⟩,⟨(R u32 Z1399 32),Z5081,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2354,(R Z6446 u58 58),Z2354,Z2354⟩,⟨Z3226,(R Z7008 u58 58),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z763 15),Z4490,Z7647,(R u15 Z763 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5326,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2573 113),Z6690,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3458,Z7129,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3488,Z7134,(R u1 Z7 1)⟩,⟨(R u112 (R u79 Z793 79) 112),Z4510,(R Z7653 u104 104),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z5350 u124 124),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u49 Z2598 49),(R Z6706 u58 58),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z247,Z3704,(R Z7239 u82 82),Z247⟩,⟨Z1057,Z4761,(R Z7790 u58 58),Z1057⟩,⟨(R u102 Z1969 102),Z5851,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2794,(R (R Z6797 u68 68) u88 88),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z434 65),Z3980,(R Z7408 u88 88),(R u65 Z434 65)⟩,⟨Z1192,(R Z4906 u76 76),Z1192,Z1192⟩,⟨Z2171,(R Z6174 u82 82),Z2171,Z2171⟩,⟨(R u63 Z3024 63),(R (R Z6883 u58 58) u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z669,Z4178,(R Z7534 u88 88),Z669⟩,⟨(R u32 (R u26 Z1406 26) 32),Z5087,(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨(R (R Z2372 u38 38) u48 48),Z6482,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u63 Z3233 63),(R Z7020 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3536,Z7164,(R u65 Z31 65)⟩,⟨Z948,Z4656,Z7688,Z948⟩,⟨(R Z1762 u100 100),Z5416,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u36 Z2661 36),(R (R Z6730 u58 58) u68 68),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u102 Z286 102),Z3756,(R Z7263 u82 82),(R u102 Z286 102)⟩,⟨Z1082,Z4783,(R Z7828 u104 104),Z1082⟩,⟨Z2016,(R Z5991 u68 68),Z2016,Z2016⟩,⟨(R u127 Z2847 127),(R Z6813 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z472,Z4038,(R Z7454 u104 104),Z472⟩,⟨Z1274,(R Z4949 u76 76),Z1274,Z1274⟩,⟨Z2187,Z6242,Z2187,Z2187⟩,⟨(R Z3097 u58 58),(R Z6914 u82 82),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨Z704,Z4282,(R (R Z7563 u58 58) u88 88),Z704⟩,⟨Z1465,(R Z5185 u124 124),Z1465,Z1465⟩,⟨(R u102 Z2394 102),Z6551,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3256 127),Z7057,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3594,(R Z7193 u82 82),(R u65 Z70 65)⟩,⟨Z974,Z4698,(R Z7716 u104 104),Z974⟩,⟨(R u36 Z1825 36),Z5493,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2706 49),(R Z6746 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3829,(R (R Z7289 u58 58) u82 82),(R u15 Z320 15)⟩,⟨Z1110,Z4810,Z1110,Z1110⟩,⟨Z2107,(R Z6034 u82 82),Z2107,Z2107⟩,⟨Z2886,(R Z6834 u68 68),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z519 15),(R Z4092 u76 76),(R Z7498 u88 88),(R u15 Z519 15)⟩,⟨(R u26 Z1302 26),(R Z5030 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2242,(R Z6346 u58 58),Z2242,Z2242⟩,⟨Z3175,(R Z6950 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z723,Z4342,Z7593,Z723⟩,⟨(R u32 (R u26 Z1501 26) 32),Z5221,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u49 Z2524 49),(R Z6603 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R (R Z7094 u58 58) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z162,Z3661,(R (R (R Z7214 u58 58) u82 82) u88 88),Z162⟩,⟨Z990,(R Z4736 u76 76),(R Z7752 u104 104),Z990⟩,⟨(R Z1893 u38 38),Z5820,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2764,(R (R Z6765 u68 68) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z374,Z3875,Z7351,Z374⟩,⟨(R Z1155 u31 31),Z4883,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2140,(R Z6099 u58 58),Z2140,Z2140⟩,⟨(R u113 Z2953 113),(R Z6861 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z590,Z4129,(R (R Z7515 u88 88) u104 104),Z590⟩,⟨Z1381,Z5065,Z1381,Z1381⟩,⟨Z2319,Z6406,Z2319,Z2319⟩,⟨Z3214,(R Z6981 u58 58),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z747 79),Z4442,(R Z7632 u58 58),(R u79 Z747 79)⟩,⟨Z1534,(R Z5305 u124 124),Z1534,Z1534⟩,⟨Z2541,(R (R Z6650 u58 58) u104 104),Z2541,Z2541⟩,⟨Z3395,Z7118,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,Z7142,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4626,(R Z7668 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5392,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),(R (R Z6714 u68 68) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z264,Z3719,(R Z7245 u82 82),Z264⟩,⟨Z1069,(R Z4766 u124 124),(R Z7798 u104 104),Z1069⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5866 u124 124),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u102 Z2798 102),(R (R Z6801 u68 68) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z446 65),Z3990,Z7423,(R u65 Z446 65)⟩,⟨Z1198,(R Z4921 u76 76),Z1198,Z1198⟩,⟨Z2175,(R Z6190 u82 82),Z2175,Z2175⟩,⟨(R u127 Z3057 127),Z6890,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z688,Z4190,(R (R Z7538 u58 58) u88 88),Z688⟩,⟨(R u32 Z1411 32),Z5097,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u112 Z2378 112),(R Z6506 u104 104),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3238 63),(R Z7033 u58 58),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3543,(R Z7171 u58 58),(R u1 Z36 1)⟩,⟨Z952,Z4664,Z7695,Z952⟩,⟨Z1808,Z5437,Z1808,Z1808⟩,⟨Z2669,(R (R Z6734 u68 68) u88 88),Z2669,Z2669⟩⟩,⟨⟨Z290,Z3773,(R (R Z7272 u82 82) u104 104),Z290⟩,⟨Z1086,Z4792,(R (R Z7832 u58 58) u104 104),Z1086⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5999 u68 68),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2855,(R (R Z6817 u58 58) u68 68),Z2855,Z2855⟩⟩,⟨⟨Z492,Z4046,(R Z7469 u104 104),Z492⟩,⟨(R Z1283 u90 90),(R Z4954 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2212,(R Z6294 u88 88),Z2212,Z2212⟩,⟨(R u63 Z3128 63),(R Z6932 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z709,Z4294,Z7567,Z709⟩,⟨Z1479,Z5195,Z1479,Z1479⟩,⟨(R u112 Z2492 112),(R Z6566 u58 58),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7081 u58 58),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,(R Z7199 u82 82),(R u1 Z104 1)⟩,⟨Z978,(R Z4704 u124 124),Z7725,Z978⟩,⟨(R u36 Z1829 36),Z5500,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2731 113),(R (R (R Z6750 u68 68) u82 82) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3854,Z7296,(R u79 Z335 79)⟩,⟨(R (R Z1123 u82 82) u88 88),Z4832,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2112,Z6054,Z2112,Z2112⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6839 u68 68),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4104 u76 76),(R Z7502 u88 88),(R u79 Z555 79)⟩,⟨(R (R u26 Z1314 26) u58 58),(R Z5037 u76 76),(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨(R u36 Z2250 36),(R Z6359 u88 88),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3197,(R Z6955 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z730 15),Z4350,Z7600,(R u15 Z730 15)⟩,⟨(R u26 Z1506 26),Z5251,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2528 113),Z6619,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3326,Z7104,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3680,(R Z7222 u82 82),(R u1 Z201 1)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z4744 u76 76),Z7761,(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R u102 Z1899 102),(R Z5826 u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2776 u38 38),(R Z6776 u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z378,Z3880,(R Z7361 u58 58),Z378⟩,⟨(R Z1176 u88 88),Z4888,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2147,Z6118,Z2147,Z2147⟩,⟨Z2961,(R (R Z6866 u68 68) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z621 15),Z4138,(R Z7520 u88 88),(R u15 Z621 15)⟩,⟨Z1390,Z5070,Z1390,Z1390⟩,⟨Z2340,(R Z6422 u104 104),Z2340,Z2340⟩,⟨Z3219,(R Z6985 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z752 79),Z4458,Z7639,(R u79 Z752 79)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5314,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2547 49),(R Z6670 u58 58),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3434,Z7122,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R Z7151 u58 58),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4638,Z7674,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5400,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6719 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3733,(R (R Z7250 u82 82) u104 104),(R Z272 u38 38)⟩,⟨Z1074,Z4771,(R Z7814 u58 58),Z1074⟩,⟨Z1977,(R Z5954 u68 68),Z1977,Z1977⟩,⟨(R u63 Z2814 63),(R (R (R Z6805 u58 58) u68 68) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4018,Z7440,(R u65 Z452 65)⟩,⟨(R u32 Z1202 32),(R Z4930 u76 76),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2179,(R (R Z6206 u82 82) u104 104),Z2179,Z2179⟩,⟨Z3079,(R Z6902 u82 82),Z3079,Z3079⟩⟩,⟨⟨Z692,Z4222,(R (R Z7549 u88 88) u104 104),Z692⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),Z5135,(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R u112 (R u102 Z2385 102) 112),Z6526,(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩,⟨(R u63 Z3244 63),(R Z7041 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3559,(R Z7177 u82 82),(R u1 Z40 1)⟩,⟨Z965,Z4674,Z7702,Z965⟩,⟨(R Z1815 u100 100),Z5451,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2695 u124 124),(R Z6738 u68 68),(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨Z294,Z3813,(R (R Z7276 u82 82) u104 104),Z294⟩,⟨Z1090,(R Z4797 u124 124),(R Z7845 u58 58),Z1090⟩,⟨(R u36 Z2037 36),(R Z6011 u68 68),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2872,(R (R Z6822 u68 68) u104 104),Z2872,Z2872⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4058 u76 76),(R (R Z7473 u58 58) u104 104),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1289 26),(R Z4963 u76 76),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2219,Z6314,Z2219,Z2219⟩,⟨(R u127 Z3152 127),Z6937,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z715,(R Z4306 u124 124),(R Z7577 u58 58),Z715⟩,⟨Z1490,Z5205,Z1490,Z1490⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R Z6575 u104 104),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨(R u63 Z3269 63),(R Z7085 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,(R (R Z7203 u82 82) u88 88),(R u65 Z129 65)⟩,⟨Z982,(R Z4724 u124 124),(R Z7734 u104 104),Z982⟩,⟨(R u36 Z1833 36),Z5507,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2739 113),(R (R Z6755 u68 68) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3861,(R Z7311 u88 88),(R u79 Z344 79)⟩,⟨(R Z1127 u82 82),Z4843,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2125,Z6066,Z2125,Z2125⟩,⟨Z2912,(R Z6846 u68 68),Z2912,Z2912⟩⟩,⟨⟨Z576,(R (R Z4116 u76 76) u124 124),(R Z7506 u88 88),Z576⟩,⟨Z1356,(R (R Z5045 u76 76) u124 124),Z1356,Z1356⟩,⟨(R u36 Z2257 36),(R (R Z6374 u88 88) u104 104),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3201,(R Z6964 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z735 15),(R Z4362 u124 124),(R Z7615 u104 104),(R u15 Z735 15)⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z5256 u124 124),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u113 Z2532 113),(R Z6631 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3372,Z7109,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3686,(R Z7227 u82 82),(R u65 Z226 65)⟩,⟨Z1023,(R (R Z4749 u76 76) u124 124),(R Z7767 u58 58),Z1023⟩,⟨(R u102 Z1955 102),(R Z5835 u124 124),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2781,(R Z6782 u68 68),Z2781,Z2781⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z3884,(R Z7396 u58 58),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1181,Z4893,Z1181,Z1181⟩,⟨(R Z2159 u58 58),(R Z6142 u104 104),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R Z6873 u58 58) u68 68),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z646 79),Z4158,(R Z7525 u88 88),(R u79 Z646 79)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z5075,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R Z2345 u111 111),Z6438,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3223,Z6999,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z759 15),Z4484,Z7643,(R u15 Z759 15)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5321,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2569 113),Z6682,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3452,Z7126,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3525,(R Z7156 u104 104),(R u65 Z27 65)⟩,⟨Z938,Z4648,(R Z7684 u58 58),Z938⟩,⟨(R u36 Z1726 36),Z5405,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2645,(R Z6723 u68 68),Z2645,Z2645⟩⟩,⟨⟨Z281,Z3742,(R (R Z7256 u58 58) u82 82),Z281⟩,⟨Z1078,Z4778,(R Z7824 u104 104),Z1078⟩,⟨Z2001,(R Z5970 u68 68),Z2001,Z2001⟩,⟨(R u127 Z2837 127),(R Z6809 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u26 Z462 26),Z4026,(R Z7446 u104 104),(R u26 Z462 26)⟩,⟨(R u26 Z1241 26),(R Z4939 u76 76),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2183,(R Z6222 u82 82),Z2183,Z2183⟩,⟨(R Z3093 u58 58),(R Z6907 u82 82),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z696,Z4254,(R (R Z7556 u58 58) u88 88),Z696⟩,⟨(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),Z5175,(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R u112 (R u102 Z2389 102) 112),Z6539,(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨(R u127 Z3250 127),(R Z7048 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,(R (R Z7188 u82 82) u88 88),(R u1 Z44 1)⟩,⟨Z970,(R Z4688 u124 124),Z7709,Z970⟩,⟨(R u36 Z1821 36),(R Z5486 u124 124),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z6742 u68 68),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R u15 Z308 15),Z3823,(R Z7284 u82 82),(R u15 Z308 15)⟩,⟨Z1094,Z4805,(R Z7851 u58 58),Z1094⟩,⟨Z2083,(R Z6023 u68 68),Z2083,Z2083⟩,⟨Z2880,(R (R Z6828 u58 58) u68 68),Z2880,Z2880⟩⟩,⟨⟨Z512,(R Z4072 u76 76),(R Z7490 u88 88),Z512⟩,⟨(R u26 Z1294 26),(R Z4986 u76 76),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2237 u111 111),Z6334,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3163 127),(R Z6946 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z719,Z4318,Z7585,Z719⟩,⟨Z1496,Z5215,Z1496,Z1496⟩,⟨(R u49 Z2509 49),Z6594,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7090 u88 88),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨Z158,Z3637,(R (R (R Z7208 u82 82) u88 88) u104 104),Z158⟩,⟨Z986,(R Z4732 u124 124),(R Z7741 u104 104),Z986⟩,⟨(R u36 Z1837 36),Z5693,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2750,(R (R Z6760 u68 68) u82 82),Z2750,Z2750⟩⟩,⟨⟨Z365,Z3866,(R Z7331 u58 58),Z365⟩,⟨Z1135,Z4878,Z1135,Z1135⟩,⟨Z2135,Z6082,Z2135,Z2135⟩,⟨(R u113 Z2943 113),(R Z6853 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z585,Z4125,(R Z7510 u88 88),Z585⟩,⟨Z1370,(R Z5055 u76 76),Z1370,Z1370⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z6394 u88 88),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3209,Z6973,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z742 79),Z4368,Z7627,(R u79 Z742 79)⟩,⟨(R u32 Z1516 32),(R Z5296 u124 124),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2536 113),(R Z6642 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3380,Z7114,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3697,(R Z7235 u82 82),(R u65 Z237 65)⟩,⟨Z1048,Z4753,(R Z7780 u104 104),Z1048⟩,⟨(R u102 Z1959 102),(R Z5841 u124 124),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2790,(R (R Z6793 u68 68) u88 88),Z2790,Z2790⟩⟩,⟨⟨Z406,Z3943,(R Z7401 u88 88),Z406⟩,⟨(R u32 Z1187 32),(R Z4901 u124 124),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2166,Z6162,Z2166,Z2166⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z6879 u68 68),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z657 79),Z4166,(R Z7529 u88 88),(R u79 Z657 79)⟩,⟨(R u32 Z1400 32),Z5082,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2355,Z6451,Z2355,Z2355⟩,⟨Z3227,(R Z7009 u104 104),Z3227,Z3227⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4494,Z7648,(R u32 (R u15 Z764 15) 32)⟩,⟨(R u32 Z1617 32),Z5345,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2575 113),Z6694,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3460,(R Z7130 u104 104),Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36913 ok36913)
