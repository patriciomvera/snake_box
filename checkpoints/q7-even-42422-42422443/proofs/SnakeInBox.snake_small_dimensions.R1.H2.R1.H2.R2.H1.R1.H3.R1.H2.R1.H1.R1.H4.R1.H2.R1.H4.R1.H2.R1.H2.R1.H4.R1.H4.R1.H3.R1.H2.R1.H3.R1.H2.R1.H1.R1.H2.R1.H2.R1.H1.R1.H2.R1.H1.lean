import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s31485 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227987) (lf 8707908131370195288106) (lf 57349)) (node (lf 1368103) (lf 8264979100320919928860) (lf 1368103) (lf 1368103)) (node (lf 1035941177349128326) (lf 16643981388) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449731119) (lf 1004413780866187334) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033271307) (lf 10939662360) (lf 1099005860212703292) (lf 5033271307)) (node (lf 61026049810471) (lf 1008900880974053420) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470512453668770955282) (lf 1004410478170505224) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577781975) (lf 8707529810309797806088) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187981) (lf 9664200720) (lf 1187981) (lf 1187981)) (node (lf 93694038668630720082395158) (lf 1116991671687970868) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 105181121531399715726917660) (lf 990873288258060308) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1007727) (lf 7231790286609372577804) (lf 1007727) (lf 1007727))) (node (node (lf 8043618171440365453450) (lf 4832362520) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504349) (lf 7516782656) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047274567) (lf 1044957721042681906) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 7453313349478921994260) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 9002902918560800620594) (lf 7158066364012550996100)) (node (lf 319497) (lf 1116978477548503068) (lf 319497) (lf 319497)) (node (lf 58829979639883) (lf 119860592590926) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986913395) (lf 1044946177043005514) (lf 7986913395) (lf 7986913395))) (node (node (lf 42334217707533) (lf 98966985769012) (lf 8707809067571555745862) (lf 42334217707533)) (node (lf 1409168) (lf 9298167914032467279916) (lf 1409168) (lf 1409168)) (node (lf 1108007568553951382) (lf 1098953083654496264) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641238713) (lf 8707628889501600137224) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161240211) (lf 837755296490422296) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 963869283820683316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843423) (lf 882796792805621798) (lf 1843423) (lf 1843423)) (node (lf 2023615) (lf 801717703512834060) (lf 2023615) (lf 2023615))) (node (node (lf 121506572181645) (lf 136347495497752) (lf 121506572181645) (lf 121506572181645)) (node (lf 95509714830349899919687724) (lf 917568) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 8121032807) (lf 990893079467360312) (lf 8121032807) (lf 8121032807)) (node (lf 3277107) (lf 8560181044298291658772) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 7305793459875714990136) (lf 13221601413)) (node (lf 10994736874783114616842) (lf 6641611587432091074604) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 42336231399437) (lf 16643981424) (lf 42336231399437) (lf 42336231399437)) (node (lf 16309182643) (lf 1044957723861254236) (lf 16309182643) (lf 16309182643))) (node (node (lf 774698310208405636) (lf 119857706909760) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8929061901273685835922) (lf 927837185985052718) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794139) (lf 882810539720867852) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 8560117987306438590472) (lf 16846315739) (lf 16846315739))) (node (node (lf 98966046916740) (lf 95661806960664) (lf 98966046916740) (lf 98966046916740)) (node (lf 3825639449) (lf 12214403126) (lf 3825639449) (lf 3825639449)) (node (lf 1892581) (lf 1099000915765919782) (lf 1892581) (lf 1892581)) (node (lf 17249018081) (lf 1098955282677465100) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319055) (lf 1117010363385823256) (lf 1319055) (lf 1319055)) (node (lf 11806492703664705568800) (lf 123151745384520) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846266603) (lf 111057050353724) (lf 16846266603) (lf 16846266603)) (node (lf 3408193) (lf 8117396146029278461990) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 891820483057057852) (lf 7305658333200028598407)) (node (lf 3020251149) (lf 94562832351276) (lf 3020251149) (lf 3020251149)) (node (lf 13893165199) (lf 1004384089891045384) (lf 13893165199) (lf 13893165199)) (node (lf 139104664461493) (lf 630578718649188360) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11745222795) (lf 79169132363792) (lf 11745222795) (lf 11745222795)) (node (lf 7852236853) (lf 8264961099116549947444) (lf 7852236853) (lf 7852236853)) (node (lf 9224371956933029609626) (lf 1098983321835044876) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245805) (lf 9002893888271801679880) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3825410069) (lf 837769590141796376) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665754) (lf 963872580610621498) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852630117) (lf 1062942977796333610) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 9003056020057410568204) (lf 3375377) (lf 3375377))) (node (node (lf 2214797329) (lf 9297933718055750565916) (lf 2214797329) (lf 2214797329)) (node (lf 13222035588) (lf 117655261069384) (lf 13222035588) (lf 13222035588)) (node (lf 110016824881924623630630956) (lf 1004413780731969604) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3293511) (lf 8707908129171172032550) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3178841) (lf 9002839868166017318962) (lf 155659)) (node (lf 56628540203047) (lf 85766739329052) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259987013) (lf 117655261069388) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911023) (lf 1004423676470984774) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403029131) (lf 89620667564060) (lf 9002902928456405270596) (lf 10403029131)) (node (lf 11745452199) (lf 113261241024556) (lf 11745452199) (lf 11745452199)) (node (lf 1089990970954113218) (lf 909801897895477256) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2039929) (lf 747672308961034248) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 1008885487811231760) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 1008905279020531764) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766813) (lf 1062930883168428052) (lf 139103053766813) (lf 139103053766813)) (node (lf 115457138689183988937637950) (lf 9002677717688710758412) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537050976269) (lf 119852807749656) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 622656) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040927463) (lf 105015708975160) (lf 16040927463) (lf 16040927463)) (node (lf 3326245) (lf 9002839851673342902292) (lf 3326245) (lf 3326245)))) (node (node (node (lf 73733) (lf 3490145) (lf 8560280139982768406578) (lf 73733)) (node (lf 7046750217) (lf 85769423781916) (lf 7046750217) (lf 7046750217)) (node (lf 99740291233316286277107722) (lf 8043744299713359953998) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7986896979) (lf 1062960569982378058) (lf 7986896979) (lf 7986896979))) (node (node (lf 81000834017453136398098442) (lf 100066497495094) (lf 8560280153176907939914) (lf 81000834017453136398098442)) (node (lf 11289668611578937106450) (lf 810743595270570030) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 8120967255) (lf 1004384090159480844) (lf 8120967255) (lf 8120967255)) (node (lf 1153058410315284664) (lf 7305712368694143107080) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 29139004497941) (lf 981870486713761816) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825655861) (lf 837769590544482358) (lf 3825655861) (lf 3825655861)) (node (lf 1843297) (lf 909832139229970470) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 828739301277106188) (lf 2105473) (lf 2105473))) (node (node (lf 990879889489084556) (lf 7516815384) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 532543) (lf 1008926169741606976) (lf 532543) (lf 532543)) (node (lf 8121032777) (lf 1062954527768805432) (lf 8121032777) (lf 8121032777)) (node (lf 3359031) (lf 8707773011286746021908) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 8707746009480191049784) (lf 2617319431)) (node (lf 129204361732267) (lf 810742495222071340) (lf 129204361732267) (lf 129204361732267)) (node (lf 59929625468997) (lf 9150593984532266614870) (lf 59929625468997) (lf 59929625468997)) (node (lf 13724936103172250681444) (lf 1062977068226936936) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1171471) (lf 138549404860480) (lf 1171471) (lf 1171471)) (node (lf 64325255864371) (lf 113261375242286) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733439179) (lf 909832137485139980) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 891787497708158984) (lf 16846119099) (lf 16846119099))) (node (node (lf 3691192343) (lf 1116988373152940056) (lf 3691192343) (lf 3691192343)) (node (lf 8120705081) (lf 113261912113206) (lf 8120705081) (lf 8120705081)) (node (lf 1925351) (lf 93464864194602) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 8560172032700990390284) (lf 3195139) (lf 3195139))) (node (node (lf 1269903) (lf 1117015860944044056) (lf 1269903) (lf 1269903)) (node (lf 680003) (lf 13825065032) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 127556167467068) (lf 16040943787) (lf 16040943787)) (node (lf 3522881) (lf 882796790993616934) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40133852274697) (lf 3383707) (lf 1062957271447273532) (lf 40133852274697)) (node (lf 59926403964941) (lf 1116987273641459756) (lf 59926403964941) (lf 59926403964941)) (node (lf 1835214) (lf 860280996443275272) (lf 1835214) (lf 1835214)) (node (lf 1117027414004498612) (lf 8117197971152999383048) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 13892968591) (lf 702640711002193936) (lf 13892968591) (lf 13892968591)) (node (lf 101716973740181) (lf 837768491838160948) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725987057755) (lf 1004396185324437524) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719069) (lf 9002902895471056437256) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6107144219) (lf 12214255640) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109995) (lf 117660227125306) (lf 138001260109995) (lf 138001260109995)) (node (lf 958565) (lf 860288695843356722) (lf 958565) (lf 958565)) (node (lf 3522833) (lf 8560036929110215540756) (lf 3522833) (lf 3522833))) (node (node (lf 6509830161) (lf 6862999529118679597084) (lf 6509830161) (lf 6509830161)) (node (lf 1630279) (lf 1117015860944044104) (lf 1630279) (lf 1630279)) (node (lf 110016824881924623227781164) (lf 990899676537126980) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3195211) (lf 828755793951522858) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204357) (lf 3342681) (lf 1044932977064640562) (lf 1204357)) (node (lf 127005338427527) (lf 1008892084880932892) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259986953) (lf 1135026961187029068) (lf 57729259986953) (lf 57729259986953)) (node (lf 70926084186217) (lf 1062958370959122502) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13624270987) (lf 927848737165393964) (lf 9002920942854914785348) (lf 13624270987)) (node (lf 16040452263) (lf 123156845821996) (lf 16040452263) (lf 16040452263)) (node (lf 8929206034056095482002) (lf 990866691188293640) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121131065) (lf 8560036922513145774088) (lf 8121131065) (lf 8121131065))) (node (node (lf 5570453523) (lf 113259361976336) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669463) (lf 98963563315252) (lf 135802102669463) (lf 135802102669463)) (node (lf 1135030266232520860) (lf 860280998456541222) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105567) (lf 8560036924712169029644) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736280084) (lf 138546787123224) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738221912093) (lf 7516815424) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040911047) (lf 882806688410271800) (lf 16040911047) (lf 16040911047)) (node (lf 3260715) (lf 1062930883168141332) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630618117) (lf 3195235) (lf 9003074055346641010738) (lf 4630618117)) (node (lf 7046897673) (lf 123155772080156) (lf 7046897673) (lf 7046897673)) (node (lf 129206509461643) (lf 136353804124246) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577896691) (lf 990907373118521426) (lf 16577896691) (lf 16577896691))) (node (node (lf 95117487743115) (lf 927843788759089210) (lf 9003074068540780544074) (lf 95117487743115)) (node (lf 102816619602099) (lf 95662343979054) (lf 102816619602099) (lf 102816619602099)) (node (lf 8120885273) (lf 860280996711710732) (lf 8120885273) (lf 8120885273)) (node (lf 2056315) (lf 8560090965708674318344) (lf 2056315) (lf 2056315))) (node (node (lf 10182836929063844724740) (lf 810742494416699416) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737953558553) (lf 100060390490166) (lf 35737953558553) (lf 35737953558553)) (node (lf 1153045214564941984) (lf 990896932522786854) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034801) (lf 8560117989505461846028) (lf 8658034801) (lf 8658034801))) (node (node (lf 778273) (lf 1117005965339246616) (lf 778273) (lf 778273)) (node (lf 1564859) (lf 1135030259721961536) (lf 1564859) (lf 1564859)) (node (lf 136355080093924) (lf 1098979471933562936) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391803) (lf 9003074038853966594068) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134560903) (lf 3277173) (lf 8560199078488010473528) (lf 10134560903)) (node (lf 129205167055019) (lf 8043591158634331406380) (lf 129205167055019) (lf 129205167055019)) (node (lf 12249124504285601153092) (lf 1117015860944175200) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13724936101522781798452) (lf 1099005867393450088) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5301739535) (lf 123156241842248) (lf 5301739535) (lf 5301739535)) (node (lf 3557187605) (lf 136351119769646) (lf 3557187605) (lf 3557187605)) (node (lf 121510733373595) (lf 990896930777956364) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926889492541) (lf 1044909887320457224) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14429642899) (lf 98960878764056) (lf 14429642899) (lf 14429642899)) (node (lf 12416630964) (lf 102259413745722) (lf 12416630964) (lf 12416630964)) (node (lf 1925283) (lf 1004410480452206634) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 8117477196528920117260) (lf 3318163) (lf 3318163))) (node (node (lf 1564823) (lf 1135043453861691416) (lf 1564823) (lf 1564823)) (node (lf 1728707) (lf 14362001480) (lf 1728707) (lf 1728707)) (node (lf 9224444023324234301610) (lf 129749620613180) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227973) (lf 1098969576328626214) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79174032212100) (lf 89620666875928) (lf 1044946171204288572) (lf 79174032212100)) (node (lf 59927477723149) (lf 11543314476) (lf 59927477723149) (lf 59927477723149)) (node (lf 1835152) (lf 860288693024784392) (lf 1835152) (lf 1835152)) (node (lf 8121147447) (lf 6124985639985762959368) (lf 8121147447) (lf 8121147447))) (node (node (lf 1224996691971784712) (lf 94567664025616) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 101167217918100) (lf 9297996781644673400884) (lf 101167217918100) (lf 101167217918100)) (node (lf 68725718605853) (lf 122605479100436) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606975724) (lf 8707809033486695284744) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10537361547) (lf 1116992771199516696) (lf 10537361547) (lf 10537361547)) (node (lf 1126004372998078634) (lf 8265123232001670463546) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15638241477) (lf 882810542271004722) (lf 15638241477) (lf 15638241477)) (node (lf 3326229) (lf 6789203541226405904404) (lf 3326229) (lf 3326229))) (node (node (lf 15100813457) (lf 8264952078723155656732) (lf 15100813457) (lf 15100813457)) (node (lf 98530627489893313900199942) (lf 13825065036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1135037413930598572) (lf 1044942872669577284) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3342667) (lf 1044928579018129450) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335431) (lf 3178845) (lf 7748515314347014651954) (lf 1335431)) (node (lf 1035923583015338118) (lf 85767007830044) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028745) (lf 136347495825484) (lf 7047028745) (lf 7047028745)) (node (lf 1657395039200723052) (lf 1004418179181199434) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 7453250302387237781643) (lf 94568939651116) (lf 8707908145663846449220) (lf 7453250302387237781643)) (node (lf 1425580) (lf 8265123224305089069100) (lf 1425580) (lf 1425580)) (node (lf 135804116164807) (lf 1062954524547579912) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554745) (lf 765686707470549000) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161191059) (lf 138548129792016) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 123157382692916) (lf 135801968320663) (lf 135801968320663)) (node (lf 794719) (lf 1004403883113906214) (lf 794719) (lf 794719)) (node (lf 2056415) (lf 7453250294686092181516) (lf 2056415) (lf 2056415))) (node (node (lf 121506572230797) (lf 117653516124184) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570810925) (lf 1117005965339246656) (lf 68723570810925) (lf 68723570810925)) (node (lf 15503777959) (lf 909832140437930040) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 8117450179329202356244) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9463472261) (lf 3244397) (lf 990893079265771576) (lf 9463472261)) (node (lf 32438747488267) (lf 9298167905236374257692) (lf 32438747488267) (lf 32438747488267)) (node (lf 1053962173196812426) (lf 136354072559706) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880275) (lf 1062964968028889170) (lf 16577880275) (lf 16577880275))) (node (node (lf 95118293082253) (lf 1135009371618508858) (lf 95118293082253) (lf 95118293082253)) (node (lf 6863008549520194945170) (lf 1135002771931004974) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8120770585) (lf 860288693293219852) (lf 8120770585) (lf 8120770585)) (node (lf 16980599027) (lf 7305739390291907379208) (lf 16980599027) (lf 16980599027))) (node (node (lf 99516339626117) (lf 94563100622872) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279136281) (lf 100063074844726) (lf 66524279136281) (lf 66524279136281)) (node (lf 876647) (lf 1062954526560845862) (lf 876647) (lf 876647)) (node (lf 8657969217) (lf 909804095509331980) (lf 8657969217) (lf 8657969217))) (node (node (lf 778255) (lf 917528) (lf 778255) (lf 778255)) (node (lf 11806208975238779568160) (lf 113254932774984) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742795) (lf 122608700391484) (lf 7315742795) (lf 7315742795)) (node (lf 3244349) (lf 7231925408891845099558) (lf 3244349) (lf 3244349)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 9003002001051137835064) (lf 13355835527)) (node (lf 8633913990596238000266) (lf 819749695013699628) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893198023) (lf 860264503768612872) (lf 13893198023) (lf 13893198023)) (node (lf 139104664576181) (lf 5460866824533992112136) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731956875) (lf 14362894422) (lf 9731956875) (lf 9731956875)) (node (lf 3825639445) (lf 819754092523339828) (lf 3825639445) (lf 3825639445)) (node (lf 138003407855771) (lf 1044912086343999500) (lf 138003407855771) (lf 138003407855771)) (node (lf 68726792364093) (lf 7453367386077380771848) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 963870385950048390) (lf 1008905279020367896) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16644513972) (lf 102262098100282) (lf 16644513972) (lf 16644513972)) (node (lf 7315726437) (lf 990885382885965866) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 8560235083095773691916) (lf 3178765) (lf 3178765))) (node (node (lf 2214830105) (lf 774704902646890524) (lf 2214830105) (lf 2214830105)) (node (lf 97926681079912863791333380) (lf 16643981384) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68727060930637) (lf 891820484734795844) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162439) (lf 8707745999584586399782) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9664798854) (lf 13086851096) (lf 1044956066809086012) (lf 9664798854)) (node (lf 15906218125) (lf 1135001672419442732) (lf 15906218125) (lf 15906218125)) (node (lf 63227757748243) (lf 105012487749640) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130775) (lf 7231790284410349322248) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731940489) (lf 98965710602256) (lf 9731940489) (lf 9731940489)) (node (lf 134152566751380) (lf 12080119860) (lf 134152566751380) (lf 134152566751380)) (node (lf 68725718491165) (lf 909808494965243924) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153060609204256988) (lf 9003056017858387312648) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14698111123) (lf 12482723864) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026797) (lf 9298276008120105762874) (lf 35738222026797) (lf 35738222026797)) (node (lf 1099008067021611204) (lf 1004411580500721714) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3473695) (lf 9002812830075578630164) (lf 3473695) (lf 3473695))) (node (node (lf 1466531) (lf 100066027552796) (lf 1466531) (lf 1466531)) (node (lf 127008023109831) (lf 14362001484) (lf 127008023109831) (lf 127008023109831)) (node (lf 138554371768492) (lf 1098986074036666436) (lf 138554371768492) (lf 138554371768492)) (node (lf 3490127) (lf 8707746001783609655338) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 90117) (lf 3277139) (lf 828760191998033970) (lf 90117)) (node (lf 3691372583) (lf 837755300114546716) (lf 3691372583) (lf 3691372583)) (node (lf 1035945575395639430) (lf 16912449612) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943823) (lf 945864779774967878) (lf 16040943823) (lf 16040943823))) (node (node (lf 2885902347) (lf 837759151358033948) (lf 7453376426261984362564) (lf 2885902347)) (node (lf 11142328850567594852390) (lf 94565516804140) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102158438020456222074355730) (lf 891817738707189768) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781943) (lf 9002677715489687502856) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187977) (lf 1116971880478670864) (lf 1187977) (lf 1187977)) (node (lf 93696104730989123407855638) (lf 1135006070465888308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839492374438441746460) (lf 1004423673115541524) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 1007711) (lf 7453151215494289850380) (lf 1007711) (lf 1007711))) (node (node (lf 1286173) (lf 5100797976) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 136347495497792) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047274535) (lf 1062947375842844722) (lf 7047274535) (lf 7047274535)) (node (lf 3227941) (lf 8117396136133673811988) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3375457) (lf 8560199075189475590194) (lf 1089541)) (node (lf 860199) (lf 1134992876326420508) (lf 860199) (lf 860199)) (node (lf 99740291233317385855918146) (lf 123159127523406) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8255348851) (lf 1044946171204460618) (lf 8255348851) (lf 8255348851))) (node (node (lf 42334217805837) (lf 98966985867316) (lf 8560280150977884684358) (lf 42334217805837)) (node (lf 1466419) (lf 6715425586424339398702) (lf 1466419) (lf 1466419)) (node (lf 1108007568553853078) (lf 1099000913752653832) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956185273) (lf 6789203534629336137736) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161436819) (lf 85766202163224) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 1008905280094470196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 1004410480183771174) (lf 1827035) (lf 1827035)) (node (lf 1958111) (lf 7231925394598193938444) (lf 1958111) (lf 1958111))) (node (node (lf 720662262378037388) (lf 138546787188760) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 95509714816837451367415836) (lf 16643981376) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7584161893) (lf 1044940129259290680) (lf 7584161893) (lf 7584161893)) (node (lf 3309875) (lf 9002902902068126203924) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13221666949) (lf 3375473) (lf 7453367412465659838520) (lf 13221666949)) (node (lf 10994736881380184383498) (lf 95669054717996) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 59929625469003) (lf 16912449648) (lf 59929625469003) (lf 59929625469003)) (node (lf 9224480056519836713138) (lf 1062970465587028060) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 774704907479523466) (lf 123156241842240) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1482805) (lf 11677564974) (lf 1482805) (lf 1482805)) (node (lf 51133398278219) (lf 882782499154460684) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 8707691939896383438856) (lf 16846315707) (lf 16846315707))) (node (node (lf 810733704834072708) (lf 95662343831576) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8120639541) (lf 963870381587365942) (lf 8120639541) (lf 8120639541)) (node (lf 1925349) (lf 1004400584847409194) (lf 1925349) (lf 1925349)) (node (lf 141304157634784) (lf 7305793435686459179020) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1564833) (lf 1008926169741606936) (lf 1564833) (lf 1564833)) (node (lf 565315) (lf 7516815432) (lf 565315) (lf 565315)) (node (lf 15906726091) (lf 122609103093820) (lf 15906726091) (lf 15906726091)) (node (lf 3440961) (lf 8560118003799113007142) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122313) (lf 3416479) (lf 909834881834975292) (lf 1122313)) (node (lf 7315234859) (lf 94563100786732) (lf 7315234859) (lf 7315234859)) (node (lf 16040714383) (lf 860278797419986952) (lf 16040714383) (lf 16040714383)) (node (lf 1135043461982863588) (lf 7231754255613330292744) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892706443) (lf 79169937670160) (lf 13892706443) (lf 13892706443)) (node (lf 64325524299797) (lf 9150404814656219037748) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956382669815962) (lf 1098955282677751820) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245789) (lf 7748524298456525225992) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3825410057) (lf 100059853537304) (lf 3825410057) (lf 3825410057)) (node (lf 94905178124558541550600218) (lf 1135009369000837178) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693637) (lf 1062972119015325738) (lf 7315693637) (lf 7315693637)) (node (lf 3440913) (lf 9003074034455920082956) (lf 3440913) (lf 3440913))) (node (node (lf 4362346521) (lf 783712101364776988) (lf 4362346521) (lf 4362346521)) (node (lf 125357547602052) (lf 1117010363385823304) (lf 125357547602052) (lf 125357547602052)) (node (lf 110016382146554406048989228) (lf 945863686705791044) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3342663) (lf 9003056034351061729318) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 9518817189505810874372) (lf 3211609) (lf 882803388063383602) (lf 9518817189505810874372)) (node (lf 10847144912193109417990) (lf 85767007764508) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 40136939708425) (lf 1117010363385823308) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040714415) (lf 1044943978019749958) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476770955) (lf 810742501865848876) (lf 8117477227315245695044) (lf 11476770955)) (node (lf 11745452175) (lf 8043708252224643252268) (lf 11745452175) (lf 11745452175)) (node (lf 981902380672499858) (lf 1004413776705437704) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8658034805) (lf 7231871349203642138632) (lf 8658034805) (lf 8658034805))) (node (node (lf 1812111379) (lf 1134986279256653840) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669491) (lf 98963563282484) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218653) (lf 1062972117538930708) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105595) (lf 6789149493632830849036) (lf 2105595) (lf 2105595))) (node (node (lf 51129237020685) (lf 123151745286168) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738221977645) (lf 117653516156992) (lf 35738221977645) (lf 35738221977645)) (node (lf 16577798375) (lf 101161445589048) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 882786895388966932) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 9003001997752602951730) (lf 4630585349)) (node (lf 466953) (lf 1116978477548535836) (lf 466953) (lf 466953)) (node (lf 99740291233317385788735498) (lf 119861129461846) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986896947) (lf 1062972121162809418) (lf 7986896947) (lf 7986896947))) (node (node (lf 81000834017453136196747268) (lf 100066497790006) (lf 8707854105766852788298) (lf 81000834017453136196747268)) (node (lf 11289920815357227335731) (lf 810743595539005486) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 6510272537) (lf 860278797688422412) (lf 6510272537) (lf 6510272537)) (node (lf 1121531563521933496) (lf 7453286321284087955464) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 83417800140907063963435012) (lf 1008892084880637976) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772813337) (lf 837769591081353270) (lf 31339772813337) (lf 31339772813337)) (node (lf 12987084341976450695200) (lf 1004413778718703654) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067569) (lf 7231952416195958210572) (lf 8658067569) (lf 8658067569))) (node (node (lf 990878240020267148) (lf 136347495530520) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516155) (lf 119854284357696) (lf 516155) (lf 516155)) (node (lf 136355080093924) (lf 1062950674377728056) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424567) (lf 8707854076080038838292) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764803079) (lf 3506545) (lf 9002893914660080746552) (lf 4764803079)) (node (lf 102815948431499) (lf 810742496027377708) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132458639373) (lf 1117010363386036310) (lf 51132458639373) (lf 51132458639373)) (node (lf 112434676557187077582389300) (lf 1062977062656868447) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1140973579) (lf 10939367496) (lf 1140973579) (lf 1140973579)) (node (lf 4094074931) (lf 119858445107246) (lf 4094074931) (lf 4094074931)) (node (lf 138003542139091) (lf 909804096918732812) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 909801896486076424) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838675991) (lf 1135002771930857496) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023577) (lf 119858981978166) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990887) (lf 122606955495466) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 8707745985290935238668) (lf 3219847) (lf 3219847))) (node (node (lf 1564827) (lf 1135030259721961496) (lf 1564827) (lf 1564827)) (node (lf 1614019) (lf 963883575726948424) (lf 1614019) (lf 1614019)) (node (lf 16846250187) (lf 127550328922172) (lf 16846250187) (lf 16846250187)) (node (lf 3547567) (lf 945847186716327974) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4899086345) (lf 3441023) (lf 1098986069003108412) (lf 4899086345)) (node (lf 4094009357) (lf 1135001672419377196) (lf 4094009357) (lf 4094009357)) (node (lf 15034073232) (lf 765686709819359240) (lf 15034073232) (lf 15034073232)) (node (lf 1135041812513980596) (lf 8559919828922833928200) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1187857) (lf 702640711539064848) (lf 1187857) (lf 1187857)) (node (lf 134702591025331) (lf 102266661453876) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332555816989) (lf 801722103908155412) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224653533) (lf 8560199052099731406856) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3959644179) (lf 963870381587218456) (lf 3959644179) (lf 3959644179)) (node (lf 138001260109979) (lf 123157785346106) (lf 138001260109979) (lf 138001260109979)) (node (lf 827461) (lf 105015306321970) (lf 827461) (lf 827461)) (node (lf 3178773) (lf 9002758786880050085908) (lf 3178773) (lf 3178773))) (node (node (lf 6510092321) (lf 810733699129049116) (lf 6510092321) (lf 6510092321)) (node (lf 47834058006599) (lf 1135030259721961544) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104127639725) (lf 1004423676336767044) (lf 139104127639725) (lf 139104127639725)) (node (lf 3244363) (lf 8560118005998136262698) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1098976173398392882) (lf 1335429)) (node (lf 127005875298439) (lf 85769423683612) (lf 127005875298439) (lf 127005875298439)) (node (lf 7047028805) (lf 123152819290188) (lf 7047028805) (lf 7047028805)) (node (lf 13577380161132323242088) (lf 1062972120894373958) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11476885643) (lf 11544059948) (lf 8560235113882099269700) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 11543642156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 1044940126038065160) (lf 1761367) (lf 1761367)) (node (lf 8121032761) (lf 8707610875103090622472) (lf 8121032761) (lf 8121032761))) (node (node (lf 10134659219) (lf 117657408552976) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 1135006070465986612) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135030266232520860) (lf 860285396503117862) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105535) (lf 6789167508031340363788) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736280076) (lf 5100863512) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311917) (lf 136347495530560) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040911015) (lf 1004410481391730744) (lf 16040911015) (lf 16040911015)) (node (lf 3309867) (lf 1098959680723976212) (lf 3309867) (lf 3309867)))) (node (node (node (lf 172037) (lf 3260771) (lf 882806686598266936) (lf 172037)) (node (lf 1333122668064718856) (lf 10469900316) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 1053962173398212802) (lf 138552827412566) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846332147) (lf 1004423677276291154) (lf 16846332147) (lf 16846332147))) (node (node (lf 95118293049483) (lf 981886984287633466) (lf 8707908153360427843666) (lf 95118293049483)) (node (lf 100617462112403) (lf 11677466670) (lf 100617462112403) (lf 100617462112403)) (node (lf 8120967241) (lf 765688908842614796) (lf 8120967241) (lf 8120967241)) (node (lf 8389615707) (lf 9002812823478508863496) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182836931262867980292) (lf 819749693805658136) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524816023607) (lf 100060658925622) (lf 66524816023607) (lf 66524816023607)) (node (lf 843877) (lf 990883183862710310) (lf 843877) (lf 843877)) (node (lf 8658034785) (lf 8707691942095406694412) (lf 8658034785) (lf 8658034785))) (node (node (lf 221199) (lf 14362001432) (lf 221199) (lf 221199)) (node (lf 1564855) (lf 136347495825472) (lf 1564855) (lf 1564855)) (node (lf 16644907238) (lf 1099000916973879352) (lf 16644907238) (lf 16644907238)) (node (lf 3506491) (lf 765703200144965670) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208302727) (lf 3309941) (lf 8707773031077955321912) (lf 11208302727)) (node (lf 6862972516324592599178) (lf 810742498443296812) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 1135030259722092640) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250566708) (lf 1099008064269221996) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 3154239499) (lf 622659) (lf 3154239499) (lf 3154239499)) (node (lf 7852171315) (lf 138550143057966) (lf 7852171315) (lf 7852171315)) (node (lf 138003542139035) (lf 990868890211549196) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727329366109) (lf 1062924286098374664) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159239) (lf 98961147199512) (lf 12282159239) (lf 12282159239)) (node (lf 136351858475188) (lf 102259682181178) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990819) (lf 891806191083634730) (lf 1990819) (lf 1990819)) (node (lf 3178761) (lf 8560199054298754662412) (lf 3178761) (lf 3178761))) (node (node (lf 1826967) (lf 6641602571436743295004) (lf 1826967) (lf 1826967)) (node (lf 1613893) (lf 14630469704) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 129757338239036) (lf 1941613) (lf 1941613)) (node (lf 3260741) (lf 7453367402570055188518) (lf 3260741) (lf 3260741)))) (node (node (node (lf 79174032212100) (lf 98966985670680) (lf 1062960569982206012) (lf 79174032212100)) (node (lf 11068532865973856059404) (lf 1008900880974020652) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1728595) (lf 828737104602660872) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 6567707497755597504520) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224996691971768328) (lf 8043555114444149587984) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 134152768102578) (lf 98960878862388) (lf 134152768102578) (lf 134152768102578)) (node (lf 68725987057741) (lf 882810540257738772) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153060609606975708) (lf 8560280116893024223240) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12550643867) (lf 1135007169977434136) (lf 12550643867) (lf 12550643867)) (node (lf 1126004372998078618) (lf 9298167921729048674362) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443613413) (lf 882803389875388466) (lf 16443613413) (lf 16443613413)) (node (lf 3424537) (lf 801722101559345172) (lf 3424537) (lf 3424537))) (node (node (lf 123156108116112) (lf 9297969746852769595420) (lf 123156108116112) (lf 123156108116112)) (node (lf 98531217785703672605851654) (lf 981897974504865868) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307833233580) (lf 1044957722250641476) (lf 130307833233580) (lf 130307833233580)) (node (lf 3391821) (lf 1062942977796046890) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204363) (lf 3244381) (lf 8117450195821876772914) (lf 1204363)) (node (lf 1035927981061849222) (lf 927827290380369948) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12101532526851584983048) (lf 138546787516492) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1657395039200723048) (lf 990902981514461258) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1155085) (lf 1135001675037114412) (lf 9003056050843736145988) (lf 1155085)) (node (lf 11678351504) (lf 981879284283686956) (lf 11678351504) (lf 11678351504)) (node (lf 118211661586583) (lf 1062924286098661384) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456441) (lf 7231889363602151653384) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013723795) (lf 9150548910053085855760) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 12080513076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 105014501015590) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 8117333081340843999244) (lf 2056383) (lf 2056383))) (node (node (lf 88521223348365) (lf 119852807815192) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570810909) (lf 14362001472) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870068535266164902) (lf 909828286174543928) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506479) (lf 8560172037099036901396) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10000343173) (lf 3260781) (lf 1044936275599523896) (lf 10000343173)) (node (lf 58827831894059) (lf 1116978477548830748) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058124478159274122) (lf 15033303136) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880243) (lf 1062972121699680338) (lf 16577880243) (lf 16577880243))) (node (node (lf 95118293049477) (lf 10939334720) (lf 95118293049477) (lf 95118293049477)) (node (lf 8929061901273753084066) (lf 95662612480046) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1549304248956272712) (lf 828739303625916428) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 16980599019) (lf 7453313342881852227592) (lf 16980599019) (lf 16980599019))) (node (node (lf 810733704834072708) (lf 11543085080) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362543157) (lf 1116992771199598646) (lf 4362543157) (lf 4362543157)) (node (lf 942183) (lf 1062972118746890278) (lf 942183) (lf 942183)) (node (lf 8657838145) (lf 990868890009960460) (lf 8657838145) (lf 8657838145))) (node (node (lf 86441664369572614215221262) (lf 16643981336) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705601592) (lf 622664) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742763) (lf 108858027065404) (lf 7315742763) (lf 7315742763)) (node (lf 3277117) (lf 9002812839971183280166) (lf 3277117) (lf 3277117)))) (node (node (node (lf 11208417415) (lf 3539321) (lf 8707908139066776682552) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 7896026213243641315372) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714443) (lf 630578720997998600) (lf 16040714443) (lf 16040714443)) (node (lf 139104933028069) (lf 6124949611188743929864) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956871) (lf 1335408) (lf 9731956871) (lf 9731956871)) (node (lf 7852204085) (lf 819754093060210740) (lf 7852204085) (lf 7852204085)) (node (lf 138003407790235) (lf 1044957718492545036) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672658419804) (lf 8117450172732132589576) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1677910037) (lf 98963563118616) (lf 1677910037) (lf 1677910037)) (node (lf 1531963) (lf 1116994970222854202) (lf 1531963) (lf 1531963)) (node (lf 7852597349) (lf 1004423674591936554) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 8560280119092047478796) (lf 3244301) (lf 3244301))) (node (node (lf 2214830097) (lf 774704902915325980) (lf 2214830097) (lf 2214830097)) (node (lf 11953940559313576148996) (lf 16912449608) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 68727060930605) (lf 1004411581708681284) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211591) (lf 9002893904764476096550) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9664798852) (lf 113260637044760) (lf 1062970465587003452) (lf 9664798852)) (node (lf 129753983303820) (lf 927836086473424940) (lf 129753983303820) (lf 129753983303820)) (node (lf 12470512453668972421186) (lf 74773166522376) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130743) (lf 7305577260705321746440) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731940489) (lf 837748700360425488) (lf 9731940489) (lf 9731940489)) (node (lf 134152768102548) (lf 981883680853590068) (lf 134152768102548) (lf 134152768102548)) (node (lf 12839492374438441861196) (lf 1004413777510744084) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1056891) (lf 9003074032256896827400) (lf 1056891) (lf 1056891))) (node (node (lf 12550627467) (lf 981886979388424216) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026781) (lf 5100863552) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 909824987639660594) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 828743699323617300) (lf 3490079) (lf 3490079))) (node (node (lf 434221) (lf 837755296893321244) (lf 434221) (lf 434221)) (node (lf 118211393151111) (lf 14630469708) (lf 118211393151111) (lf 118211393151111)) (node (lf 1957999) (lf 1098986069003329604) (lf 1957999) (lf 1957999)) (node (lf 3539279) (lf 8560181056392919564330) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 155653) (lf 3293523) (lf 7231952437086679138354) (lf 155653)) (node (lf 3154436103) (lf 9150422815860589019164) (lf 3154436103) (lf 3154436103)) (node (lf 8486466157489704943750) (lf 981902372551442508) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943791) (lf 1004418178912763974) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033517067) (lf 85766403784732) (lf 8560181070686570725444) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 1116987273641558060) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605361377491) (lf 891787499385962504) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 6272640657369000624136) (lf 16577650871) (lf 16577650871))) (node (node (lf 1319057) (lf 79169938063376) (lf 1319057) (lf 1319057)) (node (lf 93696104730989123407757334) (lf 98961147363380) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218715) (lf 1044916484390510612) (lf 139103322218715) (lf 139103322218715)) (node (lf 974959) (lf 8559955859918876213260) (lf 974959) (lf 974959))) (node (node (lf 15944730714125) (lf 113254932676632) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064438813) (lf 138546787188800) (lf 33539064438813) (lf 33539064438813)) (node (lf 7449927719) (lf 1062972119552196658) (lf 7449927719) (lf 7449927719)) (node (lf 3260709) (lf 8560117993903508357140) (lf 3260709) (lf 3260709)))) (node (node (node (lf 872488965) (lf 3408225) (lf 9002920932959310135346) (lf 872488965)) (node (lf 3825524745) (lf 10469605404) (lf 3825524745) (lf 3825524745)) (node (lf 99739700883462732043010058) (lf 13825343566) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7852679251) (lf 1044957722653294666) (lf 7852679251) (lf 7852679251))) (node (node (lf 80999653353768227677749252) (lf 1135006070465912884) (lf 8707908146763358076998) (lf 80999653353768227677749252)) (node (lf 32439284441139) (lf 6862999539014284247086) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798001593970114710) (lf 860268902083624972) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284712) (lf 801715504489578504) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 7748434236364146507923) (lf 85767007469592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 9298167918430513791028) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 891817740720455718) (lf 1827031) (lf 1827031)) (node (lf 1958079) (lf 8560090967907697573900) (lf 1958079) (lf 1958079))) (node (node (lf 8117288054694580748428) (lf 622616) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 95509714830349899516968988) (lf 16912449600) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8121098345) (lf 1044936275599810616) (lf 8121098345) (lf 8121098345)) (node (lf 3326259) (lf 8117477200926966628372) (lf 3326259) (lf 3326259)))) (node (node (node (lf 882786900221427845) (lf 3408241) (lf 8117450199120411656248) (lf 882786900221427845)) (node (lf 102816082665643) (lf 6715425585324827770924) (lf 102816082665643) (lf 102816082665643)) (node (lf 51132458688525) (lf 138555109113976) (lf 51132458688525) (lf 51132458688525)) (node (lf 2007157) (lf 1062972122370768988) (lf 2007157) (lf 2007157))) (node (node (lf 774704907278172292) (lf 10939662400) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3825639475) (lf 1008901980485681198) (lf 3825639475) (lf 3825639475)) (node (lf 104576584825608357357961242) (lf 891789698409218060) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 9002839845076273135624) (lf 16846250203) (lf 16846250203))) (node (node (lf 98966516703364) (lf 11677319192) (lf 98966516703364) (lf 98966516703364)) (node (lf 66524279119897) (lf 12214435894) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990885) (lf 828755796300333098) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 7453367388276404027404) (lf 3162371) (lf 3162371))) (node (node (lf 1826977) (lf 1135026961187029016) (lf 1826977) (lf 1826977)) (node (lf 581699) (lf 136347495530568) (lf 581699) (lf 581699)) (node (lf 15906726059) (lf 122609640030268) (lf 15906726059) (lf 15906726059)) (node (lf 3473729) (lf 8707691956389057855526) (lf 3473729) (lf 3473729)))) (node (node (node (lf 40133315338247) (lf 3506557) (lf 990899676335603772) (lf 40133315338247)) (node (lf 33538124898317) (lf 11543248940) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092016033906830) (lf 747672311309844488) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298276040563618513076) (lf 7305541231908302716936) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11745222791) (lf 9663873040) (lf 11745222791) (lf 11745222791)) (node (lf 7852171285) (lf 837768491032854580) (lf 7852171285) (lf 7852171285)) (node (lf 1810525) (lf 860278798225293332) (lf 1810525) (lf 1810525)) (node (lf 139105067180253) (lf 8560181037701221892104) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 84626873552489231146975240) (lf 100060390408216) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124557991190806554) (lf 12482871354) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 893029) (lf 1098971775352168490) (lf 893029) (lf 893029)) (node (lf 3457297) (lf 6789149498030877360148) (lf 3457297) (lf 3457297))) (node (node (lf 6509830169) (lf 95667980976156) (lf 6509830169) (lf 6509830169)) (node (lf 125357547602052) (lf 1008926169741606984) (lf 125357547602052) (lf 125357547602052)) (node (lf 110016824881924623630434348) (lf 945863680263340100) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3424585) (lf 7231925411090868355114) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1106053) (lf 3277145) (lf 909824986230259762) (lf 1106053)) (node (lf 100617059360903) (lf 10469507100) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047028807) (lf 1008926169741606988) (lf 7047028807) (lf 7047028807)) (node (lf 1076488969238724782) (lf 1044943972181205062) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 13624254603) (lf 837764099630121004) (lf 8560199085085080240196) (lf 13624254603)) (node (lf 16040452267) (lf 117659287601196) (lf 16040452267) (lf 16040452267)) (node (lf 1089988771729391762) (lf 945860934235734024) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121131113) (lf 7453232278088559411208) (lf 8121131113) (lf 8121131113))) (node (node (lf 3422724115) (lf 9664299024) (lf 3422724115) (lf 3422724115)) (node (lf 101717107859607) (lf 1135006070465953844) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553499295962) (lf 1098983322371915796) (lf 138553499295962) (lf 138553499295962)) (node (lf 2105591) (lf 747674507984289804) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569877) (lf 7516717080) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221977629) (lf 119852807848000) (lf 35738221977629) (lf 35738221977629)) (node (lf 15638257863) (lf 122607895019576) (lf 15638257863) (lf 15638257863)) (node (lf 3424553) (lf 990873288056471572) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 8707908135768241799218) (lf 1409392645)) (node (lf 860217) (lf 117658213859356) (lf 860217) (lf 860217)) (node (lf 129207314800843) (lf 123159664394326) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255332403) (lf 1098989367538212938) (lf 8255332403) (lf 8255332403))) (node (node (lf 81000834017453136398098436) (lf 102265520652346) (lf 8707908148962381332554) (lf 81000834017453136398098436)) (node (lf 11289920813158069854226) (lf 98967723868206) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 8120885321) (lf 747674510333100044) (lf 8120885321) (lf 8120885321)) (node (lf 1153058410315186360) (lf 7748434226463977652232) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10182728842672787832836) (lf 1116978477548142616) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136309) (lf 102266795671606) (lf 66524279136309) (lf 66524279136309)) (node (lf 17248821469) (lf 945860936248999974) (lf 17248821469) (lf 17248821469)) (node (lf 8658067553) (lf 7453313345080875483148) (lf 8658067553) (lf 8658067553))) (node (node (lf 990879889489035404) (lf 138546787221528) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 516151) (lf 123152819290176) (lf 516151) (lf 516151)) (node (lf 136355080093924) (lf 1062972119954849848) (lf 136355080093924) (lf 136355080093924)) (node (lf 3506487) (lf 8707908119275567382548) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4765048839) (lf 3539313) (lf 8560181064089500958776) (lf 4765048839)) (node (lf 129205167038635) (lf 7600869300864496861228) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928551661581) (lf 1008926170815397978) (lf 59928551661581) (lf 59928551661581)) (node (lf 13724936103172250681396) (lf 1062977070374420584) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1140973575) (lf 1335368) (lf 1140973575) (lf 1140973575)) (node (lf 33538661834773) (lf 123156980039726) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733439131) (lf 945860934504169484) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 945830694041911304) (lf 2072701) (lf 2072701))) (node (node (lf 5838921751) (lf 819754091852234776) (lf 5838921751) (lf 5838921751)) (node (lf 8120639513) (lf 123157516910646) (lf 8120639513) (lf 8120639513)) (node (lf 1892515) (lf 882810541734133802) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 9002893890470824935436) (lf 3285391) (lf 3285391))) (node (node (lf 1826971) (lf 136347495825432) (lf 1826971) (lf 1826971)) (node (lf 1630403) (lf 981897974504865864) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 127558314950716) (lf 16846250155) (lf 16846250155)) (node (lf 3178821) (lf 990883183661121574) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4899151881) (lf 3539327) (lf 1044943972181000252) (lf 4899151881)) (node (lf 7315365933) (lf 94563100852268) (lf 7315365933) (lf 7315365933)) (node (lf 1687696) (lf 860285394489851912) (lf 1687696) (lf 1687696)) (node (lf 1135043461982748852) (lf 8707493781512778776584) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1224988445433233416) (lf 85771570872336) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702322573461) (lf 8264979113515059462196) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725718605901) (lf 828743701672427540) (lf 68725718605901) (lf 68725718605901)) (node (lf 139104664527069) (lf 8707773004689676255240) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6107389979) (lf 1008906378532012056) (lf 6107389979) (lf 6107389979)) (node (lf 138001260044443) (lf 12483166266) (lf 138001260044443) (lf 138001260044443)) (node (lf 15906709733) (lf 122607492366386) (lf 15906709733) (lf 15906709733)) (node (lf 3277077) (lf 6789167512429386874900) (lf 3277077) (lf 3277077))) (node (node (lf 10805813393) (lf 810733699665920028) (lf 10805813393) (lf 10805813393)) (node (lf 47834057990151) (lf 138546787516488) (lf 47834057990151) (lf 47834057990151)) (node (lf 139104127590573) (lf 1044942872669356095) (lf 139104127590573) (lf 139104127590573)) (node (lf 3260747) (lf 8707691958588081111082) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 7305793456577180106802) (lf 1138823)) (node (lf 819750800901554310) (lf 1116978477548437532) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4899512329) (lf 1117015860944044108) (lf 4899512329) (lf 4899512329)) (node (lf 13577380161132323242088) (lf 1098987168514957382) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624369291) (lf 963877534184423468) (lf 8560280149878373056580) (lf 13624369291)) (node (lf 11745468561) (lf 136350985551916) (lf 11745468561) (lf 11745468561)) (node (lf 5839151175) (lf 1044909887320743944) (lf 5839151175) (lf 5839151175)) (node (lf 113643749955258445950943288) (lf 9002758780282980319240) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10403094675) (lf 9664593936) (lf 10403094675) (lf 10403094675)) (node (lf 135801968418983) (lf 117659824472116) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553297944732) (lf 1004400584578973734) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056439) (lf 765688906493804556) (lf 2056439) (lf 2056439))) (node (node (lf 86322065875085) (lf 113254932742168) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311901) (lf 138546787221568) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577781959) (lf 891813887665029176) (lf 16577781959) (lf 16577781959)) (node (lf 3326251) (lf 7305793440084505690132) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630683653) (lf 3342691) (lf 909828284765143096) (lf 4630683653)) (node (lf 1400875) (lf 136349911810076) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 123159932829786) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443662547) (lf 1044950569250971730) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321394720901) (lf 1008908582051905594) (lf 8707908158857985982556) (lf 86321394720901)) (node (lf 133602945179827) (lf 1008901980485582894) (lf 133602945179827) (lf 133602945179827)) (node (lf 6510157849) (lf 860285394758287372) (lf 6510157849) (lf 6510157849)) (node (lf 8389615675) (lf 828737102253850632) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182836931263069331460) (lf 94562295316504) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 3825655833) (lf 12214337590) (lf 3825655833) (lf 3825655833)) (node (lf 876645) (lf 1044940128051331110) (lf 876645) (lf 876645)) (node (lf 8658034753) (lf 9002839847275296391180) (lf 8658034753) (lf 8658034753))) (node (node (lf 188431) (lf 14630469656) (lf 188431) (lf 188431)) (node (lf 1564847) (lf 138546787516480) (lf 1564847) (lf 1564847)) (node (lf 16644907236) (lf 107764957872188) (lf 16644907236) (lf 16644907236)) (node (lf 3522875) (lf 8560054953404329705510) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355786375) (lf 3342709) (lf 8560280143281303289912) (lf 13355786375)) (node (lf 8633913991695816810658) (lf 9297969755648862617644) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12322920488879339945998) (lf 1135043453861691504) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104933028083) (lf 1099008059235991647) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3154239495) (lf 123156241842252) (lf 3154239495) (lf 3154239495)) (node (lf 64324987412501) (lf 9298167915131978907694) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407855819) (lf 1044912086343737356) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366077) (lf 1098953083654209544) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642887) (lf 12080021528) (lf 14429642887) (lf 14429642887)) (node (lf 136351858475188) (lf 12482773050) (lf 136351858475188) (lf 136351858475188)) (node (lf 8929278100447367282850) (lf 1004411579963850794) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 8707773006888699510796) (lf 3211529) (lf 3211529))) (node (node (lf 1826959) (lf 6862963500321660567580) (lf 1826959) (lf 1826959)) (node (lf 11953940561512800755778) (lf 15033172040) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 68726792478765) (lf 134148203995196) (lf 68726792478765) (lf 68726792478765)) (node (lf 3293509) (lf 8117450189224807006246) (lf 3293509) (lf 3293509)))) (node (node (node (lf 79174032212100) (lf 10939269144) (lf 1098989367538040892) (lf 79174032212100)) (node (lf 11611234445) (lf 94565516771372) (lf 11611234445) (lf 11611234445)) (node (lf 63228026216531) (lf 1004403881100640264) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130803) (lf 6789068426640514777096) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956877) (lf 95667175669776) (lf 9731956877) (lf 9731956877)) (node (lf 1098979476296319124) (lf 98961147297844) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332555702301) (lf 882786897200971796) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153060609606910172) (lf 8707854069482969071624) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14698127515) (lf 102258876825624) (lf 14698127515) (lf 14698127515)) (node (lf 1126004372998013082) (lf 1116994970223247418) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15906676933) (lf 1004410480989077554) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 7231925398996240449556) (lf 3391773) (lf 3391773))) (node (node (lf 1368227) (lf 6863008536317934354460) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 1008919572671742028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 138554371817644) (lf 1062957277017636932) (lf 138554371817644) (lf 138554371817644)) (node (lf 3359055) (lf 7305793452179133595690) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335435) (lf 3277149) (lf 8560172053591711318066) (lf 1335435)) (node (lf 8486322024707295297670) (lf 10469572636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 1135043453861691468) (lf 1663051) (lf 1663051)) (node (lf 1657395039200706664) (lf 990902975072010314) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 24740957921293) (lf 11678277678) (lf 9003074065242245660740) (lf 24740957921293)) (node (lf 11678351504) (lf 9298140892434703007788) (lf 11678351504) (lf 11678351504)) (node (lf 1108007568553951430) (lf 1062972116733624328) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956283625) (lf 7305676339897124077576) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161207443) (lf 9298275985030361579536) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 136351522422836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 122606687060006) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 8560054939110678544396) (lf 2023663) (lf 2023663))) (node (node (lf 121506840682645) (lf 123151745351704) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570745373) (lf 14630469696) (lf 68723570745373) (lf 68723570745373)) (node (lf 1908841) (lf 1004413779926663224) (lf 1908841) (lf 1908841)) (node (lf 3522863) (lf 8707745989688981749780) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13221568645) (lf 3309933) (lf 1062950674377441336) (lf 13221568645)) (node (lf 10994520702001000833034) (lf 1134992876326748188) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 51132458688581) (lf 136354475212896) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846315731) (lf 1099000918718709842) (lf 16846315731) (lf 16846315731))) (node (node (lf 6346382602072256233604) (lf 10939367488) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8929043885775664726162) (lf 11677532206) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1549291054145536024) (lf 105012756185100) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 16980599003) (lf 7748461248061741924360) (lf 16980599003) (lf 16980599003))) (node (node (lf 85771907383428) (lf 1116987273641295896) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953542169) (lf 1135007169977516086) (lf 35737953542169) (lf 35737953542169)) (node (lf 942187) (lf 1098983323579875366) (lf 942187) (lf 942187)) (node (lf 17249050873) (lf 1044912086343712780) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319067) (lf 16912449560) (lf 1319067) (lf 1319067)) (node (lf 96718788228421268288241696) (lf 117653516157000) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7181262891) (lf 122608834625596) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 828753594928267302) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 9003056044246666379320) (lf 13355901063)) (node (lf 1417261) (lf 837764092986343468) (lf 1417261) (lf 1417261)) (node (lf 13893197967) (lf 860268901815189512) (lf 13893197967) (lf 13893197967)) (node (lf 139104933028021) (lf 6272523563778688778248) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11745239183) (lf 16644595832) (lf 11745239183) (lf 11745239183)) (node (lf 64325255864341) (lf 819754093328646196) (lf 64325255864341) (lf 64325255864341)) (node (lf 8191345281055680184474) (lf 1062954524816015372) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 8560172030501967134728) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 31337759285257) (lf 1116991671687872536) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064487979) (lf 1135009369000771642) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258181) (lf 1044940128319766570) (lf 7047258181) (lf 7047258181)) (node (lf 3293453) (lf 8707854071681992327180) (lf 3293453) (lf 3293453))) (node (node (lf 4362346525) (lf 94568469331996) (lf 4362346525) (lf 4362346525)) (node (lf 11953940561512599404548) (lf 981902372551442504) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129722466349) (lf 909834889686761540) (lf 62129722466349) (lf 62129722466349)) (node (lf 3227975) (lf 8560181054193896308774) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1138699) (lf 1597464) (lf 1098999263142838332) (lf 1138699)) (node (lf 1433647) (lf 11543347244) (lf 1433647) (lf 1433647)) (node (lf 12470404365078690807826) (lf 882810539452432392) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880279) (lf 8117233999950018412552) (lf 16577880279) (lf 16577880279))) (node (node (lf 10805715085) (lf 79169669562384) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 1008905279020466228) (lf 1499191) (lf 1499191)) (node (lf 12839366271999406604316) (lf 945837291984273428) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1056879) (lf 6789068428839538032652) (lf 1056879) (lf 1056879))) (node (node (lf 14698111115) (lf 1116994970222805016) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311931) (lf 589888) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449944167) (lf 1004413779524010034) (lf 7449944167) (lf 7449944167)) (node (lf 3522847) (lf 7231952420594004721684) (lf 3522847) (lf 3522847))) (node (node (lf 827445) (lf 837755297430192156) (lf 827445) (lf 827445)) (node (lf 1035945575865442498) (lf 15033172044) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584211023) (lf 1099000917779185732) (lf 7584211023) (lf 7584211023)) (node (lf 3162451) (lf 8707773023381373927466) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 155655) (lf 3342675) (lf 8560118010396182773810) (lf 155655)) (node (lf 30239724199943) (lf 9297996768450533867548) (lf 30239724199943) (lf 30239724199943)) (node (lf 4899528773) (lf 1008923970718318668) (lf 4899528773) (lf 4899528773)) (node (lf 16040911055) (lf 990900776048754758) (lf 16040911055) (lf 16040911055))) (node (node (lf 9597722763) (lf 89620667236380) (lf 8707755023276515573828) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 1135001672419475500) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120410953375891) (lf 1004411577682149384) (lf 120410953375891) (lf 120410953375891)) (node (lf 9150697582724241866934) (lf 6789149491433807593480) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1204243) (lf 9664266256) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 12080185396) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890977949) (lf 1044957719029415956) (lf 123709890977949) (lf 123709890977949)) (node (lf 909407) (lf 8707529812508821061644) (lf 909407) (lf 909407))) (node (node (lf 18143888187405) (lf 524312) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860077) (lf 113254932774976) (lf 68723570860077) (lf 68723570860077)) (node (lf 6912794663) (lf 1098983324385181746) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 8707691946493453205524) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 8560235103986494619698) (lf 1409359877)) (node (lf 7046897703) (lf 963856087936237596) (lf 7046897703) (lf 7046897703)) (node (lf 99740291179273090748661770) (lf 138552290541646) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7852679219) (lf 1062960575552520266) (lf 7852679219) (lf 7852679219))) (node (node (lf 81000834017446539126980612) (lf 100066497396790) (lf 9003056051943247773766) (lf 81000834017446539126980612)) (node (lf 63225878470707) (lf 810743594733699118) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510272585) (lf 666609717040283660) (lf 6510272585) (lf 6510272585)) (node (lf 9445854497302812360888) (lf 7231925392399170682888) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1220629) (lf 10469212184) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 1135006070466281524) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827023) (lf 1004411579695415334) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 9002812825677532119052) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 990879889489084564) (lf 123151745384472) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1564735) (lf 1135024762163740736) (lf 1564735) (lf 1564735)) (node (lf 7584161865) (lf 1044957721445335096) (lf 7584161865) (lf 7584161865)) (node (lf 3424565) (lf 8560199058696801173524) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 3457393) (lf 8560172056890246201400) (lf 1105927)) (node (lf 96218878664843) (lf 6862999537914772619308) (lf 96218878664843) (lf 96218878664843)) (node (lf 59928551710733) (lf 1008923971792142422) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727597867061) (lf 1099000919389798492) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 774704907479523460) (lf 136350381572160) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 31339638579221) (lf 95665028431918) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357895706) (lf 1004411577950584844) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 882780298319200264) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237015) (lf 1008901980485435416) (lf 1237015) (lf 1237015)) (node (lf 4362543129) (lf 100063074943030) (lf 4362543129) (lf 4362543129)) (node (lf 1876131) (lf 105014769451050) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 8117450174931155845132) (lf 3187075) (lf 3187075))) (node (node (lf 1269911) (lf 123152819290136) (lf 1269911) (lf 1269911)) (node (lf 614467) (lf 138546787221576) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 120952655151164) (lf 16040943819) (lf 16040943819)) (node (lf 3506497) (lf 9002839861568947552294) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1677860873) (lf 3359103) (lf 1044942872669356092) (lf 1677860873)) (node (lf 59927477723179) (lf 1008900880973955116) (lf 59927477723179) (lf 59927477723179)) (node (lf 15101190289) (lf 1004393985495842824) (lf 15101190289) (lf 15101190289)) (node (lf 1135043461982863540) (lf 7453115184498247565320) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 13892706439) (lf 6862891436130552741904) (lf 13892706439) (lf 13892706439)) (node (lf 93091568025198314593337364) (lf 837768491569725492) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332555817037) (lf 747678908379611156) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304224719085) (lf 8707754990291166740488) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3959660571) (lf 100060658843672) (lf 3959660571) (lf 3959660571)) (node (lf 102816351084699) (lf 1135009369000869946) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564549) (lf 1099000916034355242) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 747678906030800916) (lf 3490065) (lf 3490065))) (node (node (lf 4362346513) (lf 6715425576528734748700) (lf 4362346513) (lf 4362346513)) (node (lf 125357547602052) (lf 123152819290184) (lf 125357547602052) (lf 125357547602052)) (node (lf 110016824868412175078228012) (lf 1004418178778546244) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3162443) (lf 9002812842170206535722) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138821) (lf 3293529) (lf 990889780730888242) (lf 1138821)) (node (lf 127005875364007) (lf 981870486714056732) (lf 127005875364007) (lf 127005875364007)) (node (lf 4899528713) (lf 119854284357708) (lf 4899528713) (lf 4899528713)) (node (lf 62129856946281) (lf 1044957722384859206) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476787339) (lf 94568939257900) (lf 8707773037675025088580) (lf 11476787339)) (node (lf 11745419407) (lf 119858310889516) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970752647314) (lf 945830694914506760) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528306077753) (lf 8117315064743311228936) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570207763) (lf 981863889644388368) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669479) (lf 12080218164) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160135155868) (lf 1099000914557960212) (lf 123160135155868) (lf 123160135155868)) (node (lf 2105583) (lf 7231871351402665394188) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569869) (lf 136347495432216) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311925) (lf 123151745384512) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638257831) (lf 882810542673657912) (lf 15638257831) (lf 15638257831)) (node (lf 3162411) (lf 1044916484390223892) (lf 3162411) (lf 3162411)))) (node (node (node (lf 106501) (lf 3162467) (lf 9003056040948131495986) (lf 106501)) (node (lf 860169) (lf 119857237147676) (lf 860169) (lf 860169)) (node (lf 120410416439435) (lf 14362214486) (lf 120410416439435) (lf 120410416439435)) (node (lf 7718199347) (lf 1099000918181838922) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321394720907) (lf 102265520750650) (lf 9003056054142271029322) (lf 86321394720907)) (node (lf 11289920815357093109778) (lf 102266258800686) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 5839069209) (lf 1004393985764278284) (lf 5839069209) (lf 5839069209)) (node (lf 1153058410180968632) (lf 8117369107938839773192) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10182836931263069331474) (lf 1134992876326060056) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4362543159) (lf 9297996782744185028662) (lf 4362543159) (lf 4362543159)) (node (lf 15101304993) (lf 1004418176765280294) (lf 15101304993) (lf 15101304993)) (node (lf 8658067521) (lf 8117396131735627300876) (lf 8658067521) (lf 8658067521))) (node (node (lf 270351) (lf 13825064984) (lf 270351) (lf 270351)) (node (lf 516143) (lf 1117015860944044096) (lf 516143) (lf 516143)) (node (lf 15638249700) (lf 1098983324787834936) (lf 15638249700) (lf 15638249700)) (node (lf 3359035) (lf 9003056024455457079316) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597689991) (lf 3178869) (lf 8117477220718175928376) (lf 9597689991)) (node (lf 129204227498123) (lf 98967589650476) (lf 129204227498123) (lf 129204227498123)) (node (lf 59929625468941) (lf 9298167939321234718810) (lf 59929625468941) (lf 59929625468941)) (node (lf 13724918087124272316468) (lf 1099005860212703327) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3154255887) (lf 1597512) (lf 3154255887) (lf 3154255887)) (node (lf 64325524299827) (lf 11677859886) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003542139083) (lf 945832893937762316) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732084845) (lf 990866690986704904) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282159251) (lf 98960341893144) (lf 12282159251) (lf 12282159251)) (node (lf 136901614297269) (lf 12214730806) (lf 136901614297269) (lf 136901614297269)) (node (lf 1990891) (lf 882798991828877354) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 8560181039900245147660) (lf 3293443) (lf 3293443))) (node (node (lf 1237135) (lf 138546787516440) (lf 1237135) (lf 1237135)) (node (lf 1663171) (lf 1008919572671742024) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 129755190755388) (lf 15772246187) (lf 15772246187)) (node (lf 3195205) (lf 1044926379994873894) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79791760533807327459983364) (lf 837759150552727568) (lf 990902974870536252) (lf 79791760533807327459983364)) (node (lf 7315234829) (lf 927836086473392172) (lf 7315234829) (lf 7315234829)) (node (lf 15034073232) (lf 801715506838388744) (lf 15034073232) (lf 15034073232)) (node (lf 2023543) (lf 9002641686692668473352) (lf 2023543) (lf 2023543))) (node (node (lf 1224996691971784716) (lf 774698305577123856) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 134702591025301) (lf 837768494254080052) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133398229021) (lf 105013293056020) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445872513900345131228) (lf 8560235080896750436360) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10537361555) (lf 100063074762776) (lf 10537361555) (lf 10537361555)) (node (lf 855786745484361882) (lf 138550948364346) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443580645) (lf 882803388063408178) (lf 16443580645) (lf 16443580645)) (node (lf 3293461) (lf 9002776801278559600660) (lf 3293461) (lf 3293461))) (node (node (lf 15100813469) (lf 98966515908636) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821735768226848834) (lf 1135043453861691464) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 138554371817700) (lf 1044942878508122180) (lf 138554371817700) (lf 138554371817700)) (node (lf 3293515) (lf 990885382684377130) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 7453367409167124955186) (lf 1204359)) (node (lf 1035927981531652258) (lf 1134992876326354972) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259970569) (lf 1135030259721961548) (lf 57729259970569) (lf 57729259970569)) (node (lf 1657386792662171752) (lf 945866978798223434) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13624500363) (lf 981891932693938220) (lf 8707854102468317904964) (lf 13624500363)) (node (lf 11678351504) (lf 138550008840236) (lf 11678351504) (lf 11678351504)) (node (lf 5839052823) (lf 1044957718224109576) (lf 5839052823) (lf 5839052823)) (node (lf 136905775554793) (lf 6789167505832317108232) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013707411) (lf 136349106503696) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418967) (lf 119858847760436) (lf 135801968418967) (lf 135801968418967)) (node (lf 138553499295900) (lf 860288695038050342) (lf 138553499295900) (lf 138553499295900)) (node (lf 2056431) (lf 7231889365801174908940) (lf 2056431) (lf 2056431))) (node (node (lf 121506572230805) (lf 589848) (lf 121506572230805) (lf 121506572230805)) (node (lf 33538661785629) (lf 13825065024) (lf 33538661785629) (lf 33538661785629)) (node (lf 16577781927) (lf 1004411580903374904) (lf 16577781927) (lf 16577781927)) (node (lf 3391789) (lf 7453367392674450538516) (lf 3391789) (lf 3391789)))) (node (node (node (lf 565253) (lf 3178861) (lf 945857082320977976) (lf 565253)) (node (lf 32438747504683) (lf 138548935098396) (lf 32438747504683) (lf 32438747504683)) (node (lf 1053955576127045770) (lf 14630649946) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443662515) (lf 1044957723190165586) (lf 16443662515) (lf 16443662515))) (node (node (lf 95117487743109) (lf 102265521045562) (lf 9003074085033454960744) (lf 95117487743109)) (node (lf 102816619585683) (lf 1116988373153087534) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120967193) (lf 801717705861644300) (lf 8120967193) (lf 8120967193)) (node (lf 8255135803) (lf 7231952413996934955016) (lf 8255135803) (lf 8255135803))) (node (node (lf 99516339626131) (lf 94562832187416) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120639543) (lf 1008906378532094006) (lf 8120639543) (lf 8120639543)) (node (lf 942181) (lf 1044926379995160614) (lf 942181) (lf 942181)) (node (lf 8657969249) (lf 882782497342455820) (lf 8657969249) (lf 8657969249))) (node (node (lf 778263) (lf 15033171992) (lf 778263) (lf 778263)) (node (lf 35738222010401) (lf 1135043453861691456) (lf 35738222010401) (lf 35738222010401)) (node (lf 1925227) (lf 107758515421244) (lf 1925227) (lf 1925227)) (node (lf 3178813) (lf 801731997163995174) (lf 3178813) (lf 3178813)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 8707854095871248138296) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 819749694476828716) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12322920488879339913230) (lf 105014501302310) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 136905641320629) (lf 1099008066416705644) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5301985295) (lf 10939662412) (lf 5301985295) (lf 5301985295)) (node (lf 4094107701) (lf 6863008549512073887796) (lf 4094107701) (lf 4094107701)) (node (lf 120410684874907) (lf 1044940126306500620) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329235005) (lf 7305793433487435923464) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429905047) (lf 963869282075574296) (lf 14429905047) (lf 14429905047)) (node (lf 16644513974) (lf 1008908577555349562) (lf 16644513974) (lf 16644513974)) (node (lf 1876069) (lf 909820589593149482) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 9002920912068589207564) (lf 3227913) (lf 3227913))) (node (node (lf 8191210140627507527822) (lf 774704902110019612) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11953832472922519257092) (lf 917576) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 68727060930661) (lf 134155384815676) (lf 68727060930661) (lf 68727060930661)) (node (lf 3342661) (lf 8560172046994641551398) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9195012228) (lf 10939367448) (lf 1044950569250865212) (lf 9195012228)) (node (lf 15906218155) (lf 1116987273641525292) (lf 15906218155) (lf 15906218155)) (node (lf 50033618214931) (lf 74771019038728) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130791) (lf 666607515668217864) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187983) (lf 810727102059282448) (lf 1187983) (lf 1187983)) (node (lf 1098979476296319124) (lf 927840484519837748) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057693) (lf 891794096455729172) (lf 68725987057693) (lf 68725987057693)) (node (lf 1139548161054703836) (lf 8707908112678497615880) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12550627475) (lf 102259413696536) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026805) (lf 1135009369001164858) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443547845) (lf 891810589130145842) (lf 16443547845) (lf 16443547845)) (node (lf 3490077) (lf 8560090972305744085012) (lf 3490077) (lf 3490077))) (node (node (lf 1400995) (lf 819740898383806492) (lf 1400995) (lf 1400995)) (node (lf 98531217821735768159698950) (lf 113257214492748) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1135037413930598572) (lf 1062957271447494724) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3408207) (lf 8560172049193664806954) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335443) (lf 3342685) (lf 9002893911361545863218) (lf 1335443)) (node (lf 466983) (lf 1008892084880998428) (lf 466983) (lf 466983)) (node (lf 50033081294923) (lf 117661569302606) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990771) (lf 1004423676739420234) (lf 1990771) (lf 1990771))) (node (node (lf 42333143965709) (lf 837768497676632116) (lf 8560235114981610897478) (lf 42333143965709)) (node (lf 1425552) (lf 1008900882047959084) (lf 1425552) (lf 1425552)) (node (lf 999917328870719638) (lf 1098983321566609416) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303956283577) (lf 8560054936911655288840) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12013756563) (lf 783712100156669976) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 138550545711156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 882810541465698342) (lf 778319) (lf 778319)) (node (lf 2023647) (lf 8707628891700623392780) (lf 2023647) (lf 2023647))) (node (node (lf 121506840682637) (lf 7516782616) (lf 121506840682637) (lf 121506840682637)) (node (lf 95507501207548606221221916) (lf 15033172032) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7584161895) (lf 1004418177973239864) (lf 7584161895) (lf 7584161895)) (node (lf 3162419) (lf 9002893894868871446548) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10000375941) (lf 3342701) (lf 1098979471933276216) (lf 10000375941)) (node (lf 10994736881380318609451) (lf 9298275991627431346204) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 59928551710789) (lf 138553498501216) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846315699) (lf 1044956066809110620) (lf 16846315699) (lf 16846315699))) (node (node (lf 702640716170477700) (lf 548928) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8929061900174174208146) (lf 1008901980485648430) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1549304248956272664) (lf 76972189777932) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16980598971) (lf 8117396129536604045320) (lf 16980598971) (lf 16980598971))) (node (node (lf 98966516703378) (lf 1135001672419213336) (lf 98966516703378) (lf 98966516703378)) (node (lf 66524816023605) (lf 100060658991158) (lf 66524816023605) (lf 66524816023605)) (node (lf 13060808272824844976194) (lf 1098969576328912934) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 17249050849) (lf 1062926485121630220) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319063) (lf 1008923970718318616) (lf 1319063) (lf 1319063)) (node (lf 11806492703664705601568) (lf 119852807848008) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040960235) (lf 111063492804668) (lf 16040960235) (lf 16040960235)) (node (lf 3375425) (lf 7231952430489609371686) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 9003074058645175894072) (lf 13356032135)) (node (lf 4094009387) (lf 102266124582956) (lf 4094009387) (lf 4094009387)) (node (lf 16040714439) (lf 666607518017028104) (lf 16040714439) (lf 16040714439)) (node (lf 136905641205941) (lf 6789032397843495747592) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13892722831) (lf 702640708586242064) (lf 13892722831) (lf 13892722831)) (node (lf 4094074901) (lf 100067638165556) (lf 4094074901) (lf 4094074901)) (node (lf 9224371956933029675162) (lf 1062926485121916940) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 8707745983091911983112) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1677893641) (lf 1135006070465789976) (lf 1677893641) (lf 1677893641)) (node (lf 67624059232307) (lf 12482838586) (lf 67624059232307) (lf 67624059232307)) (node (lf 860261) (lf 1044928579018416170) (lf 860261) (lf 860261)) (node (lf 3326221) (lf 8707908114877520871436) (lf 3326221) (lf 3326221))) (node (node (lf 6509830173) (lf 8264916049926136627228) (lf 6509830173) (lf 6509830173)) (node (lf 15302435010) (lf 1008923970718318664) (lf 15302435010) (lf 15302435010)) (node (lf 68726792233005) (lf 909834883244310596) (lf 68726792233005) (lf 68726792233005)) (node (lf 3260743) (lf 8560280133385698639910) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2885787659) (lf 123156241842200) (lf 1062977062656868412) (lf 2885787659)) (node (lf 25841409253391) (lf 981879282807177260) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512451469747699730) (lf 882780300131205128) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880247) (lf 8559955857719852957704) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805715085) (lf 79169937997840) (lf 10805715085) (lf 10805715085)) (node (lf 31339772796967) (lf 98963563216948) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839492374438441861148) (lf 1004418175557320724) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056863) (lf 666609714691473420) (lf 1056863) (lf 1056863))) (node (node (lf 14698373275) (lf 1135009369000722456) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504365) (lf 123151745351744) (lf 33539064504365) (lf 33539064504365)) (node (lf 7986815079) (lf 1044940128856637490) (lf 7986815079) (lf 7986815079)) (node (lf 3178789) (lf 7305739396888977145876) (lf 3178789) (lf 3178789))) (node (node (lf 1315106070263595012) (lf 102265050841116) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 963883583311200390) (lf 917580) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584210991) (lf 909835982755938374) (lf 7584210991) (lf 7584210991)) (node (lf 3195219) (lf 8707854088174666743850) (lf 3195219) (lf 3195219)))))))
set_option maxRecDepth 524288 in
private def p31485 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21643c647ab90b21eaa8f7c24506dd47b60b981a2a3d70a2c0478256a3cf1dbc429417d82fa0512202c05f0b321012072c1f90d7e1ae416040e181ca038401043db87860f6a8dbd1e7068e46da8f4c6bd0a121bca8f3c981066a2cc2246c3d1091947960ee837b23c7059c0c851e18ada16c28efc6bf06e10f9601e83e4a3bb0d3419b834912c5476605c81aa9cfb476473e818d031e396273ece7d031239a28edc58f0b59476673b8e6103163b3a8ebc05323ab00ec03851d3851209527abc43f089a3d5a59dc3c3006a04c48d383da891b19042464971967625c28e8c1710166068a246c1230919245e4dd8067122d473e4c7897d06f224f28e6c3cf0b9e155203dc03f04ea01ea1b9c3b106e5472e2dd807f0a7e090441a87958f7a1e5259dc347066a2cea4b8c971065e263a8e4c119091d471e01d813d238b005c03851c380a6086a8e0c5230a4a12228dfc5970b261c9a8dec3d1023212328ddc6bf06e546e61e8848ca36f2594197898080ef00ec03b50f383ea163c10b4799a1e61e621bac3b106e93d761d886bf06e93d560b981a89ea301fc11e4f4b8c1218142aa4f4780fe090a7a2c905143202745364b0189722f7a4aec4b1095612bc5f44333866625747a3843f1eb92576199895d087a3d2a571c4170aba0f6a4aec44306673d547a884491e890cb6196833312ba2b641a58ae292bb0cc419c8b0086670cb44ae894d0666253a8dac7150e161ab28d9c72b0db91d461e385bd0ea246ba84bc4450882425a8d8c031235946be0428242a35b158c1ee47d590421f528d5c10f00660b948869107a20e04c23b7c8210edd46a61a6864ea34f1f5c3b8c7bd0ee14696224844b1cd9468e2a4854b0d9543762cc90dca34315b42c79168a33f1c6c38b8715041e0c8c0e78292a33b1cac35985d909da1b7c8cdc619233321844318844a32f146439b852a8df302e405986f900ae00828cac561005244fa8c9c5610daa179a8c8c5650b7601fc8998241231f43bc3bf518da2d21cf4393518b879a149c2928404a3131a6c3518726a30f057c0985185810a09023cfc85d0f3d2a0654085db0bba305a540ca810bb22a828c1c22b04423efa8c0c5690aca42728bfc5550caa17ba8bec12309210c0e1d68302a2f712ac4d2514f8752453a8bcc02b07b108660fa805f052208628bbc30721b945d625589bca2e7023421a517190d21e628b7c8250eeb218c3ba516d8c3645ae87987f4a2d31aec35c8554818f171c30640c38186003c063516783ea08628b2c08d086d43760fa90dca2c715bc35085aca2c306cc077515f8d7a142437a515d82d2131a8adc5ff0c3545660468438a2af142437b51558e7a1c9c35c85cb0aa9454e2e185f2a2a314640f5914f0a561f1c414c82b1051453e0f583c0a29b0eb410185ff050e06d4182514b807e43e401051498d6e05b41b051478a460ec4364872687c7010c1f151458c82048c15e41ad8c62155433b8668835706ac0de81aca2870b54086813296670d1c19a8b32a283161c02683f48eab1e0442f8754a27f0b8413681fe8d5f03ec05f46ab8d5e1c34355513d90721e0a89dc183027544e6369844f0bcd44de3a387cca26b1b4c3285133805e09bc0ff51318b72178a895c039225544be170825f03fd44b605e81950336075a895c0fb018144a63e8883990ae20e2893c2e1224b1b54328511d820611b23c7d11d0f1d448e01c9114a2431a140ab831ea23f040c03a47e78fce447642e87cca23700540078074a2331f9c42e877ea22f0054007911581f601ca889c1a10279444631f86c9057d443e0878132a21b15a417281fea2171a140ab84a0a21304cc883c7850edb21043b651058fce21743ac51038d2e1a7439341458d7a137a09fc145002204fa03dc08b017901e603d800d00f143fe1e790fe8bd3163c186805b043517962f485350bc9440687c813aa1ff173c04b8436a1fb1b1c1b850fb81160a2412b50f9822a044c0eb50c18a4e182c23246f9832a066c05981d70226430237bc6f70e161be2860c1f5017e00840ca819b218143de02e8020a1a707e417690d28fc320843f050f58e12186c43390f390d2210a3ecc85d0fcd1d1e3a387d8a1e3045c0a050ef90ba1e3a0a1c01b02850f9e2ba83e6a1db000c401c5bb04811d363a68802a1d7046409e47db803604f23d0c74d0f411d2e3a587da87c30f2c1f04751884e1d443c950e98bce1f9c42e88368f17217c3c550e78ae243961e583e2a1c70f2c2bb83e68fdf045c0a147518ea21fba3b2c8490ec917e60a88155004117d62fc85430be943860a9814f0041437e35e817509bd437602f821a877f0ea41df50db811e0a2c12d466d85d2045c15e46678cda1514333432da1b643741a2832d12c5437686d8b3b0656263a86dc33f064e0cf44b850d7a1ae0e2c86cc37714bd435e53290d586fe2d52869c1170c6e0af2868c1bf038e06a260acc15208a11048274c15888a112c8214c0b935630542558c0aa19f05c40ba8438a19b4334829844d2085433622384412091432e2269062a19307040e481a8a0b30b8482c50c7a192432c8634f219e420b4c7a050cb85b60b1480950c985ae4322863d0c721930b841659008a18f400c169903ea18b1c4c38890c380ae430602d81d6a17f01041f350bd807e050a1ebc3c307ad42ee0148033005e396285cc1eb0779) (ReplayFast.packedGroup 6 0x46163969184860719cc181474f8e9e1fea3d9c7770f6544d6413870122694a2e01f80bca513029c943c75f0fad0f2e02083caa50b00ec8ae80209f9b3b3c1108fcca50700f41f0528182ea141c0d4527f8a86153c3345273849649ca93ec56f0cd149ee0f0806701e149e63bb87c6a4ef03440775275a47e0f6a928c5d924a149ce15b8020a49b059c926527182de05c4010524d87124932937c635237949b62d3806b0c2e450c07947798eca1de240ac73f0a611fde40a87f6a323169c0359190a4834904078526b82e63d72934c5770cd1499e38687150de920fe3af883ea4cb1aec12d827aa4c71afc37a52618232050292fc67d0e4d497620f925b8c02115292cc63b0e4d0a163008284a4af00c405552558b9a096a929c6bd0a0a1bd2928c0cf0bfe4542910c3952441493e27b872d07e902de1ca80b6a49b1ad41b1524b8b8a0952924c72f248f0efc36f924590821f028bfc1eb22fd490e02083e0a4831dcc3b1523f8f121f5a91ec6b7083e131a91dc2490ba148e6870832088af035c22b5237a28603ba05bc1dd09ee45fa058c0b70162008291ac51709c148362fe920ca46700fc05f5231877e4844077522f8bfe4854916d2010c3148ae0b684c6a453163c913c05322cd46168c283f4a44b163c8b352238aea0f7a910c72f077d487e0ba84e0a43b17f422a521b8b32100a90cc6b3098d485e2b2913d84de44cc89e85e690231dc440846fd82fe1b24270461d8e3a128a30bc61d0dfa185a90ac1dd24271ce41df52118ece1f1a907c73b077d45fe39d917ea41b034422a520b8ade16c2904c8470c35481e0b38192a40b023406252038d7a1382900c7c9109947fe8ae8074a3df169c2fe861aa3d70fd48eec8291095474e8a180f0a363040c03c51ad8b4e456a8d0c601050d464607891430c35461e3a687d2a30b1b7c4208824a2ff0efc8bcc7c710520fd28b0c7950ef54576027805103ad45568b08192a2a303bc30c91438ed2213289cc0d101e144d642386188f6b1ed4416512f846a0d8a896c1230c820afa37cc03f0df1449e1e79154a21b00fc89650fb8ae645fa85cc027230d425e2b0913495c715a489349718ac244e21d4c3a922a121b61d891ee90d7111c84b4869889a46c2433c02b15c51d46042875090c707d48e94861a3ba25c242fc1f5234121761e191ac90b309bc8c84857878645e2428c5bd2309212628d915c905700cc88648218ad244ba40bc035228514ae0fb90fa87830ea41e04285875e0a12215c3c708550fd628c852a87df0f141f743ad878a0fd2182c3ad06090a1e1d78286884f0f1c2134301875a0c02141c3af05051f2e1d490b8877b0ea41de43bb87520eea1dcc3a907710f661e183d887af00d41eb43d587860f521eec3c307b911fe1e4847e87e30f141f843f3878a0fca1fbc3c507ed11ee1e4847a89070f24241447d879211f2263c51b098d115628f84548e9f1f2c3a747c98f961f223dac7cb0f691e763e5879c8ed31f2c3b441bb905606ea3bbc82b0eed1fe641587f88f7b20ac40b476790561d9a3c4c7bd0f111d7e3de875e8f4b1ef43d2400b9042002a407c821101d1d76410875c900b208440248479092211a3d3c8590f4d1f9642c87e49083218c430481590c620523f9c8630fe51ec643187b08f2f218c3cb483190d220c2409c86910251fd643487f48f5f21a43d747a990d21ea241ac84110a12076420881c901b210440647bb90821eea40dc85710351fae42b87ea8f73215c3dc475b90ae1d6a405c85f10151df642e877c8e8b21743a247fd90ba1ff2384c86d0e1120ce43587089063219c384453f906614fa417c8310a7d1df6417853e8ef720d429f41bb8ef606ea3bcc77903751d3e3be81ba80171d3c00547498e92002a3a2c745001544fe2b0913e86cb0eac1b2436187560d821b1c3ab06c5131628d84c488af147c22b4425878e1092214c3c70851108e1e3842289030f2424043e783ee47aa1e5c3cb07cd05f6291817ca3bf0ec48ef43e587960f920a2c5230289470e0fa91c2a39b07dc8e651bb876246ea8e4c3d1239145de2cc9176a3fb07a48cb514f8e76453a8d7c5bd235d45ce1e79172a2fb19048be5159879e4562899c565226544460fc9110a2930eac8a45165879e45928a0c3c522810f8e1e583e2a17f0f2c85f50fd876243f286fc50921bd0a4e1da829288cb149c232425383ee094a12bc1f704ad09560fb825487bf0f2c1ef443b879e10ea21ac3cf086910ce1e784328cdb07e4336431d87660c72190c3b306410c8e1d9832289130f44244437187620dc21b7c3b106dd086e0fa821a842f07d410b421d83ea087212cc1f704b1436e0fb90da857307e415c42bd83f20af2248c3d10921122e1e8848a842b07d410a4403879a100a252c5250949128e29284a289431494250431b87660c6a18fc3b3063d0b060fc82c0857707e415d42bf83f20afa12dc1f704b510061e6840087fb0f341fe43ff879a0ffa21bc3cf086d10e61e78438891f0f44247449d8a4a127224fc525093d14c6290853089c7148c27144df8a46137a26ec52309b9138629184e0a19f0f3c8674405879a10128e0c3d12381442e292910aa28b07e48a25121876644828fdc04121cd17a60fa85e8a3f3010c87151f78ade19923b9c8590ee508662cc8218a3eb00d41ed51f3826647c68d383da8f1b)) (q (ReplayFast.packedGroup 6 0xcc1d9857d0abe34d41158d170aff1a841ab457d84aa0b0c14bc3a103fd0356019825505860ed42be8d1f0ad615fc3c381ff04ba03546888261052e03e4655457fa5fe00cc12a82c306731dbc19c81328afb15dc1f240d381a6346a1d2c05522290d7e346864e81a70e8445f81270762070c0e587ad1a26297465581a30312275c4fd835d1a2209dc3d68d13117e049c0e181cb14ba068c1d88cab031227ec1ae835f076627dc15380d31a6a157c12a82c3074200cc0ff87850f760e9444283b513c61dfc62b83a71a724ba4368877d0afa15fc3844a5d8f5a344c1d092e11a5a0d7452e4d2d87622d5252ec2751a211eb652e8d3d01a634d412a82eb0f5929760698d350abe095416183a1117e00cc0ff8785106a1e1c3b78127076219141cf82f925f634b488781890ca22b8c65583891a7209e452e48bf81a61c4c390825519ca22fc17783b30d4a0d5a325c785106a192a45fc0d31a6a1eb61168d1687430e8468d40d3876a034c338c25d0531035612e924b0f464b92069c0d501a50ce60c68d1a81ab15ac68f855707bd034e19c803304aa0b0c0ff8787235234f4980876f25fe00cc12a82c318ae0ec41d383b3076a04c409981d9174a2d545598b35117e19740b38149174619c43d681bb01aa034c00553058c6a198a980c25505860ce401981ff0f0e1dbc97f813307622d541c48d1a873f189c1cf8d12a5ff043c0868d2d25f6344a8d4c25505860ce401981ff0f0a20d48d492ff1a26189c98053038ae20f7a980c25505860ecc327868906ad4bfe12a82c3067200cc0ff8785106a1dfc3fe839f25f634b48d5810f0c9e4bf6258847ea5f70ec41d992f98246190416052f38b8617ba8d4c2550c8a0ce409382fa873f0ec41d9861f0c4a0b040918d2c8673339412a82c307620ecc68d83a1073e344c17482ed022e345c69e82c10ad2187c97991a903fe1e1441a83390c9d46a601180372352347a19cc3b3166a0ce44c352f3873e344c12a82ed05d24bca974c5bb25d2344297bc8390bc14bb697380a6873f346c1d092db073d46a62b690e487430974136825f23510e7e63180291a36095416192ed25c209d413c8d111a720d742b285bb03fe1dfc3c290ef0f3e1eec8d78243073e0e84694800903061b3436c82af1a6218bc69684c90a294bb66318cab25da0ec4631897500da2d42976c0291a360d74688879d01d64bb469c92f584ee1e8a976c2550586159489992e90f0e1e0c3ae883925da02b41c485e6a5db113468f857125d91e761da829e8e130a0c3ce8708a5c30ec452e924b25c14b3e07c8296a4970ec41da92cea35334e468887a387620ed492543378c4e043419b82ad0f461e7c3b7884f235204c219bc335066e04c48f3864ea5e7346c68b8d3d0e361c4c1d98d390de21b54978cb3d066a2642977c63705752bc61bd8af0a5db11341f18d1ea5d701fc05552e987620ed42db85b904b6025c69452e78eb61e0a971c1a121794b5631a86ed0cd54b464f589e906fa27ca967c08b04a54b36208858100960eb2522c58d0805253656d895106622bca12ac3b107664b444a68d130576451494792cd0c6e34b46728ad904aa34f412e91ab068e4b3a4a6d2d10766291469e82d315b24b5468b834712994b4e0ff8aa38c9e20d43c24a4587664b4c1d9825525c615bc69a822d259d09561d983b525a22a8c1d88ad7148a08dc688825504a6171404592e59a7209bc65552e3a5a2346c1d98ad907622b5c0e181cb06ba0dec68889e704ee09d40d18d3919560f8c56e844d1a3d4b861ae8d10a5a30ecc1a892d0a5bf15c41f152d1a5a24b5c68b52dd8ae20f9296dc3b502060a7a96cc63523914b5e1978335129d4b561d98350a5a70b1496752d1a59a344c1658d1aa59f0d4468b52cd87620ecc15d928f0c6e33941728d3ca5970ecc1da92c980a60852963c5ff0c310eae1d586b510614b169628af306fa2b9a962c383071e2d423d4c7a90f7d48c639c81e72461496631f9258a587027c0ed8192a58315dc85f52bf8b8a17ba92dc0d724b54af60d984c6a57707b40d450f783ae4aac87b52b982fe1b2426f52b78e821aa206cc0d901b6008295ac74122954ace90883c0a563059c35a8360a54b1a0c191514b83de14c2624c673029a0c12609c56b07b52c062fe8618953f022c0fb914a95033b0c0af8f86937f26fc5408a9e8ce30ce40a48671060926fe5408c530bbe304a4aec95d1392267425689be92bb25745808c4897c74a944dd49c197c612d44e052af82ae1292956c6b323092f8e9568be3096e2662956c4a9095626824e0c4b3094e270252dc1490296296a855c16f0345422e199886b2116113485552ab824204740eb49cf8bba273a954d2a909e613dc49252a9935a13d449752a7896a2f62952c4b3132d4a8e27984f5146d4a860f1838f0e5e0cf41de52478e5e1acc2769246a53f0ec40b981d6a53b05cc1ba4303829a0c0a3d8c04302810d8e1b187b10f8148ae2e28256a41f07ac90746b78d6e48aa927c173237544d631b86688b6b13e42ec872b03be493c89a91848b6716cc2a085b4a2ab076c3b3877722a94a6e12283748ef31de40775295a52a05e415c5295a28a4a5415d529983be493a36fc6b30dbd1ece3d98190a52f1c5433f8685237a137a94ac63f09bd4a4e1529148a5230a941b0528f822e0ae2946c1570945) (ReplayFast.packedGroup 6 0x824658532581a60ec4992420981a60ec41da82a706f62a9c103c209040e1dec3a285b700fa096a3d1c25d04be09b465887a319b90aa608680d306ba16ec1548203047d4c9e00482aea5ab4c740ff4ad78ae64b5242dc7c910b52a96552820315ad4c961da820315491ede3cf87b6a6471f241e053218e6a0f02597c459011a132421a4ad98a86153c33149f587620ecc5948b2f072a27d24f3c3b107662b5c56c837b13cd4c7e07d8c8ca5f70e245aa52cf8e8a1daa1a9c2a301a60d4c2b58569263d0d4e1a9879c9b47087c6d14d5d8b76178a670c015018133362a585450b61323601c86ae98bb004400d80be86a7034c10f92cf1aba4c64069822106a6329407c8c5c86a700dc97d8353199a32e498e8c7119c20b94990882a98e30ec41d98c7086a7034c110835305ca32321a9c0f906a531c631b82eb05750d4e1d98c71193e324c35082eb06a532360698221006e4bec98e81ff01f24c84646531d84ba4b961da8298a59f357415180d3198233cc97292cf04424c72990c625021e1dfc3c387850ffa1dbc41a847f026212c4327531fa5c237e41758e48a63b03e463e52e585860b9497052cfa5ca37d49678db4a5cb0ed497252cf80664bec6f183b1076609b40ff87870f0a1dbc41a91251bf218dc16080110036443c0c180bea24b18948924d5da632034c1d883b3251e0ba46ae8e49843e363a11dc20904761df26aec3b307624a3c17482c301a60ed401b8d5d10aa1e240ff821f263609749678cb89abb0ecc1d8928f05d2034c6ae821f197135761d983b1251e0ba498882a3263a357434483b31c9221846c44e498c3e0b0c32886cd0d122b8c2a2854b263e16c4724531f8a8a153c98f4d5d81a6087c6ae531d81a6087c98e531f84f217da98ec3b307624a3c17482c32622187c151864f1ab94c6e069821f044231c298cc22301a50e9601c83a4a62f015403952ff8022006c977c101017d4b9613c829ca4970ec41da85c524954b2e080879c92e316ec4b84e0b898610a26f7ccb11a7233226d7c3b306ad35fe31a91b89abb0ecc6d790d31ad12d7e1ae8d4c81a7034c4198b5e9a23153c12d4ce580fe02046a68d391bb92d7e6888b5f18db157c2b58dee96bf344406992e516be4b2c6728e0b1bde324c205804b006e0ecc1da8215042e4bbc00a85490af635fc14c83b1076a096c6ae825d03fe37243bf835d21de1d1c8d783f31c42114c21b4c698a9217ba5afc0d319ca0ec41d983b52596085410b92ef002a152412d92ff045e320c6368c69081231e41ae8b5ea5ff344497f80d2a62b0bec98882f2a62715cc331854f0bdd4c461d883b3261f045c160530d8ae61bb4331530b8786219a984c689065a0d546c752e98e8a1d6405252e585864b9416592e8a60f0034980c01702814ba69658dc9045e31e2972d2e525d235fa97fd2cb045e31f2977c3b107660ed410a80170582152c10b52e987660ed410a8053045e31b2972c3b107660ed415d82b90a96005c10e52e187620ecc6fc92ef1ae1492e045825aa35301fc053511382020a7a69ec2cb1b6934e61d883b51a6b173c04b825a9a23034c1d983b51a22150410b4d318b761df2696c5bd084d34a616183509817124c60584a90962269a692c549086d344668880d29a3f1d343ef41bb8a3e035c0dd4d1b88a6345e075846c9a2720143c34d1187660ed4872800d042933961d983b50b32017c10e483387660ed487942558b864562069c2551a3e034c672883325be34d2655c57507c51abe03983a1802a02fa12ac3a11a620954224844b1a7232ac1da829784f2040414e4255806e15ac12a82c307ba1f5c3c4829687430e840698ce504aa0b0c4198d3525be347c2b5803703fe1e1c3ea86af1a4a318e01b856b080e0f6a357c3a104aa0b0c0698ce5106634d496f8d1f006e15ac0ff87870faa1abc02a8c6318af10541ed46af906634d42c6840108b234a462b80d319ca04641d0825505864b7c68f80370ad607fc3c387d50d5e0f7262bc8331a6a16340698ce525be347c1d082550586074439084a1117e100c02a8c62917f00a42b58415117d2dbe3ae80aa94bb116487f49e380aa447a3d6c55f0f5922fe93a81fe910b16041f7483381a633942af83a104aa0b0c2be8d1f0f5b00dc0ff87870faa00dc384c55f0da3104c1ed46af888232ac01f91128afb010c1f043a7899245621cfc05508050ce604285bd0851035604080aa81a7346c35792ff06721dfc3cf8785106a095416180330f0e1dbc09981310afa0e7c69e80d51a724ba43c188390742034c62b83b1074e0ed41bd83950bc21ce43688d1705d6344c154862d0c56052418287ab155e17fc41946d1a5fe0ce412a82c300661e1c3b7813101a60ec41d9833116591abe97f83390efe1e7c3c2883504aa0b0c01987870ede04cc098857d073e34f40c180d307620ecc68d837b03120abc6558d1305d618dc68b82c102ba004400d86af18c50e7e069825505860e7c32883951a35035601992ff04aa0b0c06a8d3106721e1c3b7813301a60ec43768d1b0ce30dec1ca8b6e8afb00cc97f825505860ce43c3876f0262155c2b58d1f07ca057c6314339874200cc12a82c303fe20ac2ab856b1a7a347c1f2857c81ab0ed406a8d3d067219c44154339a5fe00cc12a82c30671035697f803304aa0b0c06a857d06730ce43c3457d98c6))) (q (q (ReplayFast.packedGroup 6 0x4d0e38c87110a42148c378850ca3cf149429393429c1f4d842038e0e902f0b542908523079614342878df30d9a060c2b3865123ce205a9b4c6ed198d4d9e22083dca6cb0f7491f8cdc92e309a44b8443b8a46149c04b85cf08754d8e31b82be8a231b3428853618a4a149c20a83ff00aa325a663c5210a461432492ccc7124a269429085230a1a393438c871126ba37cc9af8e25088e336c96086f0a6bf148c29384350866003c2a190e4a6bb4d6c21f8e2498171c44290871f1815331e9a38e250a46149c4da89a5083e26ba605c6a5181524964928e410a46331c29089b6998f13a44da4925924a26f24e2c6d3137925ee2928523198d24a622583dc924b25ec0e281cd1b9a25544928929035200fc16590f11b0124a6492897b027d24966e68e410a4207140e685231a0e069c0c6892b1252139c492497b92f6390438c8711038a073437982ef034e27126d3d1e70ca125ee38c871112f61bcc720852123ba148c4da497b9c8225ec4e2c5210a4626d44db84eb124d25ee6d389551c821c6438881c5039a148c6e681a9034e0bb49a483731c6e25ec37a82551c4a130c4da497b8a464d744c4897b06fa27129aec52123bb26dc27489bc9b4f369c16b8dcc850b035c14251a7a3ba0fd2096d1a702591f3e25e880b0f9d4d6e291852722e64d1c66d844d1c994d6690483c0a3bb477430d53578e720eea904d2090f89491692286dca6ab00342a090e4a6a7014c03b5351860e0d429a7c6ed0a194d26292852326914d3631a91c0a697068c28753498232122a663c3d122f932be6638405195d4d1e2918527268b170c219534380aa0ffa9a0c73f0a16452a99fca3709d228ba99ec6c902fe0dd299dc395071225d297ec53307b5486e02f921a86bf156c1af48058ede201497e8130a673163c77d4e0b81021114705533784de20aa99ac2611d414cce2c68400a21309ac8845331860e0ae268fcd1f08f54cbe170826b03fd4cb695783dea6570b8c0c4910ea653130c5fd53258b8a17ca915c2892455442616f8189221207fa97ac5c3086d4bbe4d284b717f94b562e78438a55f010401e80430aee15d42b8853ea1d30a248b34e6f8a7a10aa68dc5d51a3639660408447014d344e28681750a2d1dc628685170b4305d4271453f9a2614fc11785a08bab02042dc90e88b433a047418e590c4a16848998785106a2b8c73b45a185c239da29fc5430aae1504011800f001a39bc1178625021e0f2417287711cda168423f84810926130420184391cca399c2c085b9098614fc73488350eda194488786cd030614522d0c2e5100e1d343fe8789109e20ac328864f0b42175429f477185ca189495788070ffa1dc43c4884f221e20ac32785a901462eea957d2af0c4a043c23f84930806125477352af85ca18948998785249720d41af51ab8b02104402583f290a70b8c892818910a61dbc8874efb860e086a737cefb045e39ba77dd1ab045e3bea8d5c023045e46ac08791330f0e1dbc09981891da946ae16f8ed4a26b347c23e50e9888e109a7d6c307057937be2ec8bd69a2715142a1854100460044007800d1a263eb47d78e7f1e0a37bc2498403092a3e826f7cdef08062f442078fa09bdf1894239910b1bde44cc3c2883515c63e3a6f7c2c305a60af47bb4d1388e637bc2018493221644d46898ef721d242da89acf611cd643a60af90e89a27043c89a815f1a263be289ac10f21d244d4883d107226544d616182d1057a40ba874c10f0c4a11fc403877105ca04c26f7cdef1e9e42948538ee504de057c8d54def821e12546f7840f1dee3be47358d138c4a09bc23f8d13105537be24a847317762f444cb815f1dee3be4735844704de37bc3c3882a9bdf125424e849f0e3a073c6f78437132e3e9c0af8eea9bdf20143f0845308ca0fc41f78439000e14ec26084829b9f11341ec4dc98e2a1c3433086f09b7f025404b83749ad71a149574d478a86150422c840119df005421b4cdd806e07fa65ec0810b72111c87484268f7307fc1d187b90f0532d601780291cc52cf6125817b06dd1e8608882cb055e2cf40ff479180660d7408682430f2243bc3d0877f055e14dc0ff4cb185da44d23c5c01b018908ee65a823b059632f211dc23b19791e063c58780965b18d43d1c4c9239108ee01b856b0f4607fc3bf87870faa0f0c06983b1076632c41ae823b165a0bbc17f8cb8996300dc2b583dd196237bc21f92f519b9335e39d83f499a3006c0604ca5855a2cf63cf877e955b10fc66e49e78202030a154c1110c5e1202103c353040e35ac6da8cef197a00dc2b582d1021a4b543c3876f0faa0aa46e7885d02660f6c21f81831b7e02349778039082a31e2154c0370ad635ac67782d125aa1dfc1e1924b1a8e0aa411d47bb8dda15cc335423b81a60ec41d983b515be2bac55682a704750aa61d982f105f20d5c06986a10413088c6e4420786a6034c0e181cb2596330465a8ca5034600dc2b582cb021a1e8c0ff877f0f0e1e143c187890f3e1dbc3ea87bb1072082417882f9040e0abc30f82a919ba279c350822319ad279e2b9930d0cc63344366818d07450aa63cf90ef055237bc21f83dc840f0434099835d1bde32c408683c307660ed40c6838906f633444f38cdd0dda2cf455c82a7040d279e21f85b90bcd081e06983b1076a081a104c10d0786279c4f7932506ba) (ReplayFast.packedGroup 6 0x3bea3a7c22f0e9d2256019813090cf0bbc41ec1a1027d10166bc84051a291e8629285271a5e1014702474f8a4a149c643840518cd1c6629285271b2e101468c468f8a4a149c657458385d243c223ac2e9022e11ae01f81408877022c12b4427887a4ca2210c0f923ad09960248ca90a4e1484080846e83ab176432441c58ab234c20a1c265031e02aa024c049102e071421084271a1607540a193491c75075629285270b0616043d04143828610ec0ea855f0a46149c23585b70865050e03f843b03aa00bc29185270eb21dfc6be822f04460b0c64e8d3b0076475c07580a50306050c21a446b879243bc3be8f470c5e18941ad8d8519b6395a213c817084e149c290822f08d63182213c4210b76012421d81c503aa00bc40b855f0a42148c29384350866003c00d85430d1e109c899822f04460b0c23a83e30e9e178c2d3846f07b203ac3eb875f2351109e29085270f0e1d7421391a88d1f11341f1822f04461d3a23ac83d0eba44ec9754421809210ec0e281d5013633a46b1842104f6352c21d868f13b611d40c78d5a8d1f1484291844f0a1e356a210c183005e10ec38c81cd06ea352c2108787226644fc1658d6719b6350a210c75d0876148c2938435086601f42a180ab07c611346a841d584de09846b141c5a68e012209dc3dd250e02aa024c4210a460714290813b03aa01243478447005e02042dc88170ab2219c36685e7107a1d7405588918306143a433ccc708411d3e64093531a451a3e017881700921a3c433874f2265219e9a48e190f0e1f544338e0f1bc1219e1e4886890c7105c42b468f902e38bc6e193491c3218942ac86d5227e0b843c288350ca114460c185108093012464e822f102d0126715803b00924c0403b404981020f1c9a48e3b102e0b0c34782e91b0a00bc6be81110efe1d14023804900ee3272024c5250a4e012c02487a19c26101469d468f85864d2471d881703a61c7c6d6868f05da374c18f8d850abe00bc6be81110c5e1e843bf874506ba1e7c0238d63055a0bfc61c8d3a8d1f36b416193491c76205c72b855b0c4a1a3c5518d7c83ab04ec137826b1ba504ee0e28421027600bc9b4826b10c6205c655855f269207546eb88170abe07ec9a48dc50c4a492c3e94863995636e209dc421027607123ddc5c504b104ee9a485210a464d3c09d474f845a088c64b413b805e205c2af8cab027638bc6fe8081088207543eb875f014e03ac111822f1a82475c651413b805e205c2af813b19561d3c0ea87d70f1235f41708cdc8e9f205c2af813b195637846f38cfb1aea0f1c088862f05a635f43bf879f0efa0abc2db85bd06b6354413b88630446348a09dccab102e1c640e6897b022e1c4409d827706ea157c017874f0efe1e1c3ea81d51bc237f46f38cfb1aa20f1c31285bd0ef907560ea88168e9f35f43a7822d04460b0c6d993311a810756290852726ce0754235c10308d51d3e6be822d04460b0c17082b91b1a0c1c68e47118c6e0bb43dd43ed8882104c1ec41d59c32378464583c910cd04ee01788170abe045c65581d507da0ba4111822f1a4634ac6338441010200ec9b3813b0fae060c3af80aa87db205c11682231a310756017855f022e25ec0fc8cab0136075429281cd0a46149c20284c3013208b411787111b26367c6ce8d9718ea0f0c2208409010200ec02983d900421f3444b889107da2252388c2e90e3207341838375251d130e144829889534a1c1ec41c5884207140e6809b034611d629085230a1d108604d81c5039a11d42108d03034a343c40b87110a421c7c352868d098630f42758a34884311d4210874f09521114388871f0d4a3002254c42108ea1d3c9a485210a4a148c67f84a91c7933fe34688168e9f205c7178cff0d1a1d3a67fc7110e3e1a923a7c81717b210642068c8b23ce380223bc74f08a90fb623b83ed0e8933ee29285270b06160469184051bb530e614482148987148c61c44a9898630d42548c2a99e3045c15f4cdd85a635b2210c4750841109e075846e884300bc72393491c66189440b855b1c3e020466e8cab1bd6110429285230a4e2fe45fd8bf107ba11dc21084270f99337672284471c8e205c388871f0d4a1a34600447599e247e467f8cfb08ea37aa213c7d9078e33742134475888200c440b855d269a38cc04083c70a4a148c2938bf917f62fc41ee847508ee10843e68cdd8e8a1df402383ed19b933ee67f8445013633ea6dcc26b1b7136062e285f099ff026c70f8de1089633ee29081c5039a148c5fd8bfd09d606a45124cf1a69a026c0e281cd0a46340c67d81a519fe130c5178d03031e33c26bec55f1a0f00bc0ff4cdd8af6462c7044cdb8c6e045c17682be992f370c1658d2b1b3a35f418390d2924b15ac66e4817902e325c6f9857723f243940208cdb1b9a24942908525038a073468381a303123602707d2c10a4207140e6852323f24d2a6c0ca2d095628c264bce0f124a14842928c0b97a212ac5ea48178a4214942918e511816325c6f9935b0ace4d747128e4d087a11047208cdb0a1e14340c181a10d9a341c01a82e51b4e38dc1e8917d2382360430f88169b4f18946d3910e992f302c2918527192e336c8b98e2526be393422193431c814d7e6058c970796336a64bc92526be38942238e4d195615d468383e502be325a605c52518162fe29b0c0552315)) (q (ReplayFast.packedGroup 6 0xcce199908b10d6113c225908ea7370e0c5a9538f871e4e3a9ccc1bf0a614e5e1c08383142d487e283921ea72b40cc81e843f20694e4e01c80be91cf0df41ca88e691d3078c0ec88e8a72316fc2f74a0f89d2283a801cf7b05a2400a9c7c38316b14e362f68554a717210436d5389822e42f29c3c123091d4e1628286eea67f0ac499f8372a13b013484e4073807201ca9c1c3fb00c136165f18d8509722f521d0c00d07414e069958adea6ff04dc0d1522f8e2e1c74917537d87022d42700c1731c020dca125c24b01312e2e9be905a87d70fac5c5537d9e621134823536f81264dba9bdc37d13f94de62208f9ca6ef18dc15e537586ba1d42399c7330e6a2eb29b9c1eb03be07944915371a6e2104c20c8ec6a6e3419c20a8ed09c6f12c45e84c319c6e12bc25c8c309c6f38dc4dd536f8b92096a9b6c01b057d4dae2c883fca6d307c429840db81b6054c030534f8a824d3a9b3c2cd20114d965da8a1307122d629b0d03f1ef60b5480151c1a38226ea4aec9c112b92d0e0a581491685492e1e8924aa6bf0ddc1c6838f140d4d764c581d914214d6e2b692a6a69f150c30644f189f213c4606534d8b8e10da9a5c089010e075a9a4c05908014d1e2e48256a687024c0eb533f838e0c7a6c2cd851879031601f87db01894cc625b8b9ea65704a44fc53298bb6177458953018b1216ba97bc019080112162428642a5d7152c2a7860ca5af2a2453e841f151d1ede19e8b1c87471edc1d149d593aa274c1bd8a4693ab0e341bb89d4a59f0c7c18e815322cd43a68748a90a5630ac41b952ad83ea07e418e4d638e2e1c3c37847b39ac60e240b387b2a54f16242d54c818b7e17ca303c6071901379e8398de720d1275e1cd89d6952b2a5449d84b914e14a3601f813ca50f128424e815508010f461e883cd093943a6874893aa5030174191525d896a2a42925c5f9094548f60ba848ea2f3128c8bc849c8fef023c12b416d82da1fdc6bc522f89c6071c2525221a4420d2c19f8930a44324d41a28a4893bf0e544ef52078a12487a8fec09f13b1479e1589120a3af055c19151cb946604a458d51c38e1e1c7435251c1825228d28ddc2b105f1462e62084b917ad45f60f68ca8a2f30544247513b856246ea892c1df070a481a3e5c73b22f21f2a182c7ab0609448e2558c2ea21f00dc1ee5109a1f20562883c7250e461c74191836703ad43a625b8a94a1bf047c0eb50b1a19a3ccc795843f1e591b3e3678830a14b3bdc77584471cd542762c383f6a10f10fc42e502d82fe05dc2474f6382ae0c8272bcef72132102c8524e51a5ee1e0a726d0ad1ebe110484c4e47a556123a722ce451dce101c76f4e45882a103c8434e4185ca318271ec34d131938ee02d821a9c6f12b44d94e33a25a0c8a717c5db172938ae2ed85dd178d387e70f8c409c4b017c8b34e0f80b6383a70fc9b9096e30ea70ccee91df210247704be39b0a2f8a709c43f10ad383e186821a9c1329542ec8a4a9c0b045c15e40ad8822105c84340a9815a000c0544e0185d2068a6fec055266537ce1ae902c9bd73ce421f8f369bcf110479f4de1811603026edd2cf0265375e84e90b108823d8a6e9c039018137360f681a29b8b116c8b24dc380aa10026dec627021a0aba6dcc133001202aa6d9c01504ad36b62a28541060e3bec00b82c08df307d437c4da7805e441a3c8c2cd0f210cde16e83369b4709a48e5423b86a608ea0a1c07f02850fb601883ec9b3f0b8c89248538ac2214a6cec4e92559365e39c922e9a33162468c4cc7823e331a6c9c03126cd225e2ae88969b1b00b49954929806224a20ddc3af0375361625b92a69af3035c92e416d82da48f26b6c56b07a935461348d509acf0e4490a4cb5806e32d26b1c3892561356e0ee92209aab07bc9404869878621a2295c2750a551f2e39d87ca8a47148c86f48638aba218a630c56b18c1354603f88029a97159c62b4d43899210e26a0c685251934ee2c4858b0e4d34c62c790e89a5f091499e4d2b8036004407f819f017d349e0ba84de9a4701741ff4d1d838e06fc0d24d198b7e15b42aa4d158b221002687c7250e3a14940aa84a31a1701640eb4d03987e33fe5ed84b5137933ee1a7821699d34224169901499bb034c1118da2847708ec6604cc7839a072c657d259057d32a629380df03ad328e0fa83cd0b3245a246fc1dd03ce078c46f4c9d993a112421f906e993b41942219062992f283457c8129130d322e1bb837b13e1321e2e780970a1210e2640c6030aa90ea639d83a898eb176c395861898cf0254268843898c300dc9b24c398e7a1a92605c4e723f925ee01982e51b4d225e20491f48f430bac15e40498092103429085251816012420689968ccb18dc332474fa67e28c238fd2d715bd1c6600083da8d1f20ac8c7885084cb0dec09941d382be265a024c74f23ce36f48f3804918721a3a024c1d30a9616742af804904ca1016019910884cb14942918107021e12443d041d383a6101444b822d0e31074e9b08d2700a6074c38f82a304ca0c7c10d4265a6c2349c8e1922704ca00cc168855f04fa349c61c868f05123554130807f03fe1dfc877879f048214f44bd4c399a4e1086029912284cb349c2ce804904ca10843474897a6c2225a551c307057a276e00b8efa880b1494293840492f70bf41838d79021a0ab244bcd2700a6) (q (ReplayFast.packedGroup 6 0x38e49038d08a8cf46546db546584da464a212c69125a5000e3ee87470fd61f34212800307b1513e28f851b289d516e28d851928b5518e8c383daa8c30f6c8c3945f8a361474312847aa8bb023401054598a361474312945910b9516e36984faa8b3461c23d5457901a1f7aa2ac51f0a3616e4211545382be12f2442c51f0a3a2212a28c80d0979513e0408424a89b146c28e810f08f9512e3ec8818a8930464010416b80960fc2041d0ef0106090c0b58744a88f18bc15645e18daa15842f0481781ae205a3e5c1eb0f95511632a865b0c0d510e1d9867b0e4d4b5604b92d4a883017ca204cd180223342861d0c304393fd67fa8ff708223a6a8fec0a123f951062cc8400a87f10f4630543d8d02128a2d8c5430b614b4e2b492d29f3b3eac7ce843d1f5150ee31e86390e4d50e633e87270c7a1292a1bc58f043550d64c98067120918ce31986310e4d50ce1c983bea86304dc09c80e0a343035c8d0542f8cee19d42aa538d8bd64e32959c1e72565396672c91050ba950b60f3806725674acc078442f885e1192377c73d0ddd50ae00e8438a853195461c542787660d5c66e54258936017420154238cf2128aa0fc5490a9e507aa10c5410a8a4a1c8bc941f891e005c200541d87fa4daca0dc5950e4d506669d85aaa1b34b1486c541783ea0a4a92dc1e727c9016602c83fea1b32e141bb8b628f3317fc30c8799050d205e300925b102e0a1a077d2b301dd122631a8488a1ab4354a0b90d9149d505e1c5837915d5435653290d515f14bde2a692f6a82b17f409a54138a8215242f852a18382072405c8dcd26fe04e406c5245871e1cbc92292a0a823172c2194e3382ae35048858e251c6548b61ac9120902f1fe43cd40498092205a09ac739245a0eea097c135000a04baa07c58d0b5d50362b685490b8246242d6461384ee4c92263c41f0bfa1cac2ec84ed0d66184c42587bd0ff2131c22ac1b308a9502e087810d203150266898dcd0a2d28f61be8a3ca80f1cdc3968bb4a80b169c30b53cb804e315a4bdc56912f50fb62ae83ec9b3f15846cf4853805a214a903c1a1279523a60f088e88e671cc439944578c02115a6a5c02b1a9543de35e92069ec71a147b14e258b3238926e2c5c71b890f361e690f688ef147c23b4805821e2012a01c60b0531345622f8d14a8031bb417d49bb868e0d244dd53ffa8024ffc5c9540186920d344c153ff868e26aa79fcf151e7d497649d925d14e14ff62c48a8d8ae216ba3c6c93b152212ac546423384661e343e14f1584da3c529dbd3b71ebd3c5613782631e294fee0498367023e0602891d36908d118362c4860c9037448c61d47d190361f429f8c4ef09ea30d27efc1031fbd4fbe5578ab306f6279278bc25f04d63c5a9f4d08104463f427eacfd5044642529ddc34913914ece0ee93de9fbf4eec9f4829508ce4bac9a7870f0e3a4da4980850527564ecc8bc8e369d1f3a3c11782211fbd4fa638b870f27d24fba2c9c593042d448e89189b896732ce419a898ca2c316f48b08850a3d71cdc8f58618a7df1bc49f5c65d17c54f7e9ef93a8a6471ce40f1932310994eee9f587170e1e4fec9dd53ed927612bc54653bb8b664fb408082c327760a649fa827d27e24fbc7da53eda7d61c5c38793ed27f7197437853ed8b664fb29fcc26b1e3d4fde73582271cb54fd614682989d274fd4115821f1d254fd676182211f894fce0af8754a7e34f6442c8e84a7df088411788591e214fb69f593bb1fc139761378e5c9fc34fb47f082211ded4fb611782231d254fae38e93e90e1e4da464085450a0a119c0f885411a1e45e49e193ab1c6d4fa638e93c327562f8a9f3c59108be18329f2d3df2425399673284091cd54f8e20b840b214d4f862d485a713994f7e90093a69a5b021469653dd94ca27741bd8a5ea77f004c9df417d82fa4bd2747ce8f04463bca9edc2211e213f1e11582211f8d4f6672d82231cd54f5e49292758ad600dc93a53d5841a0d5a85bd0b706ad2cee0878b3aa47f249491f8d6ca7a70bec9d282f2a79b0bec85bc30705f11d56014806f0eaa07fa7e1c55f216d3a467e193cd045a087c74853cda79a3b027e1c22b045e08847e153d18abe15942b59098a6bb097c9ae53cf8b260a448b353cd84463a1a9e5c03f21d54f263e687d908511e2e008878a9d0b3a7c1118e84a78f189432853c5a78a3b441118e88a78b08841178fcea78716249e0c56d0b5d4efe00f81f9027a0be28d3c737234d4ef65bd834713254eae32e8c389a1f0ff468a93ab2766133468753bb85220a629dcc5a90b4e30627dac22f04423ed272ec2631cb94ede1309000a66b4cd473653b58e1e1c7492653b39a2a4eac00b848ea70f19049c353b1806639e29d7c6610af138de6188e36a6bb02143c8508ba1164d72904c739241248529d6c4eb17f54d769b9935c9fe709bc79e4f3f9e7e09847f94e37932e38dc5ec53ab8e3a1644943936a90ff07ac0f1887e97c72f8c6c289b6a7531ce41e053a78e7218623f9c7f310894e9608b813ca747102c7a7533197464cc44c353a18e7218529cfc15f1ef54e7632e86a6a49b1974354508fa402484a845d37303c607744954b79848a4a7251fc2c105f11ed694c87b52499281651f837d072a281251fca3f06f62de2332c5730cc921ae2e3845b08651c8e39287230b92096c9b7808f03ad) (ReplayFast.packedGroup 6 0x449e29f844d007608847534eab858644ca68fc53f089a113c80d852f0a5a111c80b84c9099e134428390191a3e114c22c90150b0e013424a83f7027e1f8c16187892265347e226853f1aea0aac80c8447202e347c80a84950b62073c24f911d1d4e103c5e845b19aea0aac68f8d3b21f216c409e87db1c6e00349a694431a9916c624e86790fb616c421b4d1f9a765074999934902aa075a417c53f089a3ee41558d75089e406c2239017105e130426484cf20323aac2d99103203e1894234845308b240542c3804d092a347c1fb4eab88b611a2417c44d0a7e113c80d8447202e4b542868fe50b763aac89386e908d2407c22984590ac240542c3804d105e406466687a2905f40541e28625105d449e755853f089a111c80b92d51fca16ec227901b0a1a21ac1558d750c7240641e491270e4e1b8ca08901f08a611642b08625202a161c026882f905e12543a583f6a24f174c38a858b24161bc2755c44f089a14fc80d850d0ba61cf475587150d2e1bc2755c44d0a7e111c80b844f203635d4155886b0a1a1cf431c901907924b547f285bb00fe09a428781830e4e172c37194110872407c22c80150ac2189480a858708e21df407580770eb23a9c01280a48c7350ec3d141d5889a14fc80e82ab1aea113c80d8447202e07d42c781d5203213243d1886b0a8a50ec31c852d0b56449c28641d5889a14fc80e935303a9351e267941097c313440cb850e83ab11cc2c785af0a7e11347539309089a14fc80c86250ac2111c80b85431a8e405424a804b081e4d0c427822104563ee480285e9093e16cc5f0868903a914fe2be853f1d564c0c7bb54178b1e16ba755c447089e08bc75553438e8e1ff41f8847b08a61304219532f845e3aca957cd4708b24394006800f1a4a1002814c4590801408e1728da68a7f14fc00883e08a7f408c29f50278aee19aa29fd2af00c6049c2e9809b26060f7ca4083e10a7e409a811d029265e4abc2238ead2606408a814d2af089e08bc9819028a04708bc8115027845e409a997c54507bd4abe223844f1d553abe31a8ead8992123a755c3df25060f842a18eaf1d56003c9578d431d594c262b78571203d4b9e16982e105ca3dca970d2e105a20b7c80952e19f260b2c7bc5211a42203b2968c33127bd064e0b3838903254a3e2a1854f0cd5497e968935f272e27ea8b5c081031e1114055513d8ada17ba292c52524bd442692c82c0a1bf15142f74f1f851e459a724c569265d03ce01d944881db03b40d780f29c8f071c1b9436386f648540b383629c7b15042a5866a9b67085c10a85491b6537e68b58d789beb03a4a1d8e469bc717744d24ddd84a6023c9a14db58cba1aaa6c7c67b0d5926ae2a4854f057e4b3a43cc341069a2c7243bc2e906b10d2e43c887700410cfe19f87b713550cfe19f834b12a5363608894469ae3170c21c4d4da212075a69ec25f1e3d33ce01781ff25ce0292672c56d154a17ba660c3491c7931f64e68347176531c61a389d098db17742ef8c4296df15342a385ac96bf15442a385ee954b15242d849f583ee505a212cd411c4a3d8a173c33f071e191c17343538766053c86f82af8cf60c7a155cdb5154a0b0c972825d01a60ec41da82ab1a9a34d413b82751bba37d466085b9088e15948998ce5005e44f43c386cd0daa1d746fc9311015633cc0c1838905de0bb44fa94a91b1d0aae06982ab06ba35c41578df918e23922157d2e505560d746b88353005e0ecc1d892f91bc62a94161825d10421e1c3b78d8d19e60ba408b84251b1d0aae55283b107660aac6b892f906a6378c0178b5f05d231c41578cf31bf21e1c3b78d8c96bf392406942ab81a6392415583b5055e00bc0148cc118fa03e414f42af954a0b0c972825d076607fc4108c6d0afe37e2155caa505864b9412e80d30efe43bc3cf821f1b1e2d7c29e82af05560024101823c96bf1e7c8778aa505864b9412e8f470486081c00482ef29560aba552c0d307620ecc1da928f16be36d41658aa496bf4a3c5af8cc1005e34f45b74b5fa5ca09d45af4b6fa51e4b9412e83b1076a36d41ae8d4d1a6a09dc13a8ddd1bea33042dc84470aca44cc672913d0f0e0e245b7528fa5ca09741d883b31ae24b841a9928f057600bc679861f05ca4c249694b5f96be36d26fec4591bf94c460168189015510961d883b305720bb49888df90c3e1092a56c3b107660ba415c54ab8c4e37e2a54c2ff1ae1529e9c686f08bcf16ec2f35289944a300c27b8bfc90af4a2442b54a58b1e458aa51c103053552862b685f0a93f043c240c6250901527602080be82f305e4092549b82ea07bc28381a6a93319e424e5497876a1824393549583da02e40d454938b1a0ff2a48c5050289517601c945ca91f024421b548d8fa213f2a45d121270e442aa44c1291631521e13a933ca90b15cc2f7548382fe1b241b9485b80f231fa34ac85b0d29357641b8d5ca90315dc1ef54758ade198a1e7c3cf0ae651d26f7cbdb1bde2eea93cd279077950aea158554a8ff00ec87544a5839e1292362d2071c2d1b0636086c50aa951862b394608fb7003c3ed547d8b1619f42aa547b8a3e1464611547985123892a3bc2951c49000e28f851b000551d62e18554a8e700c4a2787e707b151c628f851b010a16f4215546f8a9217caa25d4552896516aa36c6790d4951ae00b813ca8d3))))) (q (q (q (ReplayFast.packedGroup 6 0xa62a60c103278952ee1bf827d0a8e15440fb829f0bde27d6080827a9193151c2a685ae91730dfc44ec27d053d226e1bf888f84fa0a62445c1f903ee52ea1bfc89d2982037414a89f529aa5324445888f115a23241bf8fdf1141222e445837907260e2c45c8fdf113d222e446837d06ee226c7ef888aa9ab5304081854703ea15342d793c4a9a70c940fc82f30cba21829d0d3a124024d5aa68c5a7299f078c1a39358a99b079c9d448c9911e23241c388ac913322644628379116d532e1a485a526b153260fc81f706de0dc40e4871713e94f660fa91aba3564f62a63c5fd2765531678582211cbd530e0e7829280e300640098070a9832274a60846ca85b0d1ca1654c181d2182c4fa500fa0fa0b4c80754bf8d7a1bcaa5ec1f90a8e15342d69010a9773a7c1ae8eb0a97307840338164a96f3f441108ed4a96b1694a5947b383b213dc0b087b288770dcc1b785cd087552ce0f594b18bfa4d62a57c1a129570234919412d806a043c09683daa9532c241d48af2a6eb097c9ba545189ee0ea2a24d449071e0e3451b5449963e0e544f753598e724d62a23d4471d8e1044833544788161024768539d8ace0f6a6fcc5ff1bf24e9a99ac73d2739397672e9334a1231c5c3794ffb882e3fea83dc62525a541ce33d83209eaf30547974f4d8e2a1bca6ebcdd71eae42442238f4c9e730dec1df4f379e6e10f479c5069993a41cc834843d20f5502e0f193a8a7b7114c23753c98ffa4e2e42793c6a6cb0ac417844558ff21ef420f84552431478e1c491e2a6bf4e2c41248d98e8214c2467c46908e221f606f846487a321f446783d111b14c9e39792b291bb1ce430d487da64e21f2467c8cf11ba12e443e5075888241d29a1c72f0db54c9e25788cea61309ac9eb52f58e5e0eea0c8c1dd02d20642922c6b3248907360e68726a5cf0bbc0a052e18cf60c7292fc17306dd3576428843f21de357280cc2d71249120e28e851b09052bc680c8af09c8f0ac418e831b0e2a391a709c5631c25493689b83daa44f1c5438586a8a4171cf492651ff83c60d1c9d445bd810a16f49e451fd8e2a1bc28f8c1c7028237328ebd2e725c146668cc81a2a3a70c3c10d51ab845e4f6a8ccc17305814616a02806b23a544d63b380f087a319e41e8512785620bca7ffc25f04da3ffa860c0e9218143160b78137034d406e2ec91eaa0330e5492f4af1a4be4d7c5785017869a0d244c850158ae617ca7f2c6bd091d3ee639384d50e893dd637586e50e4d12ce7ba84b9096625627bacb09096e2542125c45925e905ee0bd824a9d57139c27a8a2e9c4f11342208e269c3713dc0ef91849b47112c2208e1a9aeb16fc2e087269adf19ec5bbc73d0d5928f661c835894074d9451e8a03072a2dda51ec37b1479347e31a848e91df1c7438786ac9123195432d8554905f054425047e18b9a0dca3adc67909411d5e04080a682b702cc3ed410982b6042444a475386ba4c9c12147498dda521230ac73d0de21c5461c45b1a65a0f822acd1371ad914fe36d91990c2912068f8812e88f31a148eb43f389924e1a03ac2211f71014e149829e809b09ec14d400b889a14fc026807500a6041488d800a83ab47f447740538a7e1134026805300eb08bc75340538a7e11342239017001602541558d75001e040c8ff400b809a14fc226800b1f7246c41148ea6801714fc2268447202e01bc80a8201089e406c13f804d055635d40298549237e319c21b852d08ba11c4082810303ae4314753800b0f26075410a8231061a4012029c04d0a7e1134223901700de405410083f30f2643bc3bf800b1d4e014c0818075007644cc7ba82df2015002e3f08581078a1564227844d0a7e406c2239017004a012c8d592cd08a6205c87f84351fca132403f8da3203211e400543f3889a14fc0ea92271d4e08bc02641d58a7e113413e82891aa23f92026c44d0a7e113c80d8447202e40740ea8f75009a3ee42c785af0a864c24137882b0efe43bc3fe83f30872350c260940b090240621f9c447089a14fc80b8015012e459c7f2827d1aa109fe2e584cf087101be22c9440809b14fc2268447202e013422e80f708d9013629f844d03aa3dd4227901b088e405c2d890150b0e0134037845304fe3f942e7809725aa350c260940b2032125489a83f684ff113429f844f203607547ba802d0b624054037845300fe111c80b83f304d209fa1f9c04d0b0e0f143a4874b07e646c42078ea684ff116ca0584c92362502c08382ab1aea09fc238852d0e8b50ec2474281a8a21f7a13fcea708a601342c3802d01d6119c44880a50eb21d1c0c3c40f07e501be29f844d0b6240540268587078a07547ba802d1ade111c80b90ff1fca09a403f85bb08da03ac0818ea702be103c03787530eae43bc3a380830e8a1d6c6a883f30212029413f8281030e11da2d8c53f089a40741558d75089e406c223901708b24ccc00a805d086a13440eb852f08d10756226853f203a111c80b81d51f7220bc68f8d170b62405422c9333002a10d268bc09108ba10d22d8c53f089a113c80d882f088e405c7dc85b118ce18e62a485430b5d16c6227844d0a7e406c29782ab1aea43e422390170a5a347c43586392032125496a8fe500fe09a475594110b62060c88e8ea7004a103c8a087e30ebe345c0524eab809a161c22983f70fc61e248938eab0281) (ReplayFast.packedGroup 6 0x4a7a447c521111d498629092aa91171484445515d8a424572886c52122191be629086f8a31314848c448898a422222881c521220543e629090f88e4f148439341d78a42075a8f2c1dd06f649e48f2525b914e1aa2880c521032a4402928c521118e100291cc74128d948c60c4922b84d633ca8f8d133005e4bb28dfc54b0a8a16ba8c6c161136545ee4c389bd06fa25e28b4c28904f5242e5ea8bd10956265a0e2c6250389239e47e88e7121545562a58668a1f7006c12c45ad8ade49f42a585ac8bcf098c2f350e186820cec4c0501b851209d414d4481806a12027e9c49522811946328853d2325343e6878a229f970034a35433f867e2e4c4c1834515e93eae7d58bfc9f6b45ec5fc4fab980613a45fd4c1189d613dc6084f4ba75a2892293c54f0a8a17ca290c5210a4e11a2670c00d19c13c3613a8de09d0b123c31a86b90de539261f083df001a15042004df989e60ea26fac60b0a4e0ed46fa4d8d845a08ac8524d1989ce465a104c20901a5343e9bd8a0892434cec490837d1245197e32f865708a9342e7128d40993b045c17681408ea7189c2b086d50b76194442790ef0f3e1d4a2dec43f0b7a35b245dc8bb02a2127a54fc72b0bb24b1a494c6790d5123762ec93de91b717fc9ac48d78ade19aa463c05d1a15173e04f915482ff05fc36492b084af13cc8cb4097812e173c12b425584aa10e42e586f4809308048df858f00912316073802091870e448bf48c1816a373245ec56f0c6a1a841778668917712746a0867d057900060008007026122e62a6858f0b1a018401048b78d7a1bc236fc72b0bb21b7a45ac4f32035224602192608b231644a0d43d187a22242459c3d1271903ce1e880f291630f44a2e48af87a2529a360c3d10d8122b61e8947c91570f4493848a987a24a82453c3d1285d228e1e89430913f0f4491c489d87a2511244dc3d124e5181e1e8860691330f4468c40d987a20362447c3d1153d22361e88f4a91170f4494240b187a202c237cc3d10df1217e1e8885e91130f448c6488787a243ea0d6c3d10359220e1e891688bf30f44870455587a217e2010c3d1004111561e88554803f13b42fe85d90e561acc22a88650db5004e00f801302812206223844d1fa521fe7da8e8490f711e41ab41cd8396073243ac72b24a121ce1a494b490e30e4c97a486f8bfe23723ccc44128e51e460178e488aa3159c4944491811a52721a5c27724550c1633a9428854b1ceca034239822e52b2070c3d104fa0dfc07042378b22343a102c25f0f2106be1bb9396814b05bc9bf40719dea057c7d5401d860a1f0a00cd4bb00e222e444d834b21ee02e411b888f01d6007400c818306fe154c0fc801f03ea07dc00982051f663edc7868239005e02943ac879f035e11e4152849116de3f2c7e78d8d045a0b441698fbd1ece4b9c9f441af9172226c1028071017207dc13d85d3046e0dfc45388ab11521ce43cc81af10e108161bf8205113601c445c80b903ee09ec2e994bb069643dc11b888f01d6007400c81830aa607e400f81f5043e088c2a88479054a12445b794bd20ee3fc479e83c9022208e401792e88aa30dfc45388ab0bfe4e82152c07103f2007c0fa80130cf64b84191834f23e108de1bf827d053200741bf82370472223c45c80eb003201c40c181f90a8e07d400980b904063edc78682a519e615aca6b423780320dfc0fa81f704063eca00ec37f04fa007414e81f703f252ec8ef823701360dfc00e886f019e006445b9231115908de0fc81f72976477c00e886f00320dfc13d85d3116e17fc92d88ac803b0dfc0fc81f72976477c45b88ad115e00640388547003a15440098237116a142c23384371162439487b8c9d1bf222ca11bc37f03f207dca5d91df116e22b42ff88af00e207b400c855103d645fc9f284e50ba6177443980b91119006600c8893003222e41bf85470aa221d411b85f3020207dc78a93f890eb21d400c88b903f207dca5d91df0a8e15442f988af0bba040412f93f890eb00640fc81f72976477c44c4873835606a4867833323f21bda00cc8b9003221ec46d887180e202e408194bb069643dc0fb827b0ba60dfc2a381f5002617fc439887110ea142c4648e8f27b222ec87284450896169c846487386fe17fc2e993df068e0cec441887290f7006403888b9017252ec0fb827b0ba607e48ef837f115e22f446b83770bfe4f7c44188a290eb4f7c46188c109ce47aa1a5c3d1297601c42a985470aa21534867942b0a12525200cc8b903f207dca5d91df003222b4462834b1192040c44588ba869721d400cc37f03c622042ff81e3035e01c445c80b903ee09ec2e9801f0032007400993a710961fe443f834b00e202e4a5d81f50a162324081846727b23a3c222921d10f5220e03894bb03f207d419282f30dda534c868831a90e321d419281f903ea0cd41a688a725c2231a038c8c910e2530443881f500e24f12438c8b903f207dca5d91df113a220c444810310e2221c445c5a700da222a44ec37f113a040444d81f7119209eca5d81f923be530444f93bf03ea040c9ec818f1d1d4efea5d86ed277d494e39f9252914306fc191489f914222b41c6889e91430dec1c088a0a9af43947e454d585a6189c969488f86fe097444753f983ee4fe2a64c7c7077153060fa94c090ff21fc46181e510e952ee1bf827d2976)) (q (ReplayFast.packedGroup 6 0xdec5b151f1888e47c2101cab104062cc2733ceed1cce10fc7364eed889a1104776555b8126096a951c52925464a22729c9ed15e60e545864c999932352c729535fa4c21d12910c37b125d285e27984f5142d081e1558da3040d1cb6396935f07e929a6a0491d8927b19e45bb47b7a44224f43db8a6894ab51042c68f6307f91496292872693c343dc54c49d394aa274c52449d793c2275c53541258c6a04924efc9df14cd556645394f90dc21c9a21ac0950869555e9bd9166aaab18d417c40b5815e02d401054f582ea53d2499c347065e24caaa9c63324f9554619d83491639274e1ca89d293bf277c550554f826e04e401054f5839607340b994f494f329e41ca89d893c30e3c1c689e09d1308ac10f8e88aa9b29841a3893693d327a4aa5c22d2a9308ac768553faa7e08b410f8fceaa8f39dc7b3c2211ecd0eee39a83baaa8b034c1108c789ca339440ff404981a60122952cd2325494a06712858d2502100a952ce25254a0ff2685cd0b08f12d765ae898106922682aa1cfbf04523adaaa0ce0f03ad54fe7de8223207554de767822f20f13c6e135825f1e3527cea8789eb072627ca1c2c38513d53fbe34c953693d33ad4117903a86f30de41c889e89fd33ca41308fe882ef0dd40bb940d06e13cee7f782611e7508ee11d8206aa7b0ecc2fc802103ae047c19155338ae654ca8ccd19905f154ee27b8a1caa733afc1179054a3bb47744da55379aea197aa9ac20323413d2e5fe8eab9d563d2aa99c6330cc517de2a785f6940f281c55d52b1a56250f422a55319fd60984798552f90f254b6a96833b0686263aa96d52d163900f601e89e2aa5b0d341a4894eaa4700641e886f09fe309b41318ff09f67098c1368fb29d43548c75052efa5de3002a95c26304da3a62a94d0f92519549e16186669e7f17e41ab4d3d9e7e09ac69e55258a82152c331552384be3b4aa90c34d068e28525aec34d068e2e0a59fcfed04be40f2503c203167d27ee5ae8a0713f60e1c50b53bba776262aa8fce5f04de3b0aa8ec26b1e65432e136826f1e5137ae8658deaa76f3c549db50cb888e432aa8dd03d1e521134819551988f251046a05355842e4d5410a551797822f1c50c84f7178245fc5bd55158a860f7aa89c1570d0a0ac41914a0786f20e4c503492f924224ba5aec391073a0e145ae406180c222aaa88c63324b20be2a87c38b072e0e6450b41598cf20562a86cbfd07522e22674c415081e33a2a85c683063d54263418322aa0f1264393550581260962a81c56d0be554062c7937b29693a06046846495033a0454054ff8e3a1c3c35454fd8b1a50f2a7dc72103a2128aa7cc8a70d49283e27b8a0ea9ef12bc62354f59aea1b2a8e5d1cb137153ce2908402a9e34dec10a50c38092430aa73c6830e4d4e8e7da8bfc9ccb539c7328417274546e62a591b8a9df470c477865f06a153b639e92728f171e2c85e54eb8092086aa74c72700921a0c10d54e79e863d242088e62a9cb0c3c39354e383e60d5c18681d69177451445d54e1973a2e242738b9ea9bf170436184548a4b14943408454a9bb261c5cd84ab173d17de2a285f69d03058c0b08e80890b1b042425379a53e3ea693091b89e0f1a347984f03a6f23ea2622cf011e0e10fc78149cf8bbe273a51acc3d188a13dc51a44018b221002341c6830cfe1152a6dc73d04fa0dfc34c92c707a153662e58726a9831a6434f8726a97b171422a466da4b219b281fc019110652f27fdc16329813fd675a841520653b9e81f86930d22420272bce5720ce10348304e57880e104c83640ad9cae02b476f84091dcd3a767fa94d91ff63a72a6cc40908163a7aa53c8a70d4d23ae05180a111d5511ea2394a720c140fe81f868d2075535e6ba8f750bed4cd6a5e87152669534e35f94bc8877022c21d8252a3a7165c8e945f1a8fa17c2a60c1611ced4e7e9cf8eb4a97b1974a5dc73d0de152d610d88ab0bf2075aa36d4b528da2822a5ac3930722288aa56c19f0332075a85bd0b706b1529e83684171d91525e81f82e51ef551f64538888a8e71b9c319546d873a2e1210ec049043951ae04680c0a8bb045c010545781fa03d40eb544591ca23e409488eca8634d8c15d814f286112ce2598b1ca8870264010543b849a17426dcc02d0ede1d746dc543982360562a18d0730642162c2d5542fa20a34b2a15c5650ad23ec23abc02f0ead50a6a2b84baa83b203425d541b8cf24a1aa0cc36704f5503692c82bc89b313640e6540784660f021b6c36d04b54fe635e8180a3e302048f853e982ee00829ecc09508714efe99e9386a75b22b492553a78ada503a9cbc73f0a0a14c29c6c499099613349bfc7270a423452887c56b221d03860708292812f0a2404b537b80b6015c0eb534b824619047d651f58ace47d299dc01b02814bd60ca81d6a5db024c0eb52e981a217f48c84bed97da29d453685d914f138ae17293d697db38ac5e185df17d94b9e42f913c918f19e435645218a42231a2c8c5210b2135d62908d749f7314847dc47458a421d127bac5211ee935362908d4c9bbb14846ee51098a424422963c521292d0d4e2908352a5631484a1c4caf8a4232ba955c52128314a86290934aa53f1484a1d46338a4218ca942c5212839430e29090c2a4f31484a0652738a42510a69dc5211a7549662909258879b14841e652718a42) (ReplayFast.packedGroup 6 0x1096749903d084a0a2412f8fec95030404150438783f62cdc35595d50cba0e1c4e589c70bb63cd474882a109860404ae3438783f62cdc355865d137e574459b91b50d5607ecaea8a811d220bb44f48393070e130c1b88b56abaf08b473f55d58d56574e32e85f4aba307ec59b86ab0cba26fc5d883470bea3cd682d822f1d852cde4db865303f618e4a508f35068e058c19a8b369e6b194c6818639294230ec2ed8ec300da2f5259bcf3517622eb459b85db22420ac45ab83871da53cd61a394dc8ca707ec90586770b5e15b46e4464d8ca614dc3264425884a43ca783cf071e69573e2ee8bfcab9b2a94a81425184a20a629a3c01907a11c7e146934686530ca438f55cb9eca088473a55c9911a0a6aae3c22b1cb957169bd9224ab83437471d9422ab7f453ca88c7c5108e56fa43cc69d0d2e57021a1c87913420d0c4a84597a216437424e849f0b2e38ea0fdd25d2a2207ec5834fbd84423ef2a88d51124b9570e20a84071d7154460fd9510ab83222431988d692af129c25a8956aa23544458c55bf8bb6185aa1ec425042a389410b8155287956f675a826d1d8556ee08f8374ab73046c15f55b7a67a4562adacf2904de40f2aaec6ab17c5285675a826b1cbd281688482c10a8a4e42101d55d0405280e5018a050b4a28529cdca31173e0dec5b54733a7520f043998c50972b4e6c5ca4aed95da0df459255b386ee0e3c5b34a15942a2d6c1c48bb6aadf5124ab78af89447288c5c2839b14114bee1998a7c9fdf31a47f7518fa5f20be27f9c38f187d13a625584e89e03463c7804bc79fe641fa5c0cbc716f60e5450c4a37970616945c046718ce228dc97d8ba494470e3c1c68a22aa2312d44aa52c597aa0ea45be50d9aa2246621c1cb5707062ec2578d2c521b22c32502ca030b4a28120d7c1af15e22d52338c671146d56c66ba913cab5f4fc45184f1594ca0ea45484d3d9e2a34f2abcc5eb2af145d6a6e8393186730fc8ba8c32942b281450a4f019e0207faad6c6e70dc2539a139c0a304e513a661984e9185548c60e39230ab5755d4ac255a9962a2c642558954aad30b7c49247138e421c4c35251f3806a47ca08dc11b2ad1307660e85f4ab4f55d42fa54a7a1f205028e2c6e10092221a7abc7410e7e199a6c7c7411b1d3cb61ac83510e8219ec3524f038d7e34ea60acc151eae529c21e8f2c988b31147818447089a3e5a590cb2312b612ac5904983930647129dcd4d908653ab66a1854f1d59136626c935ea38b254c1a38af492c72c742d485a51615172e9dc91c48683536421c432986820cec19489628b8f171c2e5918915491a9e39e86a6ab4b0b6c63055a395f20d1c4aa55a1932e2c1c0948a1c93070d0419d8982ab3f4bac31954d98b8e5362acec4870eb54eee0f691eca1c343849dd8af2ab374a3ca425599a9da0d42acbc6e32ae1565693994eaab270c14446946eab230e741c88b029f6b3ed45e0558f8ee652e2ac6c5cd0b925302ac5c33b0682261aac4c3b30cf635d2634c54118d14ac62fa873d183a1a9230ec61d2561529e60a8f2a9e1f3c3c8238407209941062f694a69e1f103420990409e0300dc78048819fb22204787558789ea288aac2c63922792ece2d485a71765560e3809248ab031cf4a53557f914e482a53cca7914c155f65eb8997157a2d047048b7c9a4b11646928dc2aaf71cf437954e78766539aa21c8ab288525ce1a3832f12e555e62f6946eaaef17ac34195759fbe3dd2688c5bf2a0533061b38d11058131f66608c7c98e3269425a8bfc94af1324244493598e22eda499c93314ae0cd449a4f01805e00cc780557382e6556aab8c7150e161a92ab1d2d5290634d2aacc4a3093a05447574db9831236e259ad567166a0cd44c354f583da06ac0d181cb1eea53d2a87c39516a151be39e9558946f27fc51b837d141928b65188a2d0956249a994c1c303453fbe34f8feea38b2f142d28bc2983b15cc3738d750be5306e2a0946e945730745c98395145528a65148c1b072a2e4286fc54f21bd404600891c49eef404416f82cb1eed404680882d11f1d48c60df81a2a2c30b7c9184753859e1d4a7f2c6b91fc938260f1916093ab4ca4704437986f227524ebd50f13ad0de61c58378a5cf170497345e78aca179a608c4f518211b7e27686dea3df1ce48f747a18c6e1e82609c03718254b4626485430872006c2a2848ea4f3006422a40498402012229fc72b0a7d215e0158856a2c317fc9684d5d8ac635721e3c3c722c138ce3428e328b7f16fc93c489b83f2226a951d2a32ac628c2599c2df05c23e22092c6370249259e599896693e355c4ab9838f072a27c2a85d50b13160d0457e550b86760d1c4ac53bb868e2542505cb9509ee282a18dd50b03ea0c6a4a4c349068e25224d8c349068e26c25d7d3bb068e0d345d7557395fa0e6c508557194722ec41c68b24aadf2e941cd8a0c8c831904816912c913f4ab444f556d881e4102570d29f094125b65708959064e25b2570c331067a2b82ab5c94d064e0cf44b2504f887e413aab4c11f03ad322e1a389211915259e4c1832f12cd559e1a3832f12d1559600c80d8a4433adc2268ec299170d1c910897e940328046458afd07022d5a645cc8b071a2bb2500ca1119162802ab1c4f9187d558661f8b6b06fa2e7a45bc6f7116e143aaafc55509415576687839516c7))) (q (q (ReplayFast.packedGroup 6 0x1cf45f14e85a3d23a1230ec20121ba034c251870d0c394c3e17c8119205a1cf4abd86bd1d0918f699e93870c794a2e1a78be2a05b1f6c1ab895d04ee477c6858295251518f61b8836f0c7a40b2978c5a50c2d456e2d2915aa5db0ba49a852a3a67a4fc2945c47902ae00642f685eb0d060ecc14f81f3041e0a3c45990f903ae12140c05289a3764f3433893c4a4434a8c94451e7973e0e3451849f183f611ba0d7c1af13e2512499e8a0f941e2e927edcee104423f6a8e7c7150e3a14928d2d387267a44b2815d1a5288d403e815900ea34b0b2c170932f205d45d604f80eca21b480430b50fb8b7e44f2815c2e1059640aa856c7150e3a1c8429250898b864f6282bc1fb21ba4302829d3bf25f1413e9c39555091d412e5c095169733110422690ac93630d24496493793622e641a68936a093085c02486bf0402034c10b821529e2012400a801727f12a168d28edf089e398a1a2ca4b150a0d1449c4e199c324f8c84484112135277e2e6836921f64422271c6c109c51eee00a87ba85930b244ef50139ea610fc7a44a398d221a4c7b042c985922ec41ce8a1085930e4c1c88a38858f0b1c16e82c91ee50b1e7c982c72025411644186f09e8b14840eb925101c60082047c08f25d927de08b8cae83ab07547a24335866a27da677c63725c12ca61fe83ff0a9233ba53cca791cd6104c7314a79882a10647a448eba8da29e20eac8eb03a9253676284152095084633b821086572534ab5898106562cc222ec45d03ad25864b08347066a2ca24b0c975065e258276bc3691dad3a86a958ea0a08753648ac4e5382aa394a740c44d1db5021e0438e809ca7039c9c14a239446394a799d2211cbd024604881d694b32964799844b089a415a799cf3308923cba53dd29d267a5042167c2cf05c63dc24b6c96d14f61124827496da092415c21e905292d755ac4b68957096a129c193896aa07b411c1178eb6a00b317485e482f85824be44174ae1817602cc44f4a7ba08a110c8214a5ba54202fa52cd049208a113c7954a55a5c20ca24fdca2517120dec5b248ada9fa11544568ae0930b3b141728e7492ff26ec4c3834d174525ce3199474926f26c44c242c585b60b147594933a00a0b4c825492f85e64c3c17d4921ab8655b475b48ed826e1be205ac921125e26441bd897e803b02d400e8a550e8217cc81e401d803a25cc52a866fa9021aaa329d4eb002e443200ed2e512e6194c05a82a114aa1d046c791b50d5a119c08089330cde19e447689fb250a2e2c7878a75126e298452c822914b60074a054a558ca62a524fdcec11d6e397c209922114d925ce98180b50b661d043298639054227ec2339369020225cc53d893314aa35049f6954c94f742c447649738e824b9487f843708662d5c00a84cf2b2923b65368a63150624e453d932323dd194e47680b50ca61d044b9903d8d560a849b486ed0be925ce47685f38ada18e42f9491792e64bc2476c2a10202245c865409d813a028c05088ec813b289404e890c9fdb4d042fa4ed78b9a1b2a329c2a1016a119c329886116ba30c61128d4118610896a2082248ca70a6454085b30ca60a247484e5b9ec638da6d9c4191dad348e2c684648cbf07dc50a865f10f12cd62c694f293f753fc2b7930087cf397c1178f30870f48fc82340b5816a4972118cd3b08a908967b183fd1a46165419041fb8c1607ea108c679080507ee074829281fb0f9c9fb8231044a3c4205ac0b512ba084472d80fd03f640f443091e713d24cc41a491ce816b3fb40fd865d1cb646d4108801901fa4b9474883870cf60a8414c820d13d20bc499f89fb056602d49588916870f2cd407e42119fda396c0fd82ed13d20844890895d0cba45d2108c0fd10c207ec72d8fed1d2203f46d989e905da00641c391b50cba0a641b88cff07265374ae085972826084408c95c713f602d41504feda516396c35580fd03f627a417982b11fda473c1a393309fdb1a443498feca76b12844ae528b81fa396c35588609b670a246d946878e4e1644343510d802a06049bd4fb38d060c7272dca8101fa574448bcd3d0986245c7494b3fa59e43ca48bc21f045609bc72d40fd967e03f448b89e881fb03f40fd95d317c52cfea8e81fb003203f42b78b3e81fb03f417d81fa96df0ea49984b3f8b6618e4abf94a0935b267c2d289a0935326a42ed89ac942b17242e6910287cf3cc472f82291e1503f65f180fd142a07ea07ed2e503f64ed45528b6f2b9a432c07e83e7167e04dc9454b3f811600fc0108101221a05544ae40fda76a5734ade8b3f01fa15bc8ed82211f6503f69da95cd167e432c07e95b50342387c37b85db137956d60fd93b52b9a432c01f93d2a76b4ed4a8eca8121954a2e94687db022a044ca2b928aa197432ca8e95b49c5f38bc5c8553183920a4a79ac101203503f60fd80fd17c628564f495d5122f09b479a4653aa6208bc50a442582360b0207ed5d1070e12dc07e895d2b7a109448b8101219503f6329859d070e12d467f8bd72b7e2df207ac0f501fa43e21b3c3670301575e905873d0cba47f2ae8c1fb2b9a4ed42fa865d05f52d5e1508b5705314ed62fa856d25ca07ec90593b50cba1c5433a86770cf60064abd82f328fa045c2e282c1283b4cf494e850ea07b058c0b095d69fdb08ac77c4b5781ee0a4a59bc7d30d1a50721c3c38717c5) (ReplayFast.packedGroup 6 0xa540bd91b10ba60e0c2b685b30b5e0d3c34d858d2afa56ac1558415080e320a1c1c105052a03ac161817b236209dc13c825d0ba60c945b590df18d20e0c0c180a5079a14b42338507091e30f41a795710e26506cabe9285091530f61ab8b73a21638da1e6c27923620c942e9827702f60a545b583830306041407b80eb0586006412e8b730a1a344c234813917c60d3c8e195710e2655f41e6845909150e0e28a933d0ce24dc41c18abc96d705ec00c85ed0bd61bac5b594f906ad2dce13c81ed014a0064a048dcd0dd63f7c5b581cb21b12dae1d985ed2aed0f362d08099079a1192339c67308d92da61da85ed0bd61b9439e9593114e4b1c2d7464b8ad2192c0ff4b63931e27441ca892c95b70804069801906ae4f34187830d16c614bc2968b6918d22dac0cb8adb03ad2dae10080d31f9614548b38291051e1c9c26981d696d30804069850b1eea3f2c9e74b6388e211a40828ca92aea344a10cd0dd0432539a4f8c9f1053d2b6e45488a3053d25464a88aa916162bcc7048ada962f402c169906a940b18fc94e49db8bf20c8a42fc9ef161e13bc58b43bb83123d6a0e1c56b0ad2157c84d417b82f60eec9a081c31e5a05ec1dd914b0e1a4ad413c81ef035243440d5801905d204e445583570646083447347a79ca611b2274d02b0917399470c8e9d00fe15a467943bb82f609dc1dd81c30e7e1bcc42f853126d21c5c4ed41c399ca1d0434d8531038656c21ddc17b1e5a05ec8d8827704f21e9c1748045077609dc3a0834f2ae21a9438991c30a624da4abd8677037a070414f837509160a4a1ddc35707760c1c159873f0de64da438b84e88f4f0b0c17c817b04ee3f2c3d387412ae21c4c8e1853126d256544edc1c100a51e9e13b817b140a46c412e83570f4e19c44ed4a0586e20dbc38581bd0a61276e987937117b6287427c8bba91cf342c71b47a7803209dc2f6873f0de64da4441919f053d19ce233859983f60a7a274c0e1053d122e4ed8a0487770ba41d5d28906ad0e0e5eb8b7d143a17fc9d94303a53e46f2173cb63170906be05a806d00ce239a0bdd1b104ee09e40bd83ab070646940d781ab21a2049c08b823907760b9c181835123ba442c2744303a222349a173c2a3064a2e7c61d8b19187e2da49ab87c30f4e1eac1738c3d0eb630b41818b4d060e43ec9e243bb84f206ac11c811704ee16641ac41af84ee0eac1c191a502f646c433983bb035e0d44885848a835f06bc5188351027e26dc18381292a8d0eee13b83ab070646940bd85d3064a0eec755933d0d7a4a54abd910b13810eee51883bb25462ff2576cb1709ce2c3a40dc4450896418a1c1c2771036497c13c90d1075605ec8d885d3064a0d441ac867b06462bb41c18b6b09e631c45dd4b6b9a06300a1c1cb9f18762c641c193571e421f144238bfd0896185c1178ec695db55ec42f8c3890370eac0bd8673027e475a1ddca3107762ff4abd86bd27e119ce58c89ef09ea2c3a2ccc73d2af649ac38b8cae87072bb41c1838f06ee2dca242d10d27510eee5cf8c3b187a4e6c1dd85a522190eae0bd827907560ba40d584852441122e51684f71865121617481ab0b322f8a1d5c17b04ee09e42e9832505f2121491081370272497c245834f198e30cca6e881b0756453c3e28847280a242a1d5c72f136e30b45a68b6b2816147433987c30f7e1eac8b883ab189245342fd820101c22b32663c27921a205ec8d88679094643746638d031b7e4f14aa286a32b6136fe6018b8906fa2d92681c4f31a05331e00c85d3064a2e7c61d9561278a55142ce856d0b7e1a8c45685fb2741190e4cb8067120d121617c91b1003209dc13c85ed0bd6121417c817b205a1666abd86bd1d5656bc7a5448ba19200641ab874312ba0ecc88586851a8211e402f8219004222ac7dc8098890b434486481370272121439e957b114e1a9438b888325ce0a4c45c829f02e25252242c357003217b42f5868304f2434419185991166220c32190c904ee121424545998032084c10788ab292a0a7a245c48b02ea525423844858bda17ac3418d4100be166401088ab11660264242845908652dbe5cf91e706ee49ac5b544ab8e1a473a0bdd1b104ee0c940bd835106b20ecc33d8191201e46941848307094212ac7e694dd071e30ca5b4cff3173d12ae39e957b0e2e1afc663847108d20414654419195f20ea458c417ba36209dc13c825d05864c3c0bd81ab05d2497c0c8917b2ac22dbc255834f1b7e5374619837d16d136fe868942321ba4c8c747419182f609e40d5813721a2006419285ed0bd606445b7873d114e3a1425091e496df0c945b741918bd617b400c85d3064a2e7c61d89b717c6502c39e88a70f8a1a94423859d0c2d05ee12e91b105864c3c13b827903220ba402290530ce218f41588357267e00643ad8597293219e4aaf81cf1d1e05ec6df856d0b1a537a829c019064a17b42f593512736414c945957b069e229c35c882f23c94a2e1ab910b12b9414e9459052a6a31afc158957b06ad064613b81910ce218f41b8836f0e2a071c250933fa9ba30cc1ca8a2ca61f3b3c45f9064832317ac2f6832504ee422c17c812703220064816930f2af655c445388830b1a12748f2c3a929b906465cf8c3b14624ea439c87c723ca1ddc5b5933d23be30d461f839503212bb65768afca64715b4a7e85aea3d3)) (q (ReplayFast.packedGroup 6 0x3fe2528c2e7278912b627284ad2a1927b637b86708caf27b4660838d0cad28de6748a3689b7399c52841cd845a08ac76e4095812a136c0e64ff38dda3fca87dc6bf29750db604981cd0b9a0db2103c20716094366aad827aa1933b645be8bd7143a2f241c89414a15b0e3452746878dc21b9c34350138dd21b8c0e64ff9a82a2f224e9c56b230121ce5be8bd517b22f5c4398bc886f3274c8eb83789f1b07d402f802086f3477c1bc4e0980323822774d34f26013b8e7c6953889b7136c21c4ed9977629c42ee8bd69d5315048aa4e9b852253925b4cf7716d133069be8a08982f097c1368ff893af0b2c1708eb293a7275c4e94a37982e101c51b49f39d3646bc76c49d393e6274a21ac4d108692e665cc8447211912b607584ad19824294012802b1e9139666f382e11bad37ae90d829303f64daa6f3cdeb1bcd330672690131cb22e648464bb39cca09aca2346498ab61922591caff07522c8a1b3c09306cd28de75482d31dd112b651b83a9095928de5d98a3684e7177c13946498d1a1922628c40d08324cb47714c4783ae046c6604be981be117423244ad895a16945f444ad97ce311c2568c5097d3169c5f446cf8c1e1b3a7d2d1470616520a5cad5b317293d06224843f1f49294676f8ed9088e398a45dcd41117527ceac889f2949b078c0f388e494970e4c9244a479e825032520ca4d14962904528816d148d424686a93c491bf237c4914b3d87a2229c963474faa4a4c1427144ef89de1d3a1b7c36f167a4fa2844ce7720fb08bc7c750758bd651f27c6c22b045a3bca589cf8d05ae2c4a837c7db21d605146b8506b8356432409b9442a083010c9e94ff38bd61bac8204c1183963fca458c3a1116113be60884ee938307d44e04a7ba1fe29ea660c0931981419613791f08ea7099c3a950638e6e46b2463c741118d41663979432a0a702e49dd502d82a25672815c4e50665403e0fc945c83ef07dca5e500d83ea5402805c637286140160fa94b494d302e45344ff3837a440212ac08d04a922be00c88ae9fdf1cf4a914fe981a21de21c2c71f07091a0e15a868306422234a614fe39e32063c0c68efc9f9b22ac0d44f3b857a56ec15d4f199ef640e40c58f289e2f045c7028a0505712b961358fe8949309ac78b825f087a3c624efc09f11e10e164ef8726853b0ed414e4355a45a0d5208fc2bd0576047c7ae437986f22b941c28a4896331cfc28294be812342240488d7095db2bb458c4f1b9e363cea030d0c921a201840d4467f8a9619fc96746f98402034c37c4fc99f9254e2589c2db20f92ba65898af506fa2ba2599cadd1666525a7e4d03d08960f9a4a4c949156d3e3682c90389c13537c1ba4add85b20b5c16d8f92858f0b1c9b044f18e1a4e62277c4f109dd2aae911817a92a7254c56e8af5155638245884a3f8022010c51f4f4d8e720f04a1687c3036a563a7a5cf8d05ca41f22c9d0dd2182164a77dcfad0a963bea7a0c3b105713a9e02a8d149163006462e88b0989f11e49524c179dc20b4c75344ef982e13bc6274f2d8dc21b9c9554f21827215546544eab8e0247aa742d065088241ba181d29f060539c62968d750bdd38668eb8b069b4755d437590ac9a4f437c6348573079e4e442324d0f816602ec01049c18dc21b9c32c89c091db080406988ec81eb42f407a900493db2b9c579837b13d9285e18391d69417285c5054d0395f22d541c08a0c838307240e081a28bf32b6c0a085f9022e0c8a61fcc3f1a050b9e68782e72a1e0d6c1c48d0e9a070b84663cef904423f8a61fc2e116d708bc1118e9496d34f5c8334b17844639c22c9ce25042a164c02b846487073c8458b844107060b4c8064a0787f235024fec9d109ee24b24f8c0a52331231607188c48d4b35d49f387268ce73f241108ec68caf0ddc4fe459b8e1e424211dc11b2211081e5bd838d1431080e3868f4c82f705ec33982032b361a6434f86a12362006413c85eb0dda1b841e894db0092081c104d12308d9081e2f583d10dda15cc44e95ad2af2166c06982ab04761a9422c8da3140d080e0bd8673003219744f88673069e05ec32e865705de0bac35091b1003209dc13c82030d4a3fba101c29f0d321a7c3508573040e1d249c88d7521fa53d406982030411081e14f86990d3e06ac9b48573290a4bcc82582071ae927c61da8fee82fb05f49a2467386b205ec33989f094031bb49894673a626006413b86ed0dc2196437388b326d2012433949f182f64c4c2b980190bd627c47ef95ad06ad27c600c82770dc2196437389f11383012445946a5855610542098c9288bb319c22e41358bfe04d2274d0ad09410e0e83a8f4082f705ec1c1835082f713a414a838302f6006461f8b6908e21d047969589227913a60bd84e90766340a274c4e907063cb2274c3b302f6340c66391b126e20ecc1c1817b04ee09e412e829f16d603ac07b81050d4a060c1ac867b2ae230e494e8d1318d2437ca7995b909d11a9600c82770a2e143c2f685eb0dd64cf434186a513822802681c56d0b664c0431c867b1eea17ba663c38304ee2dac4854ca9833a065c0eb4c3f87060d625b5ce330c7a442a56dc00f267501d603a8ea689173a2c1118edc879b162c7ba4303a392132ca838302870705ec1c1829f076a006413b846d08e203a40fd852f15b60d3c5b4905718d2170c63395408707) (q (ReplayFast.packedGroup 6 0xd3c972810502023f7c08180d90ae6150c2a0831708d2028c70790dd17d2080a051d1ab0f1a4e8c0518a2c862f17d40a8856d061e4eac33c873d069e15ccab8810502020c9408180d90aea155c2a085d308ce4e5c1fe831723564f145308bb327d90c5e14c827d25ca0c9416184c323a6194c7e5835b13b2389c864430f8bea4b9408280f702a23f7c2a18357062e0c3c7ba881517c50c5e9728fdf16ae0c5c4ae951302ae54140eb4317a72e1cfc256431194ce2e3c0518a1082a305442b6823b06b20d4433d92b081b317d454080d903562a0406c82a10ae615b42a38543062205cca828103219e080c2cd8c39003a0a641ac835716ae04e4106906a86232a0406c92bb054108ee081801c82a315cc2b68713284d03661508101054203dc2fa8509054210cc6e680d915b635c42b68573268215148e483110dca07b42ba81d702a23dd461c871f283a33c418b41518ada15cc9a085090a8a472418890f915b635c498386e50dd615d438e815104760c5e99884b3229a4bbc1c5838284770c5c70240d98bea0a842198dcd026e151c09c80d90ada15cc9a085090a8a4724188810304750c4639081d10e264ed211dc5f51fbe373409b86e50dd607b4aba8ddd0476380400e423b84760bcc18883ab06ae2d5c3dd815084770c5c11d44338bea0a840f685750ae615b42a281c90396065c0b98103086655d4a0082f9061627c2219d0d52b724dc470c4427827201121e4c5450a822a8a182c6ed2a6507161e481c482b340d481b9039084e40ca0a8d27302b1007e00f89e702a10a7624e94fb0c061c9a0a8c29d003e2a5492e874127da082429784330e4a18640a894230eb64e3411b83050a291866a4093032471054633c8741041214bc3928717038e4dfc24e815108da186428a848f060b46fc18246198a5e4e5c26485f50206114672284db081e105484184471e8510ce9f68a9524ba007c14e8741041214bc33c8433039e07443938603093a3924228460389964d7a228c1550e8219e424d93330c06114428a4433a7da2a5492e801f053a1d04104852f13ba508c7248433076a0ec41558413127629949ee8a43152607644374433a846392497b875b0cf24e3428a8f750865180e3ad941b03a21634acb8590886719e4a10849b283e10cc2638aad0555131e33c8727115a565a228d147236238ba14ec01f152a49749f68467018627743a08679127623c40ec8069053a131c8ee80190cf21af435c86bb22f20fe422c83d108a1131e00c8679113a180c22d84519872540c9819064853b277423388f1152e027c54985d924d9007e54a925d0e824fb49a092b51cca139449d829d003e119c150401f8e361c5c3a08e6503de4d0433c801f23464a1c94f935f269245e200fc6790e823994a108a89151e4d0454b88930d861b1c8bc84550b1a48e4322801f15250a765478a970e8219e414e8a8908a21c9c1da83b1148605b452f4451a5ae2a2454785fb1526131c2098450853b2a5c3a0867908ce2a4c47885d90e560784034829d0e4e17ec30586191486212c0679134a3bb0a7439351bb883e4832847c34707812c0639585d91601419603c84da91bb17f446e47f390961d9c93d44518bb21cac30c87f308a140562e19014951b036408188b915193fb60d080f49c4f29e413593709b534d0409f45f18b7e17c26cccd3d21d134e631b8454848716ec1214973a20625ca52aca552a5d12a601884a924ad21be847886e999321bc900920e955b389c5568cc8997332e46d48d3920ca36627a8c5b30bda16bc2c5873d0e4e1b843544f018b1a40a274ed2611d5d3996283914a9b7b040423842d585aa36f2729c05523a9273e20a89ce9c5f19c49b84a51a68211c24ecc9d91cca3a747808f5093db2aac15049cf880e3b92313c0c31fda11c22e6c6270c95142e71785df139d0eae9bd91d286cf4374a7881c72845024e04981ed075604046e690ab02ea0d5c1b382991b9a05d40d5850b0a5a2a5417c8d3d06160a345a145139b9a344c0d543ab812607b405c82950356414c0528dcd246205d41ab82f9061609ec391836d0a5a0d9e827928a8127024c14c83570b9a1bdc1d580dd0202144c17c82b3061234f408281d706ce1334945451381260eac87444ef89de144c74745cd85f20eac049835706120c2c17c82b1279a1d0c23480df280604140eb8b570e4e1734a8243ab83e20d5c07b83ab1fbe1cfc58c84ada6be2dca049c3570202477414a801904ba0c9417c93cd237609ec02282b306120c2c07b81051a6a1c8c0eb836d01260d9ca9e89ed08d21d0c2298e53095a1bda4f6d2530a5a29444f69370a3bb0be414a810104f603dc082835723760c240eb95152ab5473e11784daa35b169c62a4c4f9c4a313a6eec1ed035204dc09c8ddca33353dc4e35181890e14528aacc01097226928a6d0e91dae1e32891cb7d072228725dac6d317b5273e2ee8bb49353273c4d44ed78cf230e2590c5d916412d0e92c8ed70e4d259626d815f188905365a18999029a2592888c5b30c7223242b693c32b0a229c7ba50d996362c7c2ec8b0e9bbb55946544b05961a2c2c2ec8b0498db0a5486c47f798da3f823f0c7f70fc23772886cde705ae42c2880c6bf1ff31cfc3784a6f91ae1b8c8814a6184d627664ec8a7514c2531c5374e678e7e4da2674c591080533065eb8b7d1db2) (ReplayFast.packedGroup 6 0xc1c99c8dad002e442435191da951f0d747c94a8da3623a0a533c22f1f5d298601c946a8b430a2413e8d511edd12962e184c91a8621ac00d848f0e8a151437592f288cb48bc2d084650e2a129252fca5f09f213cc50f4a5fab0e2faa1e6c56d26b616ac1e68c6880e701cc646804f00a252b2523c20101a60e8402b805b2959016690d81fb00b237aa521d2a71a4616aa449c605112528f608c92e293e34c74630496b92d653724f0d34113c104ee018813a93b315cc796460383e2180c9b4465f942a197c22f860d851a1832274cec505a63a8a0e8c4e903a214924bec02f04c246a2477c8ef28dd25d65998b1c8cff19fc1a3834d16b519fe4be834912e90ad615a867e90af1a242d9430b8e1a0c2c523464f8c4a193a119c06d03c61ce42d38233211d144632e873d116d10a68da88ef2b2902ae89987870eba1dfc3ec802f0b72020421492170156130428844ab895612723c9c35b1a691e3e14a801c8e27170488140a7814e3eec11087928be3475c9eb429782f6189a02fc05f1e01029e42b902f0b1e4f0481885650f1e3acc01480a7095a315c80f40a78be2215c817858f052e0a549e090310f1e3acc0538f2700520a247f385bb0aca097413e8d870f9a1f5c877878910a209040ff902500fa475c01f94ab03360654389478f852e17c414a80788be31e4c42b902f0b66215c8178639052e215c81789d90bd2361c0fa82910b1e17c481880a71e4e28f4351869b05123f9c131827d13e215c480f8415012a4094428878f1c2528f66c39457054127c642b9417205d17c62b685f123c127664ec8eb302060a824ecc0630039029e42b902f0016029a42bd1b1265d0a5e14b8793a3623aca14bc297045e40ba3acc67b0d4d0a5e14c82970eb23c9c912801705f223b494642978eb23c9c14b90310aca3894810922500ae016c023800d24523acc14c840f04ba0a7c6c380eb28ae30447bc91d727e51d66912805b001a48a4759858f042e361c053800b206247842b682af1a2243940bd40a7814e1d641159008814f277c818826f00520a244ec8fe70f2601fc3ae87d5014e01ac6b684ad203d1d6614f85e913be40c4137856503ea00a43ac8295244a3894810840f10ae020403f90252ac63f9a42bc017002a00340758857151a407a3acc0eb04de27c4053875921de0a644ecc27d051227624f8c08100fe409404b8fe693bf163c9e049d99aa23f9a478c4c925a912060af8415090122e645c8ef908263b8245cc4150832426a3ddc52519d1166e35a83891c350b3e1a0801b0e8906461189341032224f45f14191a682064405c846f0b361c7416793410e42257432d819100321c544538815038208c43dd82750ba11eee22c8f0f1215166e118934116ee2572259d2112999064640a8721038208c49a0819124ce2ddc52c92ee832320543dd8721038208c49a084e509662ddc33c93a329ba42c4a8d8c8707522dbc0c844b3902a1c840e093410b350b3e40a87bb0e42070411893410dee455c38d84e50d4e2574259933125de22e416790b12a36321c1d48b6e859f006405d80b30342557c8a282c7858e0b3c9b38f889173522c4ae48ad95b6474240ac8150f760ca2449c6bb247521be57090d1064120561188d6f0f7654ba3e8c10308e11eee1188721266a1e769a08be28e4346c439047258e7a4714ac04721a68211c40e0823102f600649a08721268200640f680b90e4a1e7409c8469038208c40bd8fdf115217aca4a8fcd219e119402f8e908f3b02e49a08277038208c40bd85eb0bda006412e879d292a433c23484530f76229c5bb47bbaa5e30542e5905520a23cc481d8ec11fd600a4a17916a8f3b0704118817b00324d043904725838208c40bd801926824764390cff317c5070691194810afa070459982c30e3608c451e41c18e36490c13d923103821bdc643915704624d043908c3909651c8638d8d6305f24e1c234846507be0f842a0800d0942100a029c27500a51c6e38691fc846308c49a08dbc8e270a3c80646c386b244ec1ab42318b6608c42b685430a823fbc35f86c314a231b46e646c3a68211c4118856d04f6150c2a08fef0d7e436c2b786f70e3615148ab91c9032e067438a868909ca4b546b18557260609749a0818302060a5412d846900fa2b6c23282c329e6575c885882f064a4b14075950d09b6375c65a8cf3082a535479142318b664c0c118817b0d864c043ce8f508d87006411885eb114e4c0c0bd873d03da1aa439e80190dda1b8444381a9039634ea118c73d0d8600649a0827b22be2944075829525aa1c4c32e8655260e2b6c69887210762093435f82308e431a8466d825b14aa28546b48d89059632e2389c73d0032358c822858d10fa11a2361c6c302062942361c5b30e7a06ac98180190d8617ac0bd874924b51b0e98180450b661cf436192310382006413d8a5103da373482991d1215631b445c8a1520891b0e0e593288ca71ba43718633046105be0e4816f1171166e13d8c8721624bba1dac3b520d115d64d28bbb097230022a3cdeb218112b62b8941688673e747a08f9908863e5a1dacc171ffe097c136843d1ff90eae28e851b18090e0e08081aa862f1f441ee406180320182187c11328ad094e12c82530a9217241da888882a3277c53e40d99fa20b4c7db40a38542040c00e85f502a215b418793ab0cf2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4abc7a785871e224a0c735822b1e6200cc20e845321fe4edc40b80830efe034641581ff1ec20b0c16885771e4a439431b80111f59020e87f8f1d0a7243bc120807d2a2a10da011c40f02be012c01983c50aca335466c85d300460eb42298493092a125c87f8f59276e3c7424685bb1e4a0b4408681ff0eaa1dfc3c380d101061dbc3bc81db0255008e025818680030c3c2238023000209b479e4001861e10fc22380231e9215942dc8001021315f47824001800252047b0400199aa3364172882b09b21dfc3c38f590fb21dbc4078109250639ac0af90b900020024085810d1e4a12349c38493098210ac229813d097a1d540f48fe8827b103c7248f4e8047040409e8023061e10fc921803f1f36090c102815d213600e4833856503fe1e0c41c85b90bc21b543c288350f0e1dbc76e8df11bda057c0978ae30c9a060c31186210d16030c13a90f515c23fda0aec15d061e10fc921813d007e3e6c01c8edd0b7208ac11090471fae419c1758f35203a4d747fb415d8202490c187843f02ba0816136906682bb0c3c21f9243027a008c01f8f9b048600e476e85650b7207fc3c3876f02ba4074086815f0256060c1318ff7010a0814833415d827a008c2b2830f087e490c008803f1f36090c0ff877f21de00e476e863726c60d6c8d78ff70902411c0ae827512611206921830f087e04f400880391dba3eb41108fd684c709d4061413d861e10fc92182ab100a04f41618fed1f36090e16f9066827b0c3c21f924304860aac402813d04c606640cf915d2229098e07d86ae8487098c3278ff6827b0c3c21f9243055619b4121813d1f35090e336830f087e490c121909b100a159476e802903fe1e1c3b7877f0fb21d1c877815f112a043c849810109020aac2dc80bf18ba01f4044808b1afe347c5748ff70926132c297824114b609f40ab849b218642147eb840f228119b62b2830f087e490c76e802903fe1e1c3b7880503423e6c0c18b5684870c3c21f92430cda3e6c17291b11dba090c0c19067232a1e1c3b78b5782be04ba121c9e702020c3c21f92430cda3e6c12e880523623b74415877f21de02fc03e808b1fee090c1ad87870ede1f6417282ab0aca2ba42978a5b09b242e4849810d203a123497c849b1a812ba62dc850f09824f6c215466d861e10fc92182ab0cda201223fc49508fd2b9e08a928c95c317fc3474aad8bbe4f1a23fc2e50aca043c31284d908fe20ac3fe85df27152016187843f0886425422392431eb50c3e1878f530ba62e642be85d3061e3d4c5cc8fa704de4a0c775815f290242bc41582e50f0e1dbc097818920e1120629686e90a2d0c3e921908d089242a40808481018642344028fa7006a158c18783db0fae1e2412e8fa7211a55a483844818202490c8468449215220147d38183090241c2096c41502be04b2240c5631c420b7c24080731dd52016710803f0cdb068409ec11502790c3e20a931f1dd5045608a830f18b9193e0808f0c89b31e1441a878700660b9431288050c9d072e0e584d8847308e4336460d8b921832551c1e3211d151e074854684e70e74139488fa596223a477c73f11dd0c2e38e830a80af015c78f4815864a2052217c0e3085d02f601f80bd151b066c96592f48d0707e43414733a29e1cca43cc56f10f118762b7900a843307d410c45f983ea1872009c0130bf10ec65af8d2682ef0ec40bb44d9837a1362533c0191f9903d696580f4942f2e5457448ef8d7a4e120ecc1d903b6077447048cb84ee0f66051861287a33f8c78c8f2f03123e0a1c3c3d123c1081e13b8573264907f655583d9142e2dec12e827904ee23bc1038bc50b660d247f583871e62411c03f838d03fa12a2103caab07b2232c2f685eb0e7a299cac082310b5e46fc4fd8207262a3c0a533caab07b219740c8820691df2aac46585ed0bd616742e5872599ba23ba1eccb7b032228640ee8bc30ba64f941ec827716f62f0c39c8191143207741df87c5108e232c2f685eb0ba6365c30b8abb0b3a07ec39285ca942f17b41ef45a182f617d21ecc5fd17710d2e1d384c90a9e345c2478d2b24c101e603c834b1f5d01e654680791f622a8c7cf8aad1e121134137923f045e08b41118e831f123dac1ec8a1725910f665518f9f151a299c03c8fb10ac62ab4784844d07b21f3487785a0951b2a8c7cf841515192ab6556834ba3620d2c7414aad9f5e08bc741822308423daa533caa3006e3e7a1a5c22104563dac1a58f888c4f03ec31345bf88b2370a03ccaa300f2040c74185bf02f608ac7c445bf80f2040c6868a672a0616fc00e4a6780f2040c5338e82950309e4540407980f23a0c11580791d062a8c7c4817b18364f04533497d9a5a44144be4aa3a606299c9418e82951f00e498b434b9546163c9128217002a0c1c0538ae11f620d2c5568a8f1edd2b862c78217060e029c91280151f262ab4a0b8ae106ba150c12d8f6e95472ab41ad8d0d05120a447b78aa3151e029a556c58f155a4f047d84aad8b1e46c47418aad1c4a085c7d1830715c2505c2b88f9f081616cc67d91d715cd2b862c78e250bd22b842d78fa323623a0c2b8934f1f3e102c2d99423053e119c4854ae19c4a505c2d991b11d063e8c2b88f9f081634348c486bf1bdd2ab62e991b11d0609f41448f6f0b7600a4a158263047e43bc3bf81ff0586505c1e491d69547) (ReplayFast.packedGroup 6 0x12d45be4d6d8bb647aa52ec98703e223645be84af173619e430c8b891742261c14a81010206299462c85dd1c8a01b426d8a5d1cb935a64c384b916f9354614a8a649a9b1a842d94361a2920d840b38a2e8b33051c0eb424388da09dc2cc40d381a6090a0f4c0d303d1024e069809289b3034c26c40d181a603421a5c0d3069504560698114884b034c212460381a6180a32fc0d30cbd129606984a49a87034c8be4d3b81a6529a4ecc0d313b101ce0698072879b034c1e6465381a6194a263c0d3098d1eee06987ba860b034c18244ab81a612aa214c0d3085125ce06989729a5b034c6ee4ce981a633a21b3c0d306cd34a60698e9c9a4f034ca94468781a61a1a537c0d314dd348e0698e9a9a23034caab4d0d81a654ca1c2c0d30709341e06990748123034c0484a5b81a6296a678c0d31e4133760698e7099ab034c6d1430381a60c0a654c0d319511a9606986a488bb034c22e4cb981a655e2657c0d32085327e0698f4490f3034c43c4c9981a656e259ac0d3166928560698a148683034c1a0411b81a6046a2e3c0d30b8d324e069958c9907034c7d44c7981a64ac2636c0d329b1316606995a698af034c9dc4c4781a6567a60ec0d31839149606985249837034ca71440181a6100260bc0d32185305606994ea9823034ca604c0581a653c2600c0d328e52fa6069938c978b034c9bd4bb381a6535a5ccc0d326fd2e56069900496df034ca2b4b5f81a64942290c0d30a411646069859096b7034c6ba4b5781a63ee23a2c0d30e892d0e0698f74967f034c6a64b2981a64422587c0d3195d2ba606992aa95cf034c9504ae181a64a7a319c0d30c652ab606992849493034c69d49f781a64982445c0d3111527c6069915c92c3034c8c4488981a6222249cc0d3220524c606990f88e4f034c39341d781a6075a48cc90b136e12bc61648e981a64de243bc0d329d1086665182188fc3034c0ca954f03361482391cccd28e9064e27b81df253245bc0c945c981a64bac94f408f81a6023c12d421d81a60aec9bb86bf002e1c9c446821c890f245c1c4896088c7034c573430b81a6072414587e0847321dc11c93f501a621dc11c82e90c1a1a8c243830b037a06fc14f917d027d0c2e069887704720ba430685c90d46121c9f3846311760c2c62382e9260e50e211cc0d30d460ba48c489f70d7e08e2185c309060e441c391423981a60ba408b830b047227dc7d28b42890f034c122828d13ed05e6243817891c71964330845491bf26940948b0e90a74604250483f889231822a6c4030a9a0082419c459165119962b981f50c6e199422a86e10dce01223dcc2df00661ee2389c0d30dda15bc389481b8596341a3b6c76d081e101c763476da0c2105476445f18be23e2c3b693031f1d1db62ce876d2111205e020946a8edb17c49418f8a8be31db403190890eaa17c4150476b81a6554a2f8c063082a08acaa38f7b0b1e09748b185f127ae0c1c69447558eaa09743b58f8b006e0a540818e77045e3e3c11595471ef6163c8799163060e01e485b8f730d1253523b5c76b1f1e040c73b84ad1ecd1dae081876a8eab040c73b907d0eaa3e4440b81011dfe11349818f8a902f040c73b8817127201b4536481782023bfc3aa826f1f212016435845b0a0a11a23cfc0d322211de605191528eab1d543b6d1b11ced1d563aa907c8ed708bc73b4755a3621d52389c74919ca4e4438947558ada505caa342638cf6482a0a8cf1b1492098c79b409d813a05444ee46af97122e942ec8ba08d5b246448a85d912191a2e069804114b519b614a846c8c9f444c13d457fab6e09ea1d9cd411c4a544a155c0012131034e155930301a507660ec88e911bd034e06982aba3624c643278c9281a70aac96580d325b6088462c42ab87660aac2bf92db263519462e187488557193c15592db18f2327c17087910f0e4c244f887d5080e113464193a71931193e11080d28c4320ccae245e1a026344a2c3c6e30dd2012229cc58f167d136669d86ac892f3bd420c90b4827701fc09d4481a86a01ac03688e285ab1b5413382d4883b111c20e445388b24592049c5b301250b561ae82d4874736bc04942d587460b5220ec2710b7202048c9883f26210eee1dd818d03163cf21ddc3bb20f1009e0168027006a398a187c1dd26410c3636a85610ca10b3e98b8e5684c7206c7424243899221ac16742058206446c69241e9861a53c20c3d1cf000105760ba81a2827b08d499e4131864a0072095c26b1ebd042e28b8ef4821317fc14340d188aa220c6ba86f4804720d4571400b8046113c00081090aee47e4068810b21460f948718ee5001a00440af8eaf213e043c110822b1b4e3f7482682c305a23bec005410ba55e0002084c0230002042c084857d01a104262278001021204ac2b084d9266d04ae9578ee52146427c96883e482130424227800102be4abc851909f09924e1c811810d0015042e95790a68213214c00092af20d903469578fa0812f4b44872800f00223ab2041c565100e1ff43c4884f155a07fa011c10900024a0c73580330aca174c1158f3100461f8c3c491ab01a2097404b93b68047159400092af1e9e4a0c735804b081e057c01985d3004615ec29d85871e22020c1f88493092a3d642468f2505a20434085879f055a0bf4098876d0f0a085c0ff8289276d042e3b588948107)) (q (ReplayFast.packedGroup 6 0x198c71691b11942017c72a85e10c82454a331c05f1caa198c9118dfa8cc746c4650805f1caa1104a2787e90fb21d2c3e6862110c638549d38e4e8c8305ec1158db08ab34464a384541806210962b18dce80bf15042f08dfb084a338c226805f1c2a102c2ac862080bf109467185e11bf615042b286410f3208841178e2d1a7e017c72746418a82178420a8dfa884b17846fd8541082a17846fd92750849188628f851d0096102c1f845bd887e5152212c5e11bf6150428d8101084a2494110822b058634fc6d8901b1aca375420a9569059616f403c80a71c5a52ac1838f168c1308bc72745e18bc24c0c72745e1845e15068d88ca0884b09b46ea436d85f20bec1a78424856b33440618e650e890abe38386ff17220abc28f8b870a32119c5c742af96f606c40dc919111fd085e19482af2a5d04c608181ed02020ad40988815052a0db48798c05042e05c40ba854912ce31a421c8d8c86db04c415a832f102a245c192864112ce1764ac28e9286a741fc6f99000856b0ad4a97867b02620a5440a8609020207b419280f706a615042c7836c8a8307b468892cf038e05cc4d5808f1932437c13d436d820218240988815052a0ad44c180f703da1524634827b2ae6075c6c683132ac50ad61b6860902620a5440a82b5003222a41928e250a820ec49898d8f08d1150619286ab12fd0db609888152b0a0ad60f6810102620a54304827b056a18840b986392ab50ad6080813104f60c9414a82b5003222a440a860903da1b7c2a081732ab60db42a1867b0cc5150619281ed020218240988295003227a416180eb03062f146888dcd2a9e15041f1807d27a208ac116922b1cd50db614a81c702e64dbc1b6831f19b606ac29685e08dbf27a49e682f3224e04e41898d35011e32a42a18ee321ca40ac6df4609864a3d8c08081ed02622054320860920e64b840e786df0a8a15b42b887f713063264870875514f6119ca85958b12ad1fde19281010262190436f856d102a18242b8856f0cf60a54723827b1a6a1d5495b8c7127791b7e1928131102a19040f68019020218248398153039e071c97086df119644f463490df27224bcc70485c1127202644608c988dbf0c9400c81010262190440a860920e60a547b1923104f64b7c36f89830eaa43fc23384a7aa16438425a84a713651d5611584da8dbf41cc0a9867b25c20ad472382ed2a9e34d412784550b12163443e92b708d118261928ce50c123a4a320c3251d21182663e93ff0bb2405c49a45df93aa294c58885df164d18164d1834717090cd605a8c8b06690cbe59c8347065e25ba266c7171b8a487a1ffc26307fa2ab40b991a281df079c07743998732104c4e743998732103c2068edc873336cc84242638a420ffa0dac945036a0d1c55941b5956607ac47a894503c20e640da83b90f8e1f043b3884104c61d0455e806901da2b0c04f89e5268239945698acb0dbe2b3a131c609128906d626687c70ece1f0c3b981eb11ea25140f08acf0c0a2b341318abd00d203c425981b501360594093818913ca07bc8f646058c0a2512304cacd0c0b12d455e44cd928a502c56743b78cee4f021cccad1157a12e44a2429d8a424cca131cab3155e4fbc1be934115a507ae1cc80d3128a2b3c1a3940b0f8a211c55e84b523de2b342338ac881a70a540694145936e522451840d381a605144dc8c3b096a2f5a0a2c39901a6051c49d8145064a0cecab389bb068e25544cb85a704c626f4a889058828f07ac0f189b6828b24ec1cc93a90f8a211c0a289971bc650120a2c39927521f1442380d312760dfc0a38abd17aa05144398bc90bfa52cc4858c750b3a19e45ed8c392362315a0a2cbd527521f1c414860b053a2f6c5dd91971a32139427a8bd31b0a242c50e8175205a480c0a286790e7a2d5a14ec2571775051e1cc93a90f8a211c069893b096a573ca0240d392760e641bf829901a60d1c4dc8997028e0edc3e2884708ce0a721dbd0591ace26f49a08926828f0d1c4dc89bb0e820edc0ee8927268226f44d489a5280a211442086df1cca26d2069c46701a6051c0f181dd053a249c42693410f9221c44de4147828e4ea43e2884723de169c3aa8bf0853b265c8f789ae828f2f242fe8ed927bd034e4dc8bd701a612bc61740d39372078c32087c30ee62f5c036846701ba07c4266918b11b235043a086792846526430c8bff0206034c14e81470c1218140b2810129de540c0938964899b26e40f186410f861dcc06e84cc8c830ee482c839118864d0451944cda88226e45eb806d03e2462c46c87410cf22ffc081801d0c820d445a78c590292059409384cd038e05545cc93332b2e1fda266c1d7094227dc266904e8c83055c23c910b069e19040eb493b87322a4c39c893b15461f144238a7123de12d454484671521315e32a865b111a197400e86a10d3230441a888890d7e083c848433d867a25a41938954918307b4aa788c105f2046c0104adf93de0dec575433d867a0cc456f4a5d8e4e1af462b47558bba185a1ccca5d15660e646a893310eaa09745d1952f17422be49a08667174a191c2ed85f506b2417a3aac75515f10e6657c829514ca0e643aaca0d027e325c1cb875487330a545328ba115f235bc5cf874126822e245d2839908ce2e5c2fe919d1cca2e726b7cd6f130d29766b48ba31566261c52e8b9f1adf) (ReplayFast.packedGroup 6 0x1d561e68663266d1d4e28e85190afa025c67c930325064cdc7118c890f0e203c346841909750f9625285e3007a017c1f28e1728be201c3c4857d266e33e21f2c4a5007a017c95787530a3a4c0c94185b11c6a0f9464747538fc61f7c3c4874d28be4cdc2be8cfc8dbf147c28e8bf917762fc422c949922a912962f18ddf007a017c252844f1bd21b7c6f284c90ea64e1c6b9475380be00f42f18ddf094a1b7c6f2844f1bd223c46a787531b6d1b7e017945f01060b846db44a5894a1b7c6f244a58c8e37a4a2d84a5103d191e383851b036206e437f85190992080c6068bbf08ce243c8c88c0e8bc7017c01e851f0baa1fb43ec8837101a1fc43c4875f088e16e42b08707036206e437f851d0a3209bc3ab9133197a178c323919109751b4628e8519180d192628f851d2139156e205923e8a4f111c2268dde87cb4b34701403d80fe149c6fb805f007a38442ad8c9b0bee392c2b883e48bef147428c840d0d1a50a4442403d80fe149c6fb855b007a326a1f2c07f0a4e0f946fb455b80fe149c6fb807f07be15c41178e4a8a4f01fc02f8567006203c40db8e4b1c52149c1ecc3d91c21156620a94608a4f01fc02f8407273a1f343a38621097f46c464d43d98a3e37f422c8c9b082a2f221e6c44f28b50d7e647822f1c690c0e28e851928a63412143c13b0849080e28f8bf08147353ca388dde8103040c62d407f850e488c03f8a8100be028c04082030ace06dc669843d221e146c28c87cd0fa61f6440e94710eaa13ea101c51b0a32330c6f48445289e1fb440e84fd031e36da040c07f00be2a049118287040602041818cc307b21562181c3030146159c3cc840706be51c49928cb286bf147c28e87e90fb21d2c3e6871907e10c0e6ec87991989020603f83cd01463204143808124462a0402f84bf06060d7c6f2945f10021faca3893251a9d0d7e03f83cd0146320402f8a812446020414384bf06062ecc2ca8799199e517c1af88010d9a1fac2fb947103ee32ca25fccf50f32329a1e6c6eb0be90d7e02f8a810c4a517c3fe884f0c924e9c66c4287a446080c540805f1996377c01882871bfe03c49d38e2285bb015403b42878406017c03f8a811996488c6ef808119f20a1c70e8031014603c42038e2328c217d41e68e170a4e320437286eb12c224a48de42878a3614642a8844b0f9a1f4c3a387fd103a517c27e8e1703060a1c6ff862128fe3222143c031014603c4a078e228103488c101807f1502017c16e84bf005a02046ef80f18a3a1464078408180be2a0403f820324460b742ad84bf036e02043c28286810312fc16e855b036e020428f851b106a1b443f8842b0a7a36dc171835e8da3156c0db84a4897f0b7466180350ab612fc3e986d0897f20d42fa86cd197e0b8c346864c85bb147428c82dd199633642b69503264a32042e08aa519662584344947119761fb40b0880d097d1d5665986cd1b010b763bc8e230ada540c64085c1154a25843448d9b05ba1d546e047798ef21e662b381b68ef302046f8856d0a3e146c2fa950319021b342db85c1154a10ac34489610fda364441a82dd0c991d16346841309751b7ea2f8807094b1e24143c7911b6d080e03f8778836f1104a2787e71b2504ee89b888481e3104c59b939c80ff080c12e8a8100be09dc911807f1966330c65f82e10e8a11b43bf87d927ae51c42038ccb08b2331203fc05f2446097403f8db702f6362c16d93d718c210542098407088231ec6e58dbb1bfa370203fc05f04062a0409d9223005e15a413b825d05c21e443c387d500fe11b4238817b05f603c436f8d931b3633e4348875481e314bc17085c318ce11640d180f119ea1e6467b40f1831227ba03fc1270f221e1c40787d50efe1ff4170802f04ee097428e851928be03c49eb8d4b00fe104c20384bf0d120f3464a8e531c1903c636f84a51bc901fe3c8877f0f0a20d43c387d521de0b84017856904ba06c40db81b927ae352c20984b925a6193429e828700fe3d1c078838902ca490491542878f3e357a078d0ef0e0e06c40dc807f04823d1c1c4922b01e21d848b8821f050d1d5628e85190312058425f8811025d04ee540805f0fee488c13b813b1986156601786de8277097413b817b0ab204ec3aa818f19960b84a1f455999a6387422085588fef0974540805f244611b40bd84590fee2c4c6f487991c0d1fde0bd827704ba04ec3aa818f198633141708799880e4f5a3aacdb7197e362c22595a482771d546db8cbf1a92159c225813a8eab146c28c86d709fe207c3c4874585c21e444928cc28cc71e2440f4559805e1b7c3318e1d1ab215646e346df9a9e377c6db85598ab22082331c5510f9a31843ec82e1289e3702101c2031502232c075922302f6040c36f87450eaa11a433193c3274e21f23aac51f08ce07c446c89368e8b2a0407588cb0dbe14643cf86ab175e2d744308467044a0e6236fc51f1b22366c6a28cbb088225f2101d22302f6017c54080eb11961b7c3a2810304051d166a28cbb1b16368403f856905c2063c91542038b861c1c28d85190cc6167489e85b32786080c39e957b14ba1af42338c4d1386533c5d446df8f3e040c36f8da5045e31ca36fc79f0cc708b41158c948c831d0449446098a3614644f045e18812221202fc05f1caa17845408ce28bc346c4650805f1caa17842b686088bc3))) (q (q (ReplayFast.packedGroup 6 0x44424142e3807a15cc97942dd8b86276489e42d58aba0f6a15ac4130aba518ca2641d38a3e0ad2078c0f119a6147c0258cc303a63364209813b198a0ad65dd8bc9087a116466541d38096330c01a80f119a61c1c0d881b90dfe074c0818199198a101c5dd8907089245445eb41d38096330c62d841503a506666fe8ccb036e4e9c66f40f1807a012c661803501e2316c0b58cc50332337c376826719b20a06204813a84cf15cc9c88136827704ec44b4199836e332c28d8519080e2f4c5ea84c909a252446f7416b99863a9c28f851902d6337c0db8ccb0b7e11642ca8c231a8e14b4393416b998600f428e85190dda04dc66c841317a22f542fa852d02f6231c68641378e4644f4079c5c1127103c60258cc30107147428c841502be020625e880d0fa6304a025d481007b00f4025808126064a0c66c822f18b50206921804a80ff147428c815f081e0a0402fc51f0a3a05aa025c0f30102020c03f805f009600ac0cc8137056a03c416a8e29087a099a16ac03f00fe017c28d851928d652ac12e81831ba21b5c17084ff0cc6249215ac083009603cc0158199010204dc01f807f00be390c0db8e1d28d609746e382e1117d099e02f856707ba1f4c40e807f0a36146407884fb0dae374209bc083009603cc015805f05ba01fc02f8d0101e23422025c081010600f403f805f0a3614646618df71bd21b4c1338ddf00961dfc40c84ff030652ac0618cf504ba20aa025c03d1986017c03f8df7010637a41338ddf0da6020428d8519026e13fc0c194ab018633d4025825d056a215209bc05f00fe37dc079881f0f12519a025c05f0e8e01fc6fb80831bd2099c6ef86d301e6147c28d851919ea012c6ec8459184630844778c268097147c28e804b07ee14ec172909681e7020400c8083007a01fc02f851b0a3204dc6618df71bd231fc36982671bbe2984458825d030603cc27f8cf5056a207a133c443289503ce28d8519030606540cd84ff13e220643ec87fd0146517c0798de4833f01440278a8c826f067c0408019010601fc02f82671c86324416a8d01006e06dc70e808d295606540cd86f71b8e222c36a82e1026e2c7a16ac07f0106390c040805f006a06dc70e808d14c2349412e8e07084234cc32487e3056b1e24415426780fe12fc02f803701e1067e0418037033102060cf8101007a02020cfc083007a067c13340f18ace03c20cfc02b033d099e0808cc2833f04040ccc05f0ace00f403f8cdf19a603c6224831728b5020e28c808301e2067c67a819901f631fc0af89b70a3e119c4d741998332020c061825d0742017c078819f19ea01fc6fb851f0a36147428c82e510561dfc3c387d90ede203c051939318fe057c85c84bd001210642078df11bb23c046ef85b90855028e046808b0145067e0cf92070105067e02f807f01e237dc2b080831bca517c3fe884f033e33d46db86d5278e0b0c41e419f80be03c46f2945f0ffa213c03f8df71b3e36da0ccc0f100be01fc6fb85610106146c0d08cf51b6e1b5417181991bca4f24a4f419981e2017c0418db7034233d403f8df705c6060c13382b51a9e0b546b980bb016602e400c8199033e0d2c0918ddf004251c452385210fd234846ec874b0c910ad617186d50a3e146c019913f12f61dfc3c387851bca1f643b7883511e204cc5718ddf001239ba133c05f00fe03c46fb8db70daa0f9413382b51a9d0f961f29341152d0ad6041810100be01fc0788df71b6e1b540d08cf50306022c38f826d12f60f946f2852d05690f9628d85191532142455043cd84ea279a07fc1a108c503c61f2808300be0fcc07f84a501e200fc0d09207107a0b0c2ac920504ba22fc64783cd0bee4f5a2accc891c2e00ac2ac40f1894a017c18180f119120b7467c4303805600d462f40f181fe017c28e851901e217dca30939d0fa6203425d86910bc60b741818cfd19da171c1d345e38bc6317a2fbc415080e325464284590b1a10d45af43f380be0f9404184a507e63224a578c5f006a03c464a85e3080e321422c8f01086a11a429785208bc7017c01a80f1192a147428c91f528c21f343e98c8f0e8e203426483a7097645cc2a1868908b2321432491db18c90fce02f802b1a96105416e87cd28c21d1c31083f30bc633e45978cfc8bc752bc36244a580be01fc252802b082a0b740db946128d1129603f8c9b006e06da1f9cdff295e33da1f2c08300e703ec0394083807a017c6618083194e0b748d88c5a85bb147428c8d4b02be10543e741b78b7a1f9c8434083807a01fc66f8083199e0b7466585b9087e16f43ec8837036d020e01b803d00fe337c02f945928be020c1708cbe879b517c3ff880b0a3a14643a242dd807a32fc28d8519099223c41f987a310d632cc31e8cb715c20d742968b70836f00f403f8cdf00be519465f403d80be00f42b083e500621134a2c81b705ba1b7c70b42dd87ca017c01e8561089a06dc25283cd0c8e33e45dd8561036e10542038c8905ba37fa1e6c0310ac211341ee87d3103a0f343eb87890f22371a252c05f007a0f940188561089a0f743cc87d687cb0f9425285e3007a017c3a9857d0bee34041e6881f0f121e442f845f780be00f42f184a507ca1d4c2be87790eaa4cdc3bf8747255e381c28f851d0bee38fc96e8c910096103c1f84755807a1d5402f47998f124cda3bcce1d19f2) (ReplayFast.packedGroup 6 0x66422c8467015a0154078813f1f964754161948313f636ec6e88c7b04de156a0ccc17d060a0e7c6aa8198873f147c28d92d51a7a09ec545419982fa0c141cf803d05de02b428f92532906066489089af172e19c45a483311b150e7e09f803d060a4d049478adb086d0e6e7ab914b027d0c16054817d01aa147c28c8bf508b2116c054817d01aa1b4402a83d3007a146418292d909aa10bc46a92ef0cf224e4925803b07322f02182c459015205f406a86d10a36146424e849f0e2a071c26f8c3485c71274278849e82fb00f42e181d10ae602a40be8635237a4b6426a84d70032149422d934d19024e44007872120dd05f601e85c302fa07462b986e70bdd05f601e80a902fa116c0e881430b8615cc17186e104e30064292417d8b8615cc0be85ee83a3170c01e857308ce521480a80190e7e1b8460084550092090a054c03d165a074432880a883a303c402a844d0dbd02a601e839b08b60744296863308b22cb4056805501e2384413880a9080e0b0c9848dd083a3050c1cd845908b600f459680ad00aa03c4aac94990e1a1c54182801903a2113497741d188b600f428d851904e215bc0e8842d18690e6e01e8b2d05ba066487f851f2ab25264318930d1a7a09ec54442dd88d210d46a3852f0a5a0a1e290840084e303c402a80311c72360c7258317230e1c220ccc51f0a3a307a0a1c51d0a3230b2056c03d21a60bb40568143007a2cb428f851d0332442c5e54199807a2cb428d851d0a3211646b58bdd17be141c09f4143807a434c66d80ad0a3614740cc92b9050e050c5ee419984e200f206ac05501e211342258e42815b035401e805507a6336c176863721a63274006800f007602b433d81990cd61afc39e94ed18da116c21b4199807a15cc2b78e4b082e326a056c2ed0c6e32c493e8ea90ae640a405640d5807a01541e980d501e211340cc42878a3e146c28e910b1851066601e8cdb21a60664138c271001e3272138c2ed0c6e434c8de868502ae09c422c84a284e311a421b8f5718d9066628f851b25720eac5f9814388b235aa06ac2ed0c6e434c59690f1007602a41cc910b106502a646b927d100a29ba03bc0f100aa00c4204828680ab012c03b80f1007a03546f480551be215bca0b8d210152377c22284fb0fe21fa43af874b0c9237642c685ab0cbe00bc0a140a99bd200f438381b103721bfc00c8db7031e092c6fb844f033209c436c881f103a1d7c41d80a923221792125c56f0b860b74979869d110e1b8452441439a9e050c6db405581aa37a403b80f10832103463f8dd900aa00bc1cd8df707ba092c1fb8dde8497116412584692236399c2d0439b894a0ec202ac077081a376420c8c7f0b3a0354078851f1b220e7c40c87d900aa37dc2ea8ddf00de089c69040559d4e01546f4803d0ae60e6c37386e10032082467487270f76116424c85b71bbe382c6f2439f873e03546f480f11bee113c0cc8db6873f01dc20c8c7f081a37642ce80d501e237a401e851b0a320e6c36686e71b6e08240c784590aba14021cdc03d0ae64bcc63493131bbe0e7c463844518e1035603b803d01aa37dc2b986ed272231a42d081371be210642068c7f1bb20e7c50088c70fa104de376813681ab01dc07880d50736447463f439b883237c41d884351a8e11a4297852d081e29245af8dd881ab01dc07880d507360ec66ef852707c90e6e22c8dd9081e040c63f40d588e201dc07883b1073603546db43e58a3e17543ec88370fe21d7c38381b103721bfc2b2826f0eae4644898439b8a0a14b401e845908b6133c6ec8973081a37c206ac51f1bbe17543f887890a4e09c4017856503fe03541cd8cbc876303c403b851b17f6149c22c8dd9081e0f920d2c50702ea07bc0d24077876201dc02580f10a3e159c2df85b919ea158450c45bf88ce2f222dcc9070b2b027c50e456787621464025807719ea03c450f8561831236da1d8c077009633d428c83b117aa147c28d8507179a266c233815f10b50ec602580f10a3e14646f483b10ac22f3c22c8ddf088a2f022b0c04b1bd201dc078851f0a3607bc0d28175179a11645df855d888a377a1d8c04b1bd201dc078803d0a3e146c2ae934103de06940e48175179a2efc1d8844f1bed157603b8d1d0a3e146c0dc86ff0a322f945e781751a862674484942d16fd1566255949915b10356a27910501a9142603f8e1089f71114a2744d18ade503a252c06f0907088c69043f7888a513c3f8875f22d636da1eec26b1b6d074e8fc8dd88333146c28c818f0db2140203bc19903a5017e28f851d00be0fc463f804700ed06660cc83dd07cb46c463f43dd833200f411582211b22529469041d3833237c40e982a9845e31fa0e9cdf104464d4c6904199a3f200f20b5c88500be3252078c03d01e2329c0b591f9198505ae1f28cc502d60664669416b81e2329c01e81d3199e0f9466283d30a3e146c28e85190ad600dc0b58c5b082a0f6c3e687d30fb21ff440682a908f611f425d8cb70a7a002434482ed19b610ac333813f0d7e4a746438cca83a70f9466283d3006e074c66983dd0fb205ac3e68c5b082a304a0e9c3e5198a06660cc81d287cb0f941f9c7470f9a318a1f2c0f1194e19243108cad26a6316a0ccc413082a336462d803703310f760788ca7007a18d43d18ccb0b7a51c466f8cb30ae61bb495f43178c5e)) (q (ReplayFast.packedGroup 6 0xac023804b07d20e640b580e70a320234045815b09c21c2c540914b00060ed453940f1823200fc07887a70041011e073802b000a0fa401e851f0a3a03cc20381411c6a341431a91bd1a82050c32483f107de34dc023857b0435050e1f980e68283039c1f985e081e7039c1408407005600c460987cd0e8e19242108d3681cf012c0158df10552012c0158df10906108401840038e8e1f3407387dd0fd6147c28d80030a6a108a073ce290ac60f52054c9d90dc224e2015c03d015218d401580ad8032226403b85490b1631a40e886e10e4d01de44c856f23c203cc22a402b815200ac018813b01ce02b40618077193504ee080803081cf00ac25f804b005637dc05486210fc61e24073807f1a11039e12e803d117a36ac80c8dd0815b012c6fb86210e8e1f343ee87eb006202b471494711ac2378401f8d090ad64f2a056c3e9006251ac01f85091a1102a601580051c722a04018402b8b3a012c0028031005602b46f28407015211240398e30815b00ac0818031191a01de081803d00ee40446bf40778206446c00c8031007200f42b783e92256492c9d682310cf22b62015c0770b3a02a4056843f0892158c00280e7005601dc926862081cf00c46478c9106963222056c0e7015903c601f811924661be406040e7807a038e2b79416815b012c63f804b04423482054c03101361c1c28f81b103721bfc28c8bc11772119c5e18905246e186a03bc04b080e103c63f405f84da55a2002c005006201dc3ff874b0c92017c0258cf51a4201fc054405f8ffe1d2c002803d23f21924690805f0062103c054c42118fd01de002851b0a3a513418b847d020e01da04cc22919cd01de018803d00ee00fc0a082ed23f235ca03bc031007a01569608cf4800b147c28d851d080e015423e847b000a02a202ac51f0a3a1ffc3a6874b0fa60fbc1f885330e3100c603b813b015a03c402a80310a3e146c28e8407013211f423d80a9800e14dc92683f08133015409d80ad080e03c4018851f0a3a1ffc3a6874b0fa64bf41f74077827602b401e80e300ee02a429781370132015467e8281080e039c71a413b81c601dc054852f0a5a116421a8d47050d02b601e80e300ee02a42978137013203c402a803119ee02b470182b51c1904de2648d171a5102b6056803d01cf15bc28d8bd3015201dc071803d0a3a141426488cd0ab22f42056c0e300ee02a4297805501e200f420985f7040a383405685050992099c36f844d1c2102b602a80e300ee02a429784130bee081470680f1007a02b4435844d026e384203bc09900ee038c02a80f1007a039c682813b1a1221a43e68747028633dc31091b118bd050e04c807701e20154680844b01c6116410140e781e2015404c80771a02112c06ac413177501de078805501aa1134054820308ce03c402a80d5089a02a4071851b08da116c22c807705c615d45fd87410cf240b45ab407781e2015406a844d01520abc04c851d075630240d28077144d035607180550a3e050c06a80e71c7e104c1408e0708b22f22073c0a9007a038c2e181d122960154078844b0316289206ac0f100aa00c428d851901aa390c72580e7291a1c220a1c0e300aa00f428d85190276035472180e709fa20743e983d7080e0f6209dc0190495038e07880e3033204eca2787d90f9a443c02a413b81c6066404c805501e2146c28c8e1d19f2062c27e881d0fa6443a071c0a901c61414272805501e204ec220944f0fb21f341f680f100aa1104018803d0c8a1c1c38181b7180614fc5ff413b8152038c2828099034a139402a80f1007a1914381851f036206e437f8cf9027638a42268a2517e2300c0c484670dba37bc3568865082a44d209dc0a901c6141401e8573013233e402a83d30a3a4c4c2d08cdd1b3619e48c640e381520154078803d0a3614740568441089a38a42b986ed18564c4c33c8cdc8153146c28c8c350a322ff423480f102fa0154226851d0a3202a409d80e317bd04ee07880550882026467c81891b81038e28c88d10286026402a803d099210b422c87491c223424255813b0ade392a054c0f100aa11340a1803d01c610b422c87490151038e0788055089a1104071803d1c521bb428b417d81c61464518414381c614645188471013203c428c814302fa269c5e0824f0316040c0368c5e849f050c6e3417d80aa03c42258dc6828702640788189031e340203bc0f10e0e062c0c48e0700ee4822073c09901e234240c58e4281c702640d5803d01c60264376940908e1038e234851917fa015407885190882113471484591c22101c5ea40a9880e384204cc17d08d205f4054839f033200f407880550882113471486ed1a26145c1828143003215cc04c84e307f2119204cc6ed0ae600643a786790c6a132c56b860701c624e4678872718f2026412781d081c7073c07380e308c2553ca118666873f05f428c8bfc86bb1d3418b43058a3614640be8c34833301540788441089638720bec0a900aa03c401e817d088211342258e291c3a1bb46e081990826099c7114199807a1bb405487111af615cc28e9485257e280466e90fd1aae19e41ae8b6082fb2eec28f817d08ce2fc20bec0ad00aa00f420a81990a0e04fc176948302f9066605486fd1aaa05f67e589fb23aa31ea056c51b17f502a628d80a902fa03545fd83051aaa02a40be80d5060a) (q (ReplayFast.packedGroup 6 0x29242d7407f8092459a03bc0130c6e01fc2a186610aee01dc89682bf0a46006c040819104b210e46688d3d0f6e42c453e408180fe1984009835880ef05cc00986c300ed01fe00986370cd20bac03bc1910541017e1fd846880971c8437680830ae6184c0099341202a4bbc8748a8102a1004e00980190dc21bb432a865b0cba1cf49a0805f009630443939273127a19dc65c81f7079e49ac87b848900fe020c03b808081070f2c65581aa81031e340808f1a80ff1cf432e80130dc2017c025801919720a8203bcaed29c2435c0ac8327168a2d342738b4a80bf004c32d8721190100c613e837f1119004e009926b0d7e00c413a808b22561c7c608801c8063004c92786bf00324d0401890d300ee53b2018c01302e61afc00c93411b9a00c4608889d08dd00c600981731b9a1cf432e865524c649ac00c865b0322017c5bb8251114d004e00981910062007202fd5c914dd00c602f80130cba00c403f923103560644272934120224d8c10b90cb1e29017e009810300bd01fe040807f00621cf48af80190cb6197456d82531a7a020c32e8adb0e7a47e41a092fa810700c432d8019010201fc32e8adb04a634f4009873d22be195427286e307c60d04393889d111a29f48868a40810301fc66d873d22be006432d865d0e2a1c7433c88a724ce19ec0cb819d260e2cfc0e7830b1a2e174203fc013032100c6009803100bf064400e40318026064407c82a080271a8434c873d22be006432d865d2682017c03f86e3110602048d88351041e020c0e080890176004c12a8030811306ac8688cdb0645020e00c8c56810301fc14c829f0cba07b405c88ad24c901fe00c9341182201de44e846880bf1a6439e915f0032195432d865d06a245e40ab8e33221622349c3872719460c8a001c0030d9d0156001883080a319643308606809724e43b54047a2b20d0434c927e807b01448ea403597aa54ec5ed4031a78a3a3c9d18aed05be10ca015c22f1ce90016578925f1445000e0028003007a011c64a856f005631cca0b821f18c900ae0238005000600f46a68c94800b000c002802b006a00c4384804b0fae057c3c48a811936017c63d404b800a00ac01a851d0a32104c3e78708800700c41d28003008e46c46424047800a020c015c003006200f401592c11bb100ae025803100560e9463f402b809600f41178df100561a841158d90805700ac01e4005806200f40028055000a00c4023819b0fb600c40cd80770079011e0028031013600f428d81b100fe0234044808b0fb606840578047016613748fc80a31bbe353c6db87f104be1e5453f860911e62a7454d887510a101fe01e807f00ef47e401e8031007e43ac0408de505860bb41778d731b2201dc018803f022218bc18b88070f4a0ab417f81151f1a3482040c0f5006101fe03b8031007e00f428f8519034200643f08d3b08c20e6c61140778006074c01e4047807a18d48de800300622b9c24d81d2800b000c018803d000a18d4023803f237a01dc03f809915ce020424d8dba813300c401e8635237a006408c803f00424c1c03f920721d614c43f0870d24950206018803d0c6a46f401f80030a3e02340458c9d15ce126c9038d771c0e354c6ff843d26e901fe0f790ea80ef00c401f807f00ee066c875407f8062006408c803f118a51ea03bc031007e01dc0ca90ea80ef00c401e8635237a006401f80030a32075c0aa849b0aaa223c0ad8d531b76097c5484047806204040238c5f082a01dc03f851f1792000c67b83d30062116467c82971a12384c3f385bc80ff341462f851d0a3233b40b186931332267446389a080ef011c62f84150032000c67b803d0a3e146c2b7858d00ee33b40b1899b132a1b0422f8939005501de6a6803c808f000c67b8a8f006100160018031000a33dc09d8a8f000a33f428e85190606317c03b84151a0a011c42b84ba80ef001462f830319fa104c03f807702c633b203bc03d0a36147498587cd0ffa11f418b810719d61e841838098805715bc05440058062040401e80050ade020403b8163082a000c28e851918261f343e987d90ffa203440e84bb0d1200ac70180a98b1a16aa015c0030062147c28d851d08fa11ec00481070a7a187c215802b1b2a366c2c680e71e0100ae018803f007a146c28c82ef10ce42f48fb81830d9a08c427f946b1c390016040807702c610540158031007a146c28e8e351b4a0bbc60987cd0ffa001423e4077805604ec01b8003006200f400c80f1192a32142c680e71e02345464481b7193602a486f807681cf005407940818056020420a803101ce050464a80fb01e105060188101000600c401e80f1190a050400a808d011629146448c6b221651c486987ed06ba31ba0a0c003190a163400c803d0ade00c401f80f31e02291499985550eb6118452140f3803248cc02e8017007e06540cd8c9e81e300c488b9393033e4752073c031007e000c70189e3191d020628e8519010101fe28e8519097a011e28d851d101220343fe87d308f614dc1ed402ba362104c018803d0a3614741178c8f18261f343fe847d062e041c63782ed08d50016083846a80070014015804706be000c02380e7060600ac02583e9073205ac3a387cd05aa011c0158d0500fe3252001c047007a18d4018803f237a4b6400c920721d60654001855516de03c2001c031032a) (ReplayFast.packedGroup 6 0x78c7a641718ade194a0b7c17102dd0b561928a54859b34b46e642c794de49f215cc01906dd0ade24d91b928490ad6ac193e4855f4f844d642ad817623b40cd8d3a83bf0e740ef84f70bb635b43808e1a819b05cc158886c80cb019406692b284cf099c512426f944a04fc13742a98e62456a133c13f04cd09be46f802484d74c0c33740bd817a09bc1358ed2852f116416e409181224b5413d428b8cb62cf2143c24504f50a06126837084cf237c2f8425f8d5646d4a4084690732231c3a08aac84b34a6c122953084a7482c39e865d0e2a162c45742518cf6227a127c18f1449034657280d0832b04341668dda81a33c4c12f8f2881171984068407b82ce4a42010c01900f6022c0ca819b201e008421d828b1261092e17d8ee70d5625d20cbc5f105b2400a095cbc704da04aa071c6e1032d02ae744832513d2038c1158e89064a27a4256858f1daa0b6c9e0824b1d8e3b4c31c91bf0b6602ac750826f0a563982055c6891da63b5412782f3022e094476680ab107e3b3a128c03720f502ae492877f0fb21e8c8de848f1d961904260843f01560ce4730852b1d31093e3448ed31daa24943c387d5006e4b4c41f88690c4a3b3c7308a3d1d99092e76a8ec7006e17c44ef8ed30b6618e4344824b1c824b4c41f844d087e18947678e611d960e9c766424b84ba130c7504249835639f451242059d123ef475a41f784f217d20eac617228645d2088d073065102760ea8205032207dc00c8ff30bda17ac04e86ed1c6e044466a88bb027e092210bc13f2b420092102c1d5032202740fb80191fe617b42f586ed08e22c6471b81110956232c5ec8ee70c7a4e1c179865683ab07dc04e86ed0d56085c10281d501863c1c7948a7714420e445c142058dda07dc04e955d08ce0812124c2c7160d08161028cc0842f1bb40fb86ab0f3908169a0912314e107e609f8c97004907de37586e514924f0204ec6eb0dca07dc04e856d15d1027604e81f70222488c78741118dca1bb43758591115e044437586e516861a9422f866c822319f471b409d8dd61b940fc934124463c3c2c8801d1e1e189c6e1811108ce02720fccbe303ef07e437586e50ada29240fb4203875224620fbc0190dda07dca7f8d0683f31bb435541f78dda17cc35541f58bea19ec60e875883a71c3438a871d253a2c3a0e8c741085102b60568ccd0caa437a0dbc53d0c95044e243833480b7016ca1b831302ae07440718113036e17a417b8955162a12c458e41d181c6044c02d85e90b1e086c18c8313256e0bd42c7805b0436055c0db95a8822717a49a9801d0b1e016c6988113039e06fc0fa93c104f6343c69341b9948a24820dbc2c300b6489414881b70b1e086c18985e9218d06de2c781f510f216b20d8d1a31491069639a872f18a90486090923c833f0ae450282bc82370bec17c811b06120b020ccd0a121661044778407985be0b8403c418dab320d620bec95b0bb2257a0aac4a1093a055499940d58996134c14e849c80e735048858be9270e342c6fa951880c70a84124829e805708bc82e4025805600949818f7c804b03540128f87236239d40318efd0056063420a871316664f5a031c02515023e1a012c0631cea00941178f84804b0354039843f1f02009477e808d04fe018c73a81011ef609b4238852d082a4f5c0408b3280e7018c73a80251dfa0404240406381aa00940398efc804b066420a844d07a6018c04d802481ab06640be8f7f0056035477e818d07a206ac4ee8221274e3d94a3c827a80573e148d8802a82fb035477e818d02fa3e0c7be844b03323df4205923f045e08847c28f65282e15bc599417d82fa15c4a0b92dd2b950636137818d1f0d009600e8efd04de174c0178f7d084a48fc00c822f04421f5c5998f851eca1e242b791db1ef609ec50a802481ab2a0406a8f850202490c7be819f082a101c73a8a8f1efd067e2d98f831f0e067c2b78079244e1bbc5da419fa82e3d941108199a36239d206acf8324863df47c3844901a900961378565004a088489f881b1eca01e47b8858f1a71065e3738726831b09844658f6c82fb4a0c0158f8482d72b744c241638dc61ba4393415b8bb6292a0acc245054105462c38e3c8287050c23381508287050c0ac860d020216249e08d3d24b90566a0181438202050c2d9845b08be1c74387871701021aa42c493c10b5e155c9fe829504ba17ec081859d02b231c45e18993299e2dea0acc3251bae40ac26d84511cb232d411081ff29521e1c67d87d51a9622020a8cee901a709f4069401f9506007c53a4143852a3ba20a0d4990c6a45e209dc3991215047eab8929c823331b42294115822a10542098ef6822b426420c8ede82233cac2098f30817b39b41368e60809f50f4748403da23600f48ea804f017903ee0c081d681eb03d420a840f1f2900a601493b081eb39e42038e7a81e700fc078c1170df24e92073c65b0caa2234a7640dd8252036e1c685f0815344a42f3408985d602241ac40a3a15a299204ccec71db6063473c408985d6026431b865b0d320224a40817b13e9026617586370cb61a640448351060e0a54009813f0e7a52048d881f9192609d422a804501324d8c35f889b0b22036a04cc01b056e096a044c73d03f2022418382990062037493982930d7e4db41294089857a047c00d83848107528c00e40818ade))))) (q (q (q (ReplayFast.packedGroup 6 0x1afc0418e3c81633534981892081071a74040856f0b5e1634008829f020600c40418d4d0162081c13a836905e247e4ab180b508a2259c49040b5a36e42c45dd40b180220a7c0418101015a09ea041cd4d010500c66a68697255a004434e856f23624c04a0b85af010218e48df801d25c20c842c681c702a6053c01881bd0cba0ac417686cb053e02c46e6804504a210bc6a680ad0412351c0b680b512ca27ea0decd4d0ade505c2d792e10d3a020430e86bf1c7905b61bf8de7134900c634b8d4d0ade505c190814f02a64b848d8801d0d3a02049568011006218741b4829f244605b2018d1f91a9a46c400e869d010200449b290e7001e488c92a864e80231a5c6a6856f002200c48d89417003a1e3c9708321039e0a4c0298247048a227c66d9303008900c6018829119dd00466a691b10ade1e3ca0b801102b211b2008cd4d236215bc2d7858d0f1e46fca0b869d05661874160865d002206c487382bf037a46da15fcd4d057d0ace6a691b10ade1e3ca0b82b3057f0e9c05f42b38ade16bc2c6869d1a9a46dc16a82f10cba47e40d881bd8eda044c7328470835b173ca6441738aca39420b6c0b104f505a62fe916d2439052618a82f0817f00b40568ec326063adc224843f1d7e3aec98180bf02730a5c49040bfa6063adc2b782971d72194476194171d0e02fc72f85410f9a1d1c8a08fd30926295c75e40bf8ade37140468dbd04fe14b449c8ae880af02fc09c80bf00ae08c4912800d27a502fe02b856d0dee05242a182311b5a0be42f4816d052a0a2413d803f02d2296a02bc56d0292150c02b80bf02db489400a825b0c9d015e2a281490ada163c02b86f702da0afc64c80171a6234ac13d416d8ada1c6c09c8538817f15b414a86f7046202fc0b4c52f03e502fe2f4856d051209ec0a4858f00ae08c405f8ae703ae358c0c086bd031902fe2b680110036005c9128d31052a02fc13d41498b1e1afc2b685431fde16ca09cc5b302370a5418940fb85f2046c1598ae701f5016e02d831e81432e8405080db9372462c0168bd701b6310c0d68ba11bf230ec0f889b903c61cbc1e084af185e1efc8b881eb0e82119c61293692a6a01cc5a740db93722e840f18bd7027228cc06d84b5231630ec39e936903d6119c61280d70c0200b41d7827d137213942828c3702d2107c0b6847716da05240a58b4f076630ba06dcbd7174204e45198b1b027e472c06d413993724d0425a8c3a814326e448a8347005a05cc5198139187606f40508df91c3e2a4c621872105b504e60b98a33122a019c1a381e72682310c39783c10f8e1d9c09c80ec82e700b448a809f061d04e648a83d1077230941a381e714664d04621872f07821f0c3b981ef0136019c00c802d1aaa30dc1ea837d071e2db458d91ed02e602940938139118a1664a5c43d583ce1cbc1e087c70f7a13b43599247088e4af499343d1922a027c01643b980ce079c89c430f868e24540f381bd07a21d943e28d5b07720c3c1e08c4306f60e34620872916da2c6c32e86bf22020ec419a43d1922a019c07641bd80ce0d1c61d9211229d06b65d083471371026604c890101ee261c0a18b7d096a2e7c23385b30e82261c2578b9b0cf2055430187268133261c5be80eb08e24c0c0168069236202640769175013602845068a65046256143578edf1dda066c14b8e4481334c0c0168ba1236216743b187610ece1f94409884b0c2e1abc2ee934114ca283404c84e50a0a2e740b481ad1092131421f841b095e12e41f48b9b174611cca4c41ad8df61c0430d4099a682283439f85d3005a14c40cd81bd04ea118c7ae925301322d545ce843f08921ada071c1ad01c5012e2fa804b01850f3e057878a87630ec44f643b5815e04fa1d8caab06cb034c14c4363913a358a189c28b244e52ea145c28b2782163c121c24305410a2e39e801906260a6c14585c516b6170c33c854708d90a2e00c831305361aac370828a862717ac2f6872485b7004c1188614836b136c0164195827e5114012415982b207ea016c02d01970a6413e81eb054100b65c489a5068e078c5dd806d11a60ec40da81eb121a2ffc2d3873923fe0b6c97481cb09664d64a1680650f7e2fc4100802d0e0217ec0d980cb0f5e07ec11a824516ca0d8c189819506c90ec65dd89a517120d1c0f18bff0757169c46d43a78c8601b403588e4873f26c4491439b83ba13ac66b438b8cea154c2a2854b0d4e22249e1903e841b003400a820d113d0e168e3801c870315947e1437f9ff64e7a15dc92f05750dbe068878c86bf08b41158e6a86bb045c3d843398d562c7219ac6f1013a1bca193c3490b4a532c1e087050d290c5e2a2854f0a9638ec2fc4305a35a2fba088c1112a5d066e542831681834e3c18240af82020c9c05780190342066c01f80c108e214c41ac83570e1a160c47689da864f068419340af816602bc1504327a56a11c218bce691d023bd2189c0c9036644bc149417b82f609ea185c2f70ccd0c1657f837d15dd0c0e9c382f885ff0e341c589dc85171cf414542db868e0b6a03dc38100f50ade363943a83d3071c0f442338cee13620e5c347046505be0e3816e812b31b404a41c98392072a08ec11d056d0a063638280834b1ce40d242f7809601da014c03700510bd62f5889285c71cf4263405380a60a8216ecc010d0d000e308800285b7) (ReplayFast.packedGroup 6 0x51c1d592c4814b01141188639017244f413d408f8022143202fc639020601cc05c842703da0a54166808f02de4f043274045808a0ba40398103024209dc9e880190172109c07b81ed052a09740c182c3002203ac0528d0b06ae0d9c02f8cf100fa33cc8d540a580e6040c13b93d10172109c07b81ed014a0a5412e81830586004407580df1952242c1cc8a7900ba33cc03e854c81bf02e40f68f551a6a0186199802c808b011408180730022037c0818e90808b040c022405f94ce017c0304121820601cc05c8295002205ec748804f01bf51dc09d40d7a1624e8a06ac64f1fc234d40c340d3832229a2063c01117c501cea4080732606034cab891c3018e0634008810101ae035406980730206031c9819571238606340088a232096297c28b953681ab034c0398103018e0d449819571238606341d883250022037c06a8d410a2e15f491084971d1e0c1ca3c947706f23d2c2ef40d580224e8c06a8c3281bf004403980c72606034cab891c3031a040406bc57d0a25031e0698073260655c41d883250022031c76b86ef29ba139410140c780e60c9400880c7274653746198df91231035600894dd1bf2422c51680d709f20e5415a80d4818f034c039834f02064c0c0088121018e508c28b90dd24423a3a063c121020a034c039834f260655c48e18103002211a406f81c7026e15f424d887d012e488474780c7062e130c1ba836c826f52642cb8459246a13ba090c10102420414039930301a655c40808e01069e1d6c2be918e824315f491840d780221764a2880d5a3322f9a069c07307624c0c081948106b215f41d140c79d1e0a549aa407382064c0c11d801104d62574022c295009d00461b28045002201cc4b393ff1b1e0114068896680e700440698329018e46fc0818467008a16cc98182b300e607c446c82530f3e245c72285d9065d034e063804501a3024c2d940c7802201cc02284670206031c1cc822504be2182063c01100e6011423380c718622182063c0450cdd0046008810302020114039808508ce034420c840f018e4132068cec1081a3ae4063d4411d210216981817c802301cc02280d308ce040c4d2808517222e1c03685a71d8216cc15980111d7219041f5408583c602145638bf7095e3024063879b22e21fe43df845726420fa460c826b039d031e8d0953504023d8c5a3408583c6502c3e28847075647bc5604073808a034c0808467020601cc4d28abb17722dec5e180d703c6031c12e830f277a47fc2ce85a30b961f0c3e387bf118e09ac3b987f922e22ef490e91a1050a052c1008229010a06ecaa180fd02ca061425440c78202011406980731576119c5dc8601018e2f0c5bd8a6d17da4d045128d670f7e45c41428235277a0342063cbc316f626940f193bd27bd01ce0398045018e07c45ae91b711b21e7c6c740c788ce0c4a039c0730b6601cc02280d30206013c71b407380e601148db80939b1e19ec04192b680e71d0402280d3020207c4233810300e629648588f331a8e10d411980c7044249cc60b81bc80e709ac022c0d303e2119c0498199008a050c4b0807306a238cc6a08c4f06d60a72039c1f10126236402291bf033219e423381550286258406a91c91a9a0c0a022c09303e223640cc861900e619e43a080d30202119c08192390732311c97b8297008a2fa424d82371a3e4724a0f942105c607246e68852808b0e6497b8a790cf20ec4075910b28361d6c1a88591038e4eac1778dcd008a4f449b885152abe1b2403e9161040d01ce04981990cf207c446c87410762034c0808467020605a491c8c4700e6442c2cb94990eb60d4414b81c727560bbc6e6831517024f12039c679076204dc039836706a24eac1778315278a2e0409081a282d3034c04981990cf207c446c83b10202119c081859d028646fc4b08155061e03546a391c912ca26044ca899f1286266c39c80d7083e05a20ccc46701a6024c3a081990b9207c415f4315a39e098a189c1f117ae0c4c0f54263800239320ccc1f1012623643a083b1064a0404233810303d600b406d83130332050c98189612926351c228419984c60e641ef85b107c2150c0cc800f086e31440004263955a098cacb84d307fe1452189c99717922df40f1940b11ba1f1c5ed87f9272e35e45e9430f934a2aec5bd8bc30bfe533a15fc0f71905024e1ac835701a6024c17488e68127034c1ac835701260bac473409382060ec404983588567524c26886408283050444842518aca07fa02dc05b0639082627c82b4823b04743b842078be231144fd41cfa36224820decf0b1f8a11347df417d82fa3cac20a8e5e82fb05c40be81b18f3e05c20bec139219905c652c91b11f9205c42b69417298a112c75f82211f8105c675b918313be40f20b6c35f07cd054eac595a2807700ec7e5911e828349bc24682f2822700a40ff40b5815e42f2058c17d134902b603c85f105ca52da041c0110b65020609f837e80632274444401181060064008829f020600c434e856f260216bc04086390b1a050435e80ad236e52043b68131022502b634e80810062004414f8019010615bc98085af0c7205042c680ad02061a5c6a680b12902054c26781010169054e9b4890b293240b45ab88ce8283163408186970d3a35340d881710cba4da40a093030652053e490890a81071a742b785af0102)) (q (ReplayFast.packedGroup 6 0xd9414a801f0022023c1d480c1018e2c8c4e392451899031e1d485d9018e251c4ac838f0269031ea0581e30f824f7c4208701268503061b28295008a00446298ad5139617fca688bea811f0114008808f1762264425a8b84811f022402f864506ca0a540828101008a007c008808f175626345d686b3054a07941fa882510821b74060850d1ea9023e2ec872b01aa023c55a80c71751023e0f2808e81ab1cac4c48941018f1acc2ff919b0db5023e755872c810b56842f8405f81aa041407b8365052a031c0f4801f06a251dc6a0810300e602141cc808f25da009c1ac91c30202011400889f501b6288c02f8fb481b749c469a88ce81ab009c081801f018e0d641b283510cf6021414a810501ee0404022807301b6075c191941901aa4f1206dc01f004e0d940808295018e0d44042810300e60d64ab88045038e0c249e2837301ab035450b40c7810a0044aae408586ca0a5400f85b3018e0214192832905aa19ec29c4085818e0d9400f829500e6040c0428d0b06a2036c4a680df1266105427440df80e6040c080817d06ca007c14a80df01d61b544a940eb808a007c008895f096a2c9206fc07302063fd206dc01f06ca0a5406380851a160d442ce80450022431c4a88b0b29522c245798b0d15521b64664408581a601140088c33018e0d942d9801f052a0404013807302064e8c04283510d364a0451b8b211c89034e008890a818f0d948df801f011e041407b8101004e01cc00881031c0a3264a0c81d702ae0c2459a814f020a0d9400f808f0202009c8df80f71932506470281d702ae0044253408f81120414080838302ba01140474089803e054c022956f003e04fc02280110be2488406d4045803e01141ac8365052a011406386990e7a0d94013808901a61bd435f8d3513e9034e40281628113031c009801f027e011404483250022037c27280eb01a617c4287948313f503ae0a283a9192d037e0638013003e1cf401380730dea1afc080833313f6099a06dc1450f96325a022c01f01b654bc1b28191003e004405c81f901be0ea4272804481bf007c13740db818e0d940c8801f0022040c0808105052a020c5bb813f0e7a19ec33c83292092009405c81f9075228b40c580fc818f031c013801123d222da069c02700e6040462240c786ca009c00f819105b60d6205cc13f028a009205bc2970731009e05b80270762007c008959b2ab902de01381010762031c465801f002202dc0fa893d12d60dba05bc3b10bd617b4052c0190e49009e1d880c72b0a1cf42b68083119218e492d401f803e009c32e80c6808b01cc0808170804f009c1d8801f008a004405285110b65029601383b1003e1c6c61c80c6804f040c00e80c7003e0e2c1298026812317b49d7403580e6040481540279b6a007e00f82950122011400880a10e6e00d4013908b014a1ccc1d487c5108e02dc25b832725e20aa4369894a816f004451a40a58e6e00448458a0b07ea209c42380a5017212dc55b85ff116a2e4a052cbb705522ae2013c0350122011405b8a0b008a02440508035003e02dc008908b0e6e0974039810307ea209c42380b92a420d344a48bb7004e029433f40b992820aa44c740b786920d1c5b189fd22fd00d60488045006a02e41a380d3129602dc48f40d3806a02e41a380a1008a004484580910bfe269495488b5234e169c30240b9806a0114008908b01420244039810303d617fc05c80d3116a2d4c51280271349034e4c884b50c0902e60f58035064a0284048801f04ba011400881030172245c33d817f0562391c50785390a1e3b8a05cc0112116282c052c5ff116a0d6c39b83f5234e208c1139171102604248d08283036608d43a8933d24322e32013d299104a21043ba84f70712166c0c986b50f66478c8d985d70136009c19b4035808a004484580a10122029401a8a0b075607aa052c09101421cdc022801121160fd44138847075202e40528b848173418c0f540a58e6e004484583f5104e211c1d480a5156217fc45a904a814b418c25a8940812301140088103014a02445088bb113162e3c5bf85d909f2169c03680b92b0a145c77940b993162dfc0368bb114222e3c27c810a8123007c14a8011012202944e5804521160d1c56a83ab17d5024605280450022422c00f809101720d1c49589a5072a082205cc01127be12142ff85a7052a2afa048c0a5008a0044845801f0bb226941a38bc107560a54562401f8122007c052c0111875024600f804500220b2484581030bea26fc048898b06222dfc03681011cd9024639c83bf27ca1f143808847280a029200fccff003e0114008908b0122077c1ce929909ee02e441288c316b21e5c2858b911b3a09cc09e8baa8123004484580911426176c5128257104e211ca028a0881230e4c048917e803f01144ee801f14d624fc1a383a909ea2a1a00fc04513ba4a6441687c91ab6298c4ee9299104e211c00f85b50bb2501447540b98b364a64412877509ee449413487b4814b2f045398beb14be056a048c4f3144901161b281ed00e6040c05c8045246237340ba80a5005a034c1d880910629034e022801101a502960228011046229a202fd5631bcd011605c804500be07b47aa84e50262036a02fc045046216cc041814301720a54008805f21a213940528d35119e0474913832501b7004404c80db03d6) (ReplayFast.packedGroup 6 0x2442063c0111201030e008891c817b004447040ab802211ba02bc0c700050156475948705cd0136a0b808300ad007e74880831f8e007c762402181fa1902001c05513d20ec476993c500063984008804d01be3a62001c0211d8e01544f4800305864b0405e402195023b4c02a80390156030c76580211d9e11242e540c3807210fc2e5402180aa00e4209802104ea097400894af011a09fc2f8810f01c23ad476a93d705860b449e28ea50c6e0c1c79d40218156004407682c3018603dc0088ce1018603b41618a811da602ac01f81a1079e0084a358ecf1d6a3a847658443068903de2f882e505a23b541858ea481db015400140e180aa0b9400140ab8156015400c93c500060b0c1da85f105ca0b4476a8ea50d3e1a6431b83070792087433540bd9daa0b9416980bd0be1012e008804a817b02bc01f810a80ab015407085b3017a02ae0558eb4817b39840418ed5006e1a2400883b1053e3b4c05e80cb089a535413d8c611d4a0a2411c80ac81c3020c76a80370b661a245408ed301563ad4351869b01960974a6a8ea501c20b0c17285f1015e4e22070c3d318c24f5c21f876d02323b2a02ad3031d8d0136008809b0ba608d413d82a0800700444f493c507623b4c001804d006a09f41448e9910b2398402a80e10066035c2f840e187623b4c42c8e610b7600e42af81ff0efe1e1c877876f04822144004807d1d96527407b8183026617c202ac3b11da600e42af8ec7006e24946ae87871d961f5407083da809b0ec405e8f352a55000e4f483b11da600e42af93c5045a00442cf85a501be3a8474c804d022209f4148811d163a03b4001811f078e04ac76583c3078a3b1c9578ec880070ec476986110c1e157c63b80550d62304476a94bb0c46000c452812a81db00443b087bf01da4d5c47b411f8c5618a4752934b1d9904764f48039045a4f142af85a707623b4c30786110b3e1694088827d0022037c0268e611d323a8408e834f21ba3b241e2812b023e04843158ea4825716ec3be877b0efe1e548768250824300e41d88ed30c22183c63b811f1d4a18bc31681211d9a0154153863d0f7e4d5c5a8411f869e3a6417482eb0be23b54715868f0c4a3b1c7658ecd0922047c97c4121869e00e41d88ed30c22183c63b862d00aa1efc9ab8b30823b09f400883b11da6037c0268e611d3231dc1ab82fd060e3a9408e81210c5a18ac02a4121878e3b2c07b85f10066043465281fe823b00443b087bf01da4d5c481411180220ec406f864f0535013604d85d31d32013413e8858821f08b401c410b8fde3a9203fc07f042a1b8c9e6410986b20d5c8cf88e2820b12e458e410383de05d42838103252e069a081c1a9034e431437c886e820300444834085827e021207ec083118d03e6008847081d7004423640d58022090a069d04105f5031e1178039818e40ec8d88ed100720ec483f80d320ce1134008848081a74a0c01c809b018e40ec1d8907f005a0004227800b20f2025c83b84951da200449e285971226019c4d94039818e40ec1d8907f00223cf407580f70be200b401c92af20da034c84080d5012e11fc83b40d58022031c81d8f3d01d603dc2f880d3210200e49418ed102be205c24881c1076241fc4e2907881a73cf496080399e7a00b400880c7207603ac07b85f1076241fc8338563089241e41a5907700723b449b8815f025a088459d81831f9e0b0c7bb83a118ba3bea01cc011018e40ec79e80eb01ee17c41d8907f005a419c224907901aa42041a59077021e3714046827f1822158c9c980391ba60b3c069825d00ee2da206acf3d01d6419c00880c7207603dc2f8808d01aa00e46e982cf04ba38aa06ac011018e40ec79e80eb01ee17c4833937101aa38aa07bc0af295503ae063903b076241fc000802c81af02bc23140c781f2035c2f880eb20ce031c2268f3d00020b6422490790ac60584115834b1da241dc1d28e571675031e075906701ae0c9483f80f9018e3cf407b844120e2170c3a4824a81f3035c2f88161134903de83c80eb20ce035c2f88f3d077606ac2258a2481d74a0caa440e180de511a06bd54b064a035a06fc289053d036e1798ee7067100f607c803c81af4d4ca9f4021807e008206ac9e9278a0ec483f812b1e6a3fc2069c1832a4e47ca063ca8120fd02a6054885c804f54841cf4023a27e009c3c2853d0045030636a85cc816f027c93b40958e7e0cd2047c1dd1e71022e45992670e7e022c37b408980321b843738a49070d01ce72f82611d2d017e1988c4880bb065c16b82df004901162b483808037006c00780e1048e0a8201ac011053d009e13686d502e5007e10f8e948023041407b8089006a05d40eb8365003e01141a88157052a07a402f80830202009c039801102063f848d5805d062a11342278fd5016e242a02ec10501ee022401a817503ae011400f835102ae00449d140458112017c0418365052a040401380730022040c098804f27462e2c1178f32806b00d41b28295008a017c0418103009d011601a805f010601cc08180d307320d94a3b805f02020114013801f00e6004471e840307fa017422c811101ad00d600f808900be020c0828101008a00440818035011e14347aa8a172a6d023e01a804500223eaa01ac365003e0d6402f86990d3e0224013808f09ca00d443580952929023e192805f0c8a))) (q (q (ReplayFast.packedGroup 6 0x2f140af408d93ae000a044c22f1fad0206633845d291e075a02cc39901d6437402c4069814a098a02cc1590069013602c8af315fe169c4a7810b15e601a400d84b515fa2bd40268aff0216006c58185d90e82075473289ea80b3253c0828af2809b2bd457f8b030216253c0268aa7019e1fcc54f404d95ea2bfc58185d900b2013457a8aff1606176400280cb01024b5404d810b129e2bcc0348af52362169c26d93032149020657f81fb00b2026c8b440598216253c0f0926d15e5013657a810b15fe2bec57b91bb0fea210c0268b01160501360858afb15fe2bd457b91bb0fea208c6058afd0ff61da49a080b713d500c60b8802c8037004c00d80cb023600d200dc16900b20ec401891b1002652ec37b94d302fe00d46b195710196013400d805b04ea000c13f84db13f501ee0b4800280b707ec07540598062004c02c817f01a50166018801307620d3ca5d94d30d7228fc8739570806303e40098b1900b21bdca5d86bb006246c46b195712606032c01a804d003609fc0b481b480634564018401991be2892009c65b0cba004c39e805b00f6037400c811f141a340c1cb808f0145006604084e50032016c39e80dd0cba30449398013065207e43e580b88103197402d808901190066073865d00b60374044865b0e7a3044939807b0026047c19e802d010242fc00c93948103061ca8d8f292506027c0408926823f052c04782fe81cf016c39e80dd182249cc32e8013065207e206ec6550cb6047a03dc05b0caa196c32e80130e7a27bc57c807b07220dec5278aeb023e023e939872702ee0934098407b8cba004c4f7802d15f2028490a87c70ece2554087917500d22c1a02dc65d00261afc35e805b13de043c5758af901421ce404787c70eee217c1bd8167258600b202dc05b0f5e1efc35f865d0026058406e80a10296484a02dc65b023a1aec35e86bf0dc61ac432e80130e7a016c0ab813f01ba052c2f8812900f60d8415180e70a6206fc090815a81cf4cac4b4405b8d7e1974009805b01bb04fc073405b8cba004c09f93730a52196c08e86bd0d7e1ac438a873d0e76052c2f8805b02520c9403d8361077a0a8c3e3882903020e6c06e89b48303196c08e8013145a27e4503951880b704fc2f8812906c201ec02d938112d104a64bc812913fd016e151831d00b6084c2144157973e28c409f80dd136d052e1bb838d13fd01ee03d9293145d023e4f7808f15d502de0ed80b6817702ec21340bf9a9a02fa04ec3b10139050e161800481b71a0c0a540d5858a13a2068c5d91319029620c84da812b09dc0fd405987620612002c0f9000a02241d88059076e4ada02cc5b3000b00d48d883b1003a022491181c307621aac04a825d04ee09e465a90c701b6258c0ff87870faa01640028343013a3f240fe40598d5622e41cc805922420cb48238d4b1d81022606592232b3617ac2b983b10112029407c80eb012a1bb43738531037e0c6c068832d1e1e07f4025817081a31b84373857308be09c416e409581f2034406a82bd26ee18fc1d8863b256e0cb41d8809521bd035606a801701a2086c2a49437228a03e42cb83b10286074433241438d5638da068c0f9076203446c780cb04ee46945b940d187620342090c20f0069046651c8f06809709e402540df8cf20482046c73d0de90216149803480334d04960931f02561cfc046925304aa45648b983410a9249fc33d80190231011e282873f01be0214046804681bf4d0497f85050e7e44046b18ff9161e1aec8ac803125fe42f406f91d7163a12e44aa408580ee00c601880850dc6196c32a8c11023f047c0754085a6824c7c97f90bd0e7e43ec6b18b0f02d2475c0018adf15f100c69a0931f248604ac39f803121f6190404286a90d5619ec19481b8810b4d0406f40318dc64d0498f924302561cfc1199347010a03ac00cc6550cb6006401882c704220e62042d34113ce0214075865700320ada08cc32b042d022e148803480ff197403bce3700fe4d049f5807680ff01dc08c873f02560bac32e82ef01161b8c43d807f0213348c60a408b80ee19641d881190e7e279c1e6808b0dea1524175865d021200d208cc07713ce062c97f82eb0cba19643308035032211e40ab8119051e083c573814324f206040c682f4832301dc32e8356831b10b4055418b80ee0bac0c5407780ee062c0b992ff0c6e0af44f38275267a347c885418b8d7e0dc492783cc80ef01dc01a40e7992e340c2f840df8cae021203bc35100ee4bfc9b1815706aa1d6c7f280e680ef0ec4009807706a9006600c83628023004406f41098032042200dc0110035022e00c808a80630064018415980220562071c01901c5061e0088194830b0044145417f802229420bec01911c505ee008838480c7004403140e78032039a0b9c01105ed01de008807682df00646874051803201420b4c011074d059600c887682c300440ec415f8032553a0aec0110d15056e00c950880a70044029415580321eea0a9c0111499053e00881ae829700647d94147802252aa0a2c0191e7d050e0088c1a827b0044a22413b802248ca09bc011092104d600c88aa82630064453412d8032228a095c0110741048600c924a823f0064303411d8032220a08cc01103e5044600888e4821f004447c410b802223da07ec01111f503de00888fc81db004448d40e18022) (ReplayFast.packedGroup 6 0x415a029c0f90097014c02580f700ce2602025c06b0095014e050806916fa0284016801500a6031c03b8ba480a7031c04c91b100f601c405080cb006a28340168015130e2e9435781e1280a3bdc936918510960014225844103661ef40299219173901ee6b48ba280ef17640ea4071814246c403d8077010e07bc00a802d0a5e4c0c91194812472023c5ed89811412176427c8070811f169c77b85d9012e12bc5d3408780ee1d048d880a1002a4c0ca4080eb0c321aac8e183b1006a03a447485b11dde3bc42d38dee80ef46c4050809900ed01ee04c91b1014215f403bcedd00d3169c5be4063a2d200d2030c2f3218e00ea02ec2d90be10146178805d007500f606280af007a0072026cb3305f600ea024c9d1002a272201dc04d0142043c07c801503ce00ec58e89632aa2121458284b9016100ee07c801521b200ec08794cd0f8a211ca028b0680770c9407c8093065100c68da8083244d0066226923e802b005401d80190e7e141401b8031003630f201dc73f002a006401b8da9268205ec00d803b1f9603fc2be85b301220124030811914f22f62024c0eb00921b8c028827b00c600d40aa90c080c3005400c857d0e7e141401b934100761f6c07f91010e3601ec4fd834100d2023a01bc015013a006c4bf4031a3924b6435c86f0803300b400c8031006e005403f8d4d00920ec403091b106290186a408037802a00dc01883b1003214bc39f934105f244046b1806125fe05741848b2880c300c41d8873f0de21aec880801905f2006c00a85050a5e4d04065806104f500de9a080150a0a00c400c83b12202032c39f86f10d721aec6b182f90036058405083250a5e018413d809b25fe2ca407d8035006e0324074859d01321ce4a5880ef01c101861ab93fb21b60c240eb403180320bec00c866107be006432c8661002a012400986ed268203ac0288163005a38dc3428681014621841e690b0803300c400c8077004900669a095a1027a005400c84e50036029c25c952d00c101de00d952e80c3261c4aa892702c20292018c01b06b1005601a80cb002a494c58c85eb0bda03ac30580951382038a00ac061019603ac3058a81012a006c91185ed0bd601dc39f8219218210e400a8165023a0484430803080c301dc39f93410dee1bd435d80870cc205f403080a925fe118c17880e5041e036a054c09f00c31bdc06592d504ea5204030408781524b5437b801b0e7e1bd435c86690aee01dc065934104ea0ccc04340a98dee006c39f86f50d7219a42bb926700ee032c9a0827b195e54bc4b6826e80ef0ec437b80cb003602a403b827a81531cfc1d886f724ce006c144835905d614c44508356814f470458e408f8b2a0402029c1750a0e07bc0d4949b11da13340968052810f0cfc137408584ba032a040cbdb0b520c12024c805009203e42828d1725aa0212024c6e90dc60124040817d100a18cc37681631b92473400980a702e64d040558431011e0bc403f8086811f2f840ce808e814f1ba43718049010205f40758431100a18cc37681631b924734053827b025604ec03f81490435029e37686e90dc6012440286330102058c6e491cd13ce34f40098a948103020407c408784f63662040c01324fe20140b186e90dc601242978081063238ea023c6d5007100de01b83b10af21cfc3788ca316321cfc1d886f10d7645646b186f7268203ac2c98087060e04ec17c8046806f0ec49a0931f1fc2494c7fc86bb22b200dc01640a5871a06b2051c11d0ba249e204bc0d1132101ce16580a680df3f8436a804f96d6331a025c06d0179010e0848292806f000411782231d1a10fc745400f84ee0072006c0371d6e00349118ec2801b00dc75b80430146010c322801f00960a2401b8eb7024e013c75f90e3001a003c8b382150a9205449b2825a809f049c052806f1cbd012e2e980a504f60072021c0a51cbe00bc2e995bd006e3adc7628043004a05ac415877f0f0e1e0c3ec875d107201cc7608e9100963a5c42c897104fa3afc7128eb90b02071475e80971a363aea025c5d32b7a01cc7488043004a3b140528e5f0aca0a24001841d0daa062475d87930f71010e01b8eb700863b1496f804b00063b040528e5f0ba656f46be8785106a3a442b286d5006e3adc9e3801d1d7a45a40278140814b00dc75b91fb003a3b047488003014a3b14355868d05c22c7417d80f305e5029601b92c11d6d028e8fc802480e700dc9818eb680df1394227824880970b0c87880d4806f00dc761804b013a17d412e814307a631849eb84131d8207dc0d8404b806e3b0c02585f504ba01bc16183d318c207dc0b8404b80963b1475f80f90a520f4c36680731cbe05c42a887d3103a140c0c7800280e700dc5408ec2809700dc761804b00de0b0c05f8ec1006e3b0c2b98e5f01464bcc75d8441082648fc748825d098601ca051ce5f006e3b0c07c83d32682027475f8171049e000a037c037000a3b0a01bc03700de3afc2e9951f0146007c052883e806f01bc75f8449006e000c13686d9015220fc74b82e11e6a007a037c3d30ba601bc799802c80df03fc1e9806f04da000a037c025016e3adc05c8ec51c8238ac21f8ebb00de248205cc0bf1d823adc3d682df000502de74880bf1d8a3adc012816b1c56390441f843f1d7e04e475d40a585c2000a051c5d30022027e13d80ca811f)) (q (ReplayFast.packedGroup 6 0xa24147803f055a051c09d812b057201f44fd800106a608f480040098006001402840078006001403040038196001c01d8009000609d4008803500b6014c00d8035069e09d419280052362080486e8013015e02ec059925f05f2037c6a6839900ae02845ed837d165625dc07e805f16c1004e02991b10256058410d94370a92015c1cc80a117b62e0402a82e7072a23748ac8067143500460018009000e00ec12e8005002a00440098d4d01ae0be2009d3d700d900468d88009000e000c00880af0076001417c807f04ea497c05980bb006a022c0098357028a0a3c0b7813502422e5409281ef0e86010c56c86cb02f22572008c003000e00ec00280171a9a004200bd1b10012001c9e8825d0076000c02b801705de044c3bf90ef00fe191400a827500a6058400c93d700ae097400291b1003a0d6c140857f13e608bc155401da362280c0a78edc8033069451483271455005e01d80050023118c17c40038012001c12e91b104f632d400880190d1200d4123828d002e35344b089d303fe1e1c3ea8003003a00b49eb806b033609fc26d401d800a46c403a806901823f6a00bc03b23623f848d5806d002e1134011401984f6004412e80150b66005a001d1b1000601746a594b6802f46c47f091ab003201b2004c0070011004e9ea8034801300ec2be800529020be2003c00523620b0c00483b500263534003808d0442018c06c40138012015c00391f905860ed413d8053006a0d641bb838f22d209140098b6700da46c47f0844d2355002600291d7001235341178f76801b46c40b6801d002e0032005c22b001500968d8822d045e0032011d1b100d6000c161868923563f8401791330f0e1e0c41c802305de36e40154023a3623f840278047036e464a00fd1b100060b5c006400b8596401a004c0052362000c16f82cb1ce5001e00282e100e500160028637000e0022002c007000a0d740029303000e00ec03c805680130014813801324d1001e00582eb05d2001c0658275006a09f40298085000a0f2c161930300ae002485b9571003e2de46d690be803f0bac9819571006a0a3c1489177019609d409b90c108d21d040958042801346c4027802b1fc221fc019882b0b761dfc3c390ef0ede200c11f800904c9002e003800501964b048d8800526063a4402080f10099001e065825d2362007c17490bb05860bac0029303076201140ff878310721e1441a87870ede1dfc3a3806300ae013c0158fe1008e46ac0c48025002a0c34202864d15c6008c09780070b4a12c429d83ad00150096002930323620bac02782c30d12193200fc035000a007c98191b11d2232ac8b4401f800a520417d401da36208b41158e9f10b23bda00bd1b102da08bc82d88591fd5001600b8025003e007401280cb006a005c0029169051e020c0268117055a42f200fc017004a001401d8083003e009c11c8475013d009e8d880ac803f46c410282e1003d00761e49416802f021400e802706ae00740298025064a167400b82010142054c0b48739280d005e00d8025010600741d882c32362005c9eb8bdb00ba3f6c36a8068802f00948df801d0d36006c01391b101060ec44e982c305d2044c3c3876f005200d40358003002e05640754017858220bc08380170ce229140c1813301e9009e012801d069e16ca00ec027006a46c400e802501060bec2d991bf29fe00c415d8b7900923f2ca1b4027804a16cc04980f8804b021406580270096009202bd1b100ad012e01d83b1006a46c41a88307278a0b7c61f802b022e336c05a8286805746c402540278196009c01282e905d600d402991b107624f4416181130f0a20d419282a306ae1a2401580a102a64ea43e187ab00b24f5c03682010b2e05341808b4080b322e4037864c8057048c8278d2f25f1009e01282c3060e0d3c036801527ad00968d8801d006a01640128117000a00ac66d824504f6009c85e402b8076014c8d8833b001a27a4170802a80b3014c8d882c300e20bb40328e9113d208049eb807726ca016203bc0a127ae072c00a801b22f501c6355801505864f5c032406fa6e222e436a811480db01b4110808880db46c4245404b809608bc58b4069a3623b7c1108fd880bb46c43394025a36200ec02e802505be27a2032d1b100e1017616b805c80bf0cc402f87a92999012e7b482211cfd012601a82590195011e03793c4804f09d40b7819f03a6083200ac06b004e01b48d880f9002a00d40658053008e0d1c00683570092169c0408003072a0df451d80cd16e901268d8802700a603e40238347001a0d5c17e806d0762078c00a81a5006a09f416185b3280e3bdc10080650096315402480c280cb12bc07680491895012e1d88ef708f20bac00186d51df101260f18347280e533c03284b30b0a44cc3c0820a808f014c29482af022201244e681e7134a01dc2ec892d00d21212013d1b101f216cc2d480271df2012c00683b11dee12e402380151379012e07c83490095009e8d880f9002a01ec001805300d2405c1ca802680f716a403682c3236216cc042800d07620bbc1758ef71cfe3ac42b28033021a07fc3c3876f09722252036d1b100d654bc1ac800c80d701ac036811080e3073481e40698196014c19d803b064a21845ae8e5b00d24484885938702062f8a034d1b10b66486c1cc80352446490c8b44067848a) (q (ReplayFast.packedGroup 2 0x148d8800f006a018407c80370ae64bcc1d8931301d600842a340018002000c00280070106431a003c00100060014012801f001600e2000c0010006001404180608003002400191b11d22000414c84c304fa00f40064001800e0024042800323f20194492877f21de46c44f48e91004a00d4002827d22d2) (ReplayFast.packedGroup 0 0x10762)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31485 : (runProg 6 (evenMask 217) (s31485,get4 s31485 0) p31485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h42 h44 h76 h82 h84 h88 h94 h96 h100 h102 h104 h106 h120
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s31485 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3701,Z7486,(R u1 Z3 1)⟩,⟨Z917,Z5134,Z917,Z917⟩,⟨(R Z1814 u100 100),(R (R (R Z5800 u42 42) u102 102) u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2826 63),Z6572,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4110 u76 76) u120 120),(R Z7731 u94 94),(R u1 Z201 1)⟩,⟨Z1142,(R Z5386 u102 102),Z1142,Z1142⟩,⟨(R Z2108 u42 42),Z5992,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3061 127),Z6746,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R (R Z4852 u42 42) u96 96) u106 106),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1362,(R Z5540 u96 96),Z1362,Z1362⟩,⟨Z2372,Z6155,Z2372,Z2372⟩,⟨(R u63 Z3238 63),Z6891,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z669,(R (R (R Z5002 u76 76) u96 96) u100 100),Z669,Z669⟩,⟨Z1506,(R (R (R Z5714 u96 96) u100 100) u120 120),Z1506,Z1506⟩,⟨(R u49 Z2597 49),Z6440,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3489,Z7110,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,Z7604,(R u65 Z34 65)⟩,⟨(R u20 (R u18 Z973 18) 20),(R Z5155 u100 100),(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨Z1885,(R (R Z5818 u42 42) u106 106),Z1885,Z1885⟩,⟨(R u49 Z2914 49),Z6618,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z263,(R Z4378 u96 96),Z7785,Z263⟩,⟨(R (R (R u88 (R Z1234 u84 84) 88) u96 96) u120 120),Z5414,(R (R (R u88 (R Z1234 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1234 u84 84) 88) u96 96) u120 120)⟩,⟨(R Z2238 u108 108),Z6027,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3112,Z6791,Z3112,Z3112⟩⟩,⟨⟨(R u65 Z450 65),(R Z4909 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1392,(R Z5574 u120 120),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6255,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3259 127),(R Z6960 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z715,(R (R Z5019 u76 76) u100 100),Z715,Z715⟩,⟨Z1522,(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),Z1522,Z1522⟩,⟨(R u20 Z2656 20),Z6479,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3559,Z7142,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,Z7643,(R u65 Z68 65)⟩,⟨(R Z1046 u17 17),Z5313,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1931,(R (R (R Z5850 u42 42) u106 106) u120 120),Z1931,Z1931⟩,⟨(R u113 Z2958 113),Z6692,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4534 u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1287,(R Z5473 u102 102),Z1287,Z1287⟩,⟨Z2295,Z6062,Z2295,Z2295⟩,⟨(R u127 Z3162 127),Z6826,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4955 u76 76) u96 96),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u20 Z1408 20),(R (R (R Z5610 u42 42) u100 100) u106 106),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 Z2525 113),Z6292,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3296 127),(R Z6991 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5045 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1631 u24 24),(R (R Z5757 u100 100) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2731 113),(R Z6503 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3615,Z7339,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z139,Z3874,(R Z7688 u94 94),Z139⟩,⟨(R u18 Z1082 18),(R (R Z5363 u96 96) u100 100),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u104 Z2010 104),Z5960,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3009,(R Z6720 u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4740 u76 76) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u18 Z1306 18),Z5517,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2345,Z6098,Z2345,Z2345⟩,⟨Z3208,Z6847,Z3208,Z3208⟩⟩,⟨⟨(R u44 Z581 44),(R Z4979 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1470,(R Z5666 u100 100),Z1470,Z1470⟩,⟨(R u49 Z2546 49),Z6343,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3392,Z7035,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z763 15),Z5087,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R Z5776 u100 100) u120 120),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨Z2775,Z6540,Z2775,Z2775⟩,⟨Z3649,Z7395,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3725,Z7577,(R u1 Z12 1)⟩,⟨Z935,(R (R Z5138 u96 96) u100 100),Z935,Z935⟩,⟨Z1821,(R (R Z5804 u102 102) u120 120),Z1821,Z1821⟩,⟨(R u127 Z2850 127),Z6588,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4178 u120 120),Z7740,(R u65 Z225 65)⟩,⟨(R u88 Z1156 88),(R (R Z5390 u42 42) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2130 u106 106),Z5999,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3071,(R Z6768 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z408 1),(R Z4864 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1370,(R Z5547 u100 100),Z1370,Z1370⟩,⟨Z2384,Z6163,Z2384,Z2384⟩,⟨(R u63 Z3247 63),Z6900,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z688,(R (R Z5007 u76 76) u96 96),Z688,Z688⟩,⟨Z1510,(R (R (R (R Z5718 u42 42) u96 96) u102 102) u106 106),Z1510,Z1510⟩,⟨(R u113 Z2621 113),(R Z6450 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3496,Z7117,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3762,Z7627,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u20 Z980 20),(R (R Z5162 u102 102) u120 120),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1896,Z5823,Z1896,Z1896⟩,⟨(R u49 Z2926 49),Z6623,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z271,(R Z4434 u102 102),Z7812,Z271⟩,⟨(R Z1256 u17 17),(R Z5421 u100 100),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u44 Z2248 44),Z6032,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3120 u108 108),Z6809,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z471,(R Z4916 u76 76),Z471,Z471⟩,⟨(R u20 Z1396 20),(R Z5587 u96 96),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2454,Z6262,Z2454,Z2454⟩,⟨Z3264,(R Z6971 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R Z721 u94 94),(R (R (R Z5026 u76 76) u102 102) u120 120),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5743 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u20 Z2667 20),Z6486,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3572,Z7150,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,Z7650,(R u1 Z91 1)⟩,⟨Z1053,(R Z5329 u96 96),Z1053,Z1053⟩,⟨Z1941,Z5858,Z1941,Z1941⟩,⟨(R Z2986 u42 42),Z6702,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z300,(R Z4550 u96 96),Z300,Z300⟩,⟨Z1292,(R (R Z5481 u42 42) u106 106),Z1292,Z1292⟩,⟨Z2326,Z6070,Z2326,Z2326⟩,⟨(R u127 Z3166 127),(R Z6830 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4964 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u20 Z1412 20),(R (R Z5625 u42 42) u106 106),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2530 113),(R Z6307 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3319,Z6998,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z748 79),(R Z5052 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5761 u42 42) u100 100) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6522 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3619,(R Z7343 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z159,Z3881,(R Z7695 u94 94),Z159⟩,⟨Z1086,(R Z5371 u96 96),Z1086,Z1086⟩,⟨(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u120 120),Z5970,(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u120 120)⟩,⟨(R Z3015 u106 106),Z6727,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4757 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1317,(R Z5523 u102 102),Z1317,Z1317⟩,⟨Z2351,Z6112,Z2351,Z2351⟩,⟨Z3215,Z6855,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4984 u42 42) u76 76) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1491,(R (R Z5687 u42 42) u106 106),Z1491,Z1491⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6402,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3399,Z7065,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z767 15),Z5103,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1765,(R Z5784 u100 100),Z1765,Z1765⟩,⟨Z2779,Z6555,Z2779,Z2779⟩,⟨Z3663,(R Z7423 u94 94),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3732,(R Z7585 u94 94),(R u65 Z21 65)⟩,⟨Z962,(R Z5144 u96 96),Z962,Z962⟩,⟨Z1828,(R Z5810 u102 102),Z1828,Z1828⟩,⟨Z2870,Z6595,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z233 65),Z4284,Z7747,(R u65 Z233 65)⟩,⟨(R u88 Z1162 88),(R (R Z5399 u42 42) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2135,Z6015,Z2135,Z2135⟩,⟨(R u44 Z3087 44),Z6776,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4876 u42 42) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1377,(R (R Z5556 u102 102) u120 120),Z1377,Z1377⟩,⟨(R Z2397 u106 106),Z6234,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3251 127),Z6929,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z694,(R (R Z5011 u76 76) u96 96),Z694,Z694⟩,⟨Z1514,(R (R (R Z5722 u96 96) u102 102) u120 120),Z1514,Z1514⟩,⟨(R u113 Z2632 113),Z6455,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3522,(R Z7126 u94 94),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,Z7632,(R u1 Z42 1)⟩,⟨(R u20 Z990 20),(R (R Z5174 u42 42) u106 106),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1913,(R (R Z5841 u42 42) u106 106),Z1913,Z1913⟩,⟨(R u113 Z2940 113),Z6659,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z276,Z4482,Z7817,Z276⟩,⟨Z1262,(R (R Z5454 u96 96) u100 100),Z1262,Z1262⟩,⟨(R u44 Z2252 44),Z6042,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3124,Z6815,Z3124,Z3124⟩⟩,⟨⟨(R Z483 u42 42),(R Z4938 u76 76),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1400,(R (R Z5598 u96 96) u100 100),Z1400,Z1400⟩,⟨(R Z2503 u108 108),Z6278,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3269 63),Z6979,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z5034 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5749 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6491,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3591,Z7172,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3847,Z7664,(R u65 Z116 65)⟩,⟨Z1064,Z5335,Z1064,Z1064⟩,⟨(R Z1945 u40 40),(R Z5869 u120 120),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2990 u42 42),Z6708,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4574 u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u18 Z1296 18),(R (R Z5492 u42 42) u106 106),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2330,Z6086,Z2330,Z2330⟩,⟨Z3192,(R Z6836 u94 94),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4969 u76 76) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5653 u96 96) u100 100),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2536 113),Z6312,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,Z7012,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z752 79),(R Z5056 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5768 u42 42) u100 100) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2750,(R Z6527 u94 94),Z2750,Z2750⟩,⟨Z3635,(R Z7352 u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4050 u76 76),(R Z7709 u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨Z1096,(R (R (R Z5375 u42 42) u100 100) u106 106),Z1096,Z1096⟩,⟨(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u120 120),Z5982,(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u120 120)⟩,⟨(R u63 Z3025 63),Z6732,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4792 u42 42) u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5531,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2358,(R Z6128 u94 94),Z2358,Z2358⟩,⟨(R Z3225 u94 94),Z6872,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4989 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1495 u94 94),Z5698,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2570 113),Z6410,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3420,Z7095,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z793 79),Z5111,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1787,(R (R (R Z5789 u42 42) u102 102) u106 106),Z1787,Z1787⟩,⟨(R Z2801 u120 120),Z6559,(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3670,(R Z7441 u94 94),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3742,Z7591,(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R (R Z5148 u100 100) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u44 Z1838 44),(R (R Z5814 u102 102) u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6608,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z244,(R Z4302 u120 120),Z7766,Z244⟩,⟨(R (R (R u88 (R Z1230 u84 84) 88) u96 96) u120 120),Z5408,(R (R (R u88 (R Z1230 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1230 u84 84) 88) u96 96) u120 120)⟩,⟨Z2229,Z6022,Z2229,Z2229⟩,⟨Z3101,(R Z6782 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4888 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1387,(R (R Z5568 u42 42) u106 106),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6248,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3255 127),Z6938,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z706,(R (R Z5015 u76 76) u100 100),Z706,Z706⟩,⟨Z1518,(R Z5730 u96 96),Z1518,Z1518⟩,⟨(R u113 Z2636 113),Z6462,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,Z7133,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,(R Z7639 u94 94),(R u65 Z62 65)⟩,⟨Z1037,Z5189,Z1037,Z1037⟩,⟨(R Z1922 u102 102),(R (R Z5845 u42 42) u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2952 113),Z6667,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z287,Z4510,Z287,Z287⟩,⟨Z1282,(R Z5463 u96 96),Z1282,Z1282⟩,⟨(R u44 Z2262 44),Z6054,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u127 Z3151 127),Z6820,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z502,(R (R Z4943 u76 76) u102 102),Z502,Z502⟩,⟨Z1404,(R (R Z5605 u96 96) u120 120),Z1404,Z1404⟩,⟨(R u49 Z2514 49),Z6286,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3273 63),(R Z6984 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R (R Z5039 u42 42) u76 76) u106 106) u120 120),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1627 u24 24),(R (R Z5753 u100 100) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2706 49),(R Z6496 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3601,Z7322,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,Z7684,(R u65 Z127 65)⟩,⟨Z1074,(R Z5342 u100 100),Z1074,Z1074⟩,⟨(R u104 Z2004 104),Z5954,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2998,Z6713,Z2998,Z2998⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4652 u42 42) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u18 Z1302 18),(R Z5510 u96 96),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2340,Z6091,Z2340,Z2340⟩,⟨Z3197,Z6840,Z3197,Z3197⟩⟩,⟨⟨(R Z562 u76 76),(R Z4975 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5660 u96 96) u120 120),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2542 49),Z6335,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3372,Z7024,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z759 15),(R Z5078 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1735,(R (R (R Z5772 u42 42) u100 100) u106 106),Z1735,Z1735⟩,⟨Z2767,Z6535,Z2767,Z2767⟩,⟨Z3642,Z7360,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4088 u76 76) u102 102),(R Z7727 u94 94),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u88 Z1118 88),(R Z5381 u100 100),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2099,(R Z5986 u94 94),Z2099,Z2099⟩,⟨(R u127 Z3050 127),Z6738,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4819 u42 42) u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R (R Z5535 u42 42) u96 96) u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2368,Z6139,Z2368,Z2368⟩,⟨(R Z3229 u94 94),Z6882,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4995 u42 42) u76 76) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1502,Z5707,Z1502,Z1502⟩,⟨(R Z2593 u82 82),Z6416,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3464,Z7106,Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5120 u42 42) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1808,(R (R (R Z5796 u42 42) u102 102) u106 106),Z1808,Z1808⟩,⟨(R (R Z2805 u102 102) u120 120),Z6566,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,⟨Z3686,Z7451,Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3703,(R Z7567 u94 94),(R u1 Z4 1)⟩,⟨(R u20 Z922 20),(R Z5135 u120 120),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1815 u100 100),(R (R (R Z5801 u42 42) u102 102) u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2846 127),Z6579,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z211 1),Z4142,Z7733,(R u1 Z211 1)⟩,⟨(R Z1151 u24 24),(R (R Z5387 u102 102) u120 120),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2109,Z5994,Z2109,Z2109⟩,⟨(R u127 Z3062 127),Z6747,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4857 u96 96),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1364,(R Z5541 u96 96),Z1364,Z1364⟩,⟨(R Z2374 u42 42),Z6156,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u63 Z3239 63),Z6893,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z671,(R (R (R Z5003 u76 76) u96 96) u102 102),Z671,Z671⟩,⟨Z1507,(R (R Z5715 u96 96) u100 100),Z1507,Z1507⟩,⟨(R u49 Z2598 49),Z6443,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3491,Z7114,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3758,Z7609,Z35⟩,⟨(R u20 (R u18 Z974 18) 20),(R Z5156 u100 100),(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨Z1892,(R (R Z5819 u42 42) u106 106),Z1892,Z1892⟩,⟨(R u49 Z2917 49),Z6619,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z267,(R Z4386 u102 102),Z7791,Z267⟩,⟨Z1235,Z5418,Z1235,Z1235⟩,⟨(R Z2240 u108 108),Z6028,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3115,Z6806,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4910 u76 76) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,(R Z5581 u120 120),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6256,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3260 127),Z6961,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z5020 u76 76) u100 100),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1525,(R (R (R Z5736 u42 42) u96 96) u106 106),Z1525,Z1525⟩,⟨(R u20 Z2660 20),Z6482,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3560,Z7144,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,Z7644,(R u65 Z70 65)⟩,⟨(R Z1048 u17 17),(R (R Z5320 u42 42) u106 106),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1932,(R (R (R Z5851 u42 42) u106 106) u120 120),Z1932,Z1932⟩,⟨Z2961,Z6695,Z2961,Z2961⟩⟩,⟨⟨(R Z297 u102 102),(R Z4538 u96 96),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1288,(R (R (R Z5474 u42 42) u102 102) u106 106),Z1288,Z1288⟩,⟨Z2300,Z6063,Z2300,Z2300⟩,⟨(R u127 Z3163 127),Z6827,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4956 u76 76) u100 100),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u20 Z1409 20),(R Z5611 u100 100),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2526 113),Z6300,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6992,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z745 79),(R Z5047 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5758 u100 100) u102 102) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2732 113),(R Z6504 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3616,Z7340,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z141,Z3875,(R Z7689 u94 94),Z141⟩,⟨(R u18 Z1083 18),(R (R Z5364 u96 96) u102 102),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u104 Z2013 104),Z5966,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z3012 u106 106),Z6721,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4742 u76 76) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1307,Z5519,Z1307,Z1307⟩,⟨Z2347,Z6099,Z2347,Z2347⟩,⟨Z3209,Z6850,Z3209,Z3209⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4980 u76 76) u96 96),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1471,(R Z5671 u100 100),Z1471,Z1471⟩,⟨(R u49 Z2547 49),Z6344,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3394,Z7036,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z764 15),(R Z5091 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5777 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2776,Z6546,Z2776,Z2776⟩,⟨Z3651,Z7396,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3726,(R Z7578 u94 94),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z943 u17 17),(R (R Z5139 u96 96) u102 102),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z1822,(R Z5805 u102 102),Z1822,Z1822⟩,⟨(R u127 Z2852 127),Z6590,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4258,Z7744,(R u65 Z226 65)⟩,⟨(R u88 Z1158 88),Z5392,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2131 u106 106),Z6000,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u44 Z3083 44),Z6769,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4867 u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1371,(R (R Z5548 u100 100) u120 120),Z1371,Z1371⟩,⟨Z2390,Z6164,Z2390,Z2390⟩,⟨(R u127 Z3248 127),Z6920,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z689,(R (R Z5008 u76 76) u96 96),Z689,Z689⟩,⟨Z1511,(R (R Z5719 u96 96) u102 102),Z1511,Z1511⟩,⟨(R u113 Z2622 113),(R Z6451 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3500,(R Z7118 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,Z7629,(R u1 Z39 1)⟩,⟨(R u20 (R u18 Z984 18) 20),(R Z5163 u102 102),(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨Z1897,(R (R Z5838 u42 42) u106 106),Z1897,Z1897⟩,⟨(R u49 Z2927 49),Z6624,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z272,(R Z4458 u120 120),Z7813,Z272⟩,⟨(R Z1257 u17 17),(R Z5422 u102 102),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u44 Z2249 44),Z6038,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3121 u108 108),Z6810,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z480,(R Z4917 u76 76),Z480,Z480⟩,⟨Z1397,(R Z5588 u100 100),Z1397,Z1397⟩,⟨(R Z2478 u40 40),Z6264,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3266 63),Z6972,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z5027 u76 76) u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5744 u96 96) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6487,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3575,Z7168,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,Z7651,(R u1 Z92 1)⟩,⟨Z1057,(R Z5331 u102 102),Z1057,Z1057⟩,⟨Z1942,(R Z5860 u120 120),Z1942,Z1942⟩,⟨Z2987,Z6703,Z2987,Z2987⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4554 u100 100) u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u18 Z1293 18),(R (R Z5489 u42 42) u106 106),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2327,Z6071,Z2327,Z2327⟩,⟨Z3175,(R Z6831 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z519 15),(R Z4965 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1413,(R (R Z5633 u42 42) u106 106),Z1413,Z1413⟩,⟨(R u113 Z2531 113),(R Z6308 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,Z6999,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z749 79),(R Z5053 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5762 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6523 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3620,(R Z7347 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3883,(R Z7696 u94 94),(R u20 Z160 20)⟩,⟨(R u18 Z1093 18),(R Z5372 u96 96),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z5971,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R Z3016 u106 106),Z6728,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z353,(R Z4758 u100 100),Z353,Z353⟩,⟨Z1318,(R (R Z5525 u42 42) u106 106),Z1318,Z1318⟩,⟨Z2352,Z6119,Z2352,Z2352⟩,⟨Z3217,Z6860,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z630 15),(R Z4985 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1492,(R (R Z5689 u42 42) u106 106),Z1492,Z1492⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6406 u94 94),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3412,Z7067,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z768 15),(R Z5104 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1770,(R Z5785 u100 100),Z1770,Z1770⟩,⟨Z2788,Z6556,Z2788,Z2788⟩,⟨Z3665,Z7431,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R Z7587 u94 94),(R u65 Z22 65)⟩,⟨Z963,(R (R Z5145 u96 96) u120 120),Z963,Z963⟩,⟨(R u44 Z1832 44),(R (R Z5811 u102 102) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2880 u40 40),Z6596,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4286 u42 42) u106 106),Z7756,(R u65 Z237 65)⟩,⟨Z1181,(R (R (R Z5400 u42 42) u106 106) u120 120),Z1181,Z1181⟩,⟨Z2189,Z6018,Z2189,Z2189⟩,⟨(R u44 Z3091 44),Z6777,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4883 u42 42) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,(R Z5558 u102 102),Z1381,Z1381⟩,⟨(R Z2398 u102 102),Z6242,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3252 127),Z6934,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z695,(R (R (R Z5012 u76 76) u100 100) u102 102),Z695,Z695⟩,⟨Z1515,(R (R Z5723 u96 96) u102 102),Z1515,Z1515⟩,⟨(R u113 Z2633 113),Z6456,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3524,(R Z7127 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3771,(R Z7633 u94 94),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R u20 Z995 20) u24 24),(R (R (R Z5175 u42 42) u106 106) u120 120),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R Z1918 u102 102),(R (R Z5842 u42 42) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2943 113),Z6660,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z281,Z4494,Z7840,Z281⟩,⟨Z1264,(R (R (R Z5457 u42 42) u96 96) u106 106),Z1264,Z1264⟩,⟨(R u44 Z2259 44),Z6043,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u63 Z3127 63),Z6817,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4939 u76 76),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1401,(R (R Z5599 u96 96) u102 102),Z1401,Z1401⟩,⟨(R u49 Z2509 49),Z6279,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3270 63),Z6980,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5036 u42 42) u76 76) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5750 u96 96) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R (R Z2698 u84 84) u100 100) u120 120),Z6492,(R (R (R Z2698 u84 84) u100 100) u120 120),(R (R (R Z2698 u84 84) u100 100) u120 120)⟩,⟨Z3595,(R Z7296 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3848,Z7665,(R u65 Z117 65)⟩,⟨Z1070,(R Z5337 u120 120),Z1070,Z1070⟩,⟨Z1977,(R Z5870 u120 120),Z1977,Z1977⟩,⟨(R Z2991 u42 42),Z6710,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z4595 u42 42) u102 102) u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u18 Z1297 18),(R (R Z5493 u42 42) u106 106),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2331,Z6087,Z2331,Z2331⟩,⟨Z3194,(R Z6837 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4970 u76 76) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5654 u96 96) u102 102),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2538 113),Z6315,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3351,Z7013,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z753 79),Z5074,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1712,(R (R (R Z5769 u42 42) u100 100) u106 106),Z1712,Z1712⟩,⟨Z2753,(R Z6528 u94 94),Z2753,Z2753⟩,⟨Z3637,Z7354,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4066 u76 76),(R Z7710 u94 94),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1100 u24 24),(R Z5378 u100 100),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2083,Z5983,Z2083,Z2083⟩,⟨(R u63 Z3037 63),Z6735,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4794,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5532 u96 96) u100 100),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2362,Z6130,Z2362,Z2362⟩,⟨(R Z3226 u94 94),Z6878,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4990 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1496 u94 94),Z5704,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2572 113),Z6411,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3434,(R Z7096 u94 94),Z3434,Z3434⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5114,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1788,(R Z5791 u102 102),Z1788,Z1788⟩,⟨(R (R Z2802 u102 102) u120 120),Z6560,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,⟨Z3672,(R Z7442 u94 94),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3745,Z7593,(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R Z5149 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1841 u40 40),(R (R Z5815 u102 102) u120 120),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6614,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z247,Z4310,Z7767,Z247⟩,⟨(R (R u88 (R Z1231 u84 84) 88) u120 120),(R Z5409 u120 120),(R (R u88 (R Z1231 u84 84) 88) u120 120),(R (R u88 (R Z1231 u84 84) 88) u120 120)⟩,⟨Z2230,Z6023,Z2230,Z2230⟩,⟨Z3106,Z6783,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z446 65),Z4892,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,(R (R (R Z5569 u42 42) u106 106) u120 120),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6250 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),Z6942,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z708,(R (R Z5016 u76 76) u100 100),Z708,Z708⟩,⟨Z1519,(R (R (R Z5732 u42 42) u96 96) u106 106),Z1519,Z1519⟩,⟨Z2645,Z6463,Z2645,Z2645⟩,⟨Z3542,Z7134,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3814,(R Z7640 u94 94),(R u65 Z63 65)⟩,⟨Z1038,(R Z5190 u120 120),Z1038,Z1038⟩,⟨Z1923,(R (R (R Z5847 u42 42) u106 106) u120 120),Z1923,Z1923⟩,⟨(R u113 Z2953 113),Z6668,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z290,(R (R Z4514 u96 96) u100 100),Z290,Z290⟩,⟨Z1283,(R (R Z5464 u100 100) u102 102),Z1283,Z1283⟩,⟨(R u44 (R Z2263 u42 42) 44),Z6055,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨(R u127 Z3152 127),Z6821,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4945 u42 42) u76 76) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u20 Z1405 20),(R Z5606 u96 96),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u49 Z2515 49),Z6288,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3274 63),(R Z6988 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5040 u42 42) u76 76) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1628 u24 24),(R (R (R (R Z5754 u42 42) u100 100) u102 102) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2707 49),(R Z6499 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3602,Z7331,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3864,Z7685,(R u65 Z128 65)⟩,⟨Z1075,Z5346,Z1075,Z1075⟩,⟨(R u104 Z2006 104),Z5955,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3002,Z6715,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4662 u42 42) u106 106) u120 120),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u18 Z1303 18),(R Z5511 u100 100),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2341,Z6092,Z2341,Z2341⟩,⟨Z3198,Z6844,Z3198,Z3198⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4976 u76 76) u120 120),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1447,(R Z5661 u96 96),Z1447,Z1447⟩,⟨(R u49 Z2543 49),Z6336,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3375,Z7031,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z760 15),(R Z5079 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1736 u42 42),(R (R (R Z5773 u42 42) u100 100) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2768,Z6536,Z2768,Z2768⟩,⟨Z3644,Z7361,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4090 u76 76),(R Z7728 u94 94),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z5382 u102 102),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R Z2104 u42 42),(R Z5987 u94 94),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3051 127),Z6739,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4839 u100 100),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5537 u96 96),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R Z2369 u42 42),Z6140,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3232 63),Z6883,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4997 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1503,(R (R (R Z5708 u96 96) u100 100) u102 102),Z1503,Z1503⟩,⟨Z2594,Z6419,Z2594,Z2594⟩,⟨Z3465,(R Z7107 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u20 (R u18 Z875 18) 20),(R Z5127 u96 96),(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨Z1809,(R (R (R Z5797 u42 42) u102 102) u106 106),Z1809,Z1809⟩,⟨Z2806,Z6567,Z2806,Z2806⟩,⟨Z3688,Z7458,Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3704,Z7568,(R u1 Z5 1)⟩,⟨(R u20 Z923 20),Z5136,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z1817,(R Z5802 u102 102),Z1817,Z1817⟩,⟨(R u127 Z2847 127),Z6580,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4147 u96 96),Z7738,(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),(R Z5388 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2121,Z5995,Z2121,Z2121⟩,⟨(R u127 Z3063 127),Z6764,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4859 u100 100) u102 102),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1366,(R (R Z5542 u100 100) u102 102),Z1366,Z1366⟩,⟨Z2377,Z6159,Z2377,Z2377⟩,⟨(R u63 Z3241 63),Z6898,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z676,(R (R Z5004 u76 76) u96 96),Z676,Z676⟩,⟨Z1508,(R (R Z5716 u96 96) u100 100),Z1508,Z1508⟩,⟨(R u49 Z2607 49),Z6444,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3493,Z7115,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,Z7611,(R u1 Z36 1)⟩,⟨(R u20 Z978 20),(R (R (R Z5158 u42 42) u102 102) u106 106),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1893,(R (R (R Z5820 u42 42) u106 106) u120 120),Z1893,Z1893⟩,⟨(R u49 Z2920 49),Z6620,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z268,Z4419,Z7794,Z268⟩,⟨Z1236,Z5419,Z1236,Z1236⟩,⟨Z2241,Z6030,Z2241,Z2241⟩,⟨(R Z3118 u108 108),(R Z6807 u94 94),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z455,(R (R Z4912 u76 76) u102 102),Z455,Z455⟩,⟨Z1394,Z5583,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6258,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3261 127),Z6968,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z719,(R (R (R (R Z5022 u42 42) u76 76) u102 102) u106 106),Z719,Z719⟩,⟨Z1526,(R (R (R Z5737 u42 42) u96 96) u106 106),Z1526,Z1526⟩,⟨(R u20 Z2665 20),Z6483,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3561,Z7148,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3827,Z7648,(R Z87 u82 82)⟩,⟨Z1051,Z5327,Z1051,Z1051⟩,⟨Z1933,(R (R Z5852 u42 42) u106 106),Z1933,Z1933⟩,⟨Z2965,Z6696,Z2965,Z2965⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4542 u96 96) u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u18 Z1290 18),(R Z5477 u102 102),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2318,Z6067,Z2318,Z2318⟩,⟨(R u127 Z3164 127),Z6828,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R Z4959 u42 42) u76 76) u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1410,(R (R (R Z5618 u42 42) u102 102) u106 106),Z1410,Z1410⟩,⟨(R u113 Z2527 113),Z6303,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,Z6993,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z746 79),(R Z5050 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5759 u100 100) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2733 113),(R Z6512 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3617,Z7341,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z148,Z3878,(R Z7693 u94 94),Z148⟩,⟨Z1084,(R (R (R Z5366 u42 42) u96 96) u106 106),Z1084,Z1084⟩,⟨Z2029,Z5967,Z2029,Z2029⟩,⟨Z3013,Z6722,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4744 u42 42) u76 76) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u18 Z1308 18),(R Z5521 u96 96),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2348,Z6106,Z2348,Z2348⟩,⟨Z3211,Z6853,Z3211,Z3211⟩⟩,⟨⟨Z586,(R (R Z4981 u76 76) u100 100),Z586,Z586⟩,⟨Z1473,(R (R (R Z5673 u42 42) u102 102) u106 106),Z1473,Z1473⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6347,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3395,Z7056,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5095 u42 42) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5779 u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2777,Z6547,Z2777,Z2777⟩,⟨Z3654,Z7413,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3729,(R Z7580 u94 94),(R u65 Z19 65)⟩,⟨Z960,(R (R (R Z5141 u42 42) u96 96) u106 106),Z960,Z960⟩,⟨(R u44 Z1826 44),(R Z5807 u102 102),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2855 u120 120),Z6591,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4266,Z7745,(R u65 Z227 65)⟩,⟨(R u88 Z1159 88),(R (R Z5397 u42 42) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2133 u106 106),Z6006,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u44 Z3085 44),Z6771,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4869 u42 42) u102 102) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1375,(R Z5550 u100 100),Z1375,Z1375⟩,⟨(R (R Z2395 u102 102) u106 106),Z6166,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3249 127),(R Z6921 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z690,(R (R (R Z5009 u76 76) u96 96) u120 120),Z690,Z690⟩,⟨Z1512,(R (R Z5720 u96 96) u102 102),Z1512,Z1512⟩,⟨(R u113 Z2623 113),(R Z6452 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3510,(R Z7124 u94 94),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,Z7630,(R u1 Z40 1)⟩,⟨(R u20 (R u18 Z985 18) 20),(R (R Z5172 u42 42) u106 106),(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨Z1911,(R (R Z5839 u42 42) u106 106),Z1911,Z1911⟩,⟨(R u49 Z2930 49),Z6627,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z273,(R Z4470 u96 96),Z7815,Z273⟩,⟨(R Z1259 u17 17),(R (R Z5424 u42 42) u106 106),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u44 Z2250 44),Z6039,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R Z3122 u108 108),Z6812,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4919 u76 76),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1398,(R (R Z5591 u42 42) u106 106),Z1398,Z1398⟩,⟨(R u104 Z2494 104),Z6270,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3267 63),Z6974,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z5028 u76 76) u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5747 u96 96) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2695 u84 84) u120 120),Z6488,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3578,Z7170,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3832,Z7657,(R u1 Z104 1)⟩,⟨Z1058,Z5332,Z1058,Z1058⟩,⟨Z1943,(R Z5863 u120 120),Z1943,Z1943⟩,⟨(R Z2988 u42 42),Z6704,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z4562 u42 42) u100 100) u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1294,(R (R Z5490 u42 42) u106 106),Z1294,Z1294⟩,⟨Z2328,Z6078,Z2328,Z2328⟩,⟨Z3177,(R Z6833 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z531 15),(R Z4966 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u20 Z1414 20),(R (R Z5634 u42 42) u106 106),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2533 113),Z6310,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3324,Z7000,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5054 u76 76) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5763 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2744 113),(R Z6524 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3632,(R Z7349 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3886,(R Z7702 u94 94),(R u20 Z161 20)⟩,⟨(R u18 Z1094 18),(R (R Z5373 u100 100) u102 102),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120),Z5978,(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120)⟩,⟨(R Z3017 u106 106),Z6729,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4761 u42 42) u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1324,Z5528,Z1324,Z1324⟩,⟨Z2356,Z6123,Z2356,Z2356⟩,⟨Z3220,Z6861,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z634 15),(R Z4987 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1493,(R (R (R Z5690 u42 42) u106 106) u120 120),Z1493,Z1493⟩,⟨(R u113 Z2568 113),(R Z6408 u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3417,Z7070,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z786 79),(R Z5105 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1783,(R (R Z5787 u100 100) u120 120),Z1783,Z1783⟩,⟨Z2797,Z6557,Z2797,Z2797⟩,⟨Z3666,Z7432,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,Z7588,(R u65 Z24 65)⟩,⟨(R Z964 u84 84),(R Z5146 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u44 Z1833 44),(R Z5812 u102 102),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2881 u24 24),Z6599,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z238 65),Z4292,Z7763,(R u65 Z238 65)⟩,⟨(R u88 Z1211 88),(R (R Z5401 u42 42) u106 106),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u44 Z2191 44),Z6019,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3093,Z6778,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4886 u42 42) u106 106) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1382,(R (R Z5566 u42 42) u106 106),Z1382,Z1382⟩,⟨(R (R Z2399 u102 102) u106 106),Z6244,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3253 127),(R Z6935 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z702,(R (R Z5013 u76 76) u100 100),Z702,Z702⟩,⟨Z1516,(R (R Z5724 u96 96) u102 102),Z1516,Z1516⟩,⟨(R u113 Z2634 113),Z6459,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3525,Z7128,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,(R Z7635 u94 94),(R u1 Z44 1)⟩,⟨Z1023,(R (R Z5176 u42 42) u106 106),Z1023,Z1023⟩,⟨(R Z1919 u102 102),(R (R Z5843 u42 42) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2946 113),Z6663,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z284,Z4498,Z7849,Z284⟩,⟨Z1265,(R Z5460 u96 96),Z1265,Z1265⟩,⟨(R u44 Z2260 44),Z6050,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u63 Z3128 63),(R Z6818 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4941 u76 76) u96 96),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u20 Z1402 20),(R (R (R Z5601 u42 42) u96 96) u106 106),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u49 Z2510 49),Z6282,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3271 63),Z6981,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5037 u42 42) u76 76) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5751 u96 96) u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u120 120),(R Z6494 u94 94),(R (R (R Z2699 u84 84) u100 100) u120 120),(R (R (R Z2699 u84 84) u100 100) u120 120)⟩,⟨Z3596,Z7304,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3849,Z7682,(R u65 Z118 65)⟩,⟨Z1071,Z5339,Z1071,Z1071⟩,⟨(R Z2001 u40 40),(R Z5872 u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2992,Z6711,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z317 15),(R Z4606 u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1298,Z5505,Z1298,Z1298⟩,⟨Z2338,Z6089,Z2338,Z2338⟩,⟨Z3195,(R Z6838 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4972 u42 42) u76 76) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R (R Z5656 u42 42) u96 96) u106 106),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u113 Z2540 113),Z6316,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3352,Z7014,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z755 79),Z5076,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1733 u42 42),(R (R (R Z5770 u42 42) u100 100) u106 106),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2762,(R Z6531 u94 94),Z2762,Z2762⟩,⟨Z3639,Z7358,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4078 u76 76) u96 96),(R Z7711 u94 94),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 Z1105 88),(R (R Z5379 u100 100) u120 120),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2095,Z5984,Z2095,Z2095⟩,⟨(R u127 Z3045 127),Z6736,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4806 u42 42) u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1337 u94 94),(R (R Z5533 u96 96) u102 102),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2363,Z6131,Z2363,Z2363⟩,⟨(R Z3227 u94 94),Z6879,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4991 u76 76) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1497 u94 94),(R Z5705 u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2573 113),Z6412,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3452,Z7097,Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5115,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1789,(R Z5792 u102 102),Z1789,Z1789⟩,⟨(R (R Z2803 u102 102) u120 120),Z6562,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,⟨Z3680,Z7444,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3746,Z7594,(R u65 Z29 65)⟩,⟨Z969,(R (R (R Z5150 u42 42) u100 100) u106 106),Z969,Z969⟩,⟨Z1871,(R Z5816 u102 102),Z1871,Z1871⟩,⟨(R (R Z2885 u24 24) u40 40),Z6615,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z261,(R (R Z4342 u42 42) u106 106),Z7768,Z261⟩,⟨(R (R (R u88 Z1232 88) u96 96) u120 120),Z5411,(R (R (R u88 Z1232 88) u96 96) u120 120),(R (R (R u88 Z1232 88) u96 96) u120 120)⟩,⟨(R Z2236 u108 108),Z6024,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3108,Z6784,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z447 65),Z4903,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,(R (R Z5570 u42 42) u106 106),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6252 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),Z6943,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z710,(R (R Z5017 u76 76) u100 100),Z710,Z710⟩,⟨Z1520,(R (R (R Z5733 u42 42) u96 96) u106 106),Z1520,Z1520⟩,⟨Z2647,Z6464,Z2647,Z2647⟩,⟨Z3543,Z7135,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3816,(R Z7641 u94 94),(R u65 Z65 65)⟩,⟨(R Z1044 u17 17),(R Z5191 u120 120),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1929,(R (R Z5848 u42 42) u106 106),Z1929,Z1929⟩,⟨(R u113 Z2955 113),Z6672,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z294,(R (R Z4518 u96 96) u102 102),Z294,Z294⟩,⟨Z1285,(R (R (R Z5466 u42 42) u100 100) u106 106),Z1285,Z1285⟩,⟨(R u44 (R Z2264 u42 42) 44),(R Z6058 u94 94),(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨(R u127 Z3153 127),Z6823,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4950 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1406,(R Z5607 u96 96),Z1406,Z1406⟩,⟨(R u49 Z2518 49),Z6290,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3291 127),(R Z6989 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5041 u42 42) u76 76) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1629,(R (R Z5755 u100 100) u102 102),Z1629,Z1629⟩,⟨(R u49 Z2719 49),(R Z6500 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3613,(R Z7332 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,Z7686,(R u65 Z129 65)⟩,⟨Z1076,(R Z5352 u96 96),Z1076,Z1076⟩,⟨(R u104 Z2007 104),Z5958,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3004,Z6716,Z3004,Z3004⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4668 u42 42) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1304,(R Z5512 u102 102),Z1304,Z1304⟩,⟨Z2343,Z6094,Z2343,Z2343⟩,⟨Z3200,Z6845,Z3200,Z3200⟩⟩,⟨⟨Z579,(R Z4977 u76 76),Z579,Z579⟩,⟨Z1452,(R Z5662 u96 96),Z1452,Z1452⟩,⟨(R u49 Z2544 49),Z6338,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3378,Z7032,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5081 u42 42) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1737 u42 42),(R Z5774 u100 100),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2769,Z6538,Z2769,Z2769⟩,⟨Z3645,Z7367,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4096 u42 42) u76 76) u106 106),(R Z7729 u94 94),Z194⟩,⟨Z1129,(R (R (R Z5383 u42 42) u102 102) u106 106),Z1129,Z1129⟩,⟨(R Z2105 u42 42),Z5990,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3056 127),Z6744,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4849 u96 96) u100 100),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1341,(R Z5538 u96 96),Z1341,Z1341⟩,⟨(R Z2370 u42 42),Z6147,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3234 63),Z6889,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5000 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1504,(R (R (R (R Z5710 u42 42) u96 96) u100 100) u106 106),Z1504,Z1504⟩,⟨(R u49 Z2595 49),Z6420,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3467,Z7108,Z3467,Z3467⟩⟩,⟨⟨(R u20 (R u18 Z879 18) 20),(R Z5128 u100 100),(R u20 (R u18 Z879 18) 20),(R u20 (R u18 Z879 18) 20)⟩,⟨(R Z1812 u100 100),(R (R (R Z5798 u42 42) u102 102) u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2814 63),Z6568,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3697,Z7466,Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3706,Z7575,(R u1 Z9 1)⟩,⟨Z934,Z5137,Z934,Z934⟩,⟨(R u44 Z1820 44),(R Z5803 u102 102),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u127 Z2849 127),Z6587,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4150 u100 100),Z7739,(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),(R Z5389 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2122,Z5996,Z2122,Z2122⟩,⟨Z3068,Z6767,Z3068,Z3068⟩⟩,⟨⟨Z406,(R (R (R Z4861 u42 42) u100 100) u106 106),Z406,Z406⟩,⟨Z1369,(R (R (R Z5544 u42 42) u100 100) u106 106),Z1369,Z1369⟩,⟨Z2378,Z6160,Z2378,Z2378⟩,⟨(R u63 Z3244 63),Z6899,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z682,(R (R (R (R Z5005 u42 42) u76 76) u96 96) u106 106),Z682,Z682⟩,⟨Z1509,(R (R Z5717 u96 96) u102 102),Z1509,Z1509⟩,⟨(R u49 Z2610 49),Z6446,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3495,Z7116,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,Z7620,(R u1 Z37 1)⟩,⟨(R u20 Z979 20),(R Z5159 u102 102),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1894,(R (R Z5822 u42 42) u106 106),Z1894,Z1894⟩,⟨(R u49 Z2921 49),Z6622,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z270,(R Z4426 u96 96),Z7795,Z270⟩,⟨Z1248,(R Z5420 u96 96),Z1248,Z1248⟩,⟨(R u44 Z2247 44),Z6031,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3119,Z6808,Z3119,Z3119⟩⟩,⟨⟨Z459,(R (R (R Z4914 u42 42) u76 76) u106 106),Z459,Z459⟩,⟨Z1395,(R Z5585 u120 120),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6260,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),Z6970,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z5025 u76 76) u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1553,(R Z5742 u96 96),Z1553,Z1553⟩,⟨(R u20 Z2666 20),Z6484,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3566,Z7149,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,Z3829,Z7649,Z88⟩,⟨Z1052,Z5328,Z1052,Z1052⟩,⟨Z1934,(R Z5857 u120 120),Z1934,Z1934⟩,⟨Z2978,Z6700,Z2978,Z2978⟩⟩,⟨⟨(R Z299 u102 102),(R Z4546 u96 96),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1291,(R (R Z5478 u102 102) u120 120),Z1291,Z1291⟩,⟨Z2319,Z6068,Z2319,Z2319⟩,⟨(R u127 Z3165 127),(R Z6829 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z512,(R Z4962 u76 76),Z512,Z512⟩,⟨(R u20 Z1411 20),(R (R Z5622 u102 102) u120 120),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2529 113),(R Z6306 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,Z6997,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5051 u76 76) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5760 u100 100) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6519 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3618,Z7342,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3880,(R Z7694 u94 94),(R u20 Z158 20)⟩,⟨Z1085,(R Z5369 u96 96),Z1085,Z1085⟩,⟨(R u104 Z2065 104),Z5968,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z3014 u106 106),Z6723,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z344 79),Z4756,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1311,(R Z5522 u100 100),Z1311,Z1311⟩,⟨Z2350,Z6107,Z2350,Z2350⟩,⟨Z3214,Z6854,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4982 u76 76) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1490,(R Z5679 u102 102),Z1490,Z1490⟩,⟨(R u49 Z2549 49),Z6348,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,(R Z7057 u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z766 15),Z5102,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5783 u100 100) u120 120),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2778,Z6548,Z2778,Z2778⟩,⟨Z3661,Z7422,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3730,(R Z7584 u94 94),(R u65 Z20 65)⟩,⟨Z961,(R Z5143 u96 96),Z961,Z961⟩,⟨(R u44 Z1827 44),(R (R Z5808 u102 102) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2860,Z6592,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z232 65),(R Z4270 u96 96),Z7746,(R u65 Z232 65)⟩,⟨(R u88 Z1161 88),(R (R Z5398 u42 42) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2134 u106 106),Z6007,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3086,Z6775,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z415 1),(R Z4871 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1376,(R (R (R Z5552 u42 42) u102 102) u106 106),Z1376,Z1376⟩,⟨(R (R Z2396 u102 102) u106 106),Z6168,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3250 127),Z6922,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z691,(R (R Z5010 u76 76) u96 96),Z691,Z691⟩,⟨Z1513,(R (R Z5721 u96 96) u102 102),Z1513,Z1513⟩,⟨(R u113 Z2624 113),Z6454,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3517,(R Z7125 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3765,Z7631,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u20 (R u18 Z986 18) 20),(R (R Z5173 u42 42) u106 106),(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨Z1912,(R (R (R Z5840 u42 42) u106 106) u120 120),Z1912,Z1912⟩,⟨(R u49 Z2932 49),Z6628,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z275,(R Z4478 u102 102),Z7816,Z275⟩,⟨(R Z1260 u17 17),(R (R Z5447 u42 42) u106 106),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u44 Z2251 44),Z6040,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R Z3123 u108 108),Z6814,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4920 u76 76),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u20 Z1399 20),Z5597,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u104 Z2495 104),Z6272,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3268 63),Z6978,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5029 u42 42) u76 76) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5748 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u120 120),Z6490,(R (R (R Z2696 u84 84) u100 100) u120 120),(R (R (R Z2696 u84 84) u100 100) u120 120)⟩,⟨Z3589,Z7171,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,Z7663,(R u65 Z115 65)⟩,⟨Z1059,(R (R Z5333 u42 42) u106 106),Z1059,Z1059⟩,⟨Z1944,Z5865,Z1944,Z1944⟩,⟨(R Z2989 u42 42),Z6707,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4564 u42 42) u100 100) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1295,(R (R (R Z5491 u42 42) u106 106) u120 120),Z1295,Z1295⟩,⟨Z2329,Z6079,Z2329,Z2329⟩,⟨Z3182,(R Z6835 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4968 u76 76) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1424,(R (R (R Z5635 u42 42) u106 106) u120 120),Z1424,Z1424⟩,⟨(R u113 Z2534 113),Z6311,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,Z7006,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5055 u76 76) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5764 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2745 113),(R Z6526 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3633,(R Z7350 u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z163,Z4002,(R Z7708 u94 94),Z163⟩,⟨(R u18 Z1095 18),(R Z5374 u100 100),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),Z5979,(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨Z3018,Z6730,Z3018,Z3018⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4789 u100 100),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1330,(R Z5529 u120 120),Z1330,Z1330⟩,⟨Z2357,(R Z6126 u94 94),Z2357,Z2357⟩,⟨Z3224,Z6871,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4988 u76 76) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1494 u94 94),(R (R Z5692 u42 42) u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2569 113),Z6409,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3418,Z7081,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5108 u42 42) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1786,(R Z5788 u100 100),Z1786,Z1786⟩,⟨(R (R Z2800 u102 102) u120 120),Z6558,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3668,(R Z7440 u94 94),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,Z7589,(R u65 Z25 65)⟩,⟨(R Z965 u84 84),(R Z5147 u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1834,(R Z5813 u102 102),Z1834,Z1834⟩,⟨(R (R Z2882 u24 24) u40 40),Z6607,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z239 65),Z4296,Z7764,(R u65 Z239 65)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R Z5402 u42 42) u106 106),(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨(R u44 Z2198 44),Z6020,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3099,Z6781,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4887 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,(R (R Z5567 u42 42) u106 106),Z1383,Z1383⟩,⟨(R (R Z2400 u102 102) u106 106),Z6246,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3254 127),Z6936,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z704,(R (R (R (R Z5014 u42 42) u76 76) u100 100) u106 106),Z704,Z704⟩,⟨Z1517,(R (R (R Z5725 u42 42) u96 96) u106 106),Z1517,Z1517⟩,⟨(R u113 Z2635 113),Z6460,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3528,Z7129,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3810,(R Z7637 u94 94),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1025,(R (R Z5177 u42 42) u106 106),Z1025,Z1025⟩,⟨(R Z1920 u102 102),(R (R (R Z5844 u42 42) u106 106) u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2947 113),Z6664,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z285,(R Z4502 u120 120),Z7852,Z285⟩,⟨Z1273,(R Z5462 u96 96),Z1273,Z1273⟩,⟨(R u44 Z2261 44),Z6051,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3140 63),Z6819,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z491,(R (R Z4942 u76 76) u100 100),Z491,Z491⟩,⟨(R u20 Z1403 20),(R Z5604 u96 96),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2511 49),Z6283,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3272 63),(R Z6982 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5038 u42 42) u76 76) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1618,(R Z5752 u96 96),Z1618,Z1618⟩,⟨Z2700,(R Z6495 u94 94),Z2700,Z2700⟩,⟨Z3598,(R Z7321 u94 94),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,Z7683,(R u65 Z126 65)⟩,⟨Z1072,(R Z5341 u96 96),Z1072,Z1072⟩,⟨(R Z2002 u40 40),Z5891,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2995,Z6712,Z2995,Z2995⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4610 u102 102) u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u18 Z1299 18),Z5509,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2339,Z6090,Z2339,Z2339⟩,⟨Z3196,Z6839,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z557 79),(R Z4973 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5659 u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2541,Z6319,Z2541,Z2541⟩,⟨Z3353,Z7015,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z757 79),(R Z5077 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1734 u42 42),(R (R (R (R Z5771 u42 42) u100 100) u106 106) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2764,(R Z6532 u94 94),Z2764,Z2764⟩,⟨Z3641,Z7359,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4086 u76 76) u102 102),(R Z7720 u94 94),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u88 Z1106 88),(R Z5380 u100 100),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2096,(R Z5985 u94 94),Z2096,Z2096⟩,⟨(R u127 Z3049 127),(R Z6737 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4815 u96 96),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1338 u82 82),(R Z5534 u96 96),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2364,Z6135,Z2364,Z2364⟩,⟨(R Z3228 u94 94),Z6881,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4992 u76 76) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1501,(R Z5706 u120 120),Z1501,Z1501⟩,⟨(R u113 Z2575 113),Z6415,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3456,Z7104,Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5116 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1791,(R (R Z5793 u102 102) u120 120),Z1791,Z1791⟩,⟨(R Z2804 u102 102),Z6563,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3682,Z7450,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3749,Z7596,(R u65 Z31 65)⟩,⟨(R u20 (R u18 Z972 18) 20),(R Z5153 u100 100),(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨Z1873,(R (R Z5817 u42 42) u106 106),Z1873,Z1873⟩,⟨Z2912,Z6616,Z2912,Z2912⟩⟩,⟨⟨Z262,Z4374,Z7784,Z262⟩,⟨(R (R (R u88 (R Z1233 u84 84) 88) u96 96) u120 120),(R Z5412 u120 120),(R (R (R u88 (R Z1233 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1233 u84 84) 88) u96 96) u120 120)⟩,⟨(R Z2237 u108 108),Z6026,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3110,Z6790,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z449 65),(R Z4906 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,(R (R Z5571 u42 42) u106 106),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6254,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3258 127),Z6944,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z712,(R (R (R Z5018 u76 76) u100 100) u120 120),Z712,Z712⟩,⟨Z1521,(R (R (R Z5734 u42 42) u96 96) u106 106),Z1521,Z1521⟩,⟨(R u20 Z2654 20),Z6472,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3553,Z7136,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3817,(R Z7642 u94 94),(R u65 Z66 65)⟩,⟨(R Z1045 u17 17),Z5192,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z1930,(R (R Z5849 u42 42) u106 106),Z1930,Z1930⟩,⟨(R u113 Z2956 113),Z6691,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4527 u42 42) u96 96) u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1286,(R Z5469 u100 100),Z1286,Z1286⟩,⟨(R u44 (R Z2265 u42 42) 44),(R Z6059 u94 94),(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨(R u127 Z3154 127),Z6825,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4951 u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1407,(R (R Z5608 u100 100) u102 102),Z1407,Z1407⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6291,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3293 127),(R Z6990 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5043 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1630 u24 24),(R (R Z5756 u100 100) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2727 113),(R Z6502 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3614,Z7333,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,Z7687,(R u65 Z130 65)⟩,⟨(R u18 Z1081 18),(R (R Z5356 u42 42) u106 106),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u104 Z2009 104),Z5959,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3006,Z6719,Z3006,Z3006⟩⟩,⟨⟨(R u79 Z335 79),(R Z4733 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u18 Z1305 18),(R (R Z5514 u42 42) u106 106),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2344,Z6095,Z2344,Z2344⟩,⟨Z3201,Z6846,Z3201,Z3201⟩⟩,⟨⟨(R u44 Z580 44),(R Z4978 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1454,(R (R (R Z5665 u42 42) u100 100) u106 106),Z1454,Z1454⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6339,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3380,Z7034,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z762 15),Z5084,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5775 u100 100),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨Z2773,Z6539,Z2773,Z2773⟩,⟨Z3647,Z7392,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4106 u76 76),(R Z7730 u94 94),(R u1 Z200 1)⟩,⟨Z1141,(R Z5385 u102 102),Z1141,Z1141⟩,⟨(R Z2107 u42 42),Z5991,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3057 127),Z6745,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4850 u96 96) u102 102),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1343,(R (R Z5539 u96 96) u120 120),Z1343,Z1343⟩,⟨(R Z2371 u42 42),Z6148,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3235 63),(R Z6890 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5001 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1505,(R (R Z5713 u96 96) u100 100),Z1505,Z1505⟩,⟨(R u49 Z2596 49),Z6438,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3488,Z7109,Z3488,Z3488⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R (R Z5131 u42 42) u106 106),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R Z1813 u100 100),(R (R (R (R Z5799 u42 42) u102 102) u106 106) u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2815 63),Z6571,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3699,Z7484,Z3699,Z3699⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31485 ok31485)
