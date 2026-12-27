import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s23897 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212852920344) (lf 57349) (lf 57349)) (node (lf 10773096719422698307588) (lf 1080949679992700956) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 50033483997203) (lf 111060070252556) (lf 50033483997203) (lf 50033483997203)) (lf 1056885)) (node (node (lf 9740061028098951421958) (lf 113262784528428) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 59927477723179) (lf 927847081589604396) (lf 59927477723179) (lf 59927477723179)) (node (lf 712729) (lf 891794097059708948) (lf 712729) (lf 712729)) (lf 1056833)) (node (node (lf 9731956873) (lf 963849490866044944) (lf 9731956873) (lf 9731956873)) (node (lf 3825655833) (lf 1135039055815114828) (lf 3825655833) (lf 3825655833)) (node (lf 1876163) (lf 11408998442) (lf 1876163) (lf 1876163)) (lf 3457325)) (node (node (lf 33537050976269) (lf 105558217064472) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940565910645915652) (lf 7453223270889304653832) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 110016824881924623630630956) (lf 891810589734125618) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3473755))) (node (node (node (lf 1597575) (lf 105557613084696) (lf 1597575) (lf 1597575)) (node (lf 100616656707719) (lf 864783491727196200) (lf 100616656707719) (lf 100616656707719)) (node (lf 8929206034056095482002) (lf 7453367388276404027404) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16846315739)) (node (node (lf 13624254603) (lf 100066497658934) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971431) (lf 117654187327532) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956933029675162) (lf 11006345252) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326211)) (node (node (lf 14161240211) (lf 783712100156669976) (lf 14161240211) (lf 14161240211)) (node (lf 138001260109995) (lf 12818939916) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258181) (lf 1062942977796407338) (lf 7047258181) (lf 7047258181)) (lf 3359035)) (node (node (lf 720662262378037388) (lf 963886874261880856) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630405) (lf 120955406614536) (lf 1630405) (lf 1630405)) (node (lf 7449731119) (lf 1062950674377801784) (lf 7449731119) (lf 7449731119)) (lf 3211625))) (node (node (node (lf 4630814725) (lf 878294296783290396) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999397) (lf 7822284270745919422504) (lf 57728185999397) (lf 57728185999397)) (node (lf 7852433429) (lf 1062926485658894348) (lf 7852433429) (lf 7852433429)) (lf 139105067180253)) (node (node (lf 86321394720901) (lf 963877535526600768) (lf 86321394720901) (lf 86321394720901)) (node (lf 16308986035) (lf 9298023806540972556346) (lf 16308986035) (lf 16308986035)) (node (lf 53332555767837) (lf 1062939679261163556) (lf 53332555767837) (lf 53332555767837)) (lf 3522835)) (node (node (lf 14295408773) (lf 963862685005709336) (lf 14295408773) (lf 14295408773)) (node (lf 11658900736126696767532) (lf 950367) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 7047274535) (lf 13288128572) (lf 7047274535) (lf 7047274535)) (lf 3260741)) (node (node (lf 1269911) (lf 7084306414808068325404) (lf 1269911) (lf 1269911)) (node (lf 51132458688581) (lf 882780301540491272) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200723048) (lf 8117459212916736180292) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3277173))) (node (node (node (lf 9597689991) (lf 819747502097350696) (lf 9597689991) (lf 9597689991)) (node (lf 90068884532267570048622626) (lf 1080956277062631464) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 5839151175) (lf 108861583835156) (lf 5839151175) (lf 5839151175)) (lf 2105535)) (node (node (lf 9731956871) (lf 1135020368882270286) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957927) (lf 963875879816708160) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 93469628776486) (lf 794719) (lf 794719)) (lf 3260709)) (node (node (lf 1269787) (lf 864786790262095896) (lf 1269787) (lf 1269787)) (node (lf 140750441922744) (lf 8117197971152999383048) (lf 140750441922744) (lf 140750441922744)) (node (lf 16846266603) (lf 129755660517446) (lf 16846266603) (lf 16846266603)) (lf 3490125)) (node (node (lf 4362346513) (lf 837755297698627612) (lf 4362346513) (lf 4362346513)) (node (lf 12322848423038629232654) (lf 738667308729532428) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16846315699) (lf 8707854105766852788298) (lf 16846315699) (lf 16846315699)) (lf 89619861536784)))) (node (node (node (node (lf 548869) (lf 107213658325016) (lf 548869) (lf 548869)) (node (lf 10773348923200854310916) (lf 954848889352650780) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 102157552558725185994768402) (lf 129751768203276) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 860217)) (node (node (lf 11342520455) (lf 10939531308) (lf 11342520455) (lf 11342520455)) (node (lf 59926403915789) (lf 1135012667535654956) (lf 59926403915789) (lf 59926403915789)) (node (lf 794649) (lf 8707854076080038838292) (lf 794649) (lf 794649)) (lf 17249050865)) (node (node (lf 720655664502898824) (lf 864770297587662864) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3825541145) (lf 981901273442500692) (lf 3825541145) (lf 3825541145)) (node (lf 1892547) (lf 11409358890) (lf 1892547) (lf 1892547)) (lf 3522863)) (node (node (lf 85835946946058649289785356) (lf 981890277923356696) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1026937276495052932) (lf 91268592222216) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 139104396091621) (lf 909828284765143096) (lf 139104396091621) (lf 139104396091621)) (lf 3375457))) (node (node (node (lf 1597587) (lf 113262784528408) (lf 1597587) (lf 1597587)) (node (lf 8486322024707362447522) (lf 981877083783659560) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7852433491) (lf 891789699013197836) (lf 7852433491) (lf 7852433491)) (lf 16846119099)) (node (node (lf 13624369291) (lf 1135014320695902262) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176664260750) (lf 954858784957300782) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53332555817045) (lf 115459727441956) (lf 53332555817045) (lf 53332555817045)) (lf 3178761)) (node (node (lf 10182728842672787832836) (lf 954848888546885656) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1126004372998013082) (lf 105014367158308) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7315693605) (lf 120958225186866) (lf 7315693605) (lf 7315693605)) (lf 3277117)) (node (node (lf 990879889489035404) (lf 1135023662652096536) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1663051) (lf 7305712368694143107080) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 107759119401020) (lf 16175194287) (lf 16175194287)) (lf 3244397))) (node (node (node (lf 13221568645) (lf 837759151358033948) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335525) (lf 981877083783921704) (lf 101716168335525) (lf 101716168335525)) (node (lf 64327135043605) (lf 7453223277486374420500) (lf 64327135043605) (lf 64327135043605)) (lf 140754468946140)) (node (node (lf 85771571798154) (lf 1080969474624847936) (lf 85771571798154) (lf 85771571798154)) (node (lf 12013838485) (lf 954865382027067450) (lf 12013838485) (lf 12013838485)) (node (lf 68725718556749) (lf 882795694703280164) (lf 68725718556749) (lf 68725718556749)) (lf 3293461)) (node (node (lf 5838675991) (lf 95660598984728) (lf 5838675991) (lf 5838675991)) (node (lf 516151) (lf 108858631249990) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 852028) (lf 16040911015) (lf 16040911015)) (lf 3211591)) (node (node (lf 1237135) (lf 756690505747988508) (lf 1237135) (lf 1237135)) (node (lf 51132458688525) (lf 8707773004689676255240) (lf 51132458688525) (lf 51132458688525)) (node (lf 140753663541484) (lf 8117513256112264724548) (lf 140753663541484) (lf 140753663541484)) (lf 3449251))) (node (node (node (lf 13355835527) (lf 92365419511843) (lf 13355835527) (lf 13355835527)) (node (lf 102816082649227) (lf 927837185984806956) (lf 102816082649227) (lf 102816082649227)) (node (lf 135804116164759) (lf 9932963860) (lf 135804116164759) (lf 135804116164759)) (lf 2023663)) (node (node (lf 13892706443) (lf 119859854442586) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669479) (lf 113256140750924) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827035) (lf 101166210285606) (lf 1827035) (lf 1827035)) (lf 3211559)) (node (node (lf 6107389979) (lf 963865983540641816) (lf 6107389979) (lf 6107389979)) (node (lf 1597507) (lf 81372987424776) (lf 1597507) (lf 1597507)) (node (lf 16040943787) (lf 129755928952906) (lf 16040943787) (lf 16040943787)) (lf 3457359)) (node (node (lf 12953329821) (lf 9297996768450533867548) (lf 12953329821) (lf 12953329821)) (node (lf 16040714443) (lf 738667311682322444) (lf 16040714443) (lf 16040714443)) (node (lf 13724936101522781798484) (lf 129750157590632) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 89619861700624)))) (node (node (node (node (lf 1106053) (lf 95668450738200) (lf 1106053) (lf 1106053)) (node (lf 1026913085091496068) (lf 981870487116922908) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 133605092925651) (lf 7453313345080875483148) (lf 133605092925651) (lf 133605092925651)) (lf 8389615707)) (node (node (lf 11342585993) (lf 138549404860460) (lf 11342585993) (lf 11342585993)) (node (lf 11068532865973856010252) (lf 131948912148524) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 104576584825608357357961242) (lf 747687702123823140) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162371)) (node (node (lf 82814444134824463330082835) (lf 7084369458605781860368) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12953526441) (lf 9298239993616737894484) (lf 12953526441) (lf 12953526441)) (node (lf 1925283) (lf 990885382684377130) (lf 1925283) (lf 1925283)) (lf 3309875)) (node (node (lf 85837127663781805736230924) (lf 113254932774936) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12027736546106338197510) (lf 7231889363602151653384) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 138554573168874) (lf 7748515317645549535288) (lf 138554573168874) (lf 138554573168874)) (lf 3490145))) (node (node (node (lf 1409359877) (lf 119859854393368) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 7822203205952626606120) (lf 1384489) (lf 1384489)) (node (lf 64327135158341) (lf 8707773006888699510796) (lf 64327135158341) (lf 64327135158341)) (lf 68727329366109)) (node (node (lf 15944059559947) (lf 981886984287633466) (lf 15944059559947) (lf 15944059559947)) (node (lf 63225878437907) (lf 864791190456238134) (lf 63225878437907) (lf 63225878437907)) (node (lf 51133398294605) (lf 11006804004) (lf 51133398294605) (lf 51133398294605)) (lf 3326217)) (node (node (lf 10182981046450943836164) (lf 1080949679992307736) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723839311931) (lf 12819251250) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906676933) (lf 12348522552) (lf 15906676933) (lf 15906676933)) (lf 3440961)) (node (node (lf 221199) (lf 1135024762163740696) (lf 221199) (lf 221199)) (node (lf 99740291179273090748661770) (lf 828737105206640648) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911023) (lf 108858631045180) (lf 16040911023) (lf 16040911023)) (lf 3408241))) (node (node (node (lf 11074183301) (lf 927848736091652124) (lf 11074183301) (lf 11074183301)) (node (lf 828755251310133384) (lf 7822347321140702724136) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 121510330671253) (lf 7231871355800711905300) (lf 121510330671253) (lf 121510330671253)) (lf 1056879)) (node (node (lf 1140973579) (lf 113262784528460) (lf 1140973579) (lf 1140973579)) (node (lf 101167016476820) (lf 981890277923455040) (lf 101167016476820) (lf 101167016476820)) (node (lf 139103053766869) (lf 8707773020082839044132) (lf 139103053766869) (lf 139103053766869)) (lf 3490077)) (node (node (lf 14429642899) (lf 5100634136) (lf 14429642899) (lf 14429642899)) (node (lf 1564855) (lf 6272523563778688778248) (lf 1564855) (lf 1564855)) (node (lf 1108016365720617126) (lf 111063828348996) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3162443)) (node (node (lf 1318945) (lf 927827290380140572) (lf 1318945) (lf 1318945)) (node (lf 59928551661581) (lf 1062924286098735112) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679251) (lf 990899677946413124) (lf 7852679251) (lf 7852679251)) (lf 3416479))) (node (node (node (lf 7305658333200028598407) (lf 1134999476013858856) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 837765199679471754) (lf 100062001020972) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1108007568553951382) (lf 828743702276407316) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9445859000902036996286)) (node (node (lf 7600842263877932630150) (lf 138549404860512) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925142) (lf 1080980466318344268) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876647) (lf 11140923430) (lf 876647) (lf 876647)) (lf 3162411)) (node (node (lf 14698127515) (lf 100060658843672) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 8117233999950018412552) (lf 680003) (lf 680003)) (node (lf 9224444023324234301610) (lf 14093811794) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195219)) (node (node (lf 319523) (lf 7896071240443822080028) (lf 319523) (lf 319523)) (node (lf 8781650092016033906830) (lf 91268860657676) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7986667575) (lf 878307490117713936)))) (node (node (node (node (lf 1597573) (lf 102265520603160) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 9298239962830412316700) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8929206034056162730178) (lf 882782497342455820) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16980599027)) (node (node (lf 5033517067) (lf 107214061436974) (lf 5033517067) (lf 5033517067)) (node (lf 11142328850567594852390) (lf 963886874261880876) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 121510733439131) (lf 8117333094534983532580) (lf 121510733439131) (lf 121510733439131)) (lf 3260675)) (node (node (lf 14161191059) (lf 963849491537641488) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 1135039055815114848) (lf 32439015923739) (lf 32439015923739)) (node (lf 8929278100447367282850) (lf 891806192492920874) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424567)) (node (node (lf 88521223348365) (lf 6443073560) (lf 88521223348365) (lf 88521223348365)) (node (lf 13893165191) (lf 97865662087176) (lf 13893165191) (lf 13893165191)) (node (lf 7584211051) (lf 945857083797553208) (lf 7584211051) (lf 7584211051)) (lf 3260771))) (node (node (node (lf 2483134469) (lf 131954482479128) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174537) (lf 7822257249148155150376) (lf 31338833174537) (lf 31338833174537)) (node (lf 7852499029) (lf 990868890815528972) (lf 7852499029) (lf 7852499029)) (lf 114852675792889672658419804)) (node (node (lf 42334217707533) (lf 105564055633984) (lf 42334217707533) (lf 42334217707533)) (node (lf 12550856883) (lf 7600923351756606799930) (lf 12550856883) (lf 12550856883)) (node (lf 51133398229021) (lf 882795691481989156) (lf 51133398229021) (lf 51133398229021)) (lf 3440913)) (node (node (lf 14295408787) (lf 837761893560287256) (lf 14295408787) (lf 14295408787)) (node (lf 35738221912093) (lf 1564776) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892455) (lf 12348883000) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 1319063) (lf 138546787385368) (lf 1319063) (lf 1319063)) (node (lf 1053962173398212802) (lf 7453367386077380771848) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577380161132323242088) (lf 1062970465587003452) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3506545))) (node (node (node (lf 1105927) (lf 1080971123422527516) (lf 1105927) (lf 1105927)) (node (lf 101166412497032) (lf 8855392010868080934952) (lf 101166412497032) (lf 101166412497032)) (node (lf 117112082825364) (lf 8707628896098669903892) (lf 117112082825364) (lf 117112082825364)) (lf 2105595)) (node (node (lf 5301723147) (lf 131954482479180) (lf 5301723147) (lf 5301723147)) (node (lf 93696104730989123407855654) (lf 927847082797678656) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138553297944788) (lf 8707854084876131860516) (lf 138553297944788) (lf 138553297944788)) (lf 3522847)) (node (node (lf 963870385950048390) (lf 119852807585816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 96718788228421268288241696) (lf 7231754255613330292744) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742795) (lf 129755526299716) (lf 7315742795) (lf 7315742795)) (lf 3342667)) (node (node (lf 6509830173) (lf 1134992876326191132) (lf 6509830173) (lf 6509830173)) (node (lf 12249124504285601103884) (lf 8117234002149041668108) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 111830139851395719213236274) (lf 990900776652734534) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3383707))) (node (node (node (lf 22541666230281) (lf 107215269134380) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538124898341) (lf 954865381221548076) (lf 33538124898341) (lf 33538124898341)) (node (lf 712789) (lf 7453367392674450538516) (lf 712789) (lf 712789)) (lf 8658067553)) (node (node (lf 1224996691971784716) (lf 819734300642705424) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35737953558569) (lf 119853210615884) (lf 35737953558569) (lf 35737953558569)) (node (lf 106994141370981130044981282) (lf 891803990382575654) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309867)) (node (node (lf 14698111115) (lf 102259682131992) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 6272631650169745866760) (lf 1728707) (lf 1728707)) (node (lf 68727060930605) (lf 15838576744) (lf 68727060930605) (lf 68727060930605)) (lf 3424599)) (node (node (lf 1368227) (lf 9298023790048298139676) (lf 1368227) (lf 1368227)) (node (lf 1974417) (lf 101164465455116) (lf 1974417) (lf 1974417)) (lf 16577781943) (lf 1134996725959720976))))) (node (node (node (node (node (lf 90117) (lf 92361661374488) (lf 90117) (lf 90117)) (node (lf 10773348923201055662114) (lf 1134992876326453276) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 63227623530515) (lf 115458116829196) (lf 63227623530515) (lf 63227623530515)) (lf 958569)) (node (node (lf 9740061028098951421956) (lf 117658683621420) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 59926403964941) (lf 954868679756480556) (lf 59926403964941) (lf 59926403964941)) (node (lf 794709) (lf 8117513229723985657876) (lf 794709) (lf 794709)) (lf 8657969249)) (node (node (lf 9731940489) (lf 79171279847440) (lf 9731940489) (lf 9731940489)) (node (lf 35737953443865) (lf 954876377143345230) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876131) (lf 107763548586026) (lf 1876131) (lf 1876131)) (lf 3359023)) (node (node (lf 51129237020685) (lf 927847081589604376) (lf 51129237020685) (lf 51129237020685)) (node (lf 97926681115943859833552900) (lf 738665112659066888) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 110016382146554406048989228) (lf 945853785262669874) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3490139))) (node (node (node (lf 1204363) (lf 107215269134360) (lf 1204363) (lf 1204363)) (node (lf 127005875314855) (lf 92364077367336) (lf 127005875314855) (lf 127005875314855)) (node (lf 1744981) (lf 8117450174931155845132) (lf 1744981) (lf 1744981)) (lf 16846315707)) (node (node (lf 11476787339) (lf 107214598307894) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 131948912312364) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029609626) (lf 107763145932836) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3350935)) (node (node (lf 14161436819) (lf 837755296490422296) (lf 14161436819) (lf 14161436819)) (node (lf 855786745484361882) (lf 12819005460) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7047258149) (lf 93466273841194) (lf 7047258149) (lf 7047258149)) (lf 3391803)) (node (node (lf 990879889489084564) (lf 981901273039798296) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630345) (lf 9127657480) (lf 1630345) (lf 1630345)) (node (lf 16175194347) (lf 101162855235640) (lf 16175194347) (lf 16175194347)) (lf 3309929))) (node (node (node (lf 9463472261) (lf 89620667007004) (lf 9463472261) (lf 9463472261)) (node (lf 57727112224777) (lf 864783493874843688) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327672045637) (lf 6272631656766815633428) (lf 64327672045637) (lf 64327672045637)) (lf 141304224653533)) (node (node (lf 702640716170477700) (lf 981891934036115520) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8929061901273685835922) (lf 102261024456762) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057741) (lf 7453367401470543560740) (lf 68725987057741) (lf 68725987057741)) (lf 3178773)) (node (node (lf 954848892909928580) (lf 92365419511832) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11658900734477227884572) (lf 1826932) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7449927751) (lf 13556596796) (lf 7449927751) (lf 7449927751)) (lf 3293509)) (node (node (lf 1269903) (lf 756690504405811228) (lf 1269903) (lf 1269903)) (node (lf 59928551710789) (lf 891787500795248648) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657395039200706664) (lf 891820486144081988) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3309941))) (node (node (node (lf 10134560903) (lf 878301994170105896) (lf 10134560903) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 1134999473396383784) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 103367511432038389123694614) (lf 111060607123476) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2056439)) (node (node (lf 11745239183) (lf 116561319559252) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957911) (lf 1080969471202164800) (lf 101717107957911) (lf 101717107957911)) (node (lf 778331) (lf 765703200144965670) (lf 778331) (lf 778331)) (lf 3309861)) (node (node (lf 3959660571) (lf 95662612267032) (lf 3959660571) (lf 3959660571)) (node (lf 1153027620231119008) (lf 630578721601978376) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906726091) (lf 13288505414) (lf 15906726091) (lf 15906726091)) (lf 3539277)) (node (node (lf 6509830161) (lf 7600896313666168111132) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339945998) (lf 7231862344203410636812) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16309182643) (lf 990907373722501202) (lf 16309182643) (lf 16309182643)) (lf 107212047581200)))) (node (node (node (node (lf 155655) (lf 2953076760) (lf 155655) (lf 155655)) (node (lf 11342749829) (lf 8855392004271011168284) (lf 11342749829) (lf 11342749829)) (node (lf 102158438002440724053245970) (lf 9396191244) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2056315)) (node (node (lf 92918464454789) (lf 13087014956) (lf 92918464454789) (lf 92918464454789)) (node (lf 59927477723149) (lf 113254932774956) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794139) (lf 1062930883168501780) (lf 1794139) (lf 1794139)) (lf 17249050817)) (node (node (lf 3422724115) (lf 79169937834000) (lf 3422724115) (lf 3422724115)) (node (lf 12953526455) (lf 9298140914424935563348) (lf 12953526455) (lf 12953526455)) (node (lf 1892515) (lf 129753781469226) (lf 1892515) (lf 1892515)) (lf 3162419)) (node (node (lf 85837127537679366701088780) (lf 105559559241752) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630279) (lf 747672308961034248) (lf 1630279) (lf 1630279)) (node (lf 1135039063399416036) (lf 101162049568824) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3408225))) (node (node (node (lf 7158066364012550996100) (lf 116561319460888) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 92365419544616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5704933397) (lf 7748542315054057996300) (lf 5704933397) (lf 5704933397)) (lf 9298289549712696230074)) (node (node (lf 13624500363) (lf 864793393975787578) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664227982) (lf 963865984212058158) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332555817037) (lf 120957285662756) (lf 53332555817037) (lf 53332555817037)) (lf 3211529)) (node (node (lf 83418980732527781374738436) (lf 963856087935844376) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227823600260169882) (lf 1062972118612672548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564549) (lf 11946229810) (lf 7852564549) (lf 7852564549)) (lf 3350935)) (node (node (lf 270363) (lf 981902372551442456) (lf 270363) (lf 270363)) (node (lf 50033081294923) (lf 7748434226463977652232) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943823) (lf 1062957271447273532) (lf 16040943823) (lf 16040943823)) (lf 3342701))) (node (node (node (lf 10000375941) (lf 864780749122306076) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 92365419806760) (lf 92919941079177) (lf 92919941079177)) (node (lf 121510330785989) (lf 738671709728833556) (lf 121510330785989) (lf 121510330785989)) (lf 139105000063196)) (node (node (lf 85771370446980) (lf 1080971125838446656) (lf 85771370446980) (lf 85771370446980)) (node (lf 12416491669) (lf 1080966172667281466) (lf 12416491669) (lf 12416491669)) (node (lf 51132995575837) (lf 891802893152731172) (lf 51132995575837) (lf 51132995575837)) (lf 3326229)) (node (node (lf 3691175955) (lf 100059182366744) (lf 3691175955) (lf 3691175955)) (node (lf 516143) (lf 5460866824533992112136) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 15838576700) (lf 16577781959) (lf 16577781959)) (lf 3260743)) (node (node (lf 1564815) (lf 9297915703657241051164) (lf 1564815) (lf 1564815)) (node (lf 59928551710733) (lf 909801899304763400) (lf 59928551710733) (lf 59928551710733)) (node (lf 1990771) (lf 945863681672626244) (lf 1990771) (lf 1990771)) (lf 3187075))) (node (node (node (lf 11208417415) (lf 92365419733032) (lf 11208417415) (lf 11208417415)) (node (lf 129205167055019) (lf 95663954444332) (lf 129205167055019) (lf 129205167055019)) (node (lf 135804116066455) (lf 129752305074196) (lf 135804116066455) (lf 135804116066455)) (lf 2023615)) (node (node (lf 11745222791) (lf 1135026963804553306) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669463) (lf 1135020364117164108) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827031) (lf 11140562982) (lf 1827031) (lf 1827031)) (lf 3309863)) (node (node (lf 10537361555) (lf 95663954444312) (lf 10537361555) (lf 10537361555)) (node (lf 565315) (lf 666607515668217864) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 13556940874) (lf 16846250187) (lf 16846250187)) (lf 3490127)) (node (node (lf 12953329809) (lf 864776895462899740) (lf 12953329809) (lf 12953329809)) (node (lf 13893197967) (lf 8707601870102859120652) (lf 13893197967) (lf 13893197967)) (lf 2023543) (lf 819744752043212816)))) (node (node (node (node (lf 1138821) (lf 107214061027352) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 9298140883638609985564) (lf 1368103) (lf 1368103)) (node (lf 118211795902611) (lf 828739304229896204) (lf 118211795902611) (lf 118211795902611)) (lf 8389615675)) (node (node (lf 756683911430455428) (lf 138551552344108) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1433647) (lf 138546787221548) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357895706) (lf 8707610890496253411364) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3187075)) (node (node (lf 10134659219) (lf 837748701971038224) (lf 10134659219) (lf 10134659219)) (node (lf 105565532897448) (lf 1080981565830070358) (lf 105565532897448) (lf 105565532897448)) (node (lf 1990851) (lf 93465468174378) (lf 1990851) (lf 1990851)) (lf 3326259)) (node (node (lf 86322065875085) (lf 116553870311448) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504384708614) (lf 8117333079141820743688) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 138554371817700) (lf 8707746009480191049784) (lf 138554371817700) (lf 138554371817700)) (lf 3514795))) (node (node (node (lf 2483101701) (lf 10939531288) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174565) (lf 7084369471799921393704) (lf 31338833174565) (lf 31338833174565)) (node (lf 46734814781461) (lf 945832894541742092) (lf 46734814781461) (lf 46734814781461)) (lf 68727329366077)) (node (node (lf 42332338626571) (lf 102265520914490) (lf 42332338626571) (lf 42332338626571)) (node (lf 11289668611578869858322) (lf 1080963973644025910) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 68725718605909) (lf 801730900605157412) (lf 68725718605909) (lf 68725718605909)) (lf 3293453)) (node (node (lf 10182981046451145187332) (lf 1134992876326060056) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 33539064438813) (lf 1564732) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906676901) (lf 107764488110136) (lf 15906676901) (lf 15906676901)) (lf 3473729)) (node (node (lf 188431) (lf 1080983764853276696) (lf 188431) (lf 188431)) (node (lf 99740291233316286277107722) (lf 882780298319200264) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040714415) (lf 111057654333500) (lf 16040714415) (lf 16040714415)) (lf 3441009))) (node (node (node (lf 13221666949) (lf 89620667432988) (lf 13221666949) (lf 13221666949)) (node (lf 101166412513444) (lf 7896161319033439420456) (lf 101166412513444) (lf 101166412513444)) (node (lf 120960574963908) (lf 747678908983590932) (lf 120960574963908) (lf 120960574963908)) (lf 1007727)) (node (node (lf 1140973575) (lf 116561319460940) (lf 1140973575) (lf 1140973575)) (node (lf 11946721428) (lf 105559559340096) (lf 11946721428) (lf 11946721428)) (node (lf 121510733455517) (lf 945846088681275428) (lf 121510733455517) (lf 121510733455517)) (lf 3359007)) (node (node (lf 12282159239) (lf 113254932512792) (lf 12282159239) (lf 12282159239)) (node (lf 1564847) (lf 76974940848136) (lf 1564847) (lf 1564847)) (node (lf 7584161895) (lf 115461874925636) (lf 7584161895) (lf 7584161895)) (lf 3195211)) (node (node (lf 2214830105) (lf 954848888547016732) (lf 2214830105) (lf 2214830105)) (node (lf 59929625468941) (lf 74774576168968) (lf 59929625468941) (lf 59929625468941)) (node (lf 7852679219) (lf 1062957271447568452) (lf 7852679219) (lf 7852679219)) (lf 3473789))) (node (node (node (lf 1122313) (lf 100066497314860) (lf 1122313) (lf 1122313)) (node (lf 1053944579064422562) (lf 1135007169977434156) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1108007568553853078) (lf 882786895388966932) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2105473)) (node (node (lf 1187857) (lf 138551552344160) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 1135023662652096588) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942183) (lf 129753513033766) (lf 942183) (lf 942183)) (lf 3195179)) (node (node (lf 12550627475) (lf 954863182198259736) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 666607518621007880) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 14764802140) (lf 1941613) (lf 1941613)) (lf 3277139)) (node (node (lf 352291) (lf 8043645193033766928412) (lf 352291) (lf 352291)) (node (lf 1974479) (lf 747674510937079820) (lf 1974479) (lf 1974479)) (lf 16577880279) (lf 954870333050617872)))) (node (node (node (node (lf 1138823) (lf 107214866432024) (lf 1138823) (lf 1138823)) (node (lf 100617059377319) (lf 783718697226567720) (lf 100617059377319) (lf 100617059377319)) (node (lf 8043744303020015894674) (lf 909804095509331980) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980599019)) (node (node (lf 9597722763) (lf 837769597188259894) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 116554675683372) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121510733373595) (lf 765702103586127908) (lf 121510733373595) (lf 121510733373595)) (lf 3285391)) (node (node (lf 12013723795) (lf 1134986279256850448) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 74773770526728) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 945849388021465130) (lf 1876069) (lf 1876069)) (lf 3473719)) (node (node (lf 121506840682645) (lf 131948912148504) (lf 121506840682645) (lf 121506840682645)) (node (lf 15503909063) (lf 101164197019656) (lf 15503909063) (lf 15503909063)) (node (lf 7584211047) (lf 945857084602859576) (lf 7584211047) (lf 7584211047)) (lf 3309923))) (node (node (node (lf 4630618117) (lf 138549404860440) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999399) (lf 837761896110571560) (lf 57728185999399) (lf 57728185999399)) (node (lf 6241820693) (lf 8707854071681992327180) (lf 6241820693) (lf 6241820693)) (lf 114852675792889672658288700)) (node (node (lf 42334217805837) (lf 107215269232704) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388627) (lf 7822284280641524072506) (lf 12282388627) (lf 12282388627)) (node (lf 68725718605853) (lf 909817289648865316) (lf 68725718605853) (lf 68725718605853)) (lf 3457297)) (node (node (lf 10537312389) (lf 864783491727163416) (lf 10537312389) (lf 10537312389)) (node (lf 68723839311917) (lf 852063) (lf 68723839311917) (lf 68723839311917)) (node (lf 7449944167) (lf 129754720993336) (lf 7449944167) (lf 7449944167)) (lf 3178821)) (node (node (lf 1319055) (lf 1135039055815114776) (lf 1319055) (lf 1319055)) (node (lf 981897982089117834) (lf 7748515291257270468616) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577380161132323242088) (lf 120954064437308) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3539313))) (node (node (node (lf 2617319431) (lf 1134996726765027356) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 9298113868637915480104) (lf 1400875) (lf 1400875)) (node (lf 990909030104334484) (lf 101165002326036) (lf 990909030104334484) (lf 990909030104334484)) (lf 2105591)) (node (node (lf 5301723143) (lf 138549404860492) (lf 5301723143) (lf 5301723143)) (node (lf 93696104730989123407855638) (lf 9298086860234290741312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510666338460) (lf 1062939679261524004) (lf 121510666338460) (lf 121510666338460)) (lf 3178789)) (node (node (lf 1677893641) (lf 6442811416) (lf 1677893641) (lf 1677893641)) (node (lf 11806492703664705601568) (lf 7305541231908302716936) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742763) (lf 13154287684) (lf 7315742763) (lf 7315742763)) (lf 3375437)) (node (node (lf 2214797329) (lf 7822203199355556839452) (lf 2214797329) (lf 2214797329)) (node (lf 1695823) (lf 666609717644263436) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 108859436630086) (lf 16577880275) (lf 16577880275)) (lf 3408255))) (node (node (node (lf 9739988966106397196292) (lf 10939367468) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 24741897609229) (lf 102261024309292) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167513) (lf 7748515297854340235284) (lf 5839167513) (lf 5839167513)) (lf 8658067521)) (node (node (lf 1224996691971784712) (lf 864770297587499024) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 35737953558553) (lf 1135026961187029068) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892581) (lf 91266444918822) (lf 1892581) (lf 1892581)) (lf 3326251)) (node (node (lf 14698373275) (lf 954865381221548056) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 90169080578056) (lf 1613893) (lf 1613893)) (node (lf 62129722466349) (lf 950376) (lf 62129722466349) (lf 62129722466349)) (lf 3359067)) (node (node (lf 1400995) (lf 954848888547278876) (lf 1400995) (lf 1400995)) (node (lf 16107815056) (lf 9395732492) (lf 16107815056) (lf 16107815056)) (lf 16577650871) (lf 85764256006168))))) (node (node (node (node (node (lf 155653) (lf 92369915805720) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 927827291588378652) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 63228026183699) (lf 120955675049996) (lf 63228026183699) (lf 63228026183699)) (lf 7852597305)) (node (node (lf 92918464454791) (lf 119857706909740) (lf 92918464454791) (lf 92918464454791)) (node (lf 33538124849165) (lf 105559559241772) (lf 33538124849165) (lf 33538124849165)) (node (lf 6510256153) (lf 945837292588253204) (lf 6510256153) (lf 6510256153)) (lf 8657969217)) (node (node (lf 10805715085) (lf 6198808649475800924176) (lf 10805715085) (lf 10805715085)) (node (lf 4362543145) (lf 1135020364117311566) (lf 4362543145) (lf 4362543145)) (node (lf 1925351) (lf 108863060230186) (lf 1925351) (lf 1925351)) (lf 3457327)) (node (node (lf 51131384569877) (lf 954868679756480536) (lf 51131384569877) (lf 51131384569877)) (node (lf 15369674949) (lf 8707601867903835865096) (lf 15369674949) (lf 15369674949)) (node (lf 110016824868412175078228012) (lf 990889781536456754) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3539291))) (node (node (node (lf 1335435) (lf 10939367448) (lf 1335435) (lf 1335435)) (node (lf 100617059360903) (lf 927833887449907240) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241820755) (lf 882782499758440460) (lf 6241820755) (lf 6241820755)) (lf 16846250203)) (node (node (lf 13624270987) (lf 1080971125167358006) (lf 13624270987) (lf 13624270987)) (node (lf 855780147877691534) (lf 138546787385388) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956382669815962) (lf 108862657576996) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3482023)) (node (node (lf 1220629) (lf 864776894657298456) (lf 1220629) (lf 1220629)) (node (lf 1126004372998078634) (lf 105013293416468) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852630117) (lf 11945869362) (lf 7852630117) (lf 7852630117)) (lf 3522875)) (node (node (lf 990879889489084556) (lf 116554675683352) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1613961) (lf 129751499767816) (lf 1613961) (lf 1613961)) (node (lf 16175194343) (lf 1062950674914705464) (lf 16175194343) (lf 16175194343)) (lf 3342697))) (node (node (node (lf 10000343173) (lf 819744752848519196) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999369) (lf 9298023796645367906344) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132995510293) (lf 90169885884436) (lf 51132995510293) (lf 51132995510293)) (lf 1153060609606910172)) (node (node (lf 702640716170477700) (lf 105564055797824) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12416606373) (lf 1080966172667117626) (lf 12416606373) (lf 12416606373)) (node (lf 53332555702301) (lf 8117450188125295378468) (lf 53332555702301) (lf 53332555702301)) (lf 3195157)) (node (node (lf 1237015) (lf 1080956277062172696) (lf 1237015) (lf 1237015)) (node (lf 532543) (lf 105015306682418) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 14093533244) (lf 6912794663) (lf 6912794663)) (lf 3342661)) (node (node (lf 1564827) (lf 7822176177757792567324) (lf 1564827) (lf 1564827)) (node (lf 42336231399437) (lf 8117477194329896861704) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194349) (lf 909834883848290372) (lf 16175194349) (lf 16175194349)) (lf 3342709))) (node (node (node (lf 11208302727) (lf 837761900606865448) (lf 11208302727) (lf 11208302727)) (node (lf 90068884532266470469812234) (lf 9298239969427482083368) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 135804116164807) (lf 115458653700116) (lf 135804116164807) (lf 135804116164807)) (lf 2056431)) (node (node (lf 13892722831) (lf 117658683703382) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669491) (lf 1135012667535917120) (lf 135802102669491) (lf 135802102669491)) (node (lf 778327) (lf 765703203097755686) (lf 778327) (lf 778327)) (lf 3326245)) (node (node (lf 6107144219) (lf 927837185984806936) (lf 6107144219) (lf 6107144219)) (node (lf 140750441922720) (lf 8707493781512778776584) (lf 140750441922720) (lf 140750441922720)) (node (lf 15906726059) (lf 120959835799626) (lf 15906726059) (lf 15906726059)) (lf 3359055)) (node (node (lf 6510092321) (lf 837755299040804892) (lf 6510092321) (lf 6510092321)) (node (lf 12322920488879339913230) (lf 7453223273088327909388) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1126035163082014898) (lf 990907374527807570) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 734172510832263184)))) (node (node (node (node (lf 155659) (lf 10939105304) (lf 155659) (lf 155659)) (node (lf 15369314469) (lf 9298113862040845713436) (lf 15369314469) (lf 15369314469)) (node (lf 102158438020455122562727954) (lf 801717706465624076) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8389615731)) (node (node (lf 9731907717) (lf 131952334995500) (lf 9731907717) (lf 9731907717)) (node (lf 11068532857727317475340) (lf 116553870311468) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 51133398278219) (lf 6272640672762163413028) (lf 51133398278219) (lf 51133398278219)) (lf 17248952513)) (node (node (lf 5570207763) (lf 927820693310373904) (lf 5570207763) (lf 5570207763)) (node (lf 12416639145) (lf 1080980466318442580) (lf 12416639145) (lf 12416639145)) (node (lf 1990891) (lf 11409457194) (lf 1990891) (lf 1990891)) (lf 3227955)) (node (node (lf 85837127663781805736280076) (lf 1080969471201902616) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027736550504854511682) (lf 8707610875103090622472) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1135039063399416036) (lf 101162854875192) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3440993))) (node (node (node (lf 1089541) (lf 117658683621400) (lf 1089541) (lf 1089541)) (node (lf 8486322021408760414342) (lf 1080956277062205480) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132995625029) (lf 8117477196528920117260) (lf 51132995625029) (lf 51132995625029)) (lf 2072701)) (node (node (lf 7453250302387237781643) (lf 878307492936286266) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 864791189114060854) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725987057755) (lf 11006705700) (lf 68725987057755) (lf 68725987057755)) (lf 3260681)) (node (node (lf 10182981046451145187346) (lf 981870486713761816) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 35738222026797) (lf 91266445205542) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852564517) (lf 129754318340146) (lf 7852564517) (lf 7852564517)) (lf 3375425)) (node (node (lf 270351) (lf 117654187327512) (lf 270351) (lf 270351)) (node (lf 58829174317131) (lf 801715507442368520) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040943791) (lf 107759924707388) (lf 16040943791) (lf 16040943791)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 878307490923020316) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335497) (lf 1080956277062467624) (lf 101716168335497) (lf 101716168335497)) (node (lf 121510330785941) (lf 8707601874500905631764) (lf 121510330785941) (lf 121510330785941)) (lf 140754468831452)) (node (node (lf 85771571798148) (lf 1135012670153392192) (lf 85771571798148) (lf 85771571798148)) (node (lf 12349489316) (lf 1135009369001033786) (lf 12349489316) (lf 12349489316)) (node (lf 68725718556701) (lf 891802893958037540) (lf 68725718556701) (lf 68725718556701)) (lf 3424537)) (node (node (lf 5838921751) (lf 102258474057752) (lf 5838921751) (lf 5838921751)) (node (lf 1581247) (lf 6051162634893771505672) (lf 1581247) (lf 1581247)) (node (lf 16577781927) (lf 950332) (lf 16577781927) (lf 16577781927)) (lf 3293511)) (node (node (lf 1826959) (lf 864776894657429532) (lf 1826959) (lf 1826959)) (node (lf 59929625468997) (lf 945830696323792904) (lf 59929625468997) (lf 59929625468997)) (node (lf 7986913395) (lf 990899677141106756) (lf 7986913395) (lf 7986913395)) (lf 3219847))) (node (node (node (lf 13355901063) (lf 107213658783784) (lf 13355901063) (lf 13355901063)) (node (lf 129204361715851) (lf 1135002771930857516) (lf 129204361715851) (lf 129204361715851)) (node (lf 1108007568553951430) (lf 9933062164) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1958111)) (node (node (lf 13892706439) (lf 131952334995552) (lf 13892706439) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 981901273039798348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827023) (lf 107763280150566) (lf 1827023) (lf 1827023)) (lf 3326247)) (node (node (lf 10537361547) (lf 1135002771930857496) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 7231790284410349322248) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 120960372670546) (lf 16846250155) (lf 16846250155)) (lf 3539279)) (node (node (lf 105563922071696) (lf 7600923335263932383260) (lf 105563922071696) (lf 105563922071696)) (node (lf 16040714439) (lf 738667312487628812) (lf 16040714439) (lf 16040714439)) (lf 974935) (lf 837759150552727568)))) (node (node (node (node (lf 1204357) (lf 100066497314840) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 1080949679992864796) (lf 30239724216359) (lf 30239724216359)) (node (lf 133605361361107) (lf 8707691942095406694412) (lf 133605361361107) (lf 133605361361107)) (lf 8255332411)) (node (node (lf 2885787659) (lf 878307492130979886) (lf 2885787659) (lf 2885787659)) (node (lf 25841409253391) (lf 113256140750892) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510733439179) (lf 93469494558756) (lf 121510733439179) (lf 121510733439179)) (lf 3195139)) (node (node (lf 10403094675) (lf 864770299735310352) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 1135024762163822678) (lf 1531963) (lf 1531963)) (node (lf 1990819) (lf 7453367404769078444074) (lf 1990819) (lf 1990819)) (lf 3359031)) (node (node (lf 121506572230805) (lf 117653516156952) (lf 121506572230805) (lf 121506572230805)) (node (lf 14430101703) (lf 765686710423339016) (lf 14430101703) (lf 14430101703)) (node (lf 138554573168868) (lf 882806689819557944) (lf 138554573168868) (lf 138554573168868)) (lf 3539297))) (node (node (node (lf 4630585349) (lf 13087014936) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 819747497601056808) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327135158293) (lf 8707809035685718540300) (lf 64327135158293) (lf 64327135158293)) (lf 68727329235005)) (node (node (lf 24740957921293) (lf 107214866743354) (lf 24740957921293) (lf 24740957921293)) (node (lf 11289920813158002606098) (lf 1135007169977778230) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51133398294557) (lf 828752498369429540) (lf 51133398294557) (lf 51133398294557)) (lf 3326221)) (node (node (lf 10537312403) (lf 92361929850904) (lf 10537312403) (lf 10537312403)) (node (lf 68723570860077) (lf 778300) (lf 68723570860077) (lf 68723570860077)) (node (lf 15369543845) (lf 108863999754296) (lf 15369543845) (lf 15369543845)) (lf 3506497)) (node (node (lf 86441664369572614215221262) (lf 1135026961187029016) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233317385788735498) (lf 990866690986704904) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8855513644349823500462) (lf 115455700910140) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3457393))) (node (node (node (lf 13221798021) (lf 107212853477404) (lf 13221798021) (lf 13221798021)) (node (lf 92919873962120) (lf 8043735271623384268840) (lf 92919873962120) (lf 92919873962120)) (node (lf 990909030104334484) (lf 93468420816916) (lf 990909030104334484) (lf 990909030104334484)) (lf 974959)) (node (node (lf 3154255887) (lf 119859854393420) (lf 3154255887) (lf 3154255887)) (node (lf 12349374612) (lf 1080969471202000960) (lf 12349374612) (lf 12349374612)) (node (lf 139103053766813) (lf 8707809048879858073636) (lf 139103053766813) (lf 139103053766813)) (lf 3440927)) (node (node (lf 14429642887) (lf 116553870049304) (lf 14429642887) (lf 14429642887)) (node (lf 1581121) (lf 6789032397843495747592) (lf 1581121) (lf 1581121)) (node (lf 7584161833) (lf 120959433146436) (lf 7584161833) (lf 7584161833)) (lf 3260747)) (node (node (lf 2214830097) (lf 85768349777948) (lf 2214830097) (lf 2214830097)) (node (lf 12249052438445024641036) (lf 1062924286635638792) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8255332403) (lf 107759925002308) (lf 8255332403) (lf 8255332403)) (lf 3506557))) (node (node (node (lf 13745036271621) (lf 102265520603180) (lf 13745036271621) (lf 13745036271621)) (node (lf 1053937981793255562) (lf 102259682132012) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 9076798001593970114710) (lf 990873288056471572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1056893)) (node (node (lf 10035172900632860393480) (lf 702640708586242064) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653868811560468630) (lf 117654187327564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942187) (lf 11141021734) (lf 942187) (lf 942187)) (lf 3244331)) (node (node (lf 14698111123) (lf 100062001020952) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 666607519426314248) (lf 1630403) (lf 1630403)) (node (lf 62129722662989) (lf 129757136912476) (lf 62129722662989) (lf 62129722662989)) (lf 3293523)) (node (node (lf 417827) (lf 864776896805077020) (lf 417827) (lf 417827)) (node (lf 1695889) (lf 93467883945996) (lf 1695889) (lf 1695889)) (lf 16577880247) (lf 89619862126608)))) (node (node (node (node (lf 1204359) (lf 105557411520536) (lf 1204359) (lf 1204359)) (node (lf 96218610196615) (lf 819747494782402600) (lf 96218610196615) (lf 96218610196615)) (node (lf 8929188018558074372242) (lf 990868890009960460) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16980599003)) (node (node (lf 10403029131) (lf 878307492667850806) (lf 10403029131) (lf 10403029131)) (node (lf 11142328850567594819598) (lf 1080980466318344236) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9224371956933029675210) (lf 97867541135396) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293443)) (node (node (lf 14161207443) (lf 756690501989793816) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550600218) (lf 105012488110088) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315726437) (lf 8707854088174666743850) (lf 7315726437) (lf 7315726437)) (lf 3506487)) (node (node (lf 121506840682637) (lf 138546787221528) (lf 121506840682637) (lf 121506840682637)) (node (lf 14430036103) (lf 9127297032) (lf 14430036103) (lf 14430036103)) (node (lf 7584211023) (lf 990893080071340088) (lf 7584211023) (lf 7584211023)) (lf 3342691))) (node (node (node (lf 2483200005) (lf 138551552344088) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241161) (lf 9297996775047603634216) (lf 57727112241161) (lf 57727112241161)) (node (lf 7852433477) (lf 1062926485121990668) (lf 7852433477) (lf 7852433477)) (lf 114852675792889672121417788)) (node (node (lf 81000834017453136196747268) (lf 927848738507571264) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16308953267) (lf 864793389479493690) (lf 16308953267) (lf 16308953267)) (node (lf 53332555767885) (lf 990882084149493796) (lf 53332555767885) (lf 53332555767885)) (lf 3490065)) (node (node (lf 117108525670533) (lf 92364077334552) (lf 117108525670533) (lf 117108525670533)) (node (lf 68723839311901) (lf 1826920) (lf 68723839311901) (lf 68723839311901)) (node (lf 7986815079) (lf 12348981304) (lf 7986815079) (lf 7986815079)) (lf 3195205)) (node (node (lf 1564833) (lf 756690502258327580) (lf 1564833) (lf 1564833)) (node (lf 1053955576127045770) (lf 8117450172732132589576) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657386792662171752) (lf 129749620686908) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3424627))) (node (node (node (lf 4764803079) (lf 92369915838504) (lf 4764803079) (lf 4764803079)) (node (lf 32438747504683) (lf 963862685677174824) (lf 32438747504683) (lf 32438747504683)) (node (lf 120960574849172) (lf 9932603412) (lf 120960574849172) (lf 120960574849172)) (lf 2105583)) (node (node (lf 5301985295) (lf 138551552344140) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 954868680561950784) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138553297944732) (lf 90167738957860) (lf 138553297944732) (lf 138553297944732)) (lf 3195173)) (node (node (lf 3825410057) (lf 131948911886360) (lf 3825410057) (lf 3825410057)) (node (lf 11806492703664705568800) (lf 7453115184498247565320) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7181262891) (lf 111063962566726) (lf 7181262891) (lf 7181262891)) (lf 3391821)) (node (node (lf 4362346521) (lf 7822239228152575868956) (lf 4362346521) (lf 4362346521)) (node (lf 61028197556295) (lf 6125057699778824273932) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880243) (lf 945866980207509578) (lf 16577880243) (lf 16577880243)) (lf 3506559))) (node (node (node (lf 9740061023700435124228) (lf 13086851116) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926403964965) (lf 1080966172666970156) (lf 59926403964965) (lf 59926403964965)) (node (lf 794711) (lf 8117450179329202356244) (lf 794711) (lf 794711)) (lf 1056881)) (node (node (lf 1224996691971768328) (lf 79169937670160) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 4362543159) (lf 131948912312396) (lf 4362543159) (lf 4362543159)) (node (lf 1925349) (lf 1062940778773151782) (lf 1925349) (lf 1925349)) (lf 3375405)) (node (node (lf 8043618171440365453450) (lf 1080966172666970136) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940565911115702338) (lf 738665109706276872) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 68726792233005) (lf 15838642284) (lf 68726792233005) (lf 68726792233005)) (lf 3391835)) (node (node (lf 1466531) (lf 981870486714155036) (lf 1466531) (lf 1466531)) (node (lf 1728595) (lf 107761535320076) (lf 1728595) (lf 1728595)) (lf 1112522164304265398) (lf 89620666875928))))) (node (node (node (node (node (lf 286725) (lf 92363473354776) (lf 286725) (lf 286725)) (node (lf 10773348921001831055364) (lf 8043735265026314502172) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 102158438020456222141603906) (lf 9396092940) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 958521)) (node (node (lf 9731907719) (lf 6442811427) (lf 9731907719) (lf 9731907719)) (node (lf 59927477723173) (lf 1080969471201902636) (lf 59927477723173) (lf 59927477723173)) (node (lf 696345) (lf 990873288862040084) (lf 696345) (lf 696345)) (lf 8657838145)) (node (node (lf 10805715081) (lf 756683907336044560) (lf 10805715081) (lf 10805715081)) (node (lf 4362543129) (lf 963886874932985940) (lf 4362543129) (lf 4362543129)) (node (lf 1990887) (lf 120957688315946) (lf 1990887) (lf 1990887)) (lf 3506479)) (node (node (lf 51131384569869) (lf 963875879145439256) (lf 51131384569869) (lf 51131384569869)) (node (lf 14295801989) (lf 6272640657369000624136) (lf 14295801989) (lf 14295801989)) (node (lf 139104396091627) (lf 1062947375842918450) (lf 139104396091627) (lf 139104396091627)) (lf 3318163))) (node (node (node (lf 1597579) (lf 13086851096) (lf 1597579) (lf 1597579)) (node (lf 6715398561535624495238) (lf 963862685005742120) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5704933445) (lf 8707745985290935238668) (lf 5704933445) (lf 5704933445)) (lf 16846250171)) (node (node (lf 11476885643) (lf 1135007172595253302) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664260774) (lf 927837187193028654) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1810525) (lf 111061680865316) (lf 1810525) (lf 1810525)) (lf 3383707)) (node (node (lf 46731190542357) (lf 85767007469592) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126004372998078618) (lf 12819136548) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315693637) (lf 107764085456946) (lf 7315693637) (lf 7315693637)) (lf 3178813)) (node (node (lf 990878240020267148) (lf 1080980466318344216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13289160840) (lf 9127755784) (lf 13289160840) (lf 13289160840)) (node (lf 16175194319) (lf 990899676335603772) (lf 16175194319) (lf 16175194319)) (lf 3178861))) (node (node (node (lf 11074084997) (lf 878301993364799516) (lf 11074084997) (lf 11074084997)) (node (lf 10920940896786378440712) (lf 954855485617045544) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 64327672045589) (lf 7231862348601457147924) (lf 64327672045589) (lf 64327672045589)) (lf 140754468946156)) (node (node (lf 79174300680324) (lf 107215269396544) (lf 79174300680324) (lf 79174300680324)) (node (lf 12416606357) (lf 1135009369000869946) (lf 12416606357) (lf 12416606357)) (node (lf 68725987057693) (lf 8707745998485074772004) (lf 68725987057693) (lf 68725987057693)) (lf 3277077)) (node (node (lf 3691192343) (lf 1134999473395925016) (lf 3691192343) (lf 3691192343)) (node (lf 516155) (lf 108858631045183) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 14764703804) (lf 16040911047) (lf 16040911047)) (lf 3162439)) (node (node (lf 1826971) (lf 8043537106642709839900) (lf 1826971) (lf 1826971)) (node (lf 59929625469003) (lf 909801898499457032) (lf 59929625469003) (lf 59929625469003)) (node (lf 17248952557) (lf 909834884653596740) (lf 17248952557) (lf 17248952557)) (lf 3252619))) (node (node (node (lf 11208351879) (lf 963877533915988008) (lf 11208351879) (lf 11208351879)) (node (lf 90068884532267569981440010) (lf 864786790262095916) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 118211661586583) (lf 120956211920916) (lf 118211661586583) (lf 118211661586583)) (lf 2056383)) (node (node (lf 11745222795) (lf 117660831187030) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 9298239982621621616704) (lf 101717107859607) (lf 101717107859607)) (node (lf 778319) (lf 97867675353126) (lf 778319) (lf 778319)) (lf 3162407)) (node (node (lf 3959644179) (lf 954858784151683096) (lf 3959644179) (lf 3959644179)) (node (lf 1153027620231119008) (lf 630578722407284744) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943819) (lf 13556842570) (lf 16040943819) (lf 16040943819)) (lf 3408207)) (node (node (lf 10805813393) (lf 8855274910680699322396) (lf 10805813393) (lf 10805813393)) (node (lf 13893198023) (lf 8117306059743079727116) (lf 13893198023) (lf 13893198023)) (node (lf 8389566549) (lf 120954064535644) (lf 8389566549) (lf 8389566549)) (lf 756694357259911184)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13086588952) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 9298122869240100470812) (lf 15369281669) (lf 15369281669)) (node (lf 120410953392339) (lf 7231952416195958210572) (lf 120410953392339) (lf 120410953392339)) (lf 8389615723)) (node (node (lf 11342520453) (lf 131954482479148) (lf 11342520453) (lf 11342520453)) (node (lf 11068532865973856059404) (lf 6443073580) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 104575551798932480008470554) (lf 91270471270436) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 141304157569216)) (node (node (lf 5570453523) (lf 79171280011280) (lf 5570453523) (lf 5570453523)) (node (lf 106115288719529) (lf 1135023662652194900) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925315) (lf 801734199140040746) (lf 1925315) (lf 1925315)) (lf 3277107)) (node (node (lf 85837127663780156267462668) (lf 1135012667535654936) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027664488512300269574) (lf 93467615510536) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131957302051044) (lf 7453367412465659838520) (lf 131957302051044) (lf 131957302051044)) (lf 3473761))) (node (node (node (lf 872488965) (lf 117660831105048) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 1134999473395957800) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132995624981) (lf 909804097522712588) (lf 51132995624981) (lf 51132995624981)) (lf 68727732084845)) (node (node (lf 1155085) (lf 102265520750650) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 7822284278442500816950) (lf 1466419) (lf 1466419)) (node (lf 53332555816989) (lf 129753378816036) (lf 53332555816989) (lf 53332555816989)) (lf 3293449)) (node (node (lf 10182981044251920580612) (lf 85768349646872) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35738222026781) (lf 12819185706) (lf 35738222026781) (lf 35738222026781)) (node (lf 6778560549) (lf 11946328114) (lf 6778560549) (lf 6778560549)) (lf 3408193)) (node (node (lf 221207) (lf 1080981565829988376) (lf 221207) (lf 221207)) (node (lf 43435877294091) (lf 801715508247674888) (lf 43435877294091) (lf 43435877294091)) (node (lf 16040911055) (lf 909835981346619452) (lf 16040911055) (lf 16040911055)) (lf 3375473))) (node (node (node (lf 13221601413) (lf 107212853313564) (lf 13221601413) (lf 13221601413)) (node (lf 101716168319113) (lf 1134999473396219944) (lf 101716168319113) (lf 101716168319113)) (node (lf 117112149942421) (lf 91269397528596) (lf 117112149942421) (lf 117112149942421)) (lf 1056891)) (node (node (lf 1171471) (lf 1135014321366990912) (lf 1171471) (lf 1171471)) (node (lf 12349489300) (lf 9298239979323086733370) (lf 12349489300) (lf 12349489300)) (node (lf 68725718491165) (lf 8117477209723059650596) (lf 68725718491165) (lf 68725718491165)) (lf 3391773)) (node (node (lf 12282159251) (lf 105557411594264) (lf 12282159251) (lf 12282159251)) (node (lf 1564859) (lf 6124949611188743929864) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 108864805060676) (lf 15503777959) (lf 15503777959)) (lf 3342663)) (node (node (lf 8191210140627507527822) (lf 85767007600668) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51132458639373) (lf 990866691792273416) (lf 51132458639373) (lf 51132458639373)) (node (lf 8255348851) (lf 8707854102468317904964) (lf 8255348851) (lf 8255348851)) (lf 3391869))) (node (node (node (lf 13356032135) (lf 1080971124227833896) (lf 13356032135) (lf 13356032135)) (node (lf 129205167022219) (lf 864791188308672556) (lf 129205167022219) (lf 129205167022219)) (node (lf 999917328870719638) (lf 801722104512135188) (lf 999917328870719638) (lf 999917328870719638)) (lf 1958079)) (node (node (lf 13892968591) (lf 131954482479200) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925158) (lf 116554675683404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12987084341976450695200) (lf 108862791794726) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3457321)) (node (node (lf 12550643867) (lf 864791188308672536) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 7748299118475156291592) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 14093713490) (lf 15772246187) (lf 15772246187)) (lf 3162451)) (node (node (lf 303139) (lf 7822284264148849655836) (lf 303139) (lf 303139)) (node (lf 13893165199) (lf 6272640659568023879692) (lf 13893165199) (lf 13893165199)) (lf 974903) (lf 864780748316999696)))) (node (node (node (node (lf 1335429) (lf 107214597963800) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 1134992876326617116) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410819158163) (lf 828739305035202572) (lf 120410819158163) (lf 120410819158163)) (lf 8255135803)) (node (node (lf 5033271307) (lf 95668451147822) (lf 5033271307) (lf 5033271307)) (node (lf 61026049810471) (lf 1135020364117164076) (lf 61026049810471) (lf 61026049810471)) (node (lf 138003542139091) (lf 7453250307880231714852) (lf 138003542139091) (lf 138003542139091)) (lf 3219847)) (node (node (lf 12013707411) (lf 954842292282884112) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487979) (lf 1135026961187078234) (lf 33539064487979) (lf 33539064487979)) (node (lf 1597603) (lf 891806191687614506) (lf 1597603) (lf 1597603)) (lf 3408183)) (node (node (lf 121506572230797) (lf 119852807847960) (lf 121506572230797) (lf 121506572230797)) (node (lf 15503843527) (lf 765686711228645384) (lf 15503843527) (lf 15503843527)) (node (lf 1957999) (lf 8707773031077955321912) (lf 1957999) (lf 1957999)) (lf 3162467))) (node (node (node (lf 1409392645) (lf 131952334995480) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241189) (lf 7084387486198430908456) (lf 57727112241189) (lf 57727112241189)) (node (lf 6241820741) (lf 945832895347048460) (lf 6241820741) (lf 6241820741)) (lf 68726792364093)) (node (node (lf 42333143965709) (lf 1080966176089964602) (lf 42333143965709) (lf 42333143965709)) (node (lf 11289920815357025861650) (lf 864793388137316410) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725718605901) (lf 828752499174735908) (lf 68725718605901) (lf 68725718605901)) (lf 3375377)) (node (node (lf 117108525670547) (lf 819747494782369816) (lf 117108525670547) (lf 117108525670547)) (node (lf 68723570860061) (lf 13154902084) (lf 68723570860061) (lf 68723570860061)) (node (lf 129757741613220) (lf 111063023042616) (lf 129757741613220) (lf 129757741613220)) (lf 3522881)) (node (node (lf 1319067) (lf 131948912312344) (lf 1319067) (lf 1319067)) (node (lf 129207314768011) (lf 74773770502152) (lf 129207314768011) (lf 129207314768011)) (node (lf 1974385) (lf 120953259130940) (lf 1974385) (lf 1974385)) (lf 3482023))) (node (node (node (lf 7231862348606289805445) (lf 1080953531236483100) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101166412513416) (lf 954855486422417448) (lf 101166412513416) (lf 101166412513416)) (node (lf 120960574963860) (lf 7231889370199221420052) (lf 120960574963860) (lf 120960574963860)) (lf 115457138689183988937637950)) (node (node (lf 5301739535) (lf 13087014988) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 1135012667535753280) (lf 1499191) (lf 1499191)) (node (lf 139103053717661) (lf 990882084955062308) (lf 139103053717661) (lf 139103053717661)) (lf 3490079)) (node (node (lf 14429905047) (lf 117653515894808) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705601592) (lf 630578718649188360) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282160193960349040680) (lf 13154189380) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3293515)) (node (node (lf 4362346525) (lf 1080949679992438812) (lf 4362346525) (lf 4362346525)) (node (lf 12249124504285601153036) (lf 81373255860236) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7718199347) (lf 945864780378947654) (lf 7718199347) (lf 7718199347)) (lf 3359103))) (node (node (node (lf 22541129293829) (lf 105564055535660) (lf 22541129293829) (lf 22541129293829)) (node (lf 1053944578863022218) (lf 927843783054671916) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6510272597) (lf 81371645575188) (lf 6510272597) (lf 6510272597)) (lf 8658067569)) (node (node (lf 1224988445433233416) (lf 79167790186512) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1515577) (lf 1135024762163740748) (lf 1515577) (lf 1515577)) (node (lf 942115) (lf 882796790993616934) (lf 942115) (lf 942115)) (lf 3260715)) (node (node (lf 12550627467) (lf 864793387331960856) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 6125057697579801018376) (lf 1663171) (lf 1663171)) (node (lf 68727060930637) (lf 14764900444) (lf 68727060930637) (lf 68727060930637)) (lf 3342675)) (node (node (lf 1351843) (lf 8855301932278463594524) (lf 1351843) (lf 1351843)) (node (lf 16174932113) (lf 8117333081340843999244) (lf 16174932113) (lf 16174932113)) (lf 16577781975) (lf 107212048171024)))) (node (node (node (node (lf 1335431) (lf 105564055535640) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 837761893560320040) (lf 127005338443943) (lf 127005338443943)) (node (lf 8929206032956583854226) (lf 76972793757708) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16980598971)) (node (node (lf 11476770955) (lf 927848737836482614) (lf 11476770955) (lf 11476770955)) (node (lf 96218744414351) (lf 1135023662652096556) (lf 96218744414351) (lf 96218744414351)) (node (lf 8191345281055680184474) (lf 101166076067876) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3318163)) (node (node (lf 12013756563) (lf 85764859985944) (lf 12013756563) (lf 12013756563)) (node (lf 102816351084699) (lf 74773770788872) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852597349) (lf 990885384295252010) (lf 7852597349) (lf 7852597349)) (lf 3522871)) (node (node (lf 121506572181645) (lf 954876376337989656) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466157489704943750) (lf 107761266884616) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 990893080876646456) (lf 7584210991) (lf 7584210991)) (lf 3178857))) (node (node (node (lf 4630683653) (lf 756694358065217564) (lf 4630683653) (lf 4630683653)) (node (lf 31338833158153) (lf 864783492532666408) (lf 31338833158153) (lf 31338833158153)) (node (lf 5704818709) (lf 76973599424524) (lf 5704818709) (lf 5704818709)) (lf 114852675792886373586534460)) (node (node (lf 86321394720907) (lf 954870336271843392) (lf 86321394720907) (lf 86321394720907)) (node (lf 12550824083) (lf 8855301948771138011194) (lf 12550824083) (lf 12550824083)) (node (lf 68725987057749) (lf 90166933291044) (lf 68725987057749) (lf 68725987057749)) (lf 3522833)) (node (node (lf 14295474325) (lf 954855485616750616) (lf 14295474325) (lf 14295474325)) (node (lf 68723570745373) (lf 1564788) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047274567) (lf 13153894460) (lf 7047274567) (lf 7047274567)) (lf 3227973)) (node (node (lf 1826977) (lf 6862945485923151052828) (lf 1826977) (lf 1826977)) (node (lf 1053962173196812426) (lf 8707745983091911983112) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657395039200723052) (lf 7785480252) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3178869))) (node (node (node (lf 4765048839) (lf 107213658357800) (lf 4765048839) (lf 4765048839)) (node (lf 25841543503883) (lf 981877084186689576) (lf 25841543503883) (lf 25841543503883)) (node (lf 1761367) (lf 107762072190996) (lf 1761367) (lf 1761367)) (lf 2105567)) (node (node (lf 9731956875) (lf 113262784675918) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730988573316399126) (lf 9298113881832055013440) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 138553297895580) (lf 1062939679798427684) (lf 138553297895580) (lf 138553297895580)) (lf 3227941)) (node (node (lf 84626873552489231146975240) (lf 138546786959384) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106115624272032) (lf 7748263089678137262088) (lf 106115624272032) (lf 106115624272032)) (node (lf 16040960235) (lf 13288407110) (lf 16040960235) (lf 16040960235)) (lf 3457357)) (node (node (lf 6509830169) (lf 7084387479601361141788) (lf 6509830169) (lf 6509830169)) (node (lf 12322920488879339946054) (lf 90169349013516) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16846315731) (lf 990902975675990090) (lf 16846315731) (lf 16846315731)) (lf 3539327))) (node (node (node (lf 9740061028098481635332) (lf 113260637044780) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33538124898317) (lf 105558217064492) (lf 33538124898317) (lf 33538124898317)) (node (lf 6510272537) (lf 882786897804951572) (lf 6510272537) (lf 6510272537)) (lf 1056865)) (node (node (lf 9731956877) (lf 954842291477086224) (lf 9731956877) (lf 9731956877)) (node (lf 3825655849) (lf 138546787385420) (lf 3825655849) (lf 3825655849)) (node (lf 1990885) (lf 101166478721066) (lf 1990885) (lf 1990885)) (lf 3391789)) (node (node (lf 1286173) (lf 1135009369000722456) (lf 1286173) (lf 1286173)) (node (lf 11953940561512599404548) (lf 7231862342004387381256) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 110016824881924623630630988) (lf 882803390479368242) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3440987)) (node (node (lf 1351717) (lf 85768350040092) (lf 1351717) (lf 1351717)) (node (lf 63228026200147) (lf 108861046964236) (lf 63228026200147) (lf 63228026200147)) (lf 974905) (lf 85766403489816))))))
set_option maxRecDepth 524288 in
private def p23897 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xca61a783289cf30d3c30f83289cef05bc0d24e758ade02ac13b42ab86a60aaa739c34d03d20d7a738cbf517f60a046044e6f854e39b62d885ad0a3139a60f9809504c9399e1d383ed073d308e7338e6918460f0c61d4e699cce39a41e08c269cd707dc12482f1045d39a61e38e67986230b41e68c209b9f0f241e28dce870700ec1c14e6583e6026413243838a4e0e0a3a1c7870e851b9e373812e8d931e1c3644e638e8a1b2e39586ca9cc301540664e5f89fa13fc31546a78a9e1a9a72ec59f0696035414d4e5b8d160d9272cc59f0af216fa72bc67b06b13956270868309dd394e0f583649ca3149431985849c9f371c36d4e4d8ba61104085812f056a1c2c3614e4b82b611040974e498132098a34bc5d30882042c2f48697056d1c2e3e5870a9c8f391c2bc857b15fd391e5478577154939160ad8c5e9993331c2928cc89c87328c11a8cec9c83048c21042db86920b6a71fc6ab0e79384e1a28e129c7b00d41bf4e3b86ea01a4077839e9c730b843534e37809a033271ac4eb0b2a00ac0b581ce9c2b0d143418e151c4a1cb4719c7d90e05062e27084ef031638c63c586cf8fa21b3a30dce290ec9084630d86190a3103360fb82108193032400980cc845707e41154e2f81420ef2353c1f90d4d0d9e1a683669c5b05942494e278b3e1702712c59f042a0a72710c0a1077d387e27081e51c2613bc70bc7350f231e4c3c84e1586920be4709c1e506b9384602580070055383e274834f0c5219c20d4c0e303d604220d3c1a7036e06a2706c449021604c2103c523040d382e2a2805f072538261028d1580fa1f3636e86ab8f9a1aaa66fc1ef0db6081a66ac61f0ce133360f7820699771ea436f4c9784860812595c1ef00722caa62ac5590b052fb60f7827904111f1e39f87a98f8e1ea24b2c6330bd11bc64b286f08d371a6c3e085e896570a241044b278bf6055c17849658f961cea3d3c52b007e11241c147718a2613fc1c44753886a043409847498a5a0822379c5fb02ae11c2373c6e10d8f1eb4363469f837606e4155866905e50ec62d482aa80ef1874250407586ee15bc05583bc8013189c1924007822a044c0e74003819e03cc06b807500ee03540018009076200cc0038373006200b406680c7013a028434f83890dce311406380a1013e03340cf83a10de617141f98b2705522592379c5910b1e15842af86490cbe0fc41fd46e796563134668819f089e337c660864b19b2335424f8635091a26d234fc0330a6232ba1d8c0091c1e001e01883b10dce00b429a8373071207dc0668211027e0e8463080070d3d1b9e016853506e60e24066813f18d10ec61d880350062317c1658d5b0c0a34ca34bc70b0f961efa326ce130dcd0ec601a8d56801300cc0178bed1c2a3844017803107422ffc71287490d2e1dc45eb802d0a6a0dcc1c48423089e00240028c0b1806174470f40038f4e035403b807501ae03cc06780330062389c1d88c4507621934707803300051ba61a982a8800700b406680c7033e027c05083a10ea6315437486f3000531564a989490eaf13b42d983f08ea71d4c34b87491c4a180c66646f38dd20f1c65e86ed85023262374cc97050232ea326c3b11c19192e32586590c991a4e036802a876300c437686931c1200b429a81f70422031c04f80a118c631542ac83b10d3f313c124860918b5000e00480031c2d1a4e01a80310d3e317a1d8c51d0012000c2a08e210dce1ba434986970f3e1bcc3a985570eae15ec1d8469f8a3a1a7a376c03118d21bb470480351ab51bb60188c691c123452351c6a30dd938260168e08800f002400380010a8a085c1c886eb0e9b1e1c3a64d15806a00c462f85250d3f00d401680cd018e067c04f80a11a2a354469f8d551a060f1c34f4bed97da180c7054e2b8cae17043eb8e298fb21eba3a8c7cb0ea1389e0178e271815382629a83731c120e22713c6031c211d1e34987469c43001c0008541042d387600380051c39382609f8e089c271f2c3cf4e098ae6114448f89270af615f449889330d1219323afc7b70ebd1e9e3d3817f01e638226e3c7cb0de11e9e3d3802f00662f7a3d3c17f01e638247094757800e000c2ad82628d3f002400380030502098c37886f90d261a7c3d387570b0a0ec43198dc69a2b156c2ac8d149c27388470947738d361dca712c0090002388e29f83909c4300bc0188bd70596302c3028bf88f431a5c3d04e1f88c2102a709c0f302fe384a70ec3170ba60ada387c69b0e1d386e34b87489c33180c6054e178ab20ec270ac035005e2ff2709c02d019a38460178c069c1f00d40198ca29c1b00cc6564e0b806600bc5f442a586a60a92704c02d0199381e34f87569c0b38145f4470d8f961b9a37ac70d0f8e1bd2702c5351849380e07e8e018f1e1aee3db86ba8b2b05440aa802a8b23165427e85909bff054c0a7802a86cb0d341b24dfd8c3a05c42504dfb81aa03ea353c06f04590d6e1a2835a8d4b167c34184e301aa078c27787890f1e1a9c352877b0d761ed424980f9079616fa045c085011600aa6fccbf50512342a6cbcbdf195e0a0c64a4d938512302a6c7cd931b2e0f446c74d9387960f146c94df78376070c0d2420583de08126fac6610cb205bc1934df38cc2197c6f8c06700d6073a6f7c04f0711320e2138437190537b6145828117e937ae14082871929) (q (ReplayFast.packedGroup 6 0xd6a718ce551c620632773c68706b6385e70b84e09dcb1ed42e04ee38142032a770c18d1c62138276fc61d09453b7639b87ba9db706c418e4ed989c23b5e3c887b89dab16a43744ed38b661ba2754c5a1053935c67548d709da32e7c21e8ba69caf03ec72b85c09d2318f43d6878a9d17380407d4e85847a32b273dc1e906cd380e0f180b91c061382737c06100c6073a34ec69d0da939ae7018e549cb303e42df8e578d7e1eea726c01b0125392e1ca84729c93035c07d4e3d994638b62958cb09c47301c6bc82831a11387e3da85be9c1b16a415347258e4a1e526fdc1fd1d15337e2958cde85470d4c1514dcf9cd608aa352c4ab0d490aa60fc82a897db0d4c7374a3383f23a4234bc1f50d2d1f7e0fa8e4c831707640c547dd8062392a3edc6771cb11f6629689648faf0d1470f47d189d228ca3e7c3cb1b9d0e0e1e883828f970a1c74247c9869639ea3e0c3451cad1ef61b58e3c8f6f1574724479389c638b234fc1bd0d3d1e1e1b68e228e9300f43a447838a5a2fb2103c1ef040d1ce601f8e0c856707d4159420183de08021aec34506b90a6e1a5829a84c307cc130426583e60992133c1f304cd098e0f98262876b0dbc1da44ef83c237ea270c4e109dd0e361b6838c87270db41c942dd86920b7210cc1f10431085e0f88216853b0d2c14e42df86920b7a16cc34905b10a661a58298840707bc101420983de082215bc1f5056d0d661a2835886af0d141ab437f86d60dfa1bec36b06f9102e1b8840a871f0db41c7439186da0e42203c371080d10261b88408891f138c247449389c6124a1f1c4e707c51b4e39c86d282231ce408847378e721cda392c7390e491c7e39c871e8e131ce438446bf8e721afa0dac79303691b463c986d08ec31e4c3b0476b8f261daa395c7930f051af63c986bc801f1cac00746e58e561b9235ac72b0d691ac639586b08e271cac389469d8f0e1a72359c7870d651dd63c387748f6b1edc3da47698f6e1da2382c7b70e091c063db87008ddf1edc37745d98f9217623bcc7c90ef11eb63e887ce8efb1f443be475d8fa21d72391c7d10e451bfe3e886fe8f2f1f643cb46a18fb21a823bdc7d90ef51d963ec87648e431f6439047158fb21c523cec7ad0f811ca63d687288db31f2c36c46918f961a423b7c7cb0edd195e3ef86568f371f6c32b47998fba195a3cbc7d70cad17663de85d889f31e6427c46d98f2e13e236bc79d09f11b563cd84f8836b1b5c0da46d38db206d2360c6d503691a8636981b482231b04088400f8d42003a34ec69d001d1a6634c800e8d2b1a5400746918d22003a767c05308a20e2218dc34706350c761a3831c8923138c248446389ca118a1f0c4e707c10f7e27383de87cb139c1f243b386de0eca206c3710819320e21f8c829d6f0dcc75b4b6b84962daa4d6c34f135901de27480769d33092c74c4363869a0d8a744c1f91d1137be1b98dee9d2f0dcc74b4e81869e3a0274ac3791d2938e62a78e389cab078c72a4e138d0e384a732c55d1cc939062f18e409c430ddc71047a786d61e9a595c529165538be1bb8e2e9c170db47054771809e1dc21d8c353076100261a780089bfb13546fe42a786a60a9a156c35305590fc627683f084e307ec138427583f609d2139c1fb04e51276274849c87130dcc1c443bb86ee0eea1dcc37707710bbe1a882ee85e70d4417942f586a20bd220cc37908310cae1a7832a864b0d3c1924323869e0c8a116c1f9045908a60fc8228845f07e4117427783f609da210c3790841106e1bc841a844f07e4113447589d611d2239c4eb08e511c6275847085db0d4417642f186a20bc2161c1fd05850e7e1ba839e877b0ddc1de43bf86ee0efa20fc379083d11b6275846c88df13ac2374361869a0d821afc34d06bd129627484a4894313a4250449f89d2127a251c4e909453ac61ba8eb09d3714cc71b4e7583f639d228bc5171d353b360f48e5a8de713ac3794b2786a22c9a765c78d0d9b1f2436642a9844e08b42a482a89d931a9c1d34ec7807e0e02762c1311d87398c1c047198f921c62760c5a90b913afe3a187c29d7b042c7504ebb83d20d9275cc6c90f853ade29883889d6b161c2c485189d67019403783a6854719c415181ce9d6301bc2a7839e8c3307f430f861905853abe07580e700550e061b583809d5b006428080cc9d57319c6a3818118093aa62148441087a31ea753c61d09aa192220ec37908393146220843d18a12dc61a980e307612dae0fb80471d1213ec0664a3382f2037c0e749ad8c3e0c9223cc487090611e44d6493b8b4a168c28c493796d628cc49d82fd126d28ce183830114652dae18482ff060a25ba5a5cb6b16e206140c38b4a96e32dc40c08b6096d72dac5ab818317693a9603280450125398629a8e609d47196c33186449d430dac01f812f1cc60e0220ec5e308393a7e1bc837308b13a7627585f7073611ca6b8cd5b18da10cc6b8441d8246107274dc509004208b2193c34f064d3a66023806501251bee39586fa9d2f01541c44e958232107a749c0190042024a748ce871d113a3e02281431d1b00740494e8b858600ac134817706513a26032822c9d0f15342a48670856b07d415a4e8585162f7a741c37902321072740c61f064d0d8e34583629cff0de420e4e7d8a660332714c7a30d5f1e1c35747039c521c0a73dc0d50539) (ReplayFast.packedGroup 6 0x1247d38f9d1cb624741b2809f01c607ac1a68939126626ec060899d0b222b0c4af8171032e15ec4da84ab1ae924e604f81eb069a24e44988faf0aee249a49cc09f01c603042c88ac302e205bc0cb89391f3225744bec57712a124e66bc855512ba25f44d98335095a36e248ecfb3061607ac24483f901c6012404f8fa71f3a396c1a68947128a2474060893d0b220d9449a84c30aee2b0c0b7819712720cd46dc4fb383d60d7a7d8c23f19593ebe0658591008601347d6ccaf174a090c6bc4ee183d60d94071834d158605847704f6f973634e41218c9e9587145c32f86591be6073c1168ac31edd3eae185835e9f5337fc01582bb05e13e9e1558fa38cba0d927cfc59508e5384604f81fb1c21391e04f80ca962b120458a4da19b42391c5514f9d83d60c441af4049835202440244f958602051c7c8c5ef05b901260f5804906bd3d6e60382891959394e5fc8289193d36867238b190afa2bf26c9cafd1f4a292a3e8c7d11b42181c6f447d18c0618246d24049809206a4729868d01c6197415580650cbe19640f58f911cb60d3418583a50a2e3a2427d850507ea02342c5807516d63e7c0e78ac30fa23b2c7ca8d931eb6180c3e58d789f2b256c2438a9a9eb7352c7ce84871c8e2c323e8c7d11f292b0e0fd82691eb60c9a3e8c7d109ba308c4ff8afd14962a3c56183331c8e15546de4f9f83f6029c7cf8276960f12042438b069f43055c23a4d939962364c6be4f6f8a0a09da090c121023a073a73bc41709b9378623e892a9427130c26284ab142532264af857712b931d67cc857b137501266f081a901c6394c32e868d0cbe196432d81eb1f22396c1a6835f061612240244bd9881e11b23e8ce7504ee008c05387d11ede1292024c0e305563a242828049094e39dc3e7c7cf0986131c49347cf933a1314499404981c60aac74485070a0a1a9c28b8b6b0b2201940fd87cf04d232247cf81cf064e046c6fd804918ea2f64092845c9f3f05cc046802a991305bc7654c7589ba05ec0e7832702360b1c6fd81590092103c22c4bd9874a02345ec813900551f3e2c88e7504ee008c05381cf074a0564236840f1d9613743e78f9d0f9635d23e7c59112a2257c3e7895c97b331d45ec8c8918fa0a2c1e889509d9704fc0d04de19ca61a3472d81a901c61974155865f0cb219cc0f58f9100e60d346f08e7305ee0c2c5b58e890a0a39dc25384d902e206840e78125058e05141938ecb0b223e847cf87cb1f460cd44dd89471f4b15546bc4fa3890625ea7d0c5911f3a3e7e24189549f3b352c7cc89bb1f3715ec4ce4f998afa15e44cd4ecb83be1384765815e9cef069473b816d04ed37860d481eb01c63e446f083f500e937860d483a51cb6394c26f868d0b2237827cbc4c3098a12f45064de18912308c6f04f9589be3e4c611cf2718453e4e4cc848715dd378624189928f9f308c2bb87cf1bc13e4637482a50cba16c41b3831106163a227c7c0110036032a7c6c34f02de073a7c5c16f06513e2634185790c2212b431e4f8799422fec13d8d008e03027c37ec56504e90a6e2cf832d04ba0a3c37e87011c661ccc14d81ad1ddd3ba60f28ee89f0b078472e86851c661cb41ae4f8383aa19dc05b8f4e9e3f02dc78f4f8181ae3c7e0ea8f1f1eff380407c4f7d81d608941554f7b881e11c210cc05b04313db62d98f6c9ef3076478f4f778c2218f27bac15708e5387e25f8e1e8e3f1c7c32b4ef98cf23be27b9ceaf05553dc61bc8377093d3dbe20781589edb03bc1554f6b82de068a72cc67703aa15e405a8e588edb1b4c3b64f69861e0d9c7b3c65b0cba3d9270fc5790cf23954748878f0ca6387a745c0791d153d9610d82ab03920bca37cc6c90df10c6e20786f282cf059c18d4ed381de3b4a39ec7a10e793d8e0278eb69e6b0d3c79a4f61808a3d7e73780929ebb0ce47aa4ee783ca3b9a7adc11b00553d663be878a9eaf3bb47094f5586b6063436887349ea7035c07c4f519e1a0e027a7c5771e493d363c884e09e971a347294f4982d605b40454e35818238d278dc1631e353d1e38185be9e8b05ac0b6802a9e370cdc78d4e5b83d6396a7a1c77d0ecd3cae0b78e788f57167c06a87890f1e38cc35d87b51cba3cac07c46b58d6a1eaa788c67b06763c427a0cc0517fa0f046004f3f84ba340279ec3c51ab13cee2f986709e730eac79bc5a107c53cd631183270bbb17743384f3383d23cc634683649e5f168414d4f2d83d239da795c2830b7d3ca63d086dc9e4f3c9c1e783c91aa13c9e6aa83c51ac9189e31383289e4b03542cf8e589e470cf433d835a9e43035407c4f1f898e19e42704e278f1e1ed435d87891c6603542cf8e270f9208f407d4f1d8cca0ca278dc61306393c662b282729e2f19ec78ac35b0c7a3c4e3d6872e9e23078405c8efc9d231a0c7488e549e1f0a9415585ad04ed3c3637287449e1738cc35b4f098c2e0eac2494f079bfe0bca1f2c0dd07c93c162638e309e0718a42524e3183b202d472a8e310f1e06c435d80f89e031294251840f09bd3bfe02580c49dfb0d6c77680f89df719e4261857d1df33a442704ef782e2128a77ac52905122cac65d85849c6307647184edb8c261f6c2cf825d0f5e38cc3908edb0535170e0bd8629094516f62e186510b793bce0ec84e09de3075c777c68506b53bb635e87349dd7038c3744ee98d0e))) (q (ReplayFast.packedGroup 6 0x1ef2131c04f1dc5025604a855b04c540ee2958380a07312541df50379e1e09c27bac5fb1ee9128626984a085b717bc16d5035813e026c37444a1881e1282819c023002a04140ce80c4894305c425050318cd219942f2893a9f6301a40e7422184420bca276c2451f61039627680e5039d20be0fc83750a9e0842416c82d105e146247ac1d703c2077447a502f8ade02ac26a83be8b5716ac28c502d81aa3dfc72a4f5d83b21a1c7ae47d78d0e1f5a24dc0a909360efa815c09f04ed40a632e86650c89409e2558e548e8307640c6441b8e82106a812c4ad1339408e3b7840aa04311844d9501f83de1d2472787b6a03b393c7324af595ea333280dc73f0f5215fa103c041040d1aa638686a8a033143427f8592a02f027c13a448d8d621d3a216c42d07821232735c1e31cd53a5e2e884310bd12d0e29a8e96967b2cf43018b42842f150402d823d042d325e2918c96a02b148c1024fb58aca09da202c691080a1b623b6c76d07c53ade75883a68813014c75b438d8e8e1dbc205840909e60eac1c64b0789122c1a3a9c5d11d721d4a34cc7730d311d0627f8fb48d371a6c3a04fc789f63f1a809c65109c140460978eb99d7217a2807c2f105e60af411185189e5f037479745c18b821382806ce630255402e0cf80c8a0131a142ce81e11dcb3b941ae4f138d0639542e0ced70b813b9677287328c773c4c31d50078232106a720c3791c8140162b183b8a00718a40bd83289e830cf419b89769e2b19ec3088f149e4f3c9c7a0500183f207dc1294cd58d12335239ec73d0aad3d4636487751ea13ffe02f82169ffb0a243a44ffb8ede1b0a7fcc61d093912362468aec9fef15942c74ff58ac60ef27f9c99309122bba7f8c2751fdf14141154fed8ade0efa7f5c4d902e2137a7f4c4d909be3f9e0b884a49f47090c7d14fe58a7e01741c84fe392ca06043e186c90ea539a62ad82831cd13f86170822c8433150410c4fdf87a20dfa7eec6630cb6191a7d0c5fb1f413f6e01c803316b13f6601180ca9eab075c7aa440d821e10327ebc52f008208226c9c52f0082364a206c5d708193cde79b87989f730f0c2ac85848e27003415b46d7856e1c4c36b47278e161c9a15ac2b51f721c42351c6a30e893f560118015018d3f4e00a802301893d462058481025d259621a85d112c9081e7a882069fa310fc1c04fcf8512081265dccbb0b053f3629f85569e533ca46664fcb80823d441024e3f806a0e0471f807c9f7701047dd4fc98e9a1b52537c301060e29ba7e3c5050b253f1600880cc9c430d3c1a8835304e6388413846c18e321b027e1c5050b153f0627d85050b1d3efe08b82c29c5f158c7174ebd88923af27dec05d00fd3eee7a88ccc9f731d0c1c04fb787b61e1a794c6e30e860dfa57acf290aad26567d78af513293ed600a83889f5f11f4240899895eb122457a4fa59d721f723a5c7730e951a960b486170d493e8e01982069f37006c0634f999672180c59f49198902122448c47cd8f9a08127a9c351069a0c4a79bc4e701ba06d270dce1b0d2923e647c82fd11f53bf60ad807e9df70d441a98eed8a9e01bc1174ee187720eec710c5051be7006c1174dab803603126c9cf510411337e24a8e208e13048c2f182c28caf1c2432b4cc1869e0d4c51d4acb869e0d4c78c4ac38d6a02f255ac3170ab639a251dc09f04e128d629f805d072526ce2eb810f081525f63ce86e0928f0d441a9893980ca089a48ec3470c261e5a435c1e11df921a67868204900f07ec0fc82a68bbb17842ee48038c2618f23eac03d04011cae06e8f368e47196c33485c88e2f18e47a687d48d271e4439584e10356124a32fc1cf02421a4a06fc0df01c200aa31fceed06b9183e2fc82f48c1b19e425684e0863b19746f982aa848f078c7a9414d8be2053416e404983d6038c0248fa30dd10126024880307f2396c6d040499cb601240f583f91006091c071809f1f4e084c7ce825b015e0d3458c89b715463ecc1858ab31f2a1c5c37f831d06ca0a3c19f893914290c76551825b015e2b2c19a828e848f07ac0718049013e3e9c7ce8807048e19dc7d9830b10060fe410980af1cb60d341b2891d10d221ac5158a351f2a1c7438b86d10ec21c8c3d68591063a197c11684fb0a7238dc4a38ac3005a03046c989c9099e0cfc31e83d90c7e33046de860d0c1e148436c8cde928f05840b7817b1392297c0e9833f0976063232fc65f002201ac7c680ca863b28ac12d8277147614143098335045a0c740b08df2923b0fe472d86ef8b223e92123c1eb06be201c40181eb01c6012404f8fa704263e740fd8e5b05ee0c2c28b86a706ca298c55a865b0aaa3e5458a871b090e1bbc2398b0f048e16541c380731d91201e4018e5b137207ac7d588070092027c48e894704ee15947d24947900607ac0718049013e3e9c7ce834d06ca24bc49cc0c102de2b0a48ec8071006256c2aa833f1a91201e4018f9d1285200e0f583f901c6012404f8fa71f3a02bc72d84891f660c2c48e81d91272251c4a28807100619e4263897d126a0cfc7708011005a0134027822d127a16446d585391df636f466085210c1a183c10386e50dad25f62bb893c9273122472d8939136625f47cd895e92fb15e44be49b387f2122472d89bb1f32257249cc91d02fe0fe4024809f1cb63eba48ecfb3061607ac24483f901c6) (q (ReplayFast.packedGroup 6 0x6ba894c4891f2a2ac2559d11b0d021f5c1ae87310e661c643da9127136e3e5455941af9f5206ba893c6850b7d44962e29124a13b199432e909c9daf3b5c2de51258abe421c2c751238912207a890c48313091c1616e8705053129ee53d89e5065a275253ec339065e29f253dc339065e29ea4d0cb0708f226844d2500f861a0bbc80750d5935a4354740511f86720cbc4a6511d86ea0dcc1d3511b9f5207740eb892e959b2b34198833d13c92b36566832f142d3c6e09184588e4b3de43928f1aa2333dec26e441782ea105a20ac41509bd445e26184e08c8b13443225115827e069a889c39508e944263409108a223035c06a8aa68e0b1c1438d510f84b20b9c12a510d89121f8a07ac0f509c1442e1ca8f74a1cb048c20f49118572439419348f991f20c1c18089108f9b1f3403f45af8cd216bc2d54aab89122aaa08cc11908a5442633a8ae4985f0f041e78c2e98230b4c337866d023630421acc68106b1441e4fa8abd066e2b92568c4af15a12c4e08c8142935f2c4c4d789b6962712242408b12935f11f44d751058a8e0e7a881c70d0431105e20b84a4a20319fc3408ae2882f128c20b84de80e303840384e098066382287fc42309bd3ea60f281d903be2492110c2211f5141ce0dc9072a1f313ec87c50fd95ce27dc19b8abe9f3f3da47cf50fb9316074c4fa4e679cce151c1d350f989fa16d287bc4cf09762be2875c66f0cca19b432e90eaa1eb159c1de50f38cde19b4878c09d0136073a85dc09d217515a62b48274a1df131452350ed814e073a875ce87045d43a60c980ca934311f44d050e785723a04872c1c105e1438e1bc837308a5438634f8458a1230de484850df8096032c86ec0230285435e24490d6a1b7051417a4aab89022aaa86cc5a92191435e2438adca0d30b048344f0983fa0bd2534c0d514d11e6e2738f090c2e1e6a393c727068541168228326a1ab05dc13a50d3836e0d9285ed0b3217a2a6a868c1c100ed433e1ca846ca19b157c2c650cb82de0ae419342ef83f207f4177479b8efa1e6a864c55f0b1d16be1ca90b08b5716bc2d550c785820c9a539c2fb14e543160b78e80a1830c3410d90c0a187199433484110bc9430615e82ee9ed30de41ba846c8d3f07f41bc85e30a310c3e1878f6904361a7a85fc31106c142f6859848912a9203e406880f0a31222e444888b0a3142ee0cb80caa1730e7c03682f4a16f0e7c1d350b583f607e483250b3890e120c4ad50b1882211b2857c51908221bca856c0f1039d426e239909b08d942ae05182749e873c247a18f38a1530cf44ea50a7891225420c7c127031d429626a8ef6964f0ae459350a382ae0bd2326c64d1e1d123610d825280fb017451a848d00f9428672d85908dd71bac4ae509f9d9a16422f8c3490be21c7c0a64a618912298284ec4d70c91426e0a8841e9cff086c18682528e830ae474046d785723a0434ac1c105e917560a382da8b7301f435586948aa7128c24e81751cfd06463438190875b26342448ae2835f139c2f7867d06921314270878d0f121e2c3c787190f2e1b3c3ae87b505ba0b641eb85b9035e052c2ea83ad0aa61d0419986d6a13312244a75071862241c2843c4fd09f6421a714c05d1c523f326c7c00702b130561c285369823047c0e74c0f9b1e305460783c31821299e533830712913ffe0198c9700ba345270bc15705e53806019803916c921a6020886881eb380407a495d8a8a3ffa434c869207d06ae244895c8323385c1ac418f831e06ac0c850978cca197432350959456122449a4e3b9d6238ec1524cd180d608b2663c0a1018d2fae6638beb078a3342578caf10af22bca849c57915ad4246209802aa11f01bc115508180d64202846c04f019541d62bc857b149d19360739074842f150410b864d0aad2c3658689b70906269a586c489090e2c32845c3a308e54226032806305e9421e1fa85b49b5700446d5508592b6420e23e895693b312242408aa08e9b15dc4ec46eb8dd61d34705508185ce08b283fc05d1c7d41f63038cdca0f70bf44a55077a0ee312a83cc48914550ad62e9810b056941de0ad8b82a0eb027c15247b79b8e1eda836d06d20e707240844e299c5201f2838c1eb06cd41be2d983faa0db13f427d866f20b2042407280e30b6941ae4af8489154941a60b78326a0cf28bc2bb8a22a0cb038c15250638f6a16e2830ca21145e0cc450f505fa0be330c1e58be2a0bf0f441e18be4a0bb027c063505b952629d41988a7ea0b306dc0e18108a0af0ca47c5817701951aa601a805b042e1aa403e50558206010c0634a6583ce0682526ca2d149a15f453250538e160ada828c5d302160ada39ec73d06fd413e522833f138141361628326801b003405e504b83ce0422824ca2f137a0cf451050478cca0c9419382a1208b029c13a504386ca06dc1934753886a1d4a103c521040d3f7e01d8fde9fc714947f150419eb635e276dc3351db528ce4a38a32a05b078c8164fcf80723f3a66ac34f19a93ff60f78ffc9f73149c7dc4ab585022ad218ec0eb06393ce606e8f389e1305a47844f05867e3c12712c34b1c4940fe297903e812b0a0c04a4fdb8d1a0d9a110c15304413bc619c8ef0992f00cc64b4219847a0862791c0411fb50e0e0eb8f2286d70dac1c147b783e61eda3a4c1ef0e9137f62748dfca07f01041bf503d8a42) (ReplayFast.packedGroup 6 0x3f427efc5271fbd259629289649fc700dc7f1513d8b8a450a89bc52f226d2c4e0cf8b12a21319fc88451018cfa4402860c68b217d42c62fa90c08bab0c042ea45f38be642c21f2c5a107c93f3e2948fcea0d3188c83450a58c3a429270bc5fb1c2d423e2a7908e880b0dc4202465f86ea197a3b6c4e70ed93d460868f509ccf4474733508599e208cc6564ce9846e33a24ecc9d9210906be0d79096a24334ec69983d117f1081e89f8305061226020e8cf27132906be1fc9121035e07446fc9143040e43e469e8c9f1a622fe46998285087a364a898cafd0912266a890c10303a143e630386091af537e60238e7c91cb365c419848111c9365e244847d1059081e1fc820695c3365c5708df904f6302254cc955153611fc54c5087a10e10f421f8c6ca1cf11dc2428956840f081c84b50b59af2180c6be509d8ace0ee2836ca7f216a273a823c555208d081e72d820694bb29742408942840f3ca417b81af062615cc1035047997e307c13d8d12840f074425383a31eea081a794c65d0cca1922103c207135d3bbe25c84c51611323629780411e512f765ee827f19193b76603823717e13b467688c6d0886317a768c447088a356a0e8c3f903a1345616282f48a93152411442078b2e081c84e89e518a233f640e886899cb112c5a14c93891211f44a04c519dba2aca5c6c2b913592e1623d8a5c96eb2e6c69c823d19d12dbe291805d1a292b866cb827d1bf107460e89096957b355c1e18d6694f72e941218cae904328843eb8a2a8f771eec67e8cdb046a2f423ddc7bb170a08dc5c647bb8486324a354c54707da16d2336ca7b157911e676e8eee840f1ecc23c87d7104107468648531074e19a41fa90f9009214cc28d865d0ae619b40d780f30cca165c839906d03a2079c89e8649094e081c16a82f321ce1aa2103c6650cba432432484a70cd243e414985330a62146c2af85730b2e081c1638ce5208e1aa67588471089a2b8485e8b0d0f660ce43dd9120840f0b4c71c8b7516de1aa45bd8ed12262081a354c6a918a2323a89ec6a722792b862cb8b0d0f662b8476ecedd224d2a1e53e8a8694f32a0c4e9832f14f12fbe142827917dd451e13c8b5097e72fa411a8bf2a28b07ac1b151438a6243225a7cb4f046e2d8a8a0cbe9047a2f7289cd139062544fe49e8307147d324e649823d19b52dd65ba8b9e8cdb0fe4336513d862624dc5cd8ce92252327a81fc10d08663a82786cfd71e1a40fa89dc2d522730b84169466d8cca19743368646a2633a148988ba2a25714b42918de898a32db45ba8033225233d46278c51225544de293852119b544d629185290a5e374a71ecd7d089231aa336c66d21912dd6651912919d92dbe5d18cad225233c25b6ce3d0a5a14bc6ad46a9847a1aa221ac5d10ba62eaa218c43516da2dbc2188b74886b10d42248433179910d65e08435177544a611a91288cdb19b484b51338ba617a2895c3810e8a1ac40ad807b00163a82843cd5b0882317a589c04b089a2c4a336c4fd035e199432e8e9b1cb6421c07181050cda1924895819f20560b548658312a1e73a145d1913116f53a168798e85191d43ce121823519e119b629885011f1e19b4733507f974609045bd4c63994a41fc651466d8a620e9c7ec8f8f035e3a6c2989087020a038c72d85010cde19b4631913308ce103c0e790f3019605f402582d505a60ae4189513381c619bc33686f308b23b24708906498c706bc74d90871fb2041407184ff0cde1994336865d18c6119c20f81cf09321922632c15b18cd318e72d86f30626437c16a442d98c6319c62f842d18c93f6600a8fd8a263090c11b8b88a25f2e5411b8b8699f717442f44b8b99f62edc5be8237171533ee67d8cbf047a324267dc235048633ea896cd091a9209e4656512b8cca197432485030a0213fc337866d1e56030405f819f032e0b4c0e7811b1bfe0b0a672c2cd05ea0c4a2e0c6830b81326e64d823d0486323264dcc9b046a3392894c05b1a2944962948d158066345466650fb80ba016c67750e58bc6439255ecabd13e937ae6f590faa23732b4684827d1af137ae6f58d0b04f232ba0d7c65d035e19943234e71a17a37b67388ded1a020a0c6a54ded84fe37b468549e5a236279287dcd011a9609f46504a6f94de253a55ecabd06662a1286bc4af15d941ee0fb820b00551eee342857b0f7616fa7d4ca6f20f51ece86b87b293cb3ea487d47bb8f721eec3c8873709c23bbc778832d13c944864ff89fb090a249a85ac32f067229d276cc333156d29f653e89d7065a279a608c017004a032a583c1e503ba20ca570d11b0d020d6a4bac2fd060e25d23cdc8a311be215446b88b511d217bc25c879a835f157c89285a915c2038c85a86650cba06bc0f380910212030405f858f0a02192412a819f043a30440154ae1841a163a559c68506b921a657084811315208658389a4875b14bc43441af835e449407185a90cba41c42b98e7f0122042412c825503a2084c17b86650cba165c41083ac8f6744844c543ad95660eb433e85bf0f661ee438c8791225213844c5496f85fa0c1c4b841afa24a02442af85b3015e16a432e90710ae619942c7851b041a39fc12c825505ee084c0d78821894e19220d7c597035d20763418ed90b7d06be55983ad0cfa16fc3d987192252262c4a7896f124a260c4c08821103a)))) (q (q (ReplayFast.packedGroup 6 0x18e2123c725094e1fc40f18d1d117a22ec06b83ab048e15cc1f18f7107ad0f8e3ad875f0eca1e3c80983e2848f347445e88bb07561c9425387f103c646741bb8c2d234213843c786bb10f202e46188247183546863398ec0985b009c00c80c68e4b1fc445d919d004e00640638d1d117a0ddc39288c309560eac6168f71817221e2392c37706f218947978f71093a22b442681c30c3a3b54467825b0e49091e1458246a33f11bc4604803866e200a8cecd1d07f5466e1d588b89a3b16cc68e5199915a18446dcc625118534761ba837701de0fc266cc1c10372068a376c6ed1b72344413e8cbc8ddb34743768cd89a3b09e41438d1c9e5f05c47b848d386e60ddc61188d29e17091c7858f2ea32f187c324475781de1d5a8cacdf51d75464e0b58135034546460f481a2a0bf15dc40e4beba0be2faa266c4cd13fd463e32186410ce1446688c84dea31b0f9c7fa4a078956131425e8a06a3173c0426e5189898e076477c4c2198422f9401d8cc2984300e40208c20a30f125c3155185898612f452d455f8abe15843385183897e293a856d0f12159428e85183649f4f06e40e48fa69f9714bc7e551379cda14642b286e8959f120c56745e58cb2179289ac64108b9441e321845ca1fb157c2b28eeaa1eb250c2438a56959f122449f49e7a1fa43d44f3833d159d43d6197910698ef3db487a8c76a14f429c5474cc984da16b47754c7780ea0a9a551d135226e33220d5c1ab154531ce8c18c73087a31da8c1c43f088236b28bfcf6d00e9324e209845894bb324c52e4d959496122449e4d919b2210a46ca517b8ada0c9a882c4df09ba431e24a84589cef39dc26f50718aca41c275ec52b1d7942be1ba839b215d428e0dd82aa9ea314842a0873c996b40d40654985996a180c65b429985322612215c42b1ea11c4e18b871304c941c67da827301460aaa7ddc52f1f75169e2d39104a0c7038c1554fff83b212bc2704fef8af6131440e4f778aca40aa7acc6891d813b0e76180049eab1f2c657828518113cee2fd90a28e9f125487246cba2f63ac2058c42b016113de1df8fef06e33fb476983ba814b02941f583ba8163056c0868371006e01742308f3b09ee13cc1c9874f0d961ac4007812b016201ea79dc15b021a00dc02e846108161ddc36586b1025602dc03d497b892a107a360c1470d8217524aac2fb18a106360b1833703191f4e1218ffe89d713ac79d471b8bba0b0a235c45d207211620d6c46b073d03f60f381a281ef03dc0d680fc8e0710ec21c8c6c8ddf19ec0b284bb1ea916ee25583ab09c23d64249429993260a6447f85bb134e25543778929134a3c144d4857b098a3b5c2aa90c1127d16ee14c86ef11fe24a44aa80b503aa26942dd878f0d76091c1f9899e8b7719fc8bf84e086c71a341b042d98c46431a14cc95500920a6412d86ef1252259c12e897b1e96400c4d389a30cfa167c16c89a90b760cfc2bc8f9d1eee24fc3e9855520c50b667a589a70b3e19f414c825b03d61a2c5c6861f135a0d8c8388973055e0bdc49f82150bde191c2aa82d90ae6418c38d4291817615f41484299853207ac7d542998532396c4d44299853225522ddc6ef230624a214cc9731e96269c7ce893f0af219dc02489670aaa08542cf82990e0616ea8c1c4cf1325460602d8e3f8a4238fa377c1e906be3ccc188893f12aa3b344d489a70af21bba76bced71ca9186e30d8f389e9b1a0c7a650ed84e2028c876517f891213144c948b9917622e40154827904e20940154c418a46080a61ecc3d0c0a31028bec563077d363e6c781ce958f1444281859294eb2b1c549833114e92b1e19d832d158d3ea687282cc94df3ea45374de98a4e14842958de8986f109c21e8c36962315ec2be8b108b17143c280858a853b07ec14e517b8de61a9a8bccf75211e385a176c2bb05d945de7a281a0a2eb24ec2e440bd806e060405e4cbb8a5232ec7e74fa986aa3ea28b9c1dd03c2240a0c3c18717ae06145fd517193f62bcc2638aeea2df118451a516d8d1a17228b4c1b906cd05e60bc9168a2cb010c8b246e78faa00f408586e6a2d705ec3148326a2d305d401543b7881e17cc5ec846f0cc617dc0e085950a320edc2524f038c3a1292312c17b1e05188631086250a31437600990dca2cf00740a14e95889a3a528b2c0a10055458e3458360876715641d945818c6614942c0412d81ba04b20c8c1e503210b762f5866905ba084c1554fed81563fb28b0c017004a031a6f8cdf1045d393e7278208a2bf17dc23951578b520ec48ab82a6a2bb01d48ac83bc9acb35d46b283cb1809176e2ef85db0ce1456e7fa807522b3039c374515781ce09da8aac33b06b5454e09a813b1d5d3aa606e8ea88c7f168410a87c88107078431f80fa8103020c0008080a2a314ac39c85d31d7142166bb84371ab533a66749085048208ec647514f8a9619c28a6c80700563abc03282aa853b07e4156412d8b421cac096829c8caf139c1a585a10cae0a727e1c63f01f13b467688d551aee11246334d6d89f63f0a674cd3919d2327a219cd551ada10cc633514b89ae192a099c6650cb21722096c76b0e0d00160998005025945260dd83b0937f0cc44df4feb9fd6299426f41878306061c62e4a379382291419b8a36a20f0cc450c4acd959a441a8a1c6830cf22b9a89fcd57180e0f146b34fd18062) (q (ReplayFast.packedGroup 6 0x7363c9864f1ffd06fe463818d119e091c46088c3037e02bc09381cd119622543f880290042009c00c902d095622e2123c1bf015e073446587f1024e2254253902d118d06fe46381cd11961fc40938895037e129c81687f1031a233c1bc8455118637f412344558fe211542458127112a073446587f1094e39543c48e331cba096c0c688cf1176136c3528f2b115911560c688cf09ae091e45d80b7109906fe0e688cb031a233c1b98379118206fc4618573048e12a422988be839b00a40108027003222e40e6858a861f0ddc1bc8f02839b231c3f881e3024e22541bb837910f202e47908f0b0d6e09743b288ad1e7236e20c6c18d117615f443c418d91760c3c465818d109a049c44a81cd1e5e230c22a87890eca3ce42c5c3f31179073631681cd091613640c6884d08eb04fc74f4455918e130c33c845509c1073646388bb098607341bb83791186189445684751df20cd443c4475918e0c3c465845583c60fe43f8430f9176231c18784a7024e22542cf905f03be208a187c5b7118e0634426862d1e5e230c256858b1ae9091e09388950b3e1fc40eac1e3103907361bb83790c2646620c6c62d039a162c1f9818c839b07540c681cd07ee232a0c6c8c703b219e445d84cf024e22541bb8379117a13843c4878b0eca1b3c3d68f390e56230c31288ad031a0f2c40141d5918e076433c88bb099e05fc316802706e600641bb83790fe2031461184e109ba1e2c31286cf0ebe22b20e6c8bb024e22547c183f50fe1049e0938049039a213468e88bd024e231c0ec8879117613141fc88cb0b3a15ec40e41cd824e0fe4093804910f2347445e85010a1e232c0e688bb0b1e15ec1bb90a5118622ec1d58d68839b34740938049117a232c43c802900421404013850f00320ddc1bc88cf0b1a15e46a58d69066a22b4312919b118506fe1b98377184622ea093c127039a06fc0ea82471e661154187884088ab1a3485f430f86e60dd41188e93074d091e123830f09122152187c84f094e076c16b80210a120dd41bc8e731d761d6c188865b0cba08b47d382ab08ea033c25984e10f1e1aec187847d10cd0c3e0ed807901f5091e42784a71a3a200441488390b3a39cc41a83110f9620220eac1bf024e073442784a708aa19d434581d5061e34741858847048e0d9a33ac675061e3a4c88e424783b607a4428884110aa091c42c484786160d8a33ac1db1a3a211c44f88a903d219d4739831110c601e44368f31114921b606b859d0aaa395a22ac455102d1f2e2aa8f1288ab06fc4008455024d145e174822c83ab3b3442341bf837e07521a9c4e71051075642781d506a602dc43e43539a3a220444985130a02143c2848f81111507560bf80270032030c4278d1d016a07541a988f283ab02d40bf80270032030c0ea88e106a70cfc5fd41d5816a1404287837306ee30045fe8f8111ba164c1e18c08837f05fc09381cd109e009c00c80c306a602d48608e93037e20d4436807916a506fe427817f037e009c00c80c3094e458c1a990c11d5a1a2c0ea80210a123a4c18583650a2e08b40dd87cb055643cc2cb881d10dd0d4e42781bf1a3a4304284850f0a02144c44581d5094e0d4a42fd14104862fca28bc0b51c622d5c41c807910dd0d4e28985010a1e1424440888f101e217c123c0d71d1639520dfc36321821a2c1b285a906a606ec0df8247076219c41748516909f44343fb47f3836e0d9a22ac1e91f5507360e684548fc71c647ca44558fee1f8c24290e30fe50736093845503991d6e33e867f11dd12ce41a848111cd1156259837306f204fc22a44b39e5e3b3428080270a1e0dcc00c8377018e164c4698c2311aa237425985e71aed07360938027003203140e646398d7a03ea151cb57228e2d32123c0270a1e199430f82770dd1073642782470a02143c44e88c10b1e1a2c01085090eb6073431c83631e623f848a441cd80520084013850f0a12455c13b817d045a3b540dd81cd03920d9c17482a28eb7009c287861f04ee1d6c79848c186ee0de47fc489d8a02143c2c9484f86e60ddc6118247109e0dcc1bb8c231d5a21f47aa8725816a2fea123c37306ee091c39285010a1e43042c9475b83763b52392cc2311b20f8e3468ec0848f091c2db85010a1e163c1f146398d16434c74043e386e60ddc61190c111b9091e2db8d1d0a02143c1b983770c5a1634611887d11a2213c06b859d1cb1049e46387f11a3a22f445d837306ea0ddc1bc81e30e4a129c12388c30c4a22b41f18127119e19e430984e10f161b3c3d6875b07ba1d7c42684d3117e179c31c83c31b851d7e05b818c8eb71c9425387f11a3a22f40f18127119e19e4270878906f20ddc12388c30c4a22b4273891d06ea0de42f785ed113a3e84460412786f20ddc12388c30c4a22b439284a70fe222ec6fe84d1109a22fc05b81630cfe062c093882287c7091c4618725094e1fc40f18d1d117a22ec06b802700320ddc1bc83e30eb60f543af867918351d7e3f88d1d117a22ec39284a701ae078c1f1875b07ae15cc1ea824711864674013801906ee0de4270878b0d9e1d7c60dc8cf1bfa134406288bf084e30aa3afc37906ee189445684a7031a21347f386591d811d6e3f888bb03c61c94253824711860dcc1bb8379016e213485284d31fce233c45f860b0cf213843c587ad0eb60f446a8475b8bce) (ReplayFast.packedGroup 6 0x120444143598a06144400f8f4b0b1a0d6231ec5030a22007c7a5858d03ee07ec6f5888c8c1b07f40fc81fb064a0c8c331869489d33e7400f435983ee07ec6f5432b83ee07ec6f58872803f007c151c1f703fa0b3200fc31106560d3414e81f70a0614440fc81fb003e16346f5885d11221fa4446867903c6389c72a8f790c1a129c421888503d213a40b881a31ec243ca00fc32b003e08d62448768803f1cac11a868d053a007c00b835901260a8c31e875b0eca08543af88708ecb229c19a889a8eb707dc0fc81fb16ee09e45c342a383ee00940fd801701861d9415183350ecd0d6614e81fd03ee00940fc81fb002e0c3c19283230186198c0e0835905ea1d6c4388215114d1d6e14e875f067e0854422423583fa07ec3b687e90ff208d419f83350eb508d611a87e68edb0cac3b6848910091db603c8769046a20ec19f83350ffa07f40fd830f10311da628a85030a22142c4074767909202d43f6476591221fe40fb802503f6005c061885b016a0a8a3afc1fd03f6217419f833510ca0c3c41f475b8fda0c3c3f2432b91e20cac44481fd03f60cfc19a88b3061e214a195c32b111108d600f81f703f2005c6508ceb012608d45ce432b91e20cac476872b804a005c79980c30d310cae28185110b6e15e42c68d4a853b0cac0fc81fb20ca0a7238ec4890ff91c560fe81f91e76145428185110a16239214ec32b053a0fec0fc81fb1c19020e06b80828deb131c77346d383ca2072360c33110e91a963528843065e21d2352c32d06722122350c88d11920cb445b45b390be2d3c5a6429d81de16cc14e469983ee07ec7c34693898a3b9a195c8110912225a0bdc17b0655175e2aa85d68ceb1a1c041463d861639ea31dc6630cb61fcc1934629a2fe4192312c327064615b480b461b862239ca2ebc1e50b3a11d22ddc19f01423bfa2d0c4f12035160e2978e2c8a1f00fc28745138e06319a287d00d0701142633d863b06ad10d621a8baf0bae2f32280c43d08523722212c439086e10946e54187830e3aaa195c1fd03f618a419540f583b2131405b80f489cf131c31e449f894a127c30e84de896730046a883d11ad111d63428ee487bf078c79243798b3e186c89343778cc619221bacdcd184a0f246e2412789ce049a1b9c59f1c550da60ee8ab286b32fbc5ee4353835e418a1a4c4d708b50bfe3df8cfa85bf33fc64f827b17f10b763468e7a831b408c3df41278b423cda00cc37306f2006409382dd08a61892093c37900320dcc41a848708a6160a06dcc8318fa109463d40279e9a1ee200cc019004e415488e40219b2210f42138d9a8033144c280850f0a12008400c8d9681b30cf47734019804212241ba8f690cd20ddc1bc846f03920fc40dc86630382129406c8021106220a433f8ecb100200640ec83df02ca0abc2dd83270c2e206a06cc02109061892014c5551c55008625980d90042129c1b9837506ee0de47b4846f05fe196c3318669038206e40e48835060212941f888e911be235c01483ab11e6135c42a82df055e3a0422c88b5059636241b3818c805318b406c83751ed20ddc1bc846f0cc60704252802881b3238c243883480430364352802081b311f4010402988ea1372010c0d9003300a401080270032209c24488d681b30dd433a8f690cd20ddc1bc846f03920fc40e08663094a0bfc1a481451f420d6425380d90eb60b74093835302fe13740bf837706f21294157848911be23bc2ce8e810f3503661ac86750d2605fc1ba8f690cd20ddc1bc846f03920fc40e08663094a0bfc1a48145094e136c2118353028a0dcc1bb848911d2237c1d58c2102ca138c0e9834906d203643bf87810f0a1c643b486d31f2a1cac06b821311322dc43fb40d982ca07d43c9848f0ca6043c4d9876d0eee036406d800e86a707d41b4837306ee20d4418882906a619fc0ec816507563ffc61087890ef61a8424780d901b6043c34c89b28d27049c16ec487090620d2093c3751ed219a41bb837908de07241f881c10cc6129417f8349028a17ac25386c1106a2004415883110520d4c33f84d7075620f430886930e3a1e642d08813024e0bf416e46c18912215423a88e286b30d6423e86a5890220d21acc3590ceb144c280850f0a12239c244882c8c9f10f46a94625891220aa2c5c0b720590d661ba837908de06e40e083590912120c41583df1d9620021efc4a702fe0b7a1acc37506f211bc0dc81c1094e20d424388e31d960b7a17fc37506f23e8440b848911450b7e16f837506f211bc0e483771ed219a41f881c10cc612947d085130a02143c284848910aa228c47488df03a605941a485d50602138c360871501ba1cb444c812706b20ce444542df86ea0de423781c906ee3da433483f10382198c25281450bd63e8422f80290042009c00c8831102e20a44008835104e07640b2867f075613842dd878d0f12194c38c876505b60b7c79c83df05fe1baa2c1c48911c5071e0e3867088ab0c5c15b86f51cc90df634d837c861f05bc1914283801e1d641da418d865e0632123c1af1dd5073629382830b061f1c3de40f7817203da0dfc4ab1e8506360df80290042009c00c83f511720734461818d119e0c3c0e088c109a222fc463837506f211dc8cf41cd917a231c0c688cf024e2254013850f09560eac79c8f430ece1d94456877d0f12073442682751e55))) (q (q (ReplayFast.packedGroup 6 0x163a3c9c5310b1d1e160088f9a824b049422b47839e82248c1988924846739fc10d90b104160834119863b8a121882273c677067e15e427342f1861618ec48882f10cb245a23c0c0131c991dfe241848912cd1df656790f48edb423c7ba47138ba61494319855b0bd21efc6e3870b0e251da622784088ecf400c161476587a635623afc4c31dcd0a5e14b865b0d49162e262858a8eb7103c237447b9532439c4ad847b15411cae0368fb08e3f1a0c779471d816a21aa38acdb3078e36da387c0ab0ade09d2382c16f01f91bbe2ce857b08f103b6076802a8d9b0ce477346c1894e192a35ec0c114c91ade7c781088d4b103c7bd84d121a10fde050804f018e14c42b183f70b1d1a86000800b025d1a667e483908d2b18743234675813a43a2328c1d91fdd1916261905e8c7b00c477e45478a8e453a00cc019226d188600c8f728c1b00648b2460b803218821dbc019076d17c600c917482f300640bc45eb803245da2ebc0192299175600c8e348b5f00647a245ab8032454a2cac0191e0d163600c900e8aff006483d454b80323d2228cc0190b5d088600c82208a2b00642d54511803240c206fc01901bd142e00c8e108a130064736450180323ad2277c019127513a600c8dfa89c700645f642118032084225dc0191bfd124e00c859481170064045402b803200aa23ac0190a310f7e03a8371213a45621accc9b225e2de2195c313126e0b7a0e3c1c5038d06d627f81b4863319dc7a742ed860a175a151c4390a010a5e30e8644835b152c0d6425d83ca45ca119c14f05d907f6343914283af0064149829d1d5d06d628390e082d313942f8415f89963bba0a4c24316dd030e7698e3a804b149c2bf401f887e3b0a00bc29d03f6052400b8f3f0185005e0fe81fb003e26b400b88750292458434c401783fa07ec00f89ad11660a740fe81fb003e26b400b88b7054622ac2cf88af0292079423c857b10e9005e0fe81fb003e26b44578149002e009428883f71e9622cc1de88ab214a22c42558ee6829305a443d85110a06057c2db858f03fa07ec00f89ad10ea005c0a4829d0c96129c26a88851e860fd443f416982be16dc0fb85030a2207ec2c78dea82bf052400b81fd03f6007c4d68ecd07f21a820a4c25d052e075c196815f09c605a40f0829d01aa0d2c0fe81f9101a1a04183835d0e6a06d40a3814910e63cec441415f84ba075c196801f02be1a2400b8ea71109075e0eb823285f3078435b86bb1c661ccc3e4865106b90a5e0eb825d0fde0cb43f4425d83fa07ec00f89ad0fda07dc43a88af22c202e411acbf504f22f7a0afc017003e3b340af41d7803e3b3400b41618d060f7a0afc16102be075c119d1231189075e00f81fd03f626b414e81f703f2075c800825505ee0c34039829715661cc439a87190d7a08cc11a88b30fea20cc7c283170ba908d614e848909de1f82119c815091222820ebc01f03fa07ec4d681d70e2a08ca0ebc1fd03f6007c4d6829d03ae22cc3f6886501aa38520ebc29d065a0d640eb4233853a07dc0fc88a111361fac43081d701aa08ec742867482c323b4244883682bf007c0fe81fb135a057c45b81fd03f634ac18b8d0882bf007c14b81fd03f626b46958d09062e1c54455889b10320bec14e859f08e9005e00b80c3846a222200bc15f03fa07ec00f89ad053a097442481f7004a005c0b0833904f209fc4558e5b01862f7a0b0cc110d31057e00f8025002e05840af8e5b0fd2030c42181fb17ea02dc43d415f82c207f40fd801f135a057c43b416183fa07ec00f89ad04660be40b088aa85f307f40fd801f135a009400b82a301861d9c5fa423383f608cc1998d008547396c00f42338466007c14e82a310ae167c17c832d10964514188830b0ffa0bdc41f8845042a051c2f7870485f307ec68042a383fa07ec00f89ad1e96057c4254233804a005c06182330e3a214a14ac59f0d063d1c72e423386661a620b0c1fd03f6007c4d6815f8d4a340200fc01f03ee07ec5638dea803f007c0fe81fb046622440af8295067a0c8c0b7884282bf0a8c448823302c2145428185110a16203c18681f703f2095403982f703ba1f0439886cd03fa07dc439814702be04941694233803e21da0b0c01f02c221da0ebc1fd03f207ec670831719cd058642e8161003e14540fb85030a2207e4285889110ea0a5433d8ceb166a328411983570e6a1cb40eb81dd101d0a5e58388c503be207a14ac6c110ed075e14e834b03fa07e40fd8ceb1a02349410a8297052a0c64439891d036a17ac86d417b9efe13820b0c01f03fa07ec0bd832506461834305816102de075c4668871114e23ac42d82f9065612ec24984b911b512ee3c287371c2623c2195c1d710e218344538315053a08540fe81f703f207ec6758c8f19c2339c73286f71b8e1c3c36d832b19e9075e0fe81fb064605bc0eb8842865738743c141d7803e075c19e887683af0a7419581d706b3085442e432b8c1a21ca0ebc1f903ee32440fe81fb19c60c8c0b783250c1605ec18a801f10ee2174442884305f212ec0eb86ef0a123c5401c852d1c9e39a200fc1fd03f613a431e801f06b2224433b858d064a182c195458d8c7a0d644488677003e13a443a861306570a7442e82150b3e0d2c0fc880d0aaa17bc7ca8b2d0e3d007e2818511003e3d2c2c6832b03fa07e479d8359101a) (ReplayFast.packedGroup 6 0x43cc23b4aa1892611c22b8c4ef0ae1077e0ef898095332a645ae83c316c92a661e883c5179113067cb9171097e13045014717898613144fc45018cf21c5a275c5890d12140410884ea9427256c1838a84929b041c08081ce84471a247cc81f9044522a645486708323253c4ad894d032123c65098a84877708a44788226815302a41dd4a75817e030401541c7838e253a0e2c1710389297e24b84d894a712244a4421594e208545354191944e0642519c2b921a9289e4af84c312a125364af83311299284e8548aa4940f04d409d802a9183447c48f41c792be0cf448f41c5838a071c0b788c093fb0c4c4fdcf7513b127a623e8a2693c317d42a848059f3220123b6c76d1e75277e55d833313dd271e65e8bb5048636da4d9cbe704fe32624d5c28504f22fda4d1c5af103125be25584c5138d25ae196833913c109ee6888c1d04f632f242cc351097600ac0e7811f05e9195e06e8656895b268c4d284ad135120264048858896b1e6c57c8aef096a27fa3cdca070f35259e26090ee919b297c25c89c889db13b47b7415182a223324a0c5f308ea229e2fb88a686fb160c1be493b9dba2f7a48ece43173d0bce68a82f29233001c09084589203148c0198900922f12ec18949119eea2652481d04504e124061218e2891a31174843917111a2264a474c39d0055238e47188e913be0cd44fc48ff80ba016c67c48fb860a262a479cd31193e0a1c69d48f189f63f1234ac69509bd09ce1dc88f1077509c6139827111e313f400980cc91df35245ce823d19d523b667f8d3b050234c2475cec10ad111a6234845891d30cb419d89e891cf1e0c49948e594ea2adc19a8ad691c70ce419f83331581088e11188de846b3e1c11a828504fe32522f0c5e1059923866988bf9050a327a46fc5870b12084445948dd9eaa32845fd82891a95236e28e8d5891b3037c82548d7807e311246acc0907862ff2469c529225523466328ba09137226c4b78980919f119433845718ae211d2466c41308dd105620a84dc91972aac4b5477f8efe2aa2464c0a107e1231e2ed84588ceb22d4150c04b0ce909461508250918b04e401548c388de17f22eac0bf0ba923062af862a917f1e0437e48bd902a032a449c01b112522ee0de81cb0211197e32f83a6917320ac113417d916a20540be48b7900a204a45ac10501fe073a459c5f50ce1218600d886091633db41fd401f807e007a457c3f90b2122b6402822c915707b418982e7039d111622280da90c3004443048a989d617dc23a48a787361542446c88d156122961d383f31d61228e0ef88fa9133226447f48a1874e227e1ca89a0913b013482e489b860e0c0455648998912245a2fcc5331fed17d62fc85f508e91fb648c87ec84ef09dc28682c28ad715ac338489789fa40aa153d071054d22562b284749127008c0ac4891872a0fea447d01709fa38da446c3011315222e19f898e911316b4284906904ed22160d790cc8147028c078488393ee0ccc55f487f90fe18243038dbe8cdf198433785c880fb00c403e48819d7204c243fcd8d0c06362a43ec489155121ee32486630aa2084243cc55f1036164a43bc1ad074d21d62fe881a90e741645324871935a0024419486f86da0dbc6d7486d802e070c0dd85ab0341145e2a6851690d71a2484b85c890cf157c23a4865893e136a427c533109d218e0268e4685b3005c10682d890c300742eb485b838606ec0d148578b5240d442b4811833a065c0e746c79022383c26c46ad8d5a0cec19c8a0c8d63041442d46ad95be0cfc4f7450f8d5a1b1c002400b887e056c7e8850f0e8a002c358485fa09e0ce419d89ca90bb1774169485b8096142c33a882a90b305640e7485787f2213242ac5310b25214e29f873c90a30fc41fd484fa1fa163a426c04f018d212e027905c909308bc409816f1f1d1cf6290873c908f0c347764845902a031a421c2bf0055210631886371a9920fe00e8420907b046c0ac483b9ca634ea41cc49308dd20de1448559197520d630584a282e705cc0154833841a164a418d00321c90bc615c82f08ff311f43fc417784d205dc78e86e8905b14c400c482b80d6019c0e7460f863e073a0a7c60f029e1082414c52b1d8d1ce622487391cc640ea413ccb11af6090c5d34221861a0882285c1050a151cae59e872a90472cf47af4547967a151a40fcb3d2159157e59e855e90372cf48c74819967a363a40bcb3d21d91c6e59e871a902b2cf487845db967a176a409cb3d1be1204659e8cd48bbb2cf42ee465f967a197a407cb3d1f19142e59e850a82432cf4090480d967a3cd2404cb3d1cdd201659e8e8690072cf45194007967a001a338cb3d0ce1073e59e81ce89db13b483f4801978a2ee41e78b5c87ef02841fb8ff488ef11dc4008a5708fe294a400c485170911de49f894108ee250a3f0ca130fc11ff610a812c8ff312244d547a18dba1e847e647f782b63af2358c6b10c790b6616c84748feb0a241e883ac8fe700ec1c047f1804609da3f6c90308fa24023a5c4610fda1d2c4d947ef807e3b0a3f6c4611c1517b62969132805317b433e80288fd72b444f547e9827e46423f3ca4f095a2922254c7e7097e12a457d47e795e612b457647e5a04a265a3f0c7cb140612b44fe47cb895e131c57d47c183ca11e23cdc79b0982435a3cdc9fd095227ea3ccc50d09fe)) (q (ReplayFast.packedGroup 6 0x1e0474c8c77019a1c3c27e8ded08d642f20dbcdf9020f0234185806105520b7c25981b7009224e43878ae1217a42542118106836f0aa403082df096602341d181b706161e0446e83fb13b242f484a83e908460bcc49c81078a0a041c6c98cae85e70dc47b688610a2e2f6216fc2df1e7a3022154c08d036e42841d1808d036e0c2c3c0834d0f321644345836507f606e40dd82a90ac645f41f4858f0c3a19c427d86490bfa40e423742a987e21d5c334854908e60aa2175c075220a37b41b042df87860d8a083c3d11b262f7a080c9dd13de24a4505895513b502ae0d7881a811b0c4c04682cb008e01846fc80cd09fa0e8c7ba84a30bae02ac116408d85e60b7c043808d06260d4403081b7002e1a64083810107460fd4003802b05d601d440142eb862601840db859106a206bc793881b05d625340538803846a27f234cc591035e0d4489d906310061a6479348038b220d44387823506c21a6616982e51035175e23589a0894724ec1e042df85be0bce1d182f286c70f2c5fe4361a10e11740c381a713a50bce1898f7511ba276216fc2df046a0e8c4fe4275846a42f2049d10b1341018e02088b080c30e9403082751f66128c023806104ea06dc049806307f62654725865b06c109d603081b7040e365469c8555226109066038c691af634ac6ab81810c66188a030c3a50d320c2c1b181b70946011c16582c516d6033440184fd00c201240838365048219644818dec80c306dc3c082f30126018413a85d71e1d251e46e90a684eb090413a8dec89470d8c46e81b7094524de4ec81512179128e12084a292231c3c57044a3a082128a475ca3914820cc452d4703a10a10f421c8d548a271c0c28984411aed23567da8eea8a0b14146ab480391aa35222a7c48913fd0d8e1b188031cb6153a470d0f911d5200e0db83631006458c2c848d5980e31a40c08d571a5635ec39c8c688baf175c32e8665208522fe6038cad050a3522458c03b17bd22b66508c8d1a7d200e1b1830b115a0d8c0db87810dfa3ed42c8861f0d16200c45848ad9bf208d4853475b8aaa28022a7c1b70b21141667682371945128e6ab8f0d19590d8e1d28699040e34cc6fc8c9f11c23c32179c0151d19030e847854f01850b7e3c08df9062622fc7da82b905a6011428280930cd23df2120ca910aaa288a0dbc75b06c60fe41f981b700ea0e9416f88ad0eb6303c39183a30f02005c49b84a31eea120c3f68a5d11aa09045f580471d3212ec17942418482364c6ab48d581722354259475b87f20b7c0db87810eb6244249dc603227d24461fc82df115a0e8c1898f750fda1c8c55d89fd208202e470c48ad915a0d8c10388eb9a7a180c69c48ad85be06dc1fc87810d321d6e34688eb22d91a661d18911062514167528ab287930e3436143c19ab635ac1e28c0a85bf0fe42e28781036e1bf44308093008a37e416a83f90b8a1e040db86fd10c2024c0228fb5159637e42e382df0626428c169832111590b7e1fc85c50f0206dc37e8861012601146fc913b05bd0d9e1b383c1198a0f245f143c187820f145f3436797ca330c1e78cce8657116416981230ece10820dbc1b7008e0fe400b8781074637e43918f9f045b37b44ec41b78d3208b41fc83f3074a0e8c3c081b70a0a33a46ca909506562b8434683670efa3fd42e281b903d217cc79388a70eb60d2c26e41b78d3208b41fc83a306260aa40db8723127506de1fc8781074a0fcc11682a90d320c4c1d18ff50b8a229c1a6801709d63ccc49d8663046a3cc485381b723163c9a49dc47303723cc234cc22d07f20e8c3c08f7505be14140238df90e460bba282c3f905510b7e1fc83a31eea0aa40238df901261c8c1629088855327643f68a5d132a02e449d422d87f23a6403283f307461e0415483bd1fea141457089fb04590aa61fc8e9900ca251c16f8e89055215340dd81c921161a647ed832b13b11a66798831285bf0fe41d18f751d320e9434c89d905be1fb452e8995227e02e41208bde8d330b841fc8e991d4a0b4a2aec55d0d312ace3c0804501260bbc1639088956306e40d0482d802e20b2427c3f9109d142e07f850a8e3b0ce438e4233861a08ca00cc017003107361e881cc92ab07744aa45eb802e17aa442c4c51565201e1fc88848e7300fc39c47cb898a1f2a310c8070c410a4619f82908c4711248a841b58a1a06d2271c01709c505de3118ab081cf039c0bb41ad80da06b21dfc495089613f41df802309fe107a563c08f01122b0600b802a869716242c3801708e90a0e1b78282824f0d2c09341cd8ab607324aac59f12a91b4e2ce86d2957f1a0c2df4217847a085a55dc3130f02005c0238e99122e0bca55bc4c115662822078c0f1039d290e6518d5905122ff24c4c0431f36024a4c1c9d90be642f22b8c0170ae123ee22c845d09a610822cacad7098e27aa251c8fb0b29111625284a30896137a217c42f088a372a4bac4570711250e5208307127d23ee18488fa8b2b290c18389428933137c26e849908b10bbe177859492c312942258834837f26244bb898b12c206fc4c1488d92ea223251ecab3142e13245044a3794ba1df47cf8471073a424208fc11f039d270600b80de937f26fc51b833d065e28f24dfc9cb137e2702559c4cb099e2c3a558c2c106492ab686184ee90030f244004aab961e2b241988adc9553) (ReplayFast.packedGroup 6 0x157c38488c290630d44172855e89b3137c26c88311fcd126e4f289af0bb6167c24d8cfc966b08f462745498d4e1d5c2a44b2d87423dd24b7c017074225bc1fd4b179c32301a41ad00702e220d2428c3a110a12c3e6a08ceb1a8a1d2c6924b07974e180c5d1450fa262143c4bf479b994a3f2c6a7471788461c5a327cd571f9632b21e0c3c10f3610a43274aff9aae0eb465640918122011a08cc45302321082465ce45173d12e657f84b9162d176e2ed88ca8233046422e450f84ba314203fc50f00fd2bee76490f295f3194c40e4af59e4e2712568cc8f1b2633b24d1c13b134525a648c88fa8de311ac45445db88fa12244b444b5a1e62972213c5db09690f0621383c10852354a1e2cbfb1a7e0f146a143639a7e353421e836284071bc46238c5718f2407410146f19f960e0462186f1189123fe7698fed0ead053e2838e41029d21be82c8ad114c9211e6518d5704862e7a3cdccb11e1a356a38bc2d3106235c2258c847211d057e3cd84b102bd165638b85948fa73f2c6e087d3177920d674190070a0e20d2078c82b05ce03c22aec86f1a9a35245ce8d011a4a33ac6a08d430a3e23fc0f985d30a82157215acd4d18ba352469f8d250a3e0ad2579cbdf1f962ff2577c21b04a92bb66a686031a912b7e5b48b9f17321ce45d343ef87de0e9a56ecf3b14b92b4609b813d11b12b360eb86e8958b32ac6b982431741280635483a68fe7167c24d46a39602280419b8ac48a5b1a9c365844d227508660ad903e840b2b341028cbf192232e45be82190d461fca102cf230a5a08122a4d08f044e152403383f0959f1a9c8578eb092df03a41f845b58fae12240df40ed8b6a19c2074c0e901d91aa62af86a90ce108161028fcb0db636a467b9103176506d616381b4919b25bc4664acd97c23f2c60c48f58cba15421bbc65b06ed126e47a8c5087d7126c1f5466b8cd611c2213cc37084e10f41e28ddc919f066c0ca81ce8b6b20142da45df8c82177c8c344b59d2a125c46784b4959302b42494ab795922ada4e3c2110c9114b62c1852d0a463752235c66508d512d62ed8e82884b271c65e8fcb1b4d0a8e21282a282bf1e6c0af84b4959310dc21c8dac95770c4c37989a085470a8c6e884271bc92ade6dd843d1b4d2ace2cf8c50956315542de44cb9b9a30e41e28dde896312d425884cb14210ab600b8177064614241564aaf956e45c2556c01122cd0e5e1d3839707f51fce2c187f28cd7198c334866b115120c6418870894d34394169481f819204ec0cc88448fe306740cb881e8adb15b419087f10e35073669d81cd1a65292e5259183148d25ae4b58ed913d523c653488f094e7243c05b89d494d329a4572833f13e929a619d8339142d133626084cd15fd292669d8d33193e1fd45fc4a398422191a406c80d147124962ac8ef4920f12a4577488b9116241c492488b8672222a183c951090e2a32180c301060e2aba1f5c3eb039d270e4af8a731511241e19d893281f7392453480fa920b24144e180b5120d28fe6a68d4b0c62351a2f0c5e11275232604d88c893cf005c5564331866224520e6cb9b17f2073467f49cd92120c1c47b49c98bba0b3a378c6f11cc926e64e4833f14c520f64e680b7121102a673c9003015115fe167811b0afd183e41e860e91cb239482d45a18cc615421bfc37f0b421cf24d8c9b108fa26e24bbc9e7131e0cd44bb49c59fe6120c7c9497f95a612244c0496788b2119c5044943938a290452b89670fad0c265258a3f1386292425787d6860b250c1828309053124ee1668fbf05a9239e7ba893a8823104422c4783959a12243c188e7131e0cbc4bf4a9b80a239f2543d06714592a0e2af8a7d8bf60e7a4efc33913bd27a64f48a2a94b7129c3eb4a4d9236243a482c0bb0172241251cc62708e9282622c845d08ca44624fec13f05a927ee7dd8b7a93df1f3c77349e786760cb44bf49db85be26524e9c6710a8e17f24c4cba516f60a245a949878d4201ea489c913133525ee8498ad4855b070c156495582360b0a4a6c487161d24ee668847292731c2422b48c58282231248dc48911ed009e01385bc922715e44ce48b38de61a9c236846f0a9a3342458d179044e423c114815522bd220e07190aa864b41d45264173864a0c9c134817283a744041ae412783a6049a430c6190c91208e4df855513cd0cc648d8331122508de29182370a822bd2401c04503360654411415f82be28223c0ca830fae2a6a0e2c1c503411ab63568a9f15060cf44e9475f94b629043af8a568ecb0af4169469981760a3a2f5c47d130d123e0b2848e8baf0704558417982f212922b5c46d13b10ee659b8b23167e1ce45984047808e040c1dc4567807e3b1208fcdeb13b1046e08d811e8a0b29f44418a8689670fe4055859088d7229c108442f9c96268220acc5d1a7e353439c8d248773262402340db8866036c223842e85d70bac1dc43e9a07214344bd43cf879e2ff43b28d54879f0fa41e683cf18110fa66ba83d118090dc603a82df85be12ca1b1cca11f9634fa1b0c43f18b50bce863845c85d7159c2b542a99da212546b84117822e3c6a0dbc41508b1011e1d28046820f194c78b40cd87462142046c3511165011e02388e0810f02e40b04061a1362682023c08d020e0b2c0238061036e0b7c25980cd010e07ac1fa8e5b0bd60baa066c2cb008e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e0c599481f920e1b2e3658d548fcf27ec5cf475f9f32207c02587850392417444444b7896e2c221ded15b0ac637cc1de46cb9f7632aa334c311084d054e3348f3b05ea054c2d3417382e60a9a2fac9f508fa27c22c9c0d501ba243224bc85d0bfa219a22dc0a708b50e5e1cb8d76884f021c21385890b0e17142e387e7002e011c18983a706a2128c2fa808d0a0e0e6c40d861d02322682213cfc70b8a171c1f987e7008e0c4c1d383510b26125c16386cb084e1d7c8ad8f7d073e055c40f8f27027a429a315c8c51ef6039c315475f8626011c258876d09691b2e02386f30d9612d224bc7e707e6171c2e28047074e0c4c2c98047092e117489d84e28b270d447e38e7d0a6600445418592892f0d4480c8fc7118244ec16990f305ca20c415c86710c56125c6b884590ebd23061a88e7d0a66004453e88788fcf1f9c04348aba1e642523f3c047074e3ccc06485c50b8e0d3418586a721461f9c16590f3212a228645f860316ed1f9e02383a70d4e17142e380170fce161c2c486f113421fce463913513a51f9e02380c920321fcc26f87e71cfa004c8c68af48fe7259c22e87f308b1227e5a9823d17e122565118a1b143e28947a18a288fcf3f1c11490f3212a08d44828f190e1e2fec60285c31e4e1f9c4dc4891834e061c79380930829222676a822e90ef201411741379bee04da424c3a504b1210e32d88f48fc3229412a44b989721f844ff8a17096e28420dbc1b709bd20f66bb86031ae520d66f0892e900319c42a8860a8fe7137424b89d28953143c254475f948e23ac3af47cb850a11ba3cdc9f5095627ca389c7cf125d1bae4008b588a1f12ac2618b0a89470d4428741fb83f6128a25cc7cb097102a603a80a88467005c11946b185021c4a2fbc5f71679177e2b085de8cf719ec8aa460d861a011a2d9c4a7184515b60fd889482fb04140be45699c421ac2272c34f109100a627280288abb182c4b0450f8d12237a251c8890ad105560aa887685830b040b9444388e22682210ceb704ad09d613a8ca287db267c2448b02873320d427f8e82872f355463387391a510df6169805710850de62ce8aa684f722444d9827a850b07040e48ac8827b04f41bc88bf04862d4c1428b9c86f304f464682759a7e0a145fe413d9942328c6588cab193a18d422185d306f904de4ba80c3827a04dc01540a7834605ac0b88420812725ac8364087814e032400b85911f82021c049868b16fa030c54d804707f623841d3830b072a1a9c52e87ed13b226540e5c0b90b65030e2c890c10125029e2c88ecd0127072c1fd80a711c2024c18940a7810e09d41fd83790396011c54d8017028204e407488e1074e3d4c1ca8399005612d406180a711550de61fd8087027e10240e580471141072e043827503960d8e16588e084eb014c2048793227a04e42b1896e83970fec11880871f8216443cc8573039603240f6827506f202241d1839704a63db417b82c707de26b411a83630cda120c1f643ef8aca435478c43ed8192276485381ab15e61e6c568845f107a1fcc3754397808a09341178f99059a03bc003861909d10de613a81cb03da0fec0438017074e0fbc1ca839904aa3bb477d8ed31032029c46289a084eb072c06483fb002e0c3488582cd057208cc78c81d1846a27620e5c3fb010e3f042c88799002e04ec09f813501d2072c0e883a701122b1c1bc82531eda0b1c8628f1904ea18340cf8f2907e10de61268b57059907461fd813f113d072e09f8092834328c45238a5514b229441bc8a40810f021c4708fc10f3216442b98017034214cc1628e7d1cc237e474d858f1fee0844004802d074e158c1fd839503960d34345830b16e1072e1898ed3210e0b5c4d081d113b21fb44d785db132a0ad426b80b902c219b20d0c1cb1fee14c456582d3010e23843cc859107f60684345830b008e0e9c5b883ed0ad9072e169808711c21e642c883fb09460d34345830b0396011c76983a709620e5c271d0f30ef9128e18980472276442c25a41a185a60c4c89d82b91eda3c62066cd0304f234fa043c8e106221e642b980cd0a62163c8648ff70ac6128c12482c50416093c5a184e310e221441d083fb12de070c0dd83db1faa05440d0855d0cda27643f68995135e021c2ed44a3819a238418681cb05a5126e33684891182253a0e5c5310b1e158c7fb90c91f821e642c888510396070c3218e7911850336470831105ee1e642c880cd0a6609241278ff709c60e9c1fd839513420e9c1fd83950ae6117426b84a709350d267ea80c91e560b0a066c2d311c20c44186823105ee15cc1fd83490aca296c1d3824d011e3db482e90ab0e1e03342cb84a30a1d296e56583fb1f821e642c883ed072a17f45c3910713410d268438349019208d48538af3217a29cc41e8a5b08b90d263cc85911e561c2416183491faa09d25c3c56d0ce12e16258825496fb14c476789c6872f0e9c1cb83fb0c8218741ca811896ef32c46a6828518152dc61d383fb07da0e544e94a01903611724d5d17f0e1d22464d5827a872f28041d38397112217f25b7c21b1c2d14260eb85090dd126d625589b496d739e41614b65894e20722c6c5f50b192d5e16180e7045d109e2268426969f0e9412a44b9a1ee12e259ec39b08d925d60b680ac91870b0c384801512e9072e2b083a110a2070c0e481cb0652) (q (ReplayFast.packedGroup 6 0x129c0fb886f20b20bdc31582df05e618a43878ded09ba39e40db462b83ee21bc82c8093058a1836740916b09b916e61b6805d0b7117c6292851d1af5177e1fa90b6893f20fc1cf4465a0b229945a1824907f20c34188820d058a177c2c8880720b23a0482c83f9074e163c2b188911036136c2a88465093d177e5a182310bbe2d0c1fa8feb1ce201d461188d08bbf416474083f51ce201d484385a305be024a2d1c0f300b50fb637783ec872f425c1cb45a18d2a136a2c2c9c1119d10ce56284330d9515463cc8fc110e9132e855917b102d080e54c820286eb132c61783748a5b31a459a8b688767025c1d9450f9a1235ec6958d571af231a422486b0896f156c25144ad80e212b2252c4a50cca200225aca8f15222a2c1768a7e895f2a044e8832f14ed12b6784885884eb09d45d241779bd2236c6ea85251ba5016e5ce8ceb00b634fc5ce8e3f1a9100260048176894714942c287c70f4d11ae2578f5c885b119435444138a561a6a208cba31af24494656432b91a632bc28e8cac8613233418442f592fa1f62137c34d20b206a445c425d8b223f044e3417782ee11d2120c5910f323fdc5b542178afa1a6210ac7eb098a1e6a046c25d0119028e12e80a303b62452107cd591afa34b439c8c6a841735647dd8cae840b356c6818d270d6235620f6cce719e633d43588ce0837b351c6bb8d751a521ac468341539af209046a440f1802e12ec07882f4829f085451540a384ba02344c5400b88260fcc2db802d014604fc22e845909ae134c00582d706a20c3430683a702a6196c32c865d2196053c649841102ae0e6c1ce81bd16da04fc22e84d7084614b487982050fe20a4c0bc87e710ce085c67641bd861a0b14139876d037a22740f68aec837b2b341078570829f0e9c72088a5029e42e20a9c00b0c1a0e9c051813f08b200b418683510266172476085470b46423c0a982c50a6e1a7a005c0a3027e1164209802d037a196c32c865d062610b400583a3049a093c2a882d3022e1c2434f8ac704de3e2a005c02d082606f4189842d0cc21964051813f08ba134c26b845902fe0fcc00b83a708d610441cd846708ea002c6fa8f8b04d60b145c2400b862608c417b870905a6082c075832b03222b7c4658de90016127663484998c0631b2235c3130cc20fcc0168e410fc237d4105846b1faa1e140ac80ea88d705fc4ec832b9bda105403a81ed85be23920dec02d014604fc22e84d309ae11640bf841307e6005c33787230b920bac2d185a5062610b42f8869f082241a41698415049e2394733878505bd06de33687d72131028e016886b019200b400b80a3061a18341d381b705960b1c29b814102720e9c1f988dd212a43cc4528eb3211e2b3c4f388c504da2b320dbc0c908ba259c88289da8147028c1658413037a0c4a051c45908ba13742078e77093206dc20981ed07e600b400b866f062610b4235824d011e0224404824f0c76028c195446b862600b433781ed0192005c3f083a7114a0b14105872b0c7645ac0ac8817045910b61068c14882700b4209909722d9072e4ca8a5d03961fb2209c68d005a0c2c18881331e6645b40238ec10192168c1d3841315f6109e46e909488270c4416582c51206259c116437186e22b821acc7bb06b20a045c543c1a0f20642102d0f311ba418410243978c8e168451c42a38fc2229425a4275971e2e745d386b11731080e5df8bb907962d620e2c02308262a82016c427005a093c11881c502e61c0c843900b217a2ddc21e8274838b109c016824f037b08c4211817382f2180c0b94179995a3eec6ab41739ab63eec65840eb8192067442240cd8b12161c4f084a2805b00b4043408d83c6228a016c427002e00b434485870b12171404680cd04aa0b2c00b845d0c9211ac4d040cd874e1a2441780cc811b109c00b802d0d12161c2c485c50c82033412a82cb011a0e9c0758f990de103ae4d084d70fe603244ca87ed13b202e459040cd874e229477d88a880df0aac0758172805b109c1f985c50b8e0e9c7e38231061a00b403780cd04aa1f8477d83bd0ce211947f4849d05461b2c40f850f095a12dc4a640cd80de00b4213830d07e617142e383a70cd240647e38533059620cc162856d10e2158c0de8f990ce211947f4849d1ae2224421680c902fe0e5c56f815b095901be0168427061a0fcc2e285c7074e19a47e382310ac220cc12a87e109620ef403790bd0e0622643f386cb138a1ecc4428f2707da1d7c06b81791e2239144d4406f8cc60bdc25386c714be11c40e48ed5205622841e08780805b109c18683f30b8a171c1d386691f8e005c0e282550fc23bec03783bd005a19c42328453019a11620bcc5831f76002c62240cd828204fc0bc84dc805b109c1d386690b8e17141f981c504aa12c403787e12032005c3318561005a117422984670c5500b621383a70cd2171c2e283f3038a095425882931f8e0c341de87e10462005c016813f058e1d7c26e916b0f060f14456402d8846198c1d3806f1df640647e38c9308b2259c2ef817f062a0b4c5ab8b87005600b4101912d10ce033465148679f76157e3018cb084072db432782030abe1ede3018d5a8abf3eec1c0800b0e762e043db8b78838b0c3480c8fc70a660b2c41982c508b215b44388561037a11947cc855e837b40647e389d30bfa0e7c0de8785038a) (ReplayFast.packedGroup 6 0xb7c25a422da0b20fe40a982df1b2a1d6c0c384df0c1a108c47181be840b0fe41918153104607b20a3c007062639841fc8105009a032c45e809f013a055c173832314ba23bc411850e8203001c1698147061601240f5836501c2196411390f3212a2374070822721e642546f583f501e603fc0b1804f020228ec30789670ef9058e065809f1bd6415c093414785a6001c079831322760ae419590f3137e32845ce912919d504065b6814921fe0402093c3f9024e24d2070c0e10d6d049e50f8a1d145e26f450d8a2d144a19f42f7861302c6051c09341f18aaa1a8a0f6cc73037f0ad469f803f18b906d60ad8c688283103c25c40598cb61792003c01b002e001c02c81350276236202cc05900360b2c00388a0827b3c9c09e4059836a006c16582c7061a001c1fc805921ba2ab42c88fc1035e095482c822f1d02235202cc1b500360b2c186800707f216440d7814100b21544226825520e612c4237405987f216441bb82cb028206bc7e08423061a08c40798255096208bc853805907ea0ef40df8b6d06ea0d9c70487d31f761baa0dfc7690ad505061fc8591035e3f043cc8139002e050406f8311058e20b477590591d02429c73a849b078906960f381a5026a04ec2c241b580360b2c00388dd217a0fd483982cb04aa06d43258fdd08a211342388eb6836b0b2c60a88dd04aa429c1fa9073002e0c441fc868f036a0f3c2268eb3074e3adc46284b1199219aa0dac3a1089e18aa003c01b0596001c12a810501fe0c341fc82a10ad216447e082471025001e00d80ff020a001c16582c7061a005c0258255054215a4415802b14ea206486e8c15036a0e9c2588eeb218614220dac44f074217dc2f98509045d056648f848913a901b6036815882bf2c4457841558af62b9a080ced116da0522038c101195d015e5d18d5f00ba104200ec44b0711006e0388255037e06d40d782d3061a015c1fc87991f82055411780110036007437e86190586415c82c832882ab09541fc8fc107ea0ef43cc82d3002e038c10e8eeb03da2d5c161802b06fa0c7c0608105116a183c0aa84b308ba170c0af8a69086507b601182bf1f6906fe03882d3061a015c1fc85310f2615841fc8ff71f821e6412a90fd045e004400e82c30482415c82c41b5915e015a0bcc4891b41029e1fc8c7507f2244a02bc0710462015c1d0908702e5015e038823101e60cac0bc8057020a03fc03882d302360c3412a804f036a0e2405381bf00d63e3c408880f127106fe0fc822f14ea00ac283809f013a0b0c3b38e790972137441e40a783f2087410f80a70056027c6f541b583f213fc0da82c3043a039c0154179a10e05260bc87e718c63eec0a48d4e836b13ec27f84e50585045e5ca8b83178e2dcc80f8bd282032e940a48d6080af01c4169830d11ba095482c8a6520e60fd4080821d043e06fc1d0839f00ae14dc85e8a09022e06d441784e8837f23740fc83a7217a260c49b838716ae00aa080c8dd20b2299483981f909620e9c85e89d9182a0e1c74e847308de0edc32d844b147212e441e40a7930624dc23a8cc9005501c617b8249045a07b41868311058a01c203ec4af00fa278c19689ec80fb0ccc19c8ab880e314cc40390630e0201340fb823107f203fc082858f0b2221c43cc8fc10ac604040f883f5074201f426b8071014e115a03ec0f3117a032c0e088930aba117c03e80930cda081424485b5037e13141968922840b19b4244891f223e06fa03ecb9d1a92317403e8d4083e30fe43cc8591020a03fc22c88bd0196224c2348a00820314cc1fc858f0ac61e642c8880720c615cc02681f71686040485281f10382065c0b5837703f7107c22141f1817e0fe42c888b501fa124c2a8410187f21194843810113be29e20f6c2c5041a0c44186822d009a09240fb823105ee03fc187820503f60e841fa8423020a03fc1fc80f320ca09d457681ed03e2127c03889d9132a26bc2ed857b1ac234b46358d0b021600c412f85b8893f032c45e809d11260c8c1db80930cda1e0c36085b480e302fc2ea849300e1081607f81fb084603cc1028aec861f08b407f82c5041a0134124830f03f7027c81b80cb02de07ec8318624861f0bdc0fb822d009a0c441628b430462092423285f50b420c3c24f80fd1da205c455584a9037916861fc83110d1e23c42d084c11da206f22fac64b135a127e85d88b5093e02fc2d1c4931341127e253866d0fae1eca232cc730b450816102850f03da460413a4459817e0e5e22e8811092625a2116c3f9045a16441cb822d074215cc23281f710de41cc12482f707f2396c4f2845906ee3ca42399063030e176c4d78ab30be911661d0907307f2112c237913d061a15421cbc22d07f21644232845d07f208b423286410c86134442787991f820bce1fa8459074e10b424f422d88ca07dc437907320b20bcc1cb822d0c5118d631a88411af918ee6ba86331aed18a60c3839703ee21bc82c83f5094a0c4431482c50f060c8c8b5807509723592252cd4718ba2e740ad8712845b14d412481f708960fd41d0846f094a01d411643978a6a07dc437905904920bdc72d90970c96134483184a707ea0e841cb865915da413404985b50cd918ae23789d8894b1374225855d088a210c33184a485e71194179845c8c53280c4f5833b139d0bce18880f304621194211824900b6))) (q (q (ReplayFast.packedGroup 6 0x19b41768214844b0f1425a9047226106de13d81b7084904f65428ad3017627d2084cf99000d03f604880fd02aa14c429984fd074e089409e81090d4e3bec17480aa82130d4c72d8533012214c41d3822521e613f40aa80fd027a190432181af09f60c4c1a88a33021241c44f485df1f1e08d209ec3a7044a396c17b8313027a43cc3818d9512861b2c52e831b119904f672d83a7044a0c4c1a883f5035e0b8475984b12276091c8ae850b027a425479384b4844b001c77d825482133dd421686f281fb04241168225040a05542818591018202fc47080fd054205ac11ec6610cce19220b5c103000e245c45a40fd840a040c470822d044a14c427f845d1f32006c07e817102d6107c55d422d840a0554299850309f6164426b8109032e040c06080bf1f3222d44708493000e42045544109840a04245328503026a04ec06f820f8122412a084c20503ce140c0e1820f021108960aa909e841f152c0234205810e05560aa88e083f7133c2628aa483e30b3c16980cd1d36040c003400b87f2002a0b1c53302c64364153416391c214cc16281870559049e29980171d3601340b181271eee159404f861f03e20d4c06341f1843a087c160847482c701342998163206a16441fc80c682c716a48664127809a14cc1238fd521b22b3206ac0d50c7103962c385890b1901462e9810b1101011602882cb061601143be8139002e037c02481eb008e396c1b281090cb20fd41fc859102c5014609f877c808b01440258311008a07ac07290f3061609ba072c05101ca012c0938ae106224252093c31101ca012c02281a900a2004c0088ff121e6109a072c3110026011402581a90dfa04ec1a6905903d641cc072805106160b1c72d8323046a09bc879812683bf156c13241cb92a6252c3fe8948837f06fc56981dd133106fe0f281de837b00cc3e641918bf239841fc802c830f14cc7fb815587f203367cc80cc81db171427540cd80de0e94016407f90c20b4a037c02d074201bc1fb913d109a026c1f880c907f6171c3c28017009e16bc42585311faa03b403f80cd02a901fe1fb913d109a026c1f883fb10ae0324799804f10963d8c05782f71d360b14438823104920fec2e384230a6244f40bf8573002e061c43d81bd032225dc5ce8c5d21f600c403f41bd836a12640ad8b06836b06d45d1418788460dec253801d09ae134c58788e507b21d8c35f85b501460cc488880f882ab0b4c42e82c3101a39e47e3406f810e17142e380ed002e00b4298806f06220c2c7998e6105a621741f983a1030e05540de4187802e43cc84a82350aca1df44a081ca80df00b404385c50b8e03b417b83f303e20b14730830d0492061c1d0806f037d061e5a183a10a62069c2eb84d710f23394102406f9cc2005c02a806f10e214c4107818710f6238c252406f8aca41c40fd88550c3e01ba107cb430846398402a8531002e129c43c8ce50cc601bc58781fb10e21e0c4b5866d09a216d20fdc56507de21520dfc1fb034e06fa0fdcb43084639841d08531094e21e467281fb0bae135c102c46f20323f1c2fe41fb93062c3c4ec81b7114e15b443841f1805a0e8404380ed002e07c418980cd85a617142e3913b1062033442a41f18b8a171c42e82d307420fcc2988017061a2d3c0aa81a7037b06f40f6c235037f061c0ac41bd8ada15345c3415590ba14c443c86630a9a125c1a5856d077a13641c3844b0f95054e174822881db03b40a3c0c9027e04067b1802c81db0b2c00b8087005a0fcc204876900a622841d08531130627641db85f708de40142b6828481b72f7c5a98243180d032e4bd857d02a901c61928a8680af032c43980170196079c00382f707f2030407f80bf00ae0c2c25d88b51022203c0b885af0c9601c440b868f01b60b147308e3709fa13fc72f80ed1e76116c4d040ed87f20ba41fa80ec81b744ec6f590f3078101c6112864c80af032c05f80ff0182005c0f3800707f203cc1898ebb00923b3432c80db02de465440782bf11724134249806d21e64254192807100ad036e065800706263b3402480bf01fe030400b81e702fe0fe451d80db058a39841dd8e3709fe0404408849315be083c20a850f13b20c94140823d19c1040675d865b017e03fc060801703ce03f466c919302e20e5c0fd40db85a637ac08d82c30a0e08a445540cb800e032c06d82d7061604040a390590e82054c16282e111ba43cc50f8a21137a0cbc57641538c960b4c73082711bda429c1fa82df04e60aa42688a79037d051e06d830b000e0404065864b094e0bdc0a382c505720b8451d90f31bd620820a3cf8f020a036c00382d31cc238dc02684fb117a055c2ef410181b6032c0d78101028e054c16288dc82a7032c0d780db02020c2c16b800705a6398482c81531d02024c0f64153835e3bac82c82df1d0239d20a3c0cb035e036c080830b000e051c1628e61212a06bc1fc8eeb20b23a0473a83f50481051e0d7913b20c504068318cb5009a44ea06dc0cb000e396c18940cb800e051c185810100920eec0f58e61058a0fe41b28659019641648398109209a03942658ded024e054c477852d113e07c40c0820f0e9a275a065ce611fb238dc026888f09fe032c45e80a1013a224c78084b909ba117420f80db0379051e003831305ae0fe40808e61058a0fd40a39059040a01d411690950483) (ReplayFast.packedGroup 6 0x20208bc07b022a017460382890a5206f408b8c8502ba0b1c6cc41bd822a017460382890a5206f4636815d058e368a0decc070ba210a463482c716560bd443f411788961d3a08ac3a11abd00561708ffc80270efc2258389002600541f4410f8a521ddc3b786e50f7e0bcc104407b8ae6043c0ff80052082359c1e183cb000a3094087852903fe04545ed83a5074230fc5b18c29006601740ae8c13022e1b843ce82c7181a174c60f87d9090e01ea08bc529041104560ff83a507422d8c614815b00ba01ee06d81bc800b359c1e180051aad00a623082ec800b35ec1d282850882043c01e8573042a045413e87490dc61b243578607000a03cc014815b130d00a658e8057176100166b3810f042a0a141d0827d0e921b7c3d486e10f3a11042948115009e156417f86330fb2160427985cf0b9a06d43a486e10882180430387290dc61abc36486db0e8e00f40ff86a1000a05fc062809f00f600a458f8b1b06e6045a03dcb49168e345c715859f203d00a60de807b07260e441ee900900520d1c1a042ff88821d2437186c9019205fc5db815b000909f614283a105fe11040878215022a15ec13e82870612212c689430987f206d46b7844b134d0bfe08782ed08c2357a179c57d19f50bb62208529021a1744170840b0e921dbc2be87bf04590a1610a8c69022b013c08a42159ace0f1c6b9410f821e359c1e383c31b9a335c1d28bcf1686108c38a8215190e00c40ad8de70a4a18cc14282e9058a3612174c10b0ba64042142cde70c0e367210ac3c7078637341d28bcf0742376402e8b430846113c6f38de30a4a18cc2e8846105fe1d1c3b7838f0756101a087cd670786043c6ab416989ae135487241438216174c22a4123821a3e944b2410f821e0e945d1410f9ace0f0c1e582e9009e043c08ac4511f32067c08a8142821f359c1e183cb05d2048c6368c4b021e31bc162860718e1043e1d08c8119ca32145a184230a6a07dc6368b25009e1d2c629810f02a317cc0a8410f9ace156429281f519ca32142e8836f074232045a1842320421dcc27c853908c2043c1c687bf009e05a410a83f9135e15dc1164215964a03aa0b4c60718e20924840415188da1bcc41c846f02a2196c331809d013e06e414288b682470bcc29a81230742332a091c3c307960ba4179853519ba01cc27f851b05da334c22581690ba6048c659416980e641dc66e8441042a0bdc02e80310ab20dbc3008123196607d408587df0fba1b0c36487470db21a443e185450a860ebc2f4838f0c5e05a2091c215165215cc091841d21ca2cb43b3805710950bb666e844105d90bce1e183cb05d20e84027801d00620bcc6eb8ddb0ba210ac3e189651b610bce027801d0712108c6b782ed821a00c40ad8461079204ba174cbe91c0a2d0c1d28ce51d9e0e842118b6318662f6c6148c3f021a11841c686c30fb908b62148cfa822b04541168fd285c31b8c01e85d10855029e05383f91911085e19f821681473e64285408d811a028a16bd05d05830fe411f42bf8afe0b5215cc51d06fd0ab60f385d4850b005c284425d802e28e20e3c88b038d090611880468243337c24a850d014a107c8198120847f03f47fb423d9ec6006c2c841f1846239820aec15d047e06f20f6c043198d074602e8e1b146907167cc8dab00ce01ac40841b7834e07b20d4c17d145d069602580c682fb28fc31a863a82cf1f9426189b482a7067c3254149932a09042da41398c2a0ac40b3413790e6416483981a48233013c66341058796315404b8ac281bf006c04880ada0b2001e05680ab047a006c04883f901fa1e642c785631dbe046406f8e61000e238206fc3f901fa3fdc0e840ad815608f41bb801700360fe41fa86a501fa401412e858f1fee1a2c3138139020a0e1c14281c501be11cc05688e8820b024400b842308ba0e9c1ce8137020a0fe447082f7036d04e609c8a9b1cc2117209cc3f9012203f42c78fc1027241cc87e8473073a0e846e782c908b904e6048800704ad041600382588037005c055809107f22384082853305963a6c12e8661003504161fc87991f820fd4717810501fe238472d80ab06ee005c048810906260d4409c90f30dae054c0f882e3057620540a480c114ea12b41ce83a111f5052608283f5084602440798f8f117a05f41c38ff9081e2db41cf814882a70c4c1638adc82730c4c1a890810cea44e2055c8e102723e6426b8091000e3e6405582e90a2e054c1898f8f035104e61fc879909ae18b40488139055a095a15ace1713b10ab6048800706a20d3c45d8acb1fb20b0c12a82cb035b2cfc5998b2f16622ce4591851f062e1a5a09cc0910272238472d8313035e0d4440d82e5074e114473082d2827323841d08643056a3d4c05586410a8e0fd40d683f9012203f42c78ff707ea1e6432184d709a2190425390fd055a0b2c09c82c721e626b444a817d04690ad60488108855b02441fc82f2855316743e041538cc6196c4028152854f112441442a188760614002427b946a12047de42438a46090c3d08c9684e7148c121805d037909c631b8a0284df12547f6401f82b6007a132c24f000d097e55a83170dee1ca41a1424189561fe2116c11311690816118804709d903f607e8204844b24ec16682bf064213a210ac9850c1241f207ec8e102aa03f42c841b7836e0c24112850500fa)) (q (ReplayFast.packedGroup 6 0x3e6440841f19f320afa0efcf991391073e7cc8802835b3e6448c411b9f32046a0c8cf99055906367cc82ea830f3e6445441859f3222d20c0cf99105505de7cc887882bb3e6439541439f32206a098cf99103104be7cc871a82573e6440a41239f321772090cf990ce1045e7cc81ce821f0594235410d9f32064c50381990e55042e6a58bfb07a234fa062ccad050e35e205ec09104a1026604c807b1af202f40168204817b026403d8d79074a13b4052cf99074a01ba04cccad0132355c0528d79074a02f40628ac507a6046460340c58742357c0098d6f005235ea05eccad0132355c1d28ba3006602946bc83a11abe31a441380bd1ae6004c2dd8d6f022e10a4695810f204102f604c8d5700a602946bc83d3198e301a052cf990132355c1d280a4813308c40238f99013235e4052c06f09d902662c1809704620f441e68c071ae6071405085bb09ee31a424a8d6f008e08645d140978462011c049d0f3012e024c122823919e1025e8798b89174608ec049c00116e902061698001059d016e0028cda803f0c044b982fd053100462d4906e801b0034143827918b10036626828118850026006812a80030044301805b00220024319801f0ba6085401f8d57042a007c00880090a4a2d0c21180010062016c31980928013004430180091af1004605280bd1ab6085400f810b0002056c0188b43084604bc29a805b074200441428d7b1ac61b1435586c30e161d1c6e38fe51f7a343414083170ab6026404040118742085400f810b0002056c0188b43084604bc361874700b607d400482cb181600446bd8d6306da01747f2869107b6025c03a8d6a810309843fe82b28023042c0ad80311686108c09786c30e8e07d40c0801101023464691836d00ba45bc3488d1b016633943258d1f034e09c205ec0091af9029610a8001003e042c00482cb06f6029471e815b02ee3a82052c5270002085400f810b02b610fc750405b9a9a085400f800100b61fdc3018da880b7002402d86031b79016e5a184230a4a007c10a80010062016c318809382b60ba202dc3a11686108c3018db700b6042c6d887dd1ff6408202dcce51b690006004827d00022f44004827d0002180c5ea400184fa00045ce405187963152000c01f04fa002410a82cb00b603142e985250c6600fc049800116b20604145810d04be111c5c88bbd04de080c05e8bb8800318cc29285d316863394211864b1696069c35885e9021a014450187bf16a22d8400083c70e8e2d741d0807516c63edc5ad4093842a031400f85d30c6600fc02d827d012605fc0c28863014a2d0c67284230d622e4a01fc03f089206b2052c863172208240a1827f1771024e062863300b6007c13e82150e72029459b809302422e44104831702b90486026827d03ee0a1404f889d10c613f485d819d1106197a049c6330a4a007c13e8215177a111c04940a584fa0024162853516860a14211827480b709f41628435003e085402d85351686108c05280c50a4a1ac42f487bf0ede04340908285171d048600f805b1686108c13e8b5f20420e845ad410d806e060402840c584fa2e9a052c05b1686108c13e82c5086a085400f810b0c662f3406282b70e221dd405240c58c662d0c2118535042a007c085827d062e0cdc5cb828516ce00dc09886c30ede029681083a11785016e13e82c5086a085400f810b00120b2c0bb843100b618cc5e0803f0702159c39d833720a5016e13e82cb08620b1421a8215003e042c02d8bc1179a00fc1c085670e761cfc385876f0f520adc20683170666122c5cb8fb91fda2f2a02dc27d059610c41628435003e085435885e90d2e1f0c18a8743054e2eec5c88fe316b2225c142405580160fea00fc2c51a5e002400f86031b0d007e0c8801f058a34bc13e821500b6015429a8b43003a0e8421180a5175610d45d4810d12ca11840c640a580b614d402a801f003a0b146978191042a180c0918d8280b70b1469781910c66007c13e8009042a0b2c0c38bad168a35fc018844900ae029460683d10516016a052cd7f168a34bc319852503ee013444e8d0f050212dc55e80a1018a05fc05287531b0502960ce80a1092a337c09080a50a1a0e5a00fc01f03230b14692401f858a0854004827d1a5e007c0c3c2c50c0634ba00fcd851b0e2eb40188525030a007c0ad8d7f05420e843628d810d5607c47de415d8e4e414205ec28b0ab2025c72886b50179026614083170132077a049c62300a200c45cf405b85c213d42514011821600dc0c08ab50df204c2004c0cd0582002410a82cb00223a6c6fc887316a62e3c5ce818102b900460668f9904c90026004823d00590026004817f047a0b1416580111d360ee41324011801201cc1658872801308f403985330ae60b1416581f7030e0b9c0c8802d01e60fe4004858f0b223f0473e83f50ac6004472d90fd0456279402d8505012601f43368f270b3a2d9202dcc7311de016a0d6c4132075061e74d8187058a0b2c064826501920fe42c8862d03590b9e03982e6847b3984039823c85cf033445d8264801326b46b68008847b03341fc8265047a22ea170c5250bd23afc1b54285913a33041328e3684ff0134771427d849e011a10ac2cb093908265d98281172106f617388b8825b2a5c0968a6c82bb09fc0ac412987f202ac2c84081805e04a436286ab03e2) (ReplayFast.packedGroup 6 0xb0a043ca4b230a298c2648a5680cb019455b401b88e62682003c3a50b22001c5a18087003602b2003c3a50b222384066801b047e08d482c8007217904a609a8087058204a407e81d30f32163c26d85632006238409d808110620b0c384817510c904ee47080870122042400080fd0322074c0bb8129026a2ab428b84e2826b00442c8413190be4122097c64b0351002635986c903060f4c0044127867a1bd2091c4dd02661112078c1e91ed503ae59689d8808300ec01a8041169903a60f081db129d039684589d88183442c4ca40938a9e249a034c68101c501661fc806880ab0fe406483a107f22384016805907e60e8c099807f05460e6c049823b061a16a481a802d002e01547c5906904d614dc23a4055805a3f5402a90bd1bd609dc040409387460e84470807f00b23ccc189913b0126002c3be407f8002238202cc8e1074201fc1fc802d06c614dc0058199032605740cf8017021a0b1c04f80a10256030407289a10a6e0e6c2e4865900b215c2072c4670731030600b85a708ce144203fc00b21bd01ae0ad86e680d30044064406793560b7a032c4830cd901861d68cae809b3114635828718b900fe43484890bd500f60ee8796803f007c46b8ca2803f010401e8c5e8023004400f819f09ae00fc02680611bda08e44e240618182021c00886430c82135c00b85890b0e26842e28186809b01a4008403f8022135c03380611686212200fc0e90022135c0338061002e1a2416a886b041a19042c3801f030e268200fc06100ce0b54106801109ae2d0c0408169002e3b3431684ef1ae2172c15e801f1a6634f401f8c5a8023019c03282d50c960194035801101ca030479481a7009a020403f86891faa04ba072cf2b0e02069a035c64b00ca0184060801719b2039404340658c960194060808680cb004403380610d12465c03583630d1217241298259044601942f0887680d7171481440118022018400b864b1e5201ac106812702c637dc10f86e9042219243448ff680d7019c03080111e520ddc7b2864b01820b5416681350c32192434480868023030400884d700ce018403580eb10da0aac10f80f10bae048c344886b03be0d2a091c3fb010e3f7421740f180c20304035820d002e0044075886d0556087c108821b043a1ba426a819b05920824503821504da061c23a868900b20fec23388fe80d7030400884d709aa019c030801705aa3ea403585ab0336065432d86891ece0c741fd90cf026101ae16a82cd0b5604ec104812305561ba4035821b044903ae0268fd5024e22740eb90970dd101a626b90bc80cf01a403380e98102030407484d702d2021c7ee83fb219e2682074c0c1010e192a034c15510d5019e033815322960b2c074406780ce03040164067827e1022030c8e100d2019c09f800100c203a646e90bc80cf019c435806981820332033c0c1019a020403081a702d2135c2eb8001018223747ee83fb222611ea030c06100ce012c02682d51d9a0c4a033c0c111c201a426b8067020221aa033c067010201a426b88e100020bdc03080c11d9a01fc253808120ba37ac1a487710e2e1e02034c0670102238400080610182192c034807f85ae1e641a440698d123f5403f406791c203040a340618182005c0b581c3037607240f3806100ce03ac0d140678136067c503837700ce0bba030c1e702d6026c0dd81c30182005c030819f026a0b1c2d5837701d203c2030c00103ce05ac04d81bb0386005c040876503460b9415d84d509ae00ac034806083cf05ac0dd81c31d9a012c026808103460b540b484d7157505ae47080c102d6051e0a3815282d7030404082e303ea033432540c187f2079c13080c1017e03fc132801702d61c14137864b01020ddc16a87990432088474d426f84c2040c08482611d9a09940b580170002336405f80c106ee44e404b8a3682d7098400b80bf01823b340c9816b11c1099613084d7017e030400b80ff0b4607d2130c091026d095e000825684a314fc67741ed812207b211eca73151d083e05c815883e30edc1c441cf839e3a3a0eecb410c062cea0e9c5c70c8616420c8c5c52191006e00d8f6282df18c421c85ec81cf106c20c40e383c23f0a05ecdef074d021604280bd127e122452b40bd847a021485e80e3017a0fe41aa830503a61ccc3da808b1561038e1fc8b0c817b07940ee89a4811715ec4e240858efe08f414e808501160d541fc83f513ca2c3485e83ed1389022e07181e7011602441fa904b02120304326821b043a064453a85af0262046c1688b430841022e071816f0116087407382648117038c152826920c616b42d8866502de079c193811b0116042416c8250810b038c1aa826120c60d4c2d885ad0d5a083c073816f05b207c405e80850211083e1aa86ad01c61934107426181c6084c10d821d04c207c405f820e83e3079c503826503e2152c084426583ce281c35e8081023600aa130c261067242f2130c3f9141624a44ee868503ba0bec1ae87e30e6102f60719063017a0a920c6c1210c3a063212fc579103908f614c87b3009221f211dc2550962096211cc3cf205e0b7a0decf99037905467cc815084333e644aa41379f3204da0b5cf9902d503b67cc80ec80df3e6403740579f32015a075cf9901d503c67cc80f0842b3e644d142099f32233a101cf9907d507de7cc87f083eb)))) (q (q (ReplayFast.packedGroup 6 0x3eb43e8804500ad03be7ba8fad14b9030e0488e5b00dd014e1fc8053017a02ac6ca857b2129029e1fc8179014d02f604880bc80a7014c5968231074203bc0f58097009222c411480c322bd03be596809100de2382029c05307f226bc2bd89d881db26c42448b1480a708c47308053000e024404b8b7b02b631144ca88b3089e2712029c09100a607fc301882680a707fc1d083f5003203bc029857b0aee01ec1d48075012e084c10280ed1eea047a076c09100de396c024812c80a7025c0fc83a10122001c0da8053138a26541c2844f01d903be1fc80ef00f644c2077c3f500320fe403a911b035503b6237815120e5026e0a0809a81bf0fe40d58a1906722b9a053c0a7000d037603288e0819b07840f2890e807f02343f685db007e052488882f901f100360068c5c8183078c0bd40bf8cf2130c0bd40ab94c22512042cc411fae1f5463f4065819a006647088af1cb6006406f88ae803322bc05580bf058204d406e8b8d07f21e647e08091021200042b980fd0b1e0fd42b1801908122ab416383a701823cec847829300ca021200cc09102120fe489d81b70032091c28990f30aa60682055c8af017e04d40d783f91f8202ac0a182e50bf602042048aad018103761fc8fc1002e22bc07e8210817f024403740a58b3e11e200cc019014902f608488e0814b024402b88e0803302441fc8f63074e238407f80fd02520e6c1ce82f702121e6400c8e5b1da2004411580971285028616f89468137130451e80a4810f057c54e815f153e15dc546402d8b3a1702015c02d0332064c0c08017140e00ac016819903260604126808706c6026c04f812b0236443c0508ed51dda08bc27d813f0179028604f83fb1da60e548758182805b028404383a5005a0d8c06e809f1bd602fa06ed05501430d8c12a802a810f00ac08181088057005c0c981990096021c05081850226124c0158181012e04fc23b40bf827e42f2050c1a5010f02fc1b181990256027c023819f0142015409f8101017a054c27d9081010d028609f80bf07f60d8c04f80a1008e067c080815301ba0c2c2a48087812e021c09740dd8626268400b81991eea055c095810c810f0d6404386ec81b305f454940c3838206f2060c0910bbd02d61b681d080df0424189406d820e11e200ec679222d001e00e899d133201b44c0800701261f3c06c4007803a26740368981016a001c03689811dce2662003c01d133a001c4cd80ed00da260400e899d016a00744ce8999097e264c253806f015e4452037c06d13022664774872f0dfe01bc12d828f12a101be06080c3021e01b40df89811332001c4cd86d3132220742cf806e818700744ce8999097e264c25391148183001c4cd801d133a03b403681bf1302001c4cd80c3132216740608478818702bc03681bf1302266400e899d000e266c769896312a20cec14d867b12f21cbc3d68f892006265a036c951133200744ce80071336037447e8f05012615e40368979066a184c74884a702ce05c470f87e9132501b60aa896312a2266400e899d000e266c06e88fd1e0a024c412816904d201b425384bf01e23cb44c98785018501b64a88999003a2674003899b01ba23f4782809300da45ac157815512c607a40f185791caa3b5c12f878d0ca6167438c82f10a0226444b880ef0c0a0b6c0a2880e80db05a40aa896312a2266400e899d000e266c06e88fd1e0a024c0f481e30af2265c0b38fed0c22097c28085970b3a0bc44c880ef0eae179c4078851072a01b40d6899282d325444cc801d133a001c4cd80dd11fa3c1404985792006059c76b861b0aaa24f20aac951133200744ce80071336037447e85790b3e0a5476d81d504b625e4801816681bb00744ce8007133625444cc80dd024a186c04940dd809224f400e899d000e266c4a889630fb63b6c3d789791c660fd44c880dd1c4a0bc44b84125867e0764263857904be194c8c4410f803a2674003899b01db15e44a840c1803a267405ac33b12a101be7698962803b2544003899b003a26043428999037e01bc47e801101260ce4778871d016a38c439a81b1021e129c4ca89c50da2265c0c4840f024901be4cc8951000e266c00e89810d0a004404983391de21cd43c88483132626541fa81751ffe15cc14b8996803b23840088e5b019a254400e80c900023d5200ec09311fa25440648724800f2664076893d01820fe447e81e307e62644470830b132a27144b8867f000e055427087890f1e38cc35d863f1c92258c039806f07c5001e346800b000e0e1c1c2864b003a17dc12e40ed81820fe447e831121820b744a88999133a024c05a8f8107e62642060c98113321a1c07682f7138a081c44d89950bfe030418d8b2716de385c4c8899712f2258c10986170cad03b64cc89811c261cd43c8868707f223f40f08995138a03b42708155904a129c0b3840f0bee05a41c2845281db26544cc8981104a1f5c25381550b4a03b481441558d1205542e4416982ce05a43e7418391920fea052c4cd155d001e470800707f202920bbc001047505d64cd899113020aa44cc413587f204d20b1c3cf02c60b7a020c0411e462dfc0178be282d70e945cd41698c161282062c0c51a91058e03a856f040505761ef8ee0828f024474c40b7816e083a09dc055074d00160028c8a823704ac8878892815b0b54040811b05c6) (q (ReplayFast.packedGroup 6 0x1e9437287a30d5e1e7c3a887471f9e00046538ca516f6047c02e839322de122c31e845f1952311422780e681cb150412840c591c2000406e80b5001a0e841f9891104aa026c85e89d9165a2f640ae40b591c200340bb83a6801b0e9400283f30746003402b86090075018e304800480af001411880dd0b6e093c12683711486018c02b400d801a002c85e400d87460fcc039809b00fa00ec0ac800d1fb606e4072400da14e299c50980f3001a03ec34380f4807708c406e85b7224200ea034c0af00d1024639a872d0ed638cc1f28e0b1d5100c60a580b4801b2a040538a8512fe035c33f80f4800b0014048803101ba04ec0f6800d214d001601888e100aa0e94002409180fe0374062405b8462093c57f40318062429c4708001117d00c61f980dd00b600c403a800c80b7301c02d83d101220e846ab409180b60f4c6b9805b07a201ec6ab801313b2026c236405b81ba35e2018c0dd1c4500160578ba300020012006c07b1af100166a483a70462037400280c901221aac36e800d00b601ec0198d2104f20802006c0931e6603840b680c900b223940858328800b037460380c9012600ac118800502b600c40814005800a00348534005980e024c048802b0009049603e8092824705ac699411f87960eca08cc07f04b1031e0639056822f14ac74b411381ba3d62087cf67021b0374760410b81ba04ca01bc0012271002601b8008821303741f140399962302c6be8fcf00721fd436d86e31ab61d1c35783a1074a358c13d8ba6815b02b408b41078b6e0292081cfbd1abd01860308d58813b01941f983a7211a027413181230149006600c8a4c80db0064036405f8032017a066c019019900fe00c803e820300640e74017802e07c207fc0190479026600c809881fb00640e2408d8032023207dc0190b2503de00c885081e700644e640f1803207da077c0171071038600c884c81bf006444e40c98032212a063c01920b9030e00b8518817b005c28a40bb8032031a055c019121d02a600c88f6814f006448440a580320fea051c0191215014e29380528143380466640838032331a03cd0a703b601e4244808314e2053c3f186b881370374391409380320322048c0190231020e07b80fa80fb0b7403e8083150a1a041fc807314260fcc02f408380fa0fe448d83f300fa020c15a807d05ba01cc53780912132078c7ab8e48812312244a9407da1f201f2041c14721f201f44fe90bc80fb037403f88f280bf2a1448780831529011602f878680772fe4699803b008901be5b6864f0aae1e8c3d287430dca0e0480a8ca280db23e444d8a6f111a4424701405790a63d4467740459a6a34e44298d32805b2be42804019803200b44708065008a0004050401981de006447080650c963e3c00080c300ae2c4c05186f3023d015e05288e0805b238403280ef012200b4771804b00ad00b600c88e100ca192c2538fdd000202f40d780ef008a0fe41fa807501520634570868b212a429c0d589e5021601f433685550059014e7ef87bd16a9009e2bd802680933eb402980011a75006600c83f900de3684077806d0092024a036c3f900de368400c80ef00da024e4788d4a80db0fe40378da1003201b40488ba5008a356407780f303d603844708001061602ac657406f80da03bc022809101e6029c037809303d6012404d857906be0194000830b1ab232bc5d280e1015714bc894822719e5026e03683f90156024c0f580ef0122038404b804903d63eac113409380de029c0778093024a1224078409393ca0fe404d89f7012619142ce810681370cec07e8ee680df01b4077804500de02ec06f80ff126627e418187d7094e121423f8a0d0136283a06fc3f901be2b9a07fc0ef00de03fc0e389ef131d03fe03780a701de011423f83f501fe131432886cd0b3a2b6a07fcad7138a2bdc36684a70137026c22940bb8262272c5228693149d01be05380ef021a01241fc848900de26ea053c0a70912257a053c06d01de05647bc87950e6e0e0c3c787b5014e29fc0ac8f790f2a1cdc1c181d907f206ac322859d0211029e1fc81ab012207ac1af80650002429c84a857714f616f2036cf9d00d901be4b6859f0ca2001a036c0ef13ca08c41fc80a700da23c403781ab163228544db8ae30cf61cd439786d10ec21bfc57e80bb099e03fa037c3f501de01b447880a713ca08c4080868500de0d6c23c872f0b2e167437f8eeb140a2ba45828a9504b6085a080c8f113ea2a145728ad9027a262c56986770b3a133c2df87b90f621b443b086ff01fd01b607780a70202040c4f2806d021e044c54984c5103a1f5c2cf89c3046629b2089c33905521a4c1fa8aea821f03bc4f280a70202040c036810d891224ca036c10d02b2024c19d84c300d90436263833d00d9040e1fc81fd13ca1654270881d0f16194c2ce87ad0206041c273810987ea2a02083c3f513d9040e1fa8ada8203029c11883f9035603bc06f89f715ce263419f8f79098e1e2c56a86cf0dfe1d7405d80ff87b20a440c78fba81bf0fe40d580df06763b9c26380fd8986024a06fc3f91432037c3498b0081e30fe40e38931136e1bd44c640ef91c20244052802b026d0296032809100ad01be052837908f1014e6bc824517490116048801900a6011408487d0808b398402983a1003202440778091008a01bc3e840458122) (ReplayFast.packedGroup 6 0x108c85a80490a4a010c6f5809f0082006c25384d301c200a482a8fed0fae0064018861b061600dc2a4891d09121fba00dc005001a006c021404b808e0b54006c043001a2382024d0b5008e35341438cb08037006c22e4047808643e400080dd01be23b2021c07f1141010603f80dd0022024c46e4005a16a022c002403f8aee42d2002c005161900f600281aa806f00140384031800a032a014c0051b4100561e888468027004c06e90b4802700540ff801b002615cc3018030802b238400d80130002157a009c01500f6004c6b78c07022a00a429a83a51d9e31a40588ba28053301c65680991f9e1b6c3b78015022a01ec0098d6f11c235ec014842918d240841638d2a802b006c58b83d31ae6180c01b400991c2000465680090036301c6bd88e100ca42d42f88b2b007a1b843ce822d1ade004c1638d7302de34aa004c01b11c2019485a8f5b195a301c6bd8c69036a00547fe8441007a35bc3718009002635ca01ec07b124a359a00dc00511c20194011801b093a0004049801107420e9485a803d010d006e1c288e100ca00041d283a10046006c00c80930022013c01f844b008203b200dc01b0939010606188c901dd00fe0028385003223840498023009e216c22b80810bc602f404180f6807b00f42208d7a807b42d4220803d1961006e85a801b0076180c01ecd4d174e358c143815b04e500ee6bd86331a9100de60583d31aed00c66bd8039074a209a017c8e1210e00040b94019800a0292006c02b00960d8c7238dea80170e946358d59087e1f44023823106f609f4105400591c2000400680dd11ba0014470800b00321a3407583128033042c04d800b02420e8400c802f000a4252017c5a50136001404b88e713b100664708001001a2282005c0190016238200cc0dd0032003416f89c480330fcc002801911c20c4c0179095008e429c03f800d01ba012406d83d101d6211a00cc8e1000a00bc1d4830b02120064018807920f100c60e58934805f00bc06e800d1bd900be1f98074804b0d84091400d801a0014023401b995e32843198cb0801b04ec4708093001a00ac00080c90036001401b401b800a03746f58097212900367998092800b0034002807d02310036049800c800b01fc0068093001a015401180050136009466c801a804b0034012825501fa129c79983f305ee02bc06e802f03ea03c4067829f021a37ac3398019018201a4542402f801a06740cb81c9001a00940118005021604ec0278771018e02b2012c00d000a016408580dd00860224041802f1fd2009408e8ac1013e37ac85e4025800a026c012402f801a024c002802301363364012d08b13410016006800506c600940118258804b0034002802f004700ac0494005804a108c011807f001a001411880dd0b6e01541d28ac7003e027c017824d01ca37ac03740238046009482a800c805f04940064025804a00bc03f8848805f0034049802f001a00941f980550002003404d8cd908e6216c799804f0216095404182131dee003417b804f015e042c06480c71daa00fa017c02508960034017819d009e026c02a846d0002046c05d402f801a016402a809c804b04ec006c0250076014400680dd0b6e0fcc01780751c1a092487c81cc805f0144006810901ba0b7c018821b11360034084803b004a00c4124808d01ba014416f897f068a04343398005046216dc5cd8d331a762fe469b835d005e014c39e82b90e5a1cec29e853b0ea200f4308811e8063009401d8256804b00ec12a821304b20bdc0068aef00a2010408686730226042400280dd07e600941b882df079e0ea40ae8075094e3b540678031150a029c5448f1f090605642698780806303343eb835d0156221c538805f152a1cc439a80e301661c643b58f91029a00c41f0402587e60374012807515c2429a012c00d021225fc1a2803b04b20bdc0288041021a19cc002823101ba16dc02b8a431eaa262481e873d06ae1cec3a2873f09e214f429d872d0ea21b943d4803d1f4603742db8ca717be32bc08f86110049015e006810912fe0fcc01d825905ee014402080dd154604343398113046216dc54580a3151e018454980d701c6049c02b8105194d015e1d6805d17f900ee006803b00fa09341d881c903763834028809b01ba058c8458994807701cc028800d022616a4084810b0746023c02b824f0496043c70686211356105c25c806d0075015e02b807300a2003406e90a700c609340338e0c80c7003408981590212429c0fd805104620374087806d1491015e1d183f300a2037402b80631075017641b8d5080a323841d08001074a001402e851d001a0a4c11885b707e6014405080b516a501465ff8ca505123f3c36d86df1b8e1ea404a80511a0a01d46ae40b58a3a08c47e687a50dca02847d18bde814314741188fcd0f4a1b943cf8dc70a7e02547e780e700ea325202ec005046203742db8ba518123584657853f00ba148c48082431f9a02e43cf87471f5e0e4a006c005046203742db800d11c202d406283a11ac2000465785231f9a1e9437280a0818b0314470800d000a03d429f80fb02ee2ffa07dc0050a7e08c42db817701ca357412483cb106e329207ac0050a3a031405a88e1001a08c42db855707421e7c3d187470d5e039c5a98bff22de01741c98c030c7a117c5eb844f1341039e118851d0aae))) (q (q (ReplayFast.packedGroup 5 0x24c008906a802f01940ff83a5000a090400b86030071007e120801d000a021436d870d0e8e093417b897f000e00a400f802706d212040484029800a09341208c8d00b6353c0228cec803f09046468005049a07fc00f805b046e33b2013cc8d1a9e257467640179aae005c786401d800a425200cc019000a294a00cc00514d5005e6ab83d1180d003e0798a6f007a08cc0148a66801b024c0158e728007001c006800512b600dc00180b901ba003c01f895e8007001401b81e31016003c4af8a270aee007418c878d0f1625243bc875d07b20f5c1d4810707b61d5c1c5839512ae02fc016864503660344069852b0caa166c2cc84631cd6000c020400f8022037401b80190062003c2bb857b12be05644ac858b129201241f389d9217a2f642688ea2801f00c401b8093016e00640b0800f02b22524262871f0f161d741eb83a90eae0e544ec400f806e005c2628f05001d005e00c80dd125a009c2538713097a24a401a83fd00ee07040218ff9184e0f9c1c28387002e20d2021c019004e03741bd85b307ce11f4237892a806b037461a840f1069009e01b816112421fec1ed81e30d0639540138e0303aa03043c6878b0caa166c2cc81b301a2034c00187790eba0f641eb8521075201043ab838b072a118c4954031806e02dc0f186830956409c3c4878b0f1e1dec3ae86bb0f6a010c0ac87fb0ffe15ec0138e03157e03e41ec8521006a194c2cd85990362034406980310921010e01b90270f161d7405b84ab205a1a0c0b2818b008615ec4a480490752011c1ea40498af600643ab83952105011e2ba90270f121dec25583c3207e123a021c037016e409c3c584ab0eba122c04980dd07b20f5c61d83a909b61374316842306f600dc05b809301ba003c6c98beb000230f45fc4037800a02a2014c59f0e0e1f24109807f04a5003e34181e31caa075476b80b91c061e343c4878b0f2a1eac32a86530b3a166c2cc80c10e421dec37f875d036206cc06880d300060f5c1ec836f0a4200dc0208491076a0a0c3ac8e0700521b541588139001e1762020c36f00620ed414187511c0e1cec36a8403070100de0f781f3051900c6202873b070210041ff869c801f14841b780310dca00a47d1828d03e60c5c0078037076a1d543a8879d0e76045c1538110806f124420287bf022d00c63ac87c5076a045c24840298df61b941338fa3051900860108b9a804b43e4010c0730246008401280051b25009603f8c9e804301cc091837b00fe03742118025087a10dc6d28021196e367c039812302022c4c11887f5182d006e00290bc801b00f4002c0dd0086024c02582f702fe011c002800d009a) (ReplayFast.packedGroup 3 0x1432580d8800f001c00780031745003e00380030c062e9a006c00d0101001e1188007000a00346348d2b001e35ea003c033000a08c410086db0e8e1b8c357827b0026001c0ad83a118c1003e220806a801b00340098005214d003600688e10462000c04b8e39074d003600788e1058e0032007c00303fe0964163802e801b421c002800303fe364c423801c80170964001c3a500160014120801d0006003c30d800d216600147dd8bfd091203fa007c0dd0016003c01180172169003e0028241003a01cc0ff802114de03cc24680e900320354007400b804a090400e831107460e94002801f007a01940058577002e)) (q (ReplayFast.packedGroup 2 0x400288e10002180c0018cac800b32c4001c0dd11c20034002803d216a001c00181ff0046002406d80130029001e003801c8013000c00585550011002e002800303fe3c34423400783fe002c00382311f76108c00d4007800e1edc6ab400780ca003c003400980760022007c0050026003c2288306801f) (ReplayFast.packedGroup 0 0x11c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23897 : (runProg 6 (evenMask 217) (s23897,get4 s23897 0) p23897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h60 h76 h86 h88 h90 h94 h100 h102 h104 h108 h112 h116 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23897 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4052 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z885 u26 26),(R Z5162 u102 102),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2090,(R (R Z6951 u24 24) u88 88),Z2090,Z2090⟩,(R u60 (R u44 Z3083 44) 60)⟩,⟨⟨(R Z166 u36 36),(R Z4284 u86 86),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1085,(R Z5365 u86 86),Z1085,Z1085⟩,⟨(R u60 (R u44 Z2252 44) 60),(R Z7142 u116 116),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,(R u63 (R u60 Z3271 60) 63)⟩,⟨⟨(R u104 Z386 104),(R Z4745 u76 76),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u60 Z1404 60),(R Z5815 u102 102),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨(R u113 Z2528 113),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3531⟩,⟨⟨Z688,(R (R Z5003 u76 76) u102 102),Z688,Z688⟩,⟨(R Z1736 u36 36),Z6756,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2775,(R Z7602 u116 116),Z2775,Z2775⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4079 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z951,(R Z5197 u86 86),Z951,Z951⟩,⟨Z2135,Z6993,Z2135,Z2135⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z227 65),(R Z4454 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1168,(R (R Z5404 u86 86) u112 112),Z1168,Z1168⟩,⟨Z2344,(R (R (R Z7204 u24 24) u88 88) u94 94),Z2344,Z2344⟩,Z3327⟩,⟨⟨(R u65 Z450 65),(R Z4906 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1491,(R (R Z6046 u24 24) u88 88),Z1491,Z1491⟩,⟨(R u49 Z2544 49),(R Z7486 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3589⟩,⟨⟨(R Z718 u94 94),(R Z5036 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z6802 u24 24) u88 88),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u63 Z2826 63),(R Z7685 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4124,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z985,Z5261,Z985,Z985⟩,⟨(R u44 Z2152 44),(R Z7036 u122 122),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3211⟩,⟨⟨Z284,Z4532,Z284,Z284⟩,⟨(R u90 Z1268 90),Z5662,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2361,(R Z7246 u94 94),Z2361,Z2361⟩,Z3410⟩,⟨⟨(R u90 Z505 90),(R Z4931 u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1522 u26 26),(R (R (R Z6399 u24 24) u88 88) u122 122),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2598 49),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3637⟩,⟨⟨(R u79 Z747 79),Z5062,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1929,(R Z6847 u122 122),Z1929,Z1929⟩,⟨(R (R Z2884 u24 24) u40 40),Z7737,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4202,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1045,(R Z5307 u112 112),Z1045,Z1045⟩,⟨(R u44 Z2191 44),(R (R Z7086 u24 24) u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z331 79),Z4648,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1369,(R Z5739 u112 112),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7293 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3493⟩,⟨⟨Z618,(R Z4955 u76 76),Z618,Z618⟩,⟨(R (R Z1654 u88 88) u94 94),Z6727,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2731 113),(R (R Z7537 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3677⟩,⟨⟨(R u15 Z766 15),(R Z5129 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1999 u40 40),(R Z6906 u94 94),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2956 113),Z7813,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4056 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z889 u26 26),(R Z5174 u112 112),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2105,(R (R Z6957 u24 24) u88 88),Z2105,Z2105⟩,(R u60 (R u44 Z3091 44) 60)⟩,⟨⟨(R u100 Z177 100),(R (R Z4298 u86 86) u112 112),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1095,(R Z5372 u86 86),Z1095,Z1095⟩,⟨(R u60 (R u44 Z2261 44) 60),Z7168,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z400 u88 88),(R Z4788 u86 86),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u60 Z1414 60),(R Z5843 u112 112),(R u60 Z1414 60),(R u60 Z1414 60)⟩,⟨(R u113 Z2532 113),(R (R (R Z7408 u24 24) u88 88) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3543⟩,⟨⟨Z692,(R Z5007 u76 76),Z692,Z692⟩,⟨(R Z1763 u102 102),(R (R Z6765 u24 24) u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2790,(R Z7635 u94 94),Z2790,Z2790⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4092 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z965,(R Z5203 u86 86),Z965,Z965⟩,⟨(R u44 Z2139 44),(R Z7006 u116 116),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z238 65),Z4468,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1179 u88 88),(R Z5490 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2349,(R (R Z7209 u24 24) u88 88),Z2349,Z2349⟩,Z3351⟩,⟨⟨(R Z480 u26 26),(R Z4914 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1497 u94 94),(R Z6222 u116 116),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2548 49),(R (R Z7497 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3602⟩,⟨⟨(R Z723 u94 94),(R Z5041 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1871,Z6809,Z1871,Z1871⟩,⟨(R u127 Z2841 127),(R (R Z7694 u94 94) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4142,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z998,(R Z5280 u102 102),Z998,Z998⟩,⟨Z2156,Z7045,Z2156,Z2156⟩,(R (R Z3226 u94 94) u122 122)⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4542,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u90 Z1322 90),(R Z5689 u112 112),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2365,(R Z7256 u122 122),Z2365,Z2365⟩,Z3418⟩,⟨⟨(R u15 Z519 15),(R (R Z4937 u76 76) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6591 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),(R (R (R (R Z7519 u24 24) u88 88) u94 94) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3644⟩,⟨⟨(R u79 Z751 79),(R Z5069 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1933,Z6861,Z1933,Z1933⟩,⟨(R (R Z2907 u88 88) u116 116),Z7755,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4237 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1063,(R Z5319 u86 86),Z1063,Z1063⟩,⟨Z2231,(R (R (R Z7092 u24 24) u88 88) u116 116),Z2231,Z2231⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z341 79),(R Z4696 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1376,(R (R Z5792 u102 102) u112 112),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7308 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3500⟩,⟨⟨(R u15 Z634 15),(R Z4960 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1659,(R (R Z6734 u24 24) u88 88),Z1659,Z1659⟩,⟨(R u113 Z2739 113),(R (R Z7544 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3684⟩,⟨⟨(R u79 Z787 79),Z5137,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2006 104),(R Z6914 u116 116),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2990 u26 26),(R (R Z7852 u116 116) u122 122),(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R Z3986 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4062 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z913 u86 86),(R Z5183 u112 112),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2112,Z6974,Z2112,Z2112⟩,(R u63 Z3127 63)⟩,⟨⟨(R u100 Z186 100),(R Z4310 u86 86),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1102 u24 24),(R (R Z5387 u86 86) u102 102),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2318,(R Z7177 u94 94),Z2318,Z2318⟩,Z3317⟩,⟨⟨Z429,Z4827,Z429,Z429⟩,⟨(R u90 Z1431 90),Z5851,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u113 Z2536 113),(R Z7440 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3560⟩,⟨⟨Z697,(R (R Z5021 u76 76) u102 102),Z697,Z697⟩,⟨(R Z1788 u36 36),Z6783,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2803 u86 86) u102 102),Z7646,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4104 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z970,Z5215,Z970,Z970⟩,⟨Z2144,Z7014,Z2144,Z2144⟩,Z3194⟩,⟨⟨Z249,Z4494,Z249,Z249⟩,⟨Z1254,(R Z5604 u112 112),Z1254,Z1254⟩,⟨Z2353,(R (R (R Z7214 u24 24) u88 88) u122 122),Z2353,Z2353⟩,Z3359⟩,⟨⟨(R Z484 u26 26),(R Z4918 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1504,(R (R Z6350 u24 24) u88 88),Z1504,Z1504⟩,⟨(R u113 Z2573 113),(R (R (R Z7501 u24 24) u88 88) u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3616⟩,⟨⟨(R u15 Z732 15),(R Z5046 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1894,(R Z6826 u116 116),Z1894,Z1894⟩,⟨(R u127 Z2850 127),(R (R Z7702 u94 94) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4160,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1017 u88 88),Z5285,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2180,Z7058,Z2180,Z2180⟩,(R u63 Z3234 63)⟩,⟨⟨(R u15 Z302 15),(R Z4592 u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5720 u102 102),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2380,Z7270,Z2380,Z2380⟩,Z3456⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4943 u76 76) u86 86) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6716,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2645 u116 116),(R (R Z7523 u24 24) u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3661⟩,⟨⟨Z758,(R Z5080 u86 86),Z758,Z758⟩,⟨Z1943,(R Z6881 u116 116),Z1943,Z1943⟩,⟨(R u49 Z2920 49),(R Z7765 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3875⟩⟩,⟨⟨⟨Z139,Z4250,Z139,Z139⟩,⟨(R Z1070 u86 86),(R (R Z5348 u86 86) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2238 u108 108),(R Z7115 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3263 127)⟩,⟨⟨Z349,(R Z4718 u112 112),Z349,Z349⟩,⟨Z1390,(R Z5799 u102 102),Z1390,Z1390⟩,⟨(R u49 Z2514 49),(R (R (R Z7317 u24 24) u88 88) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3517⟩,⟨⟨(R u79 Z648 79),(R (R Z4982 u76 76) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6744,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2750,(R (R (R Z7556 u24 24) u88 88) u122 122),Z2750,Z2750⟩,Z3699⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5142,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2029,(R (R Z6918 u24 24) u88 88),Z2029,Z2029⟩,(R u63 Z3037 63),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4074 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z941,Z5191,Z941,Z941⟩,⟨Z2130,(R Z6982 u94 94),Z2130,Z2130⟩,(R u127 Z3151 127)⟩,⟨⟨(R u1 Z213 1),(R Z4356 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1151 u24 24),(R Z5397 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2328,Z7198,Z2328,Z2328⟩,Z3323⟩,⟨⟨(R u65 Z441 65),(R Z4890 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1464,(R Z5870 u112 112),Z1464,Z1464⟩,⟨(R u113 Z2540 113),(R Z7460 u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3575⟩,⟨⟨Z708,(R (R (R Z5025 u76 76) u102 102) u112 112),Z708,Z708⟩,⟨(R u100 Z1798 100),(R (R Z6793 u24 24) u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u63 Z2808 63),(R Z7675 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4112 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z978,Z5251,Z978,Z978⟩,⟨(R u44 Z2148 44),(R Z7031 u116 116),(R u44 Z2148 44),(R u44 Z2148 44)⟩,Z3198⟩,⟨⟨Z263,(R Z4518 u102 102),Z263,Z263⟩,⟨(R u90 Z1262 90),Z5655,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2357,(R Z7238 u94 94),Z2357,Z2357⟩,Z3394⟩,⟨⟨(R u90 Z495 90),(R Z4925 u76 76),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1514,(R (R (R Z6390 u24 24) u88 88) u116 116),Z1514,Z1514⟩,⟨Z2594,(R (R (R Z7509 u24 24) u88 88) u116 116),Z2594,Z2594⟩,Z3620⟩,⟨⟨(R u79 Z743 79),(R (R Z5053 u76 76) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1918 u102 102),Z6840,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2880 u40 40),(R Z7728 u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3831⟩⟩,⟨⟨⟨Z88,Z4180,Z88,Z88⟩,⟨(R (R Z1022 u88 88) u116 116),Z5295,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R (R Z2186 u108 108) u122 122),Z7080,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z315 15),(R Z4612 u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1363,(R Z5728 u112 112),Z1363,Z1363⟩,⟨(R (R Z2395 u102 102) u112 112),Z7288,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3467⟩,⟨⟨(R Z562 u76 76),(R (R Z4947 u76 76) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1629,Z6721,Z1629,Z1629⟩,⟨(R u49 Z2706 49),(R (R Z7529 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3670⟩,⟨⟨(R u15 Z762 15),(R Z5087 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1950 u40 40),Z6897,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2935,(R Z7791 u116 116),Z2935,Z2935⟩,Z3881⟩⟩,⟨⟨⟨Z158,(R Z4272 u86 86),Z158,Z158⟩,⟨Z1081,(R Z5356 u86 86),Z1081,Z1081⟩,⟨(R u60 (R u44 Z2245 44) 60),Z7129,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,(R u63 Z3267 63)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4738 u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1399,(R (R Z5807 u102 102) u112 112),Z1399,Z1399⟩,⟨(R u49 Z2524 49),(R Z7344 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3524⟩,⟨⟨(R u79 Z659 79),(R (R Z4993 u76 76) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6749,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2768,(R (R (R Z7564 u24 24) u88 88) u116 116),Z2768,Z2768⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5147,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z6947 u24 24) u88 88),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,(R u127 Z3062 127),Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4053 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z886 u26 26),(R Z5164 u102 102),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2093,(R (R Z6953 u24 24) u88 88),Z2093,Z2093⟩,(R u60 (R u44 Z3085 44) 60)⟩,⟨⟨(R Z167 u36 36),(R Z4290 u86 86),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1086,(R Z5366 u86 86),Z1086,Z1086⟩,⟨(R u60 (R u44 Z2254 44) 60),Z7159,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u104 Z392 104),(R (R Z4747 u76 76) u112 112),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1411,(R Z5819 u112 112),Z1411,Z1411⟩,⟨(R u113 Z2529 113),(R (R Z7401 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3536⟩,⟨⟨Z689,(R Z5004 u76 76),Z689,Z689⟩,⟨Z1737,(R Z6761 u116 116),Z1737,Z1737⟩,⟨Z2776,(R Z7620 u116 116),Z2776,Z2776⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4080 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z952,(R (R Z5199 u86 86) u102 102),Z952,Z952⟩,⟨Z2136,Z6997,Z2136,Z2136⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z232 65),(R Z4456 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1174,(R (R Z5412 u86 86) u112 112),Z1174,Z1174⟩,⟨Z2345,(R (R Z7205 u24 24) u88 88),Z2345,Z2345⟩,Z3328⟩,⟨⟨(R u65 Z452 65),(R Z4909 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1494 u94 94),(R (R Z6114 u24 24) u88 88),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2545 49),(R (R Z7487 u116 116) u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3591⟩,⟨⟨(R Z720 u94 94),(R Z5037 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R (R Z6803 u24 24) u88 88) u116 116),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u127 Z2834 127),(R (R Z7686 u116 116) u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4126 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z986,(R Z5264 u112 112),Z986,Z986⟩,⟨Z2153,Z7038,Z2153,Z2153⟩,Z3217⟩,⟨⟨(R Z294 u86 86),Z4536,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1287,(R (R Z5676 u102 102) u112 112),Z1287,Z1287⟩,⟨Z2362,Z7249,Z2362,Z2362⟩,Z3412⟩,⟨⟨(R Z507 u76 76),(R (R Z4933 u76 76) u112 112),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1525 u26 26),(R (R (R Z6400 u24 24) u88 88) u122 122),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2606 49),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3639⟩,⟨⟨(R u79 Z748 79),(R Z5064 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1930,(R Z6855 u122 122),Z1930,Z1930⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7740 u122 122),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4204,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1046,(R Z5309 u112 112),Z1046,Z1046⟩,⟨Z2215,(R (R Z7087 u24 24) u88 88),Z2215,Z2215⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z334 79),(R Z4660 u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1370,(R Z5747 u112 112),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7296 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3495⟩,⟨⟨(R u15 Z621 15),(R (R Z4957 u76 76) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1655 u94 94),(R Z6728 u116 116),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2732 113),(R (R (R Z7538 u24 24) u88 88) u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3679⟩,⟨⟨(R u15 Z767 15),Z5130,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2001 u40 40),Z6907,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2958 113),(R Z7837 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4057 u76 76) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 Z904 90),Z5175,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2107,(R (R (R Z6958 u24 24) u88 88) u122 122),Z2107,Z2107⟩,Z3124⟩,⟨⟨Z179,(R (R Z4300 u86 86) u112 112),Z179,Z179⟩,⟨Z1096,(R (R Z5382 u86 86) u102 102),Z1096,Z1096⟩,⟨Z2295,(R Z7170 u116 116),Z2295,Z2295⟩,(R u127 Z3294 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z4790 u86 86) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1421 90),Z5846,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2533 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3553⟩,⟨⟨Z693,(R (R Z5008 u76 76) u112 112),Z693,Z693⟩,⟨Z1765,(R Z6768 u94 94),Z1765,Z1765⟩,⟨(R Z2800 u102 102),(R (R Z7640 u94 94) u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4096 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z966,(R (R Z5204 u86 86) u112 112),Z966,Z966⟩,⟨(R u44 Z2140 44),Z7010,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3175⟩,⟨⟨(R u65 Z239 65),Z4470,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1180 u88 88),(R Z5495 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2350,(R (R Z7211 u24 24) u88 88),Z2350,Z2350⟩,Z3352⟩,⟨⟨Z481,(R Z4915 u76 76),Z481,Z481⟩,⟨Z1499,Z6228,Z1499,Z1499⟩,⟨(R u49 Z2549 49),(R (R (R Z7498 u24 24) u88 88) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3613⟩,⟨⟨(R u15 Z726 15),(R Z5042 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1873,Z6812,Z1873,Z1873⟩,⟨(R u127 Z2846 127),(R Z7695 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4146,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,(R (R Z5281 u102 102) u112 112),Z999,Z999⟩,⟨Z2167,(R Z7050 u116 116),Z2167,Z2167⟩,(R (R Z3228 u94 94) u122 122)⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4544,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u90 Z1328 90),(R Z5702 u112 112),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2366,(R Z7262 u116 116),Z2366,Z2366⟩,Z3420⟩,⟨⟨(R u15 Z524 15),(R (R Z4939 u76 76) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6713,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3647⟩,⟨⟨(R u79 Z754 79),Z5072,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1934,(R Z6862 u122 122),Z1934,Z1934⟩,⟨Z2912,(R Z7758 u122 122),Z2912,Z2912⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4239 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1064,(R (R Z5323 u86 86) u112 112),Z1064,Z1064⟩,⟨Z2235,(R (R Z7093 u24 24) u88 88),Z2235,Z2235⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z343 79),Z4706,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1377,(R Z5795 u102 102),Z1377,Z1377⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3505⟩,⟨⟨(R u79 Z645 79),(R (R Z4962 u76 76) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6737 u94 94),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),(R (R (R Z7545 u24 24) u88 88) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3686⟩,⟨⟨(R u79 Z792 79),(R Z5139 u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z2007 104),Z6915,(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3018,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4064 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,Z5186,Z917,Z917⟩,⟨Z2113,(R Z6979 u116 116),Z2113,Z2113⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z188 u76 76),(R Z4312 u86 86),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1129,(R (R Z5389 u86 86) u102 102),Z1129,Z1129⟩,⟨Z2319,Z7186,Z2319,Z2319⟩,Z3318⟩,⟨⟨(R u65 Z434 65),(R Z4845 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z5857 u112 112),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u113 Z2537 113),(R (R Z7441 u94 94) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3561⟩,⟨⟨Z702,(R (R Z5022 u76 76) u102 102),Z702,Z702⟩,⟨(R Z1789 u36 36),Z6789,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7650,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4106 u76 76) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z972,Z5236,Z972,Z972⟩,⟨Z2145,(R Z7024 u116 116),Z2145,Z2145⟩,Z3195⟩,⟨⟨Z251,(R Z4498 u112 112),Z251,Z251⟩,⟨(R Z1256 u26 26),(R Z5647 u112 112),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2354,(R Z7224 u116 116),Z2354,Z2354⟩,Z3378⟩,⟨⟨(R Z485 u26 26),(R Z4920 u76 76),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1508,(R (R (R Z6358 u24 24) u88 88) u94 94),Z1508,Z1508⟩,⟨(R u113 Z2574 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3617⟩,⟨⟨(R u15 Z735 15),(R Z5048 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1896,(R Z6829 u94 94),Z1896,Z1896⟩,⟨(R u127 Z2852 127),(R (R Z7709 u94 94) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4174 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5292,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z7065 u116 116),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u15 Z305 15),(R Z4596 u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5721 u102 102) u112 112),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2381,(R Z7280 u116 116),Z2381,Z2381⟩,Z3460⟩,⟨⟨(R u79 Z555 79),(R (R Z4944 u76 76) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6717 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u60 Z2652 60),(R (R Z7525 u24 24) u88 88),(R u60 Z2652 60),(R u60 Z2652 60)⟩,Z3663⟩,⟨⟨(R u15 Z759 15),(R Z5081 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1944,(R (R Z6882 u116 116) u122 122),Z1944,Z1944⟩,⟨(R u49 Z2921 49),(R Z7766 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3877⟩⟩,⟨⟨⟨Z141,(R Z4262 u86 86),Z141,Z141⟩,⟨(R Z1071 u86 86),(R Z5351 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2240 u108 108),(R Z7118 u94 94),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3264⟩,⟨⟨Z353,(R Z4720 u112 112),Z353,Z353⟩,⟨Z1392,(R Z5801 u102 102),Z1392,Z1392⟩,⟨(R u49 Z2515 49),(R (R Z7318 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3519⟩,⟨⟨(R u79 Z656 79),(R Z4984 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6745 u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2753,(R (R (R Z7561 u24 24) u88 88) u116 116),Z2753,Z2753⟩,Z3703⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5143,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6929 u116 116),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R u127 Z3056 127),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4076 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z948,(R Z5193 u86 86),Z948,Z948⟩,⟨Z2131,(R Z6984 u94 94),Z2131,Z2131⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z221 65),Z4422,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1153 u24 24),(R (R Z5399 u86 86) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2330,(R Z7199 u116 116),Z2330,Z2330⟩,Z3324⟩,⟨⟨(R u65 Z446 65),(R Z4900 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1470,(R Z6017 u116 116),Z1470,Z1470⟩,⟨Z2541,(R Z7478 u122 122),Z2541,Z2541⟩,Z3577⟩,⟨⟨Z710,(R (R Z5026 u76 76) u102 102),Z710,Z710⟩,⟨(R u100 Z1799 100),(R (R Z6794 u24 24) u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2811 63),(R Z7677 u122 122),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4118 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z979,(R Z5254 u112 112),Z979,Z979⟩,⟨(R u44 Z2149 44),Z7032,(R u44 Z2149 44),(R u44 Z2149 44)⟩,Z3200⟩,⟨⟨Z267,(R Z4520 u102 102),Z267,Z267⟩,⟨(R u90 Z1264 90),Z5656,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2358,(R Z7240 u94 94),Z2358,Z2358⟩,Z3395⟩,⟨⟨(R u90 Z502 90),(R Z4926 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1515,(R (R (R Z6391 u24 24) u88 88) u116 116),Z1515,Z1515⟩,⟨(R u49 Z2595 49),(R (R Z7510 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3632⟩,⟨⟨(R u79 Z744 79),(R Z5055 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1919 u102 102),Z6842,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2881 u24 24),(R (R Z7729 u94 94) u122 122),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4186,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,Z5297,Z1023,Z1023⟩,⟨(R Z2187 u122 122),(R (R Z7083 u24 24) u88 88),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z318 15),(R Z4618 u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1364,Z5731,Z1364,Z1364⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z7290 u116 116),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3488⟩,⟨⟨(R u44 Z580 44),(R (R (R Z4948 u76 76) u86 86) u112 112),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1630 u24 24),Z6722,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2707 49),(R (R (R Z7530 u24 24) u88 88) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3671⟩,⟨⟨(R u15 Z763 15),Z5095,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1977,(R Z6898 u116 116),Z1977,Z1977⟩,⟨(R u113 Z2952 113),(R (R Z7795 u116 116) u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3882⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4278 u86 86) u102 102),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1082,(R (R Z5359 u86 86) u112 112),Z1082,Z1082⟩,⟨(R u44 Z2246 44),Z7131,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u63 Z3268 63)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4740 u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1400,(R Z5810 u102 102),Z1400,Z1400⟩,⟨(R u113 Z2525 113),(R (R Z7350 u94 94) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3525⟩,⟨⟨(R u79 Z660 79),(R Z4995 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,(R (R Z6750 u24 24) u88 88),Z1712,Z1712⟩,⟨Z2769,(R (R (R (R Z7565 u24 24) u88 88) u116 116) u122 122),Z2769,Z2769⟩,Z3733⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5158 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R (R Z6948 u24 24) u88 88) u94 94),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,(R u127 Z3063 127),(R Z4049 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4054 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z887,(R Z5168 u112 112),Z887,Z887⟩,⟨Z2102,(R (R Z6955 u24 24) u88 88),Z2102,Z2102⟩,(R u60 Z3086 60)⟩,⟨⟨Z173,(R Z4294 u86 86),Z173,Z173⟩,⟨Z1093,(R (R Z5369 u86 86) u112 112),Z1093,Z1093⟩,⟨(R u44 Z2255 44),(R Z7160 u116 116),(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u104 Z394 104),Z4751,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u60 Z1412 60),(R Z5834 u112 112),(R u60 Z1412 60),(R u60 Z1412 60)⟩,⟨(R u113 Z2530 113),(R (R Z7402 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3540⟩,⟨⟨Z690,(R Z5005 u76 76),Z690,Z690⟩,⟨(R u100 Z1752 100),Z6762,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2778,(R Z7627 u116 116),Z2778,Z2778⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4086 u76 76) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z960,(R Z5200 u86 86),Z960,Z960⟩,⟨(R u44 Z2137 44),(R Z6998 u116 116),(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z233 65),Z4460,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1176 u88 88),(R (R Z5414 u86 86) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2347,(R (R Z7206 u24 24) u88 88),Z2347,Z2347⟩,Z3335⟩,⟨⟨Z459,(R Z4910 u76 76),Z459,Z459⟩,⟨(R Z1495 u94 94),(R Z6158 u116 116),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2546 49),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3596⟩,⟨⟨(R Z721 u94 94),(R (R Z5038 u76 76) u112 112),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z6804 u24 24) u88 88),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u127 Z2837 127),(R Z7687 u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4138,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z990,Z5267,Z990,Z990⟩,⟨Z2154,(R (R Z7039 u24 24) u88 88),Z2154,Z2154⟩,(R Z3224 u122 122)⟩,⟨⟨(R Z295 u102 102),(R Z4538 u112 112),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u90 Z1316 90),(R Z5677 u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2363,Z7253,Z2363,Z2363⟩,Z3413⟩,⟨⟨Z512,(R Z4934 u76 76),Z512,Z512⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6438 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3641⟩,⟨⟨(R u79 Z749 79),Z5066,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1931,Z6859,Z1931,Z1931⟩,⟨(R u104 Z2888 104),(R Z7745 u116 116),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4206,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1048,Z5311,Z1048,Z1048⟩,⟨Z2229,(R (R Z7089 u24 24) u88 88),Z2229,Z2229⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z335 79),(R Z4678 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1371,(R Z5749 u112 112),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7304 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3496⟩,⟨⟨(R u15 Z622 15),(R Z4958 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1656 u88 88) u94 94),Z6729,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2733 113),(R (R Z7542 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3680⟩,⟨⟨(R u15 Z768 15),(R Z5134 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2002 u40 40),Z6909,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2961 u122 122),(R Z7839 u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4058 u76 76) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z905 90),Z5177,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2108,(R Z6968 u116 116),Z2108,Z2108⟩,(R u63 Z3125 63)⟩,⟨⟨(R u100 Z180 100),(R Z4302 u86 86),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1099 u24 24),(R (R Z5383 u86 86) u102 102),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z2300,Z7173,Z2300,Z2300⟩,(R u127 Z3299 127)⟩,⟨⟨(R u1 Z415 1),(R Z4791 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1422 90),(R Z5847 u112 112),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2534 113),(R (R (R Z7410 u24 24) u88 88) u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3557⟩,⟨⟨Z695,(R Z5009 u76 76),Z695,Z695⟩,⟨(R Z1786 u36 36),Z6777,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2801 u86 86),(R (R Z7642 u94 94) u122 122),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3760⟩⟩,⟨⟨⟨Z35,(R Z4098 u76 76),Z35,Z35⟩,⟨Z967,(R Z5205 u86 86),Z967,Z967⟩,⟨Z2141,Z7012,Z2141,Z2141⟩,Z3177⟩,⟨⟨Z244,Z4472,Z244,Z244⟩,⟨Z1181,(R Z5599 u102 102),Z1181,Z1181⟩,⟨Z2351,(R (R (R Z7212 u24 24) u88 88) u116 116),Z2351,Z2351⟩,Z3355⟩,⟨⟨(R Z482 u26 26),(R Z4916 u76 76),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1502,(R Z6283 u116 116),Z1502,Z1502⟩,⟨(R u49 Z2550 49),(R (R Z7499 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3614⟩,⟨⟨(R u15 Z728 15),(R (R Z5043 u76 76) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1874,(R Z6815 u116 116),Z1874,Z1874⟩,⟨(R u127 Z2847 127),(R (R Z7696 u94 94) u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4148,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1004,(R Z5282 u102 102),Z1004,Z1004⟩,⟨Z2169,Z7051,Z2169,Z2169⟩,(R (R Z3229 u94 94) u122 122)⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4550,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5704 u112 112),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2367,(R Z7264 u122 122),Z2367,Z2367⟩,Z3434⟩,⟨⟨(R u15 Z531 15),(R (R Z4940 u76 76) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6714,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2635 113),(R (R (R (R Z7521 u24 24) u88 88) u94 94) u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3649⟩,⟨⟨(R u79 Z755 79),(R Z5077 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1941,(R Z6873 u122 122),Z1941,Z1941⟩,⟨(R u49 Z2914 49),(R Z7763 u116 116),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4240 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1065,(R Z5326 u86 86),Z1065,Z1065⟩,⟨(R Z2236 u108 108),(R (R (R Z7094 u24 24) u88 88) u122 122),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z344 79),(R Z4710 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1388,(R Z5797 u102 102),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7310 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3506⟩,⟨⟨(R u79 Z646 79),(R Z4965 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6738,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),(R (R Z7553 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3688⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5140,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u104 Z2009 104),(R Z6916 u122 122),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u63 (R u60 Z3024 60) 63),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4070 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,(R Z5187 u112 112),Z922,Z922⟩,⟨Z2115,Z6980,Z2115,Z2115⟩,(R u63 Z3137 63)⟩,⟨⟨(R u1 Z200 1),Z4328,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1141,(R (R Z5393 u86 86) u112 112),Z1141,Z1141⟩,⟨Z2326,(R (R Z7188 u24 24) u88 88),Z2326,Z2326⟩,Z3319⟩,⟨⟨(R u65 Z437 65),(R Z4855 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1447,(R Z5859 u112 112),Z1447,Z1447⟩,⟨(R u113 Z2538 113),Z7445,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3572⟩,⟨⟨Z704,(R (R Z5023 u76 76) u102 102),Z704,Z704⟩,⟨(R u100 Z1796 100),(R Z6790 u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7651 u122 122),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4108 u76 76) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z973,(R Z5243 u112 112),Z973,Z973⟩,⟨Z2146,Z7025,Z2146,Z2146⟩,Z3196⟩,⟨⟨Z261,(R Z4500 u112 112),Z261,Z261⟩,⟨(R Z1259 u26 26),(R Z5649 u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2355,(R Z7235 u116 116),Z2355,Z2355⟩,Z3380⟩,⟨⟨(R u90 Z491 90),(R (R Z4921 u76 76) u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1509,(R (R (R Z6359 u24 24) u88 88) u94 94),Z1509,Z1509⟩,⟨(R u113 Z2577 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3618⟩,⟨⟨(R u15 Z741 15),(R Z5050 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1897,(R Z6835 u94 94),Z1897,Z1897⟩,⟨Z2855,(R (R Z7720 u94 94) u116 116),Z2855,Z2855⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4176 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5293,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R Z2184 u108 108),(R (R Z7068 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z308 15),(R Z4604 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5722 u102 102),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2384,Z7281,Z2384,Z2384⟩,Z3463⟩,⟨⟨(R u79 Z556 79),(R (R Z4945 u76 76) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1606,Z6719,Z1606,Z1606⟩,⟨(R u60 Z2665 60),(R (R Z7527 u24 24) u88 88),(R u60 Z2665 60),(R u60 Z2665 60)⟩,Z3666⟩,⟨⟨(R u15 Z760 15),(R (R Z5084 u86 86) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1946 u40 40),(R Z6883 u122 122),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2930 49),(R (R Z7767 u116 116) u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3878⟩⟩,⟨⟨⟨Z152,(R Z4266 u86 86),Z152,Z152⟩,⟨(R Z1072 u86 86),(R (R Z5354 u86 86) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2241,(R Z7124 u94 94),Z2241,Z2241⟩,(R u63 (R u60 Z3265 60) 63)⟩,⟨⟨(R Z375 u40 40),(R Z4733 u76 76),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1393,(R (R Z5803 u102 102) u112 112),Z1393,Z1393⟩,⟨(R u49 Z2518 49),(R (R (R Z7319 u24 24) u88 88) u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3521⟩,⟨⟨(R u79 Z657 79),(R (R Z4987 u76 76) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6747 u122 122),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2765,(R (R Z7562 u24 24) u88 88),Z2765,Z2765⟩,Z3704⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5144 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R Z6932 u24 24) u88 88),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,(R u127 Z3057 127),(R Z4034 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4077 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z949,(R Z5195 u86 86),Z949,Z949⟩,⟨Z2133,(R Z6988 u94 94),Z2133,Z2133⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z225 65),Z4428,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1154 u24 24),(R Z5400 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2342,(R (R Z7202 u24 24) u88 88),Z2342,Z2342⟩,Z3325⟩,⟨⟨(R u65 Z447 65),(R Z4904 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1471,(R Z6018 u116 116),Z1471,Z1471⟩,⟨(R u49 Z2542 49),Z7484,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3578⟩,⟨⟨Z712,(R (R Z5028 u76 76) u102 102),Z712,Z712⟩,⟨(R u100 Z1800 100),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z2814 63),(R Z7682 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4120 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z980,Z5257,Z980,Z980⟩,⟨(R u44 Z2150 44),(R Z7034 u116 116),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3201⟩,⟨⟨Z272,Z4524,Z272,Z272⟩,⟨(R u90 Z1265 90),(R Z5659 u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2359,(R Z7244 u94 94),Z2359,Z2359⟩,Z3397⟩,⟨⟨Z503,(R (R Z4928 u76 76) u102 102),Z503,Z503⟩,⟨Z1516,(R (R (R Z6392 u24 24) u88 88) u116 116),Z1516,Z1516⟩,⟨(R u49 Z2596 49),(R (R (R Z7511 u24 24) u88 88) u122 122),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3633⟩,⟨⟨(R u79 Z745 79),(R Z5057 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1920 u102 102),Z6844,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7730 u94 94) u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4190 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1025,(R Z5299 u112 112),Z1025,Z1025⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R (R Z7084 u24 24) u88 88) u94 94),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z320 15),(R Z4620 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1366,(R Z5734 u112 112),Z1366,Z1366⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z7291 u116 116) u122 122),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3489⟩,⟨⟨(R u44 Z585 44),(R (R Z4949 u76 76) u86 86),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1631 u24 24),Z6723,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2719 49),(R (R Z7531 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3672⟩,⟨⟨(R u15 Z764 15),Z5120,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1989,Z6901,Z1989,Z1989⟩,⟨(R u113 Z2953 113),(R Z7807 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3885⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4280 u86 86) u102 102),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1083,(R Z5360 u86 86),Z1083,Z1083⟩,⟨(R u60 (R u44 Z2248 44) 60),Z7133,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,(R u63 (R u60 Z3269 60) 63)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4742 u76 76) u102 102),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u60 Z1401 60),(R (R Z5811 u102 102) u112 112),(R u60 Z1401 60),(R u60 Z1401 60)⟩,⟨(R u113 Z2526 113),(R Z7395 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3527⟩,⟨⟨Z669,(R Z4999 u76 76),Z669,Z669⟩,⟨(R Z1733 u36 36),(R Z6753 u94 94),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2773,(R (R (R Z7566 u24 24) u88 88) u122 122),Z2773,Z2773⟩,Z3735⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5160 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2083,(R (R Z6949 u24 24) u88 88),Z2083,Z2083⟩,(R Z3068 u124 124),(R Z4050 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4055 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z888 u26 26),Z5173,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2104,(R (R (R Z6956 u24 24) u88 88) u116 116),Z2104,Z2104⟩,(R u60 (R u44 Z3087 44) 60)⟩,⟨⟨(R u100 Z174 100),(R (R Z4297 u86 86) u112 112),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1094,(R Z5370 u86 86),Z1094,Z1094⟩,⟨(R u60 (R u44 Z2258 44) 60),(R Z7167 u116 116),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u104 Z397 104),(R Z4775 u102 102),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u60 Z1413 60),(R Z5839 u112 112),(R u60 Z1413 60),(R u60 Z1413 60)⟩,⟨(R u113 Z2531 113),(R (R Z7407 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3542⟩,⟨⟨Z691,(R Z5006 u76 76),Z691,Z691⟩,⟨(R u100 Z1753 100),Z6764,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2781,(R Z7630 u116 116),Z2781,Z2781⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4088 u76 76) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z964,(R Z5202 u86 86),Z964,Z964⟩,⟨(R u44 Z2138 44),Z6999,(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z237 65),Z4466,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1177 u88 88),(R Z5484 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2348,(R (R Z7207 u24 24) u88 88),Z2348,Z2348⟩,Z3341⟩,⟨⟨Z472,(R (R Z4912 u76 76) u102 102),Z472,Z472⟩,⟨(R Z1496 u94 94),(R (R Z6178 u24 24) u88 88),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2547 49),(R (R Z7491 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3598⟩,⟨⟨(R Z722 u94 94),(R Z5039 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R Z6805 u24 24) u88 88) u122 122),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u127 Z2840 127),(R Z7693 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4140,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z995 u24 24),(R Z5278 u102 102),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2155,Z7043,Z2155,Z2155⟩,(R (R Z3225 u94 94) u122 122)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4540 u112 112),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1317 90),(R Z5679 u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2364,Z7255,Z2364,Z2364⟩,Z3417⟩,⟨⟨(R u15 Z518 15),(R Z4936 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6589 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3642⟩,⟨⟨(R u79 Z750 79),Z5068,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1932,(R Z6860 u116 116),Z1932,Z1932⟩,⟨(R u104 Z2899 104),(R Z7747 u122 122),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4232,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1049,(R Z5316 u86 86),Z1049,Z1049⟩,⟨Z2230,(R (R Z7091 u24 24) u88 88),Z2230,Z2230⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z340 79),(R Z4680 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1375,Z5751,Z1375,Z1375⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7307 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3498⟩,⟨⟨(R u15 Z630 15),(R Z4959 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1657 u88 88),(R Z6730 u122 122),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2738 113),(R (R (R Z7543 u24 24) u88 88) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3682⟩,⟨⟨(R u79 Z786 79),Z5135,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2004 104),Z6913,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u60 Z2977 60),(R (R Z7850 u116 116) u122 122),(R u60 Z2977 60),(R u60 Z2977 60)⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4060 u76 76) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z910 90),Z5182,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2110,Z6972,Z2110,Z2110⟩,(R u63 Z3126 63)⟩,⟨⟨(R u100 Z183 100),(R Z4304 u86 86),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1100 u24 24),(R (R (R Z5386 u86 86) u102 102) u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2317,(R (R Z7174 u24 24) u88 88),Z2317,Z2317⟩,(R (R Z3316 u112 112) u124 124)⟩,⟨⟨(R u1 Z426 1),(R (R Z4795 u86 86) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1425,(R Z5849 u112 112),Z1425,Z1425⟩,⟨(R u113 Z2535 113),(R Z7420 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3559⟩,⟨⟨Z696,(R Z5011 u76 76),Z696,Z696⟩,⟨(R Z1787 u36 36),(R (R Z6779 u24 24) u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7644,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4100 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,(R Z5207 u86 86),Z969,Z969⟩,⟨Z2143,(R Z7013 u116 116),Z2143,Z2143⟩,Z3182⟩,⟨⟨Z247,(R Z4478 u102 102),Z247,Z247⟩,⟨Z1235,Z5601,Z1235,Z1235⟩,⟨Z2352,(R (R Z7213 u24 24) u88 88),Z2352,Z2352⟩,Z3357⟩,⟨⟨(R Z483 u26 26),(R (R Z4917 u76 76) u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1503,(R (R Z6294 u24 24) u88 88),Z1503,Z1503⟩,⟨(R u49 Z2551 49),(R (R (R Z7500 u24 24) u88 88) u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3615⟩,⟨⟨(R u15 Z731 15),(R Z5044 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1875,(R Z6817 u122 122),Z1875,Z1875⟩,⟨(R u127 Z2849 127),(R Z7697 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4156 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1010,(R Z5284 u102 102),Z1010,Z1010⟩,⟨Z2171,(R (R Z7054 u24 24) u88 88),Z2171,Z2171⟩,(R u63 Z3232 63)⟩,⟨⟨Z300,Z4552,Z300,Z300⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5706,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2368,Z7268,Z2368,Z2368⟩,Z3452⟩,⟨⟨(R u79 Z550 79),(R (R Z4941 u76 76) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6715,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),(R (R Z7522 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3651⟩,⟨⟨(R u79 Z757 79),(R (R Z5079 u86 86) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1942,(R Z6878 u116 116),Z1942,Z1942⟩,⟨(R u49 Z2917 49),Z7764,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4244,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1069,(R Z5341 u86 86),Z1069,Z1069⟩,⟨(R Z2237 u108 108),(R Z7104 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z346 79),(R Z4712 u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1389,(R (R Z5798 u102 102) u112 112),Z1389,Z1389⟩,⟨(R Z2478 u40 40),(R (R Z7311 u24 24) u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3512⟩,⟨⟨(R u79 Z647 79),(R Z4980 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6742,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),(R (R (R Z7554 u24 24) u88 88) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3697⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5141,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2010 104),Z6917,(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u63 (R u60 Z3025 60) 63),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4072 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,(R Z5189 u112 112),Z940,Z940⟩,⟨Z2116,(R Z6981 u122 122),Z2116,Z2116⟩,(R u63 Z3140 63)⟩,⟨⟨(R u1 Z201 1),(R Z4354 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1142,(R Z5396 u86 86),Z1142,Z1142⟩,⟨Z2327,Z7194,Z2327,Z2327⟩,Z3320⟩,⟨⟨(R u65 Z440 65),(R Z4885 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1452,(R Z5865 u112 112),Z1452,Z1452⟩,⟨(R u113 Z2539 113),(R Z7458 u116 116),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3574⟩,⟨⟨Z706,(R (R Z5024 u76 76) u102 102),Z706,Z706⟩,⟨(R u100 Z1797 100),(R Z6792 u122 122),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2806,Z7665,Z2806,Z2806⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4110 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z974,Z5247,Z974,Z974⟩,⟨(R u44 Z2147 44),(R Z7026 u122 122),(R u44 Z2147 44),(R u44 Z2147 44)⟩,Z3197⟩,⟨⟨Z262,Z4502,Z262,Z262⟩,⟨(R Z1260 u26 26),(R Z5654 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2356,(R Z7237 u122 122),Z2356,Z2356⟩,Z3392⟩,⟨⟨Z492,(R Z4924 u76 76),Z492,Z492⟩,⟨Z1510,(R (R Z6362 u24 24) u88 88),Z1510,Z1510⟩,⟨(R (R Z2593 u116 116) u122 122),(R (R Z7504 u24 24) u88 88),(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩,Z3619⟩,⟨⟨(R u79 Z742 79),(R (R Z5051 u76 76) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1917,(R (R Z6836 u94 94) u116 116),Z1917,Z1917⟩,⟨Z2859,(R (R Z7727 u94 94) u116 116),Z2859,Z2859⟩,Z3830⟩⟩,⟨⟨⟨Z87,Z4178,Z87,Z87⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5294 u112 112),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R (R Z2185 u108 108) u122 122),Z7072,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z309 15),(R (R Z4608 u102 102) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,(R Z5724 u102 102),Z1341,Z1341⟩,⟨Z2393,(R Z7287 u116 116),Z2393,Z2393⟩,Z3465⟩,⟨⟨(R u79 Z557 79),(R (R Z4946 u76 76) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1628 u24 24),(R Z6720 u94 94),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2670 u36 36),(R (R (R Z7528 u24 24) u88 88) u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3668⟩,⟨⟨(R u15 Z761 15),(R Z5085 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1948 u40 40),(R (R Z6887 u24 24) u88 88),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2932 49),(R Z7784 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3880⟩⟩,⟨⟨⟨Z153,(R Z4270 u86 86),Z153,Z153⟩,⟨(R Z1074 u86 86),(R Z5355 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u44 Z2243 44),(R (R Z7127 u94 94) u122 122),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u63 Z3266 63)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4735 u76 76) u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1394,(R Z5806 u102 102),Z1394,Z1394⟩,⟨(R u49 Z2522 49),(R Z7343 u94 94),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3522⟩,⟨⟨(R u79 Z658 79),(R Z4991 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6748,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2767,(R (R (R Z7563 u24 24) u88 88) u122 122),Z2767,Z2767⟩,Z3706⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5145,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2066 104),Z6942,(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R u127 Z3061 127),(R Z4036 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4078 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z950,(R Z5196 u86 86),Z950,Z950⟩,⟨Z2134,(R (R Z6989 u94 94) u116 116),Z2134,Z2134⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z226 65),Z4440,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1167,(R Z5402 u86 86),Z1167,Z1167⟩,⟨Z2343,(R (R Z7203 u24 24) u88 88),Z2343,Z2343⟩,Z3326⟩,⟨⟨(R u65 Z449 65),(R (R Z4905 u76 76) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1490,(R Z6019 u116 116),Z1490,Z1490⟩,⟨(R u49 Z2543 49),(R Z7485 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3579⟩,⟨⟨Z715,(R Z5029 u76 76),Z715,Z715⟩,⟨Z1817,(R (R Z6796 u24 24) u88 88),Z1817,Z1817⟩,⟨(R u63 Z2815 63),(R Z7684 u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4122,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z984,(R Z5259 u102 102),Z984,Z984⟩,⟨(R u44 Z2151 44),(R (R Z7035 u116 116) u122 122),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3203⟩,⟨⟨Z275,Z4528,Z275,Z275⟩,⟨(R u90 Z1267 90),Z5660,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2360,(R (R Z7245 u94 94) u116 116),Z2360,Z2360⟩,Z3399⟩,⟨⟨(R u90 Z504 90),(R Z4930 u76 76),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1520,(R (R (R Z6398 u24 24) u88 88) u122 122),Z1520,Z1520⟩,⟨(R u49 Z2597 49),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3635⟩,⟨⟨(R u79 Z746 79),Z5061,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1922 u102 102),Z6846,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z7731 u94 94) u116 116) u122 122),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4192 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1026,(R Z5303 u112 112),Z1026,Z1026⟩,⟨Z2189,(R (R Z7085 u24 24) u88 88),Z2189,Z2189⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z328 79),(R Z4636 u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1367,Z5737,Z1367,Z1367⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z7292 u122 122),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3491⟩,⟨⟨Z586,(R (R Z4951 u76 76) u86 86),Z586,Z586⟩,⟨(R (R Z1653 u88 88) u94 94),Z6725,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2727 113),(R (R (R Z7536 u24 24) u88 88) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3675⟩,⟨⟨(R u15 Z765 15),Z5127,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1998 u40 40),(R (R Z6903 u24 24) u88 88),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2955 113),(R Z7812 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3886⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4282 u86 86),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1084,(R (R Z5364 u86 86) u102 102),Z1084,Z1084⟩,⟨(R u44 Z2249 44),(R Z7134 u116 116),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u63 (R u60 Z3270 60) 63)⟩,⟨⟨(R u104 Z383 104),(R Z4744 u76 76),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u60 Z1403 60),(R (R Z5813 u102 102) u112 112),(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨(R u113 Z2527 113),(R (R Z7399 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3528⟩,⟨⟨Z671,(R Z5001 u76 76),Z671,Z671⟩,⟨(R Z1735 u36 36),Z6754,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2774,(R Z7594 u116 116),Z2774,Z2774⟩,Z3737⟩,⟨⟨Z864,(R (R Z5161 u102 102) u112 112),Z864,Z864⟩,⟨Z2089,(R (R Z6950 u24 24) u88 88),Z2089,Z2089⟩,(R u60 (R u44 Z3081 44) 60),(R Z4051 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23897 ok23897)
