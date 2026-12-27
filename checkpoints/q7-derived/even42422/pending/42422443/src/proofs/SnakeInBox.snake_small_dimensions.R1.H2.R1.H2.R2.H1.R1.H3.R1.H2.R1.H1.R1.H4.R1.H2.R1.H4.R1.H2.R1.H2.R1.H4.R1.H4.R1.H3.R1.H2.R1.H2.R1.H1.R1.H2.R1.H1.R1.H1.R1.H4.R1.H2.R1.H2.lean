import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s33236 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 7231970447087142141994) (lf 57349)) (node (lf 59926403964965) (lf 981884780365135896) (lf 59926403964965) (lf 59926403964965)) (node (lf 120410953392339) (lf 945860934235734024) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582389332) (lf 1099008064269221996) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1663115) (lf 13087637548) (lf 972891881070002232) (lf 1663115)) (node (lf 93696104730988573316399126) (lf 100067101294636) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136354006221012) (lf 122608834625572) (lf 136354006221012) (lf 136354006221012)) (node (lf 16846119099) (lf 972888579313844232) (lf 16846119099) (lf 16846119099))) (node (node (lf 963870385950048390) (lf 1135039058432458864) (lf 7748569368537659473990) (lf 963870385950048390)) (node (lf 9298023808194401632412) (lf 8855401021365870575662) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1925349) (lf 118760075051058) (lf 1925349) (lf 1925349)) (node (lf 8657838145) (lf 7674728321559367811092) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564815) (lf 105559559241744) (lf 1564815) (lf 1564815)) (node (lf 12175328519691862294538) (lf 1135007169977778230) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727060930605) (lf 909835982755938374) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506487) (lf 891816085010481188) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1204363) (lf 3424633) (lf 7748569353144496685098) (lf 1204363)) (node (lf 25841409253391) (lf 131948912312344) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158341) (lf 81370236092436) (lf 64327135158341) (lf 64327135158341)) (node (lf 1117027414004498644) (lf 891787497707962376) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 11745222795) (lf 12886237248) (lf 7674728343549600366652) (lf 11745222795)) (node (lf 1405189058732695576) (lf 9150404810258172526636) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 9224371956933029609626) (lf 129749620613156) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067180221) (lf 747678904554389524) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12550627475) (lf 981870486713761808) (lf 1098997069891141706) (lf 12550627475)) (node (lf 96718788228421268288241696) (lf 12483035194) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693605) (lf 1004417078461595704) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 972891878654083092) (lf 3211529) (lf 3211529))) (node (node (lf 303139) (lf 1117010363385823248) (lf 303139) (lf 303139)) (node (lf 1941707) (lf 9298113889528636407886) (lf 1941707) (lf 1941707)) (node (lf 16980484325) (lf 936859779543466058) (lf 16980484325) (lf 16980484325)) (node (lf 3178821) (lf 936857579513495588) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1220741) (lf 1335312) (lf 9002893911361545863218) (lf 1220741)) (node (lf 4362444817) (lf 105563585773596) (lf 4362444817) (lf 4362444817)) (node (lf 121510599237829) (lf 909832138022010900) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577781943) (lf 6789203534629336137736) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 16913031292) (lf 8707809062073997606972) (lf 12013707411)) (node (lf 138001394393259) (lf 981879283209945132) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832853205) (lf 122610043371558) (lf 14832853205) (lf 14832853205)) (node (lf 1056891) (lf 972868788909555732) (lf 1056891) (lf 1056891))) (node (node (lf 103914386186389) (lf 1135001672419213328) (lf 9003002015344788996178) (lf 103914386186389)) (node (lf 1663171) (lf 131955220676686) (lf 1663171) (lf 1663171)) (node (lf 2023655) (lf 118759873044540) (lf 2023655) (lf 2023655)) (node (lf 3359007) (lf 882796790993436708) (lf 3359007) (lf 3359007))) (node (node (lf 10847144907794593103878) (lf 85768349646872) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 131405666967755) (lf 1080981565830070358) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040714415) (lf 118761215221840) (lf 16040714415) (lf 16040714415)) (node (lf 3457359) (lf 990907372917112868) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13356032135) (lf 107214866432024) (lf 7674728341350577111096) (lf 13356032135)) (node (lf 133602945163411) (lf 981870487116922908) (lf 133602945163411) (lf 133602945163411)) (node (lf 12618104422856248672278) (lf 1098959680724262932) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018073) (lf 7748479262460251439112) (lf 17249018073) (lf 17249018073))) (node (node (lf 117108525670533) (lf 113260637192270) (lf 7748569367438147846212) (lf 117108525670533)) (node (lf 11658630518499585654812) (lf 136351119769646) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1827035) (lf 118758665084970) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 7674674278363839266836) (lf 2023647) (lf 2023647))) (node (node (lf 221207) (lf 14630469648) (lf 221207) (lf 221207)) (node (lf 963883583311200390) (lf 16643981408) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925227) (lf 1004417079266902084) (lf 1925227) (lf 1925227)) (node (lf 3162411) (lf 882803388063301668) (lf 3162411) (lf 3162411))) (node (node (lf 102816082665643) (lf 819750793317302296) (lf 102816082665643) (lf 102816082665643)) (node (lf 53331750412305) (lf 666607518017028104) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986896947) (lf 1062972121699680338) (lf 7986896947) (lf 7986896947)) (node (lf 3244381) (lf 8707745999584586399782) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 155655) (lf 3342701) (lf 7305793452179133595690) (lf 155655)) (node (lf 7315365933) (lf 102261024309272) (lf 7315365933) (lf 7315365933)) (node (lf 133605361377491) (lf 118756383383560) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936101522781798484) (lf 6789068426640514777096) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11611119755) (lf 1135014320024813612) (lf 972892980581646392) (lf 11611119755)) (node (lf 7010591510958326464662) (lf 116559775957036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16644776148) (lf 114362027737124) (lf 16644776148) (lf 16644776148)) (node (lf 70926889558125) (lf 972891877848776712) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10330320810210796666888) (lf 196624) (lf 972892981521170502) (lf 10330320810210796666888)) (node (lf 532543) (lf 9150666020136072118318) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 1062972119552196658) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 8707745989688981749780) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214830105) (lf 981897974504865808) (lf 2214830105) (lf 2214830105)) (node (lf 13893197963) (lf 1116994970223116346) (lf 13893197963) (lf 13893197963)) (node (lf 13429788191944845590572) (lf 1004418178912763974) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3359035) (lf 118759872757796) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3187075) (lf 9002947950159027896362) (lf 1597587)) (node (lf 131403384971431) (lf 6420241642551826022428) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995510293) (lf 1004393986301149204) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147495) (lf 118756382900232) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892968591) (lf 14228676692) (lf 8707746011679214305340) (lf 13892968591)) (node (lf 16711688377) (lf 8855301941074556616748) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057755) (lf 134155384815652) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719037) (lf 882786895388770324) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698373275) (lf 1134992876326060048) (lf 8707809073069113884752) (lf 14698373275)) (node (lf 869299194305118368) (lf 113262583201856) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1941733) (lf 1062954527768805432) (lf 1941733) (lf 1941733)) (node (lf 3178773) (lf 972892978165727252) (lf 3178773) (lf 3178773))) (node (node (lf 1368227) (lf 131948912312336) (lf 1368227) (lf 1368227)) (node (lf 1810641) (lf 9298140911126400680014) (lf 1810641) (lf 1810641)) (node (lf 1957999) (lf 118760812568650) (lf 1957999) (lf 1957999)) (node (lf 3342661) (lf 1098987168514752548) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 107215269134352) (lf 7748569357542543196210) (lf 2617319431)) (node (lf 1369129474180087824) (lf 10469769244) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 119311307415701) (lf 1004417076045676564) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693423836756623476) (lf 6936804508817045258248) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 12013756563) (lf 107214598307894) (lf 7453376426261984362564) (lf 12013756563)) (node (lf 9224227824150620029082) (lf 1135001672419639340) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853149) (lf 1098983323579875366) (lf 14832853149) (lf 14832853149)) (node (lf 974959) (lf 7231889370199221420052) (lf 974959) (lf 974959))) (node (node (lf 103914654638229) (lf 954858784151683088) (lf 9003074078436385194076) (lf 103914654638229)) (node (lf 11953940565910645915652) (lf 131955623329876) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 1062952873400983612) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 1062940778772611108) (lf 3522847) (lf 3522847))) (node (node (lf 15503581351) (lf 11543085080) (lf 15503581351) (lf 15503581351)) (node (lf 113813078204559) (lf 1080983764853325914) (lf 113813078204559) (lf 113813078204559)) (node (lf 8657969261) (lf 1062963868517261392) (lf 8657969261) (lf 8657969261)) (node (lf 3195219) (lf 129756868476964) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1677795335) (lf 117658683621400) (lf 8707746009480191049784) (lf 1677795335)) (node (lf 1089971177395601554) (lf 1116978477548699676) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 119311441748119) (lf 122606686879780) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056315) (lf 9002857859474782650376) (lf 2056315) (lf 2056315))) (node (node (lf 116558232961156) (lf 963886881576763476) (lf 9002947964452679057476) (lf 116558232961156)) (node (lf 106115557187741) (lf 8855256906177794457646) (lf 106115557187741) (lf 106115557187741)) (node (lf 12986944728738600452128) (lf 1062942977796333610) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1827007) (lf 8707691946493453205524) (lf 1827007) (lf 1827007))) (node (node (lf 1319067) (lf 16912449552) (lf 1319067) (lf 1319067)) (node (lf 5436399685) (lf 138555109113976) (lf 5436399685) (lf 5436399685)) (node (lf 16040960235) (lf 118760410701892) (lf 16040960235) (lf 16040960235)) (node (lf 3178801) (lf 1098976173398310948) (lf 3178801) (lf 3178801))) (node (node (lf 129205167038635) (lf 12214255640) (lf 129205167038635) (lf 129205167038635)) (node (lf 7583965201) (lf 122604673597448) (lf 7583965201) (lf 7583965201)) (node (lf 16846332147) (lf 120960776134748) (lf 16846332147) (lf 16846332147)) (node (lf 3375457) (lf 972891879862042662) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3506545) (lf 8117450191423830261802) (lf 1138821)) (node (lf 15906218155) (lf 1116998268757737496) (lf 15906218155) (lf 15906218155)) (node (lf 8043744303020015894674) (lf 1004423672310235144) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664576213) (lf 7748299118475156291592) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1286277) (lf 864786790463569966) (lf 990910677626093624) (lf 1286277)) (node (lf 9076653868811560468630) (lf 131952938975276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 122609640030244) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329235005) (lf 972892977360420872) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1946378251) (lf 6442647568) (lf 8707854103567829532742) (lf 1946378251)) (node (lf 1581247) (lf 116560447045686) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 1099000916571226162) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 8707754996888236507156) (lf 3219847) (lf 3219847))) (node (node (lf 2214797329) (lf 1135020364117164048) (lf 2214797329) (lf 2214797329)) (node (lf 14027415749) (lf 9298113881832055013440) (lf 14027415749) (lf 14027415749)) (node (lf 132507057873069) (lf 990900782491205702) (lf 132507057873069) (lf 132507057873069)) (node (lf 3522875) (lf 891820483057057828) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483101701) (lf 3539325) (lf 972878686527619122) (lf 2483101701)) (node (lf 1071961176664227982) (lf 774704904257503260) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311307530437) (lf 1004403881905946644) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 6936723444023752441864) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436088337) (lf 1335392) (lf 8707755018878469062716) (lf 5436088337)) (node (lf 32439015923739) (lf 8043708252224643252268) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718605853) (lf 882796792805621798) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664527037) (lf 945837291111481364) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 33537319477269) (lf 864785690750451728) (lf 1098997070293794896) (lf 33537319477269)) (node (lf 1153027620231119008) (lf 12885688384) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906676933) (lf 882810542942093372) (lf 15906676933) (lf 15906676933)) (node (lf 3408153) (lf 990910675210174484) (lf 3408153) (lf 3408153))) (node (node (lf 1315106069726666786) (lf 1135039055815114768) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1941701) (lf 9150666037728258162766) (lf 1941701) (lf 1941701)) (node (lf 16175194347) (lf 1062960569982378058) (lf 16175194347) (lf 16175194347)) (node (lf 3424585) (lf 1062960569982205988) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9597689991) (lf 131952334995472) (lf 1062968271261499442) (lf 9597689991)) (node (lf 1369155863667114000) (lf 819740900531290140) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 134704470204565) (lf 118757188689940) (lf 134704470204565) (lf 134704470204565)) (node (lf 1693423836756607032) (lf 972878683709046792) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 1220629) (lf 107214866743354) (lf 8707755023276515573828) (lf 1220629)) (node (lf 35738222026797) (lf 100067235512366) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053717661) (lf 860290894329774122) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105583) (lf 6936777493816350752788) (lf 2105583) (lf 2105583))) (node (node (lf 12684861589) (lf 1116988373152940048) (lf 12684861589) (lf 12684861589)) (node (lf 5839118407) (lf 131955757547606) (lf 5839118407) (lf 5839118407)) (node (lf 16712081639) (lf 891820484734795844) (lf 16712081639) (lf 16712081639)) (node (lf 3260709) (lf 891806189405683748) (lf 3260709) (lf 3260709))) (node (node (lf 1368201) (lf 954857684640038936) (lf 1368201) (lf 1368201)) (node (lf 8781650092566125297806) (lf 9298276025712291807322) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194321) (lf 1099000918584492112) (lf 16175194321) (lf 16175194321)) (node (lf 3342675) (lf 1099008059235991588) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9195012228) (lf 13087014936) (lf 972886383511781432) (lf 9195012228)) (node (lf 31339772796967) (lf 6715398563727063498796) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 122607492284452) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599027) (lf 7748515291257270468616) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691192343) (lf 1080980471888609364) (lf 9002956971651933814852) (lf 3691192343)) (node (lf 139100906021021) (lf 864786792409727022) (lf 139100906021021) (lf 139100906021021)) (node (lf 843877) (lf 1004403883919212594) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 7453331363877431509012) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826977) (lf 1080963973643681808) (lf 1826977) (lf 1826977)) (node (lf 180325276237892) (lf 8855301946572114755638) (lf 180325276237892) (lf 180325276237892)) (node (lf 16040943819) (lf 990899676537126980) (lf 16040943819) (lf 16040943819)) (node (lf 3326257) (lf 909828284765110308) (lf 3326257) (lf 3326257))) (node (node (lf 8633859947400709554314) (lf 14227767320) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16107839694) (lf 882810539452432392) (lf 16107839694) (lf 16107839694)) (node (lf 16577880243) (lf 129757339123820) (lf 16577880243) (lf 16577880243)) (node (lf 3490145) (lf 990910676418134054) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138823) (lf 3309941) (lf 972886382572257322) (lf 1138823)) (node (lf 3154468903) (lf 1135024762163740696) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 1098983321566609416) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 765686706262540296) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1171471) (lf 12215148598) (lf 9003002001051137835064) (lf 1171471)) (node (lf 66524279136281) (lf 7600878308063751618604) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003407855771) (lf 120959097602084) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672121417788) (lf 1062968268442927112) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361555) (lf 783712100156669968) (lf 8707800062571324244042) (lf 10537361555)) (node (lf 1581121) (lf 138550679928886) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 891817741928415288) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 8117477200926966628372) (lf 3285391) (lf 3285391))) (node (node (lf 6509830161) (lf 1117009263874179088) (lf 6509830161) (lf 6509830161)) (node (lf 15906463941) (lf 9150666030031676768320) (lf 15906463941) (lf 15906463941)) (node (lf 132507057823917) (lf 1062972120894373958) (lf 132507057823917) (lf 132507057823917)) (node (lf 3440961) (lf 118760409694244) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 3506559) (lf 7674728338052042227762) (lf 4630814725)) (node (lf 7583686701) (lf 7822203199355556839452) (lf 7583686701) (lf 7583686701)) (node (lf 121510330785941) (lf 1004410478975811604) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130743) (lf 6936741458422261956616) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570207763) (lf 16107724912) (lf 972891881338437692) (lf 5570207763)) (node (lf 94905178124558541550600218) (lf 954857685445673004) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556701) (lf 945847187588923430) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345000124) (lf 1098959680723779604) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10478164998020239958042) (lf 981879282806915088) (lf 990910679370924114) (lf 10478164998020239958042)) (node (lf 614467) (lf 116562057658446) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 1004417078730031164) (lf 7986798663) (lf 7986798663)) (node (lf 3375389) (lf 9003001981259928535060) (lf 3375389) (lf 3375389))) (node (node (lf 1368103) (lf 10469212184) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 1080980466318442580) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 1099000918181838922) (lf 16040943823) (lf 16040943823)) (node (lf 3260747) (lf 990906273405468708) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11208351879) (lf 107213926793240) (lf 972880885953560632) (lf 11208351879)) (node (lf 11289920813158002606098) (lf 927827291588378652) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9002984002601856041108) (lf 1062954525352886292) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249018101) (lf 7231970428395444469768) (lf 17249018101) (lf 17249018101))) (node (node (lf 10182981044251920580612) (lf 1080971125838446656) (lf 972888583340376132) (lf 10182981044251920580612)) (node (lf 35738221912093) (lf 116559910174766) (lf 35738221912093) (lf 35738221912093)) (node (lf 794719) (lf 936842187357421610) (lf 794719) (lf 794719)) (node (lf 2056431) (lf 6936804515414115024916) (lf 2056431) (lf 2056431))) (node (node (lf 8117414157133615939732) (lf 12885426192) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98531217821735768159698950) (lf 131956025983066) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974501) (lf 1004413780731969604) (lf 1974501) (lf 1974501)) (node (lf 3211559) (lf 118758664650788) (lf 3211559) (lf 3211559))) (node (node (lf 32438747504683) (lf 1080958476085461016) (lf 32438747504683) (lf 32438747504683)) (node (lf 6510223439) (lf 12818571300) (lf 6510223439) (lf 6510223439)) (node (lf 1153054011731837136) (lf 990907379560972370) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3490135) (lf 8707709970787567370278) (lf 3490135) (lf 3490135)))) (node (node (node (lf 5033517067) (lf 878297595318222876) (lf 8117477220718175928376) (lf 5033517067)) (node (lf 30239992635415) (lf 783720899605282860) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571222) (lf 107758515421220) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846315739) (lf 9002893888271801679880) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642899) (lf 119859854442586) (lf 8707854102468317904964) (lf 14429642899)) (node (lf 139100905906333) (lf 8043735274921919152174) (lf 139100905906333) (lf 139100905906333)) (node (lf 942183) (lf 1004411580500721714) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 8117414150532183326740) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826971) (lf 927847081589604368) (lf 1826971) (lf 1826971)) (node (lf 58829979607051) (lf 9298122883533751631926) (lf 58829979607051) (lf 58829979607051)) (node (lf 15772246187) (lf 1062972120760156228) (lf 15772246187) (lf 15772246187)) (node (lf 3309875) (lf 990893079265738788) (lf 3309875) (lf 3309875))) (node (node (lf 3020251173) (lf 16107044888) (lf 3020251173) (lf 3020251173)) (node (lf 102157552558725185994768402) (lf 891787499385962504) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9224480056519836713138) (lf 1062970465587028060) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3228003) (lf 6936804527508742930474) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 90117) (lf 3244397) (lf 7305757423382114566186) (lf 90117)) (node (lf 59927477723179) (lf 100062001020952) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605092925651) (lf 945830694914506760) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724936103172250681444) (lf 1099008059235991647) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11476787339) (lf 954870334929666092) (lf 8117504242315940200504) (lf 11476787339)) (node (lf 135802102669491) (lf 102266124582956) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564376788) (lf 111063492804644) (lf 14564376788) (lf 14564376788)) (node (lf 2072701) (lf 8117477194329896861704) (lf 2072701) (lf 2072701))) (node (node (lf 31337759301653) (lf 85763786211344) (lf 972891882009526342) (lf 31337759301653)) (node (lf 1135011022429847708) (lf 981880382721572910) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1990885) (lf 118759201955890) (lf 1990885) (lf 1990885)) (node (lf 17249050873) (lf 7748515297854340235284) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826959) (lf 1080969471201902608) (lf 1826959) (lf 1826959)) (node (lf 99740291233317385788735498) (lf 9150666024534118629430) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110016824881924623630630956) (lf 936857586962661446) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3522871) (lf 909830483788398628) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335435) (lf 3449251) (lf 972891880130478122) (lf 1335435)) (node (lf 61026049810471) (lf 136347495694360) (lf 61026049810471) (lf 61026049810471)) (node (lf 46734814781461) (lf 122605478903828) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135041812513980628) (lf 909801896485879816) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 13892706443) (lf 13087801408) (lf 7748515319844572790844) (lf 13892706443)) (node (lf 12953526455) (lf 9297978762848117375020) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956382669815962) (lf 129757338239012) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067049149) (lf 765693303332306964) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14698111123) (lf 85768349646864) (lf 9003002010946742485066) (lf 14698111123)) (node (lf 106115557171361) (lf 131953878499386) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852564549) (lf 1004418177973239864) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 8117504222524730900500) (lf 3375377) (lf 3375377))) (node (node (lf 319523) (lf 119853210615824) (lf 319523) (lf 319523)) (node (lf 14832771269) (lf 963883576398102606) (lf 14832771269) (lf 14832771269)) (node (lf 15906676909) (lf 1004417079669555274) (lf 15906676909) (lf 15906676909)) (node (lf 3227973) (lf 118760543928356) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1613957) (lf 1597456) (lf 972886383109128242) (lf 1613957)) (node (lf 7583834157) (lf 116558702215196) (lf 7583834157) (lf 7583834157)) (node (lf 134705007239381) (lf 1004413777510744084) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577650871) (lf 6936777487219280986120) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 864791194952532022) (lf 1062968271932588092) (lf 14161191059)) (node (lf 102816351084699) (lf 9298140892434703007788) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766869) (lf 990896932522786854) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056887) (lf 8117315071340380995604) (lf 1056887) (lf 1056887))) (node (node (lf 121506572230805) (lf 11677319184) (lf 1062970472834891868) (lf 121506572230805)) (node (lf 1728707) (lf 136353267253326) (lf 1728707) (lf 1728707)) (node (lf 1892551) (lf 990896933999181884) (lf 1892551) (lf 1892551)) (node (lf 3408159) (lf 936839987327189028) (lf 3408159) (lf 3408159))) (node (node (lf 10847144912192639614982) (lf 1080949679992307736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131405666967751) (lf 1117010363385905238) (lf 131405666967751) (lf 131405666967751)) (node (lf 8855513644349823500462) (lf 122610043715664) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3490127) (lf 1062964968028782628) (lf 3490127) (lf 3490127)))) (node (node (node (lf 7305658333200028598407) (lf 105564055535640) (lf 7748515317645549535288) (lf 7305658333200028598407)) (node (lf 133603213598867) (lf 9150566931048665137180) (lf 133603213598867) (lf 133603213598867)) (node (lf 12618104422856248573974) (lf 1099000914557960212) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018041) (lf 972880882732335112) (lf 17249018041) (lf 17249018041))) (node (node (lf 85771907383428) (lf 113262784675918) (lf 972891881875308612) (lf 85771907383428)) (node (lf 11658900736126696767532) (lf 138550143057966) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1827031) (lf 990896932791222314) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 7748461254658811691028) (lf 2023615) (lf 2023615))) (node (node (lf 221199) (lf 786448) (lf 221199) (lf 221199)) (node (lf 1035941177349128326) (lf 16912449632) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742795) (lf 945863686705791044) (lf 7315742795) (lf 7315742795)) (node (lf 3195179) (lf 936846584397053988) (lf 3195179) (lf 3195179))) (node (node (lf 96218878664843) (lf 864786790262095896) (lf 96218878664843) (lf 96218878664843)) (node (lf 62127843434513) (lf 1004384089891045384) (lf 62127843434513) (lf 62127843434513)) (node (lf 8255332403) (lf 1098993770618060882) (lf 8255332403) (lf 8255332403)) (node (lf 3277149) (lf 9002893904764476096550) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 155659) (lf 3285391) (lf 7453367404769078444074) (lf 155659)) (node (lf 59927477723173) (lf 981890277923356696) (lf 59927477723173) (lf 59927477723173)) (node (lf 120410953375891) (lf 122610043125768) (lf 120410953375891) (lf 120410953375891)) (node (lf 13724936103172250566740) (lf 6936642379230459625480) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1286283) (lf 11678277678) (lf 8117513249515194957880) (lf 1286283)) (node (lf 9076653869361651925158) (lf 117659287601196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 114355585286180) (lf 1794139) (lf 1794139)) (node (lf 70926889492541) (lf 8117504215927661133832) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10330428900450345598996) (lf 100059182202896) (lf 990910678565617734) (lf 10330428900450345598996)) (node (lf 516155) (lf 102266795671606) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 1098976173398417458) (lf 1990887) (lf 1990887)) (node (lf 17248952513) (lf 9002893894868871446548) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214830097) (lf 113256140750864) (lf 2214830097) (lf 2214830097)) (node (lf 15772377291) (lf 927847082797678656) (lf 15772377291) (lf 15772377291)) (node (lf 13429788193594314358828) (lf 118760544919622) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3391803) (lf 990895278289027108) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 990910676686569514) (lf 7158066364012550996100)) (node (lf 855780147877691534) (lf 94568469331996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045589) (lf 860280997248581652) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147479) (lf 990866690986508296) (lf 8121147479) (lf 8121147479))) (node (node (lf 927837190347636870) (lf 14362894422) (lf 9002893916859104002108) (lf 927837190347636870)) (node (lf 136352328261814) (lf 9150449846254446313516) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555816989) (lf 860285396503117862) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224653501) (lf 891794094777729044) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8043618171440365453450) (lf 783720896249823248) (lf 9002956978249003581520) (lf 8043618171440365453450)) (node (lf 1153027620231151800) (lf 116561118134336) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2007269) (lf 1062972119954849848) (lf 2007269) (lf 2007269)) (node (lf 3277077) (lf 8117513229723985657876) (lf 3277077) (lf 3277077))) (node (node (lf 1400995) (lf 136347495694352) (lf 1400995) (lf 1400995)) (node (lf 1941713) (lf 1080977167783559246) (lf 1941713) (lf 1941713)) (node (lf 7584211047) (lf 122610043666506) (lf 7584211047) (lf 7584211047)) (node (lf 3162439) (lf 936859778536783908) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764803079) (lf 113260637044752) (lf 972891880667349042) (lf 4764803079)) (node (lf 1369155863667130412) (lf 131951865233436) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 134704738771093) (lf 945860935041040404) (lf 134704738771093) (lf 134704738771093)) (node (lf 13872528070710259515448) (lf 7231952413996934955016) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161240211) (lf 1080963977066709046) (lf 7674737355146901635140) (lf 14161240211)) (node (lf 9224227824150619963546) (lf 9150666019036560490540) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053766813) (lf 1099000915765919782) (lf 139103053766813) (lf 139103053766813)) (node (lf 115457138689183988937637950) (lf 972870987932844052) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506840682645) (lf 963865983540641808) (lf 121506840682645) (lf 121506840682645)) (node (lf 14295801989) (lf 136353669906516) (lf 14295801989) (lf 14295801989)) (node (lf 16577781959) (lf 1098983325056270396) (lf 16577781959) (lf 16577781959)) (node (lf 3178789) (lf 828755793682972708) (lf 3178789) (lf 3178789))) (node (node (lf 12282290311) (lf 819749693805658136) (lf 12282290311) (lf 12282290311)) (node (lf 131405532684431) (lf 1117012562409160794) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584194641) (lf 1062972121565462608) (lf 7584194641) (lf 7584194641)) (node (lf 3227987) (lf 134154915053604) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13745036271621) (lf 117660831105048) (lf 9002893914660080746552) (lf 13745036271621)) (node (lf 1089973376418857106) (lf 1134992876326617116) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135804250415303) (lf 105014769303588) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615707) (lf 7305793433487435923464) (lf 8389615707) (lf 8389615707))) (node (node (lf 954848892909928580) (lf 981901280086278228) (lf 972892981386952772) (lf 954848892909928580)) (node (lf 139101174472891) (lf 9297978763947629002798) (lf 139101174472891) (lf 139101174472891)) (node (lf 12987084341976450695200) (lf 1098983323848310826) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445859000902036996286) (lf 9002839851673342902292) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319063) (lf 864791188308672528) (lf 1319063) (lf 1319063)) (node (lf 4765294601) (lf 837769592691966006) (lf 4765294601) (lf 4765294601)) (node (lf 16846266603) (lf 118760409915460) (lf 16846266603) (lf 16846266603)) (node (lf 3211569) (lf 846777889042399268) (lf 3211569) (lf 3211569))) (node (node (lf 129205167055019) (lf 12482723864) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192721) (lf 1004400582565707784) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662547) (lf 120960775348316) (lf 16443662547) (lf 16443662547)) (node (lf 3408225) (lf 8117504232420335550502) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3178869) (lf 8707746001783609655338) (lf 1204357)) (node (lf 15906349229) (lf 1117005965339246616) (lf 15906349229) (lf 15906349229)) (node (lf 8929188018558074372242) (lf 1062954524547579912) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028069) (lf 972858892499451912) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1417349) (lf 878307492130979886) (lf 1062968271664152632) (lf 1417349)) (node (lf 1515577) (lf 136350985551916) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 14497079332) (lf 121510733439179) (lf 121510733439179)) (node (lf 68726792364093) (lf 8117513223126915891208) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959660571) (lf 131948911722512) (lf 7748569370736682729546) (lf 3959660571)) (node (lf 1564859) (lf 12214599734) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 882810542673657912) (lf 1925315) (lf 1925315)) (node (lf 3227907) (lf 9002902902068126203924) (lf 3227907) (lf 3227907))) (node (node (lf 4362346521) (lf 981901273039798288) (lf 4362346521) (lf 4362346521)) (node (lf 14832771275) (lf 8855401031261475225664) (lf 14832771275) (lf 14832771275)) (node (lf 16980484331) (lf 990900776048754758) (lf 16980484331) (lf 16980484331)) (node (lf 3277117) (lf 909834881834975268) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 9002839868166017318962) (lf 4630585349)) (node (lf 8781505959233624260750) (lf 9297933718055750565916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704738771155) (lf 860290892853379092) (lf 134704738771155) (lf 134704738771155)) (node (lf 16712130803) (lf 972868788104249352) (lf 16712130803) (lf 16712130803))) (node (node (lf 10035389081661512728584) (lf 1597536) (lf 7674755365147364638780) (lf 10035389081661512728584)) (node (lf 67623924949035) (lf 8855364991469339918380) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057749) (lf 1004410480183771174) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664395965) (lf 118757188206612) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51131384569877) (lf 927836086473162768) (lf 8707854109065387671632) (lf 51131384569877)) (node (lf 1597507) (lf 131954281152576) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 882808887433527356) (lf 16443547845) (lf 16443547845)) (node (lf 3424537) (lf 1062968269248233492) (lf 3424537) (lf 3424537))) (node (node (lf 10773348923200854310916) (lf 1135043453861691408) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1941725) (lf 963886874932985940) (lf 1941725) (lf 1941725)) (node (lf 16175194343) (lf 1062972121162809418) (lf 16175194343) (lf 16175194343)) (node (lf 3457353) (lf 1098989367538040868) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10134560903) (lf 131954482479120) (lf 1098997068280528946) (lf 10134560903)) (node (lf 1466419) (lf 7822284264148849655836) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 122610043224084) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130805) (lf 8117396129536604045320) (lf 16712130805) (lf 16712130805))) (node (node (lf 15944596496403) (lf 1080966176089964602) (lf 9002902928456405270596) (lf 15944596496403)) (node (lf 35738222026781) (lf 102266258800686) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980353181) (lf 882810541734133802) (lf 16980353181) (lf 16980353181)) (node (lf 2105567) (lf 7674647256766074994708) (lf 2105567) (lf 2105567))) (node (node (lf 14832345237) (lf 1135002771930857488) (lf 14832345237) (lf 14832345237)) (node (lf 6912860231) (lf 136353804124246) (lf 6912860231) (lf 6912860231)) (node (lf 1974503) (lf 1004411581708681284) (lf 1974503) (lf 1974503)) (node (lf 3309861) (lf 909820588183601188) (lf 3309861) (lf 3309861))) (node (node (lf 1515657) (lf 963864884028997656) (lf 1515657) (lf 1515657)) (node (lf 8781650092566125265038) (lf 1117024657037197408) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17248952557) (lf 118761350226002) (lf 17248952557) (lf 17248952557)) (node (lf 3359063) (lf 9002812839971183280166) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1138699) (lf 131952334995480) (lf 8707755016679445807160) (lf 1138699)) (node (lf 31339772796951) (lf 6862972516317008347180) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116066455) (lf 105015708942372) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599019) (lf 972885280778911752) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838675991) (lf 117658683703382) (lf 990910678431400004) (lf 5838675991)) (node (lf 106115557073053) (lf 8855301942174068244526) (lf 106115557073053) (lf 106115557073053)) (node (lf 876645) (lf 882810542271004722) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 7674692292762348781588) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269911) (lf 1116992771199516688) (lf 1269911) (lf 1269911)) (node (lf 180325276237832) (lf 927841585239539766) (lf 180325276237832) (lf 180325276237832)) (node (lf 16040943787) (lf 1004423676336767044) (lf 16040943787) (lf 16040943787)) (node (lf 3162419) (lf 936849882931986468) (lf 3162419) (lf 3162419))) (node (node (lf 8633913990596238000266) (lf 14362001432) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1728595) (lf 882780300131205128) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 134154915668084) (lf 16846315731) (lf 16846315731)) (node (lf 3514795) (lf 1062968270456193062) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3342709) (lf 8707755008982864412714) (lf 1204359)) (node (lf 7449468971) (lf 119853210615832) (lf 7449468971) (lf 7449468971)) (node (lf 51132995625029) (lf 1098953083654496264) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298276040563618513108) (lf 828737101985251336) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3154255887) (lf 13087719478) (lf 9003074058645175894072) (lf 3154255887)) (node (lf 66524816023577) (lf 7822239236948668891180) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029675210) (lf 120952655151140) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245805) (lf 8707854069482969071624) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537361547) (lf 10469212176) (lf 9002947967751213940810) (lf 10537361547)) (node (lf 4362575929) (lf 105565599039546) (lf 4362575929) (lf 4362575929)) (node (lf 1876069) (lf 1004411580903374904) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 8707773011286746021908) (lf 3293443) (lf 3293443))) (node (node (lf 6510092321) (lf 1135023662652096528) (lf 6510092321) (lf 6510092321)) (node (lf 1663173) (lf 9298239982621621616704) (lf 1663173) (lf 1663173)) (node (lf 16980517101) (lf 1098987173548294214) (lf 16980517101) (lf 16980517101)) (node (lf 3506497) (lf 990899676335603748) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122437) (lf 3539327) (lf 7748515314347014651954) (lf 1122437)) (node (lf 4362461201) (lf 8855220867485170778140) (lf 4362461201) (lf 4362461201)) (node (lf 134704470319301) (lf 891817739512496148) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880279) (lf 7674611221371986198536) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570453523) (lf 16644333688) (lf 8117504244514963456060) (lf 5570453523)) (node (lf 103916399648939) (lf 9150539918246993887276) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839492374438441861204) (lf 1004418176765280294) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513899808129212) (lf 6789149498030877360148) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10478164998020038606868) (lf 94564442800144) (lf 1062968273408983122) (lf 10478164998020038606868)) (node (lf 680003) (lf 117661569302606) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 945860937725395004) (lf 7986798631) (lf 7986798631)) (node (lf 3391773) (lf 9003074038853966594068) (lf 3391773) (lf 3391773))) (node (node (lf 56628540203047) (lf 819740897712504856) (lf 56628540203047) (lf 56628540203047)) (node (lf 100949364644900102929465358) (lf 1135023662652194900) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943791) (lf 945870277333106768) (lf 16040943791) (lf 16040943791)) (node (lf 3342667) (lf 1062963868517138468) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355835527) (lf 1335320) (lf 8117414170323392626744) (lf 13355835527)) (node (lf 11289920815357025861650) (lf 8043735265026314502172) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9003002017000365523092) (lf 1062930883168428052) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114393) (lf 7305757404690416893960) (lf 16712114393) (lf 16712114393))) (node (node (lf 10182981046450943836164) (lf 954876383787122766) (lf 8117477227315245695044) (lf 10182981046450943836164)) (node (lf 68723839311917) (lf 117659421818926) (lf 68723839311917) (lf 68723839311917)) (node (lf 778331) (lf 945860936517435434) (lf 778331) (lf 778331)) (node (lf 2056415) (lf 7231952420594004721684) (lf 2056415) (lf 2056415))) (node (node (lf 270363) (lf 13825064976) (lf 270363) (lf 270363)) (node (lf 127008023109831) (lf 136354072559706) (lf 127008023109831) (lf 127008023109831)) (node (lf 2040037) (lf 936856480001851455) (lf 2040037) (lf 2040037)) (node (lf 3227943) (lf 1062942977795899428) (lf 3227943) (lf 3227943))) (node (node (lf 90068884532267570048622626) (lf 1116987273641295896) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 7583965263) (lf 107764958093380) (lf 7583965263) (lf 7583965263)) (node (lf 1990771) (lf 990907373118521426) (lf 1990771) (lf 1990771)) (node (lf 3359067) (lf 7674728331454972461094) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1171595) (lf 10940022812) (lf 8707773031077955321912) (lf 1171595)) (node (lf 65424633258023) (lf 8855220876281263800364) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061472918) (lf 122608700391460) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846315707) (lf 972886380290555912) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159239) (lf 131952334995552) (lf 9003002007648207601732) (lf 12282159239)) (node (lf 864795044787617948) (lf 954858784957300782) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 942187) (lf 936853737799548978) (lf 942187) (lf 942187)) (node (lf 8658034753) (lf 8707709960891962720276) (lf 8658034753) (lf 8658034753))) (node (node (lf 1237135) (lf 954868679756480528) (lf 1237135) (lf 1237135)) (node (lf 12175328519692063694914) (lf 981884780768084022) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9224444023324234301610) (lf 1098986074036666436) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326259) (lf 1062950674377408548) (lf 3326259) (lf 3326259))) (node (node (lf 4094009387) (lf 16643981336) (lf 4094009387) (lf 4094009387)) (node (lf 102158438002440724053245970) (lf 1004413776705437704) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 1062972122370768988) (lf 2007157) (lf 2007157)) (node (lf 3260771) (lf 7453313361573549899818) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 155653) (lf 3260781) (lf 7674692304856976687146) (lf 155653)) (node (lf 4094009381) (lf 1080963973643681816) (lf 4094009381) (lf 4094009381)) (node (lf 118211795902611) (lf 1004418174752014344) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724936103172250681428) (lf 1099008066416705644) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 11476885643) (lf 981891932693938220) (lf 8707800052675719594040) (lf 11476885643)) (node (lf 100617327796375) (lf 105564659515436) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354006221012) (lf 111057050353700) (lf 136354006221012) (lf 136354006221012)) (node (lf 68727732084845) (lf 8707773004689676255240) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 18143619751945) (lf 94560952975376) (lf 8707800060372300988486) (lf 18143619751945)) (node (lf 1135012671898615964) (lf 1080959575597514798) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1876163) (lf 990896933328093234) (lf 1876163) (lf 1876163)) (node (lf 17249050865) (lf 972885281584218132) (lf 17249050865) (lf 17249050865))) (node (node (lf 8191210140627507527822) (lf 1116998268757737488) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14698537163) (lf 8043735281518988918842) (lf 14698537163) (lf 14698537163)) (node (lf 13429734148749317144620) (lf 936857580520210502) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3211577) (lf 936852081955274788) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597579) (lf 3473785) (lf 8117504234619358806058) (lf 1597579)) (node (lf 91277957943849737030778894) (lf 138546787385368) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327135158293) (lf 860278798225293332) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982748884) (lf 936823494652755976) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 11745222791) (lf 13825761358) (lf 972885284268572732) (lf 11745222791)) (node (lf 136902151184567) (lf 7822284272944942678060) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810525) (lf 134153237332004) (lf 1810525) (lf 1810525)) (node (lf 141304224719085) (lf 828743699055018004) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550627467) (lf 1080949679992307728) (lf 972892982192259152) (lf 12550627467)) (node (lf 141300197728441) (lf 136351925076026) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564517) (lf 118760075100216) (lf 7852564517) (lf 7852564517)) (node (lf 3440913) (lf 8707800032884510294036) (lf 3440913) (lf 3440913))) (node (node (lf 352291) (lf 1117012562409111568) (lf 352291) (lf 352291)) (node (lf 15906513093) (lf 9298122896727891165262) (lf 15906513093) (lf 15906513093)) (node (lf 16980484269) (lf 945866978798223434) (lf 16980484269) (lf 16980484269)) (node (lf 3260741) (lf 990900775847247908) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221666949) (lf 107214597963792) (lf 9002902918560800620594) (lf 13221666949)) (node (lf 7583670289) (lf 117658213859356) (lf 7583670289) (lf 7583670289)) (node (lf 121510599237781) (lf 936853735786283028) (lf 121510599237781) (lf 121510599237781)) (node (lf 9150697582724241866934) (lf 972875385174114312) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013723795) (lf 927848737836482614) (lf 8707854098070271393852) (lf 12013723795)) (node (lf 7010609527555859234970) (lf 1080958476085887020) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733455517) (lf 1062940778773078054) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056879) (lf 9002758786880050085908) (lf 1056879) (lf 1056879))) (node (node (lf 12684861595) (lf 819750793317302288) (lf 1098999269853921372) (lf 12684861595)) (node (lf 1613893) (lf 119860995244116) (lf 1613893) (lf 1613893)) (node (lf 1892519) (lf 990895278490615868) (lf 1892519) (lf 1892519)) (node (lf 3440927) (lf 118758396182564) (lf 3440927) (lf 3440927))) (node (node (lf 12282355879) (lf 1134992876326060056) (lf 12282355879) (lf 12282355879)) (node (lf 131405666967695) (lf 1135024762163822678) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974385) (lf 990906273606893648) (lf 1974385) (lf 1974385)) (node (lf 3293521) (lf 1098993765584617508) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1122313) (lf 113260637044760) (lf 972885284000137272) (lf 1122313)) (node (lf 837769598262853778) (lf 9298140883638609985564) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311441748167) (lf 105014500835364) (lf 119311441748167) (lf 119311441748167)) (node (lf 16711884985) (lf 8117414143935113560072) (lf 16711884985) (lf 16711884985))) (node (node (lf 954848892909928580) (lf 1080977171206242382) (lf 8117504248913009967172) (lf 954848892909928580)) (node (lf 11658900734477227884572) (lf 7084369475098456277038) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1827023) (lf 1004423674591936554) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 972878684514353172) (lf 1958111) (lf 1958111))) (node (node (lf 188431) (lf 16107044880) (lf 188431) (lf 188431)) (node (lf 1035945575395639430) (lf 136355548954736) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742763) (lf 945863680263340100) (lf 7315742763) (lf 7315742763)) (node (lf 3326251) (lf 118759201587236) (lf 3326251) (lf 3326251))) (node (node (lf 129204361732267) (lf 95663954444312) (lf 129204361732267) (lf 129204361732267)) (node (lf 7584096337) (lf 105012487553032) (lf 7584096337) (lf 7584096337)) (node (lf 7718199347) (lf 1098993765584724050) (lf 7718199347) (lf 7718199347)) (node (lf 3293533) (lf 972886382303821862) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 7674728333653995716650) (lf 77978150488493595035746308)) (node (lf 12684992683) (lf 105559559241752) (lf 12684992683) (lf 12684992683)) (node (lf 133605092909203) (lf 990896930509520904) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028083) (lf 7231790284410349322248) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1417355) (lf 11677491246) (lf 8707809059874974351416) (lf 1417355)) (node (lf 9076653869361651925142) (lf 119858310889516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 122609505796132) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 8707800026287440527368) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10330428900450345598984) (lf 105557411430416) (lf 1062968272603676742) (lf 10330428900450345598984)) (node (lf 516151) (lf 105565330604086) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 1098983324385181746) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 7453376399873705295892) (lf 3162371) (lf 3162371))) (node (node (lf 4362346525) (lf 1080977167783411728) (lf 4362346525) (lf 4362346525)) (node (lf 129207314800843) (lf 9150512907644345892928) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091627) (lf 118760544133190) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440955) (lf 1062952873400696868) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3391869) (lf 1062968270724628522) (lf 1089541)) (node (lf 1071961176664260774) (lf 6715389547731715719196) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 860285395295158292) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147447) (lf 1062924286098178056) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140973577) (lf 14631067738) (lf 7674737350748855124028) (lf 1140973577)) (node (lf 1531963) (lf 9298023798844391161900) (lf 1531963) (lf 1531963)) (node (lf 68725718605909) (lf 860288695038050342) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224522429) (lf 909808493555646484) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1286173) (lf 11543085072) (lf 990910679236706384) (lf 1286173)) (node (lf 9445602264933595545760) (lf 117660629778496) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876165) (lf 1098983324787834936) (lf 1876165) (lf 1876165)) (node (lf 3293461) (lf 8707809040083765051412) (lf 3293461) (lf 3293461))) (node (node (lf 1466531) (lf 138546787385360) (lf 1466531) (lf 1466531)) (node (lf 15906611397) (lf 1117005965339394126) (lf 15906611397) (lf 15906611397)) (node (lf 7584211023) (lf 990902975072010314) (lf 7584211023) (lf 7584211023)) (node (lf 3211591) (lf 118760812396580) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617368583) (lf 117658683621392) (lf 9002947954557074407474) (lf 2617368583)) (node (lf 1369155862459154448) (lf 136349911810076) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 134705007206597) (lf 1004418175557320724) (lf 134705007206597) (lf 134705007206597)) (node (lf 1693419988264583224) (lf 7674674271766769500168) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 14161436819) (lf 927848738104918074) (lf 7748524331441874059332) (lf 14161436819)) (node (lf 9224227823600260169882) (lf 9298239971626505338924) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353237) (lf 860285396771553322) (lf 16980353237) (lf 16980353237)) (node (lf 2105595) (lf 8707628896098669903892) (lf 2105595) (lf 2105595))) (node (node (lf 12684894365) (lf 95663954444304) (lf 12684894365) (lf 12684894365)) (node (lf 1026937276495052932) (lf 138552693194836) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781927) (lf 1098981670956818492) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 846770192460890148) (lf 3195173) (lf 3195173))) (node (node (lf 8486322024707295297670) (lf 864785690750451736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092566125297862) (lf 1135026961187078234) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577380161132323242064) (lf 1098992671106433104) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3277139) (lf 1062970465587003428) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1677860873) (lf 119859854393368) (lf 7453376419664914595896) (lf 1677860873)) (node (lf 8929061901273685835922) (lf 9298275991627431346204) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441649815) (lf 122606955348004) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615675) (lf 7453367386077380771848) (lf 8389615675) (lf 8389615675))) (node (node (lf 116558702747780) (lf 116559172075604) (lf 8117513256112264724548) (lf 116558702747780)) (node (lf 103916399599773) (lf 7822284274044454305838) (lf 103916399599773) (lf 103916399599773)) (node (lf 106390194929471084095471648) (lf 1098971775352168490) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105473) (lf 7231970434992514236436) (lf 2105473) (lf 2105473))) (node (node (lf 1319055) (lf 963870381587218448) (lf 1319055) (lf 1319055)) (node (lf 5436399625) (lf 8043645207327418089526) (lf 5436399625) (lf 5436399625)) (node (lf 15906726091) (lf 122610043617348) (lf 15906726091) (lf 15906726091)) (node (lf 3244337) (lf 882806686598234148) (lf 3244337) (lf 3244337))) (node (node (lf 6862972516324592599178) (lf 12885426200) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396716473473078771728) (lf 860288693024784392) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16443662515) (lf 129756869156972) (lf 16443662515) (lf 16443662515)) (node (lf 3440993) (lf 8707800042780114944038) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3228021) (lf 9002893906963499352106) (lf 1335429)) (node (lf 129754989961386) (lf 1135020364117164056) (lf 129754989961386) (lf 129754989961386)) (node (lf 8929206032956583854226) (lf 1062924286098661384) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028053) (lf 8707529810309797806088) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1417373) (lf 95668451147822) (lf 1098997068683182136) (lf 1417373)) (node (lf 35737953558553) (lf 138550008840236) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733439131) (lf 14496292900) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658419804) (lf 8707809033486695284744) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107144219) (lf 136347495104528) (lf 972891882277961802) (lf 6107144219)) (node (lf 1564855) (lf 131953610063926) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 882806688410271800) (lf 1990851) (lf 1990851)) (node (lf 3252619) (lf 7674755343157132083220) (lf 3252619) (lf 3252619))) (node (node (lf 6509830169) (lf 116554675683344) (lf 6509830169) (lf 6509830169)) (node (lf 15906513099) (lf 1080969471202164800) (lf 15906513099) (lf 15906513099)) (node (lf 15906726061) (lf 1004423676470984774) (lf 15906726061) (lf 15906726061)) (node (lf 3350935) (lf 936856480001851428) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 7231970451485188653106) (lf 2483200005)) (node (lf 4362461229) (lf 95667980976156) (lf 4362461229) (lf 4362461229)) (node (lf 119311307530389) (lf 882810540257738772) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130791) (lf 8707610875103090622472) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 16107462768) (lf 8117477222917199183932) (lf 1204243)) (node (lf 94902964506261946789871642) (lf 7896161321232462676012) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 53332555767837) (lf 936839988334166054) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345131228) (lf 990873288056274964) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10478164982626875818004) (lf 954857684640038928) (lf 9003002014245277368400) (lf 10478164982626875818004)) (node (lf 565315) (lf 136352327729216) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 1004410481660166204) (lf 1892455) (lf 1892455)) (node (lf 3473689) (lf 1098997066267262996) (lf 3473689) (lf 3473689))) (node (node (lf 1315106069256880132) (lf 774704900767711256) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1062970472298791108) (lf 981901273442500692) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16175194319) (lf 1098989372571549770) (lf 16175194319) (lf 16175194319)) (node (lf 3162443) (lf 945870276460675108) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208302727) (lf 136350381572112) (lf 9003001997752602951730) (lf 11208302727)) (node (lf 63225878470707) (lf 8855301932278463594524) (lf 63225878470707) (lf 63225878470707)) (node (lf 8117540287063797563540) (lf 990896931314827284) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130777) (lf 8707691939896383438856) (lf 16712130777) (lf 16712130777))) (node (node (lf 46731190542357) (lf 105564055797824) (lf 7674755369545411149892) (lf 46731190542357)) (node (lf 68723839311931) (lf 105564793733166) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135028616763703452) (lf 1004410480452206634) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105535) (lf 7748434233061047418900) (lf 2105535) (lf 2105535))) (node (node (lf 121508719730837) (lf 12214255632) (lf 121508719730837) (lf 121508719730837)) (node (lf 6912925767) (lf 138552827412566) (lf 6912925767) (lf 6912925767)) (node (lf 2040039) (lf 909834889686761540) (lf 2040039) (lf 2040039)) (node (lf 3326245) (lf 936842186350477348) (lf 3326245) (lf 3326245))) (node (node (lf 12349390984) (lf 981879282806915096) (lf 12349390984) (lf 12349390984)) (node (lf 8781650092016033906830) (lf 1135039055815114848) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177937) (lf 118761349439570) (lf 16175177937) (lf 16175177937)) (node (lf 3424599) (lf 972878685722312742) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2885804043) (lf 131954482479128) (lf 7674755362948341383224) (lf 2885804043)) (node (lf 65424767508531) (lf 7084333445201925619756) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798002144061571270) (lf 105015977410596) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599003) (lf 8117450172732132589576) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838921751) (lf 117660831187030) (lf 1062968272469459012) (lf 5838921751)) (node (lf 139101174472877) (lf 9150449847353957941294) (lf 139101174472877) (lf 139101174472877)) (node (lf 942181) (lf 1004410480989077554) (lf 942181) (lf 942181)) (node (lf 8658067521) (lf 7748479269057321205780) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269903) (lf 864793387331960848) (lf 1269903) (lf 1269903)) (node (lf 180325276221448) (lf 963870382258569270) (lf 180325276221448) (lf 180325276221448)) (node (lf 16846250187) (lf 1062957277017636932) (lf 16846250187) (lf 16846250187)) (node (lf 3195187) (lf 945857082320945188) (lf 3195187) (lf 3195187))) (node (node (lf 8633913991695749628042) (lf 14630469656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033618231379) (lf 1004410478170505224) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315699) (lf 134154915053663) (lf 16846315699) (lf 16846315699)) (node (lf 3539297) (lf 7674647268860702900266) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 7674755355251759988778) (lf 1335431)) (node (lf 3154436111) (lf 1080983764853276696) (lf 3154436111) (lf 3154436111)) (node (lf 64327672045651) (lf 1099000913752653832) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982863588) (lf 846751500763168776) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301739535) (lf 12483584058) (lf 7305793462074738245692) (lf 5301739535)) (node (lf 1405158271937331224) (lf 7896026213243641315372) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 8191345281055680184474) (lf 122610311200804) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245789) (lf 9003001974662858768392) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550643867) (lf 864776894657298448) (lf 990910678834053194) (lf 12550643867)) (node (lf 4362575905) (lf 116560715481146) (lf 4362575905) (lf 4362575905)) (node (lf 7852630117) (lf 909832140437930040) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 9002920916466635718676) (lf 3318163) (lf 3318163))) (node (node (lf 12953329821) (lf 117654187327504) (lf 12953329821) (lf 12953329821)) (node (lf 15906611403) (lf 8043735292514105196622) (lf 15906611403) (lf 15906611403)) (node (lf 139104396091565) (lf 1098987168514957382) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522881) (lf 1062957271447273508) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 94568939094032) (lf 8117450195821876772914) (lf 10000343173)) (node (lf 7583834159) (lf 100066027552796) (lf 7583834159) (lf 7583834159)) (node (lf 117112149942421) (lf 891794096455729172) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880247) (lf 972870987127537672) (lf 16577880247) (lf 16577880247))) (node (node (lf 10134659219) (lf 16644595832) (lf 8707800054874742849596) (lf 10134659219)) (node (lf 103916399648923) (lf 9298113870836938735660) (lf 103916399648923) (lf 103916399648923)) (node (lf 12839366271999406669852) (lf 118760074952742) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9335178535360133824700) (lf 6936723450620822208532) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10478164998020239958036) (lf 1080958476085461008) (lf 1098997070428012626) (lf 10478164998020239958036)) (node (lf 1614019) (lf 119860592590926) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 1004418178241675324) (lf 6912794663) (lf 6912794663)) (node (lf 3490077) (lf 828753594659684388) (lf 3490077) (lf 3490077))) (node (node (lf 10846928735012479320070) (lf 864776894657298456) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 100949364644900102929432590) (lf 981902372954128470) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 1004418179583852624) (lf 16040911055) (lf 16040911055)) (node (lf 3359055) (lf 1098992666072973348) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208417415) (lf 1597464) (lf 8707709980683172020280) (lf 11208417415)) (node (lf 102816619585683) (lf 954848889352650780) (lf 102816619585683) (lf 102816619585683)) (node (lf 9003002018649834291348) (lf 1062972117538930708) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16712114361) (lf 7453331357280361742344) (lf 16712114361) (lf 16712114361))) (node (node (lf 10182981046451145187332) (lf 963883583041880142) (lf 8707773037675025088580) (lf 10182981046451145187332)) (node (lf 68723839311901) (lf 11677728814) (lf 68723839311901) (lf 68723839311901)) (node (lf 778327) (lf 1004418177033715754) (lf 778327) (lf 778327)) (node (lf 2056383) (lf 7305739396888977145876) (lf 2056383) (lf 2056383))) (node (node (lf 270351) (lf 14227767312) (lf 270351) (lf 270351)) (node (lf 118211393151111) (lf 138553095848026) (lf 118211393151111) (lf 118211393151111)) (node (lf 2040049) (lf 936856487451033668) (lf 2040049) (lf 2040049)) (node (lf 3260711) (lf 1098971775351734308) (lf 3260711) (lf 3260711))) (node (node (lf 90068884478223274941366282) (lf 1135001672419213336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465169) (lf 14497079391) (lf 5436465169) (lf 5436465169)) (node (lf 7852679251) (lf 1062964973599031378) (lf 7852679251) (lf 7852679251)) (node (lf 3391835) (lf 7748515307749944885286) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1269899) (lf 13087506460) (lf 9002920936257845018680) (lf 1269899)) (node (lf 93696104730989123407855638) (lf 9150368781461153497132) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 108864469516324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 9002902895471056437256) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642887) (lf 131954482479200) (lf 9003074065242245660740) (lf 14429642887)) (node (lf 1135012671898730668) (lf 8855392014166615818286) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 106994141370981130044981282) (lf 945860937054306354) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969249) (lf 7305793440084505690132) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564823) (lf 963875879145439248) (lf 1564823) (lf 1564823)) (node (lf 12175256455500754599946) (lf 1080963973644025910) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941613) (lf 1098986069003329604) (lf 1941613) (lf 1941613)) (node (lf 3359031) (lf 1098979471933243428) (lf 3359031) (lf 3359031))) (node (node (lf 7315234859) (lf 16912449560) (lf 7315234859) (lf 7315234859)) (node (lf 102158438020455122562727954) (lf 936853734980976648) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329415253) (lf 1098999268176199772) (lf 68727329415253) (lf 68727329415253)) (node (lf 3309923) (lf 972878685990748202) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 286725) (lf 3309933) (lf 8707709972986590625834) (lf 286725)) (node (lf 7315234853) (lf 1116992771199516696) (lf 7315234853) (lf 7315234853)) (node (lf 133605361361107) (lf 118760074706952) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724918087124272316500) (lf 666607514057605128) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13624500363) (lf 1080958479508570156) (lf 9002947957855609290808) (lf 13624500363)) (node (lf 135801968418983) (lf 113261241024556) (lf 135801968418983) (lf 135801968418983)) (node (lf 16644776150) (lf 122609103093796) (lf 16644776150) (lf 16644776150)) (node (lf 68727732019261) (lf 9002920909869565952008) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 31337759285257) (lf 95660598820880) (lf 9002947965552190685254) (lf 31337759285257)) (node (lf 1564735) (lf 1116988373153349678) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 1062954527366152242) (lf 1876131) (lf 1876131)) (node (lf 17249050817) (lf 8117450179329202356244) (lf 17249050817) (lf 17249050817))) (node (node (lf 1318945) (lf 1135012667535654928) (lf 1318945) (lf 1318945)) (node (lf 15772278987) (lf 1080966172667281466) (lf 15772278987) (lf 15772278987)) (node (lf 13429788193594314407980) (lf 945864779774967878) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3277113) (lf 945859281344233508) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335443) (lf 3506553) (lf 8707800044979138199594) (lf 1335443)) (node (lf 96218744414351) (lf 1117024657037197336) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045637) (lf 747678908379611156) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023543) (lf 945830694041714696) (lf 2023543) (lf 2023543))) (node (node (lf 13892706439) (lf 13826023502) (lf 8117450201319434911804) (lf 13892706439)) (node (lf 16711622839) (lf 864785692898099244) (lf 16711622839) (lf 16711622839)) (node (lf 53332555817045) (lf 134148203995172) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224719069) (lf 846758097832935444) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698111115) (lf 1116978477548142608) (lf 8117513262709334491216) (lf 14698111115)) (node (lf 141300197728417) (lf 138550948364346) (lf 141300197728417) (lf 141300197728417)) (node (lf 6778560549) (lf 122610043519032) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 9002947938064399990804) (lf 3457297) (lf 3457297))) (node (node (lf 417827) (lf 1135026961187029008) (lf 417827) (lf 417827)) (node (lf 1712325) (lf 981897974907617358) (lf 1712325) (lf 1712325)) (node (lf 9298240007368016167084) (lf 118760813355082) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3293509) (lf 1062958370958917668) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1105927) (lf 105564055535632) (lf 9002920932959310135346) (lf 1105927)) (node (lf 7583834129) (lf 119857237147676) (lf 7583834129) (lf 7583834129)) (node (lf 134704738771141) (lf 936830092729516052) (lf 134704738771141) (lf 134704738771141)) (node (lf 2039929) (lf 9002812823478508863496) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 954870335600754742) (lf 9003074060844199149628) (lf 14161207443)) (node (lf 9224227824150620029098) (lf 1116987273641721900) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353243) (lf 1062972118746890278) (lf 16980353243) (lf 16980353243)) (node (lf 1056831) (lf 6936741465019331723284) (lf 1056831) (lf 1056831))) (node (node (lf 10805813397) (lf 864786790262095888) (lf 1099008065946943596) (lf 10805813397)) (node (lf 5704818693) (lf 14227865684) (lf 5704818693) (lf 5704818693)) (node (lf 16040911047) (lf 1062954528037240892) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 990883183660941348) (lf 3490079) (lf 3490079))) (node (node (lf 11745419399) (lf 783720896249823256) (lf 11745419399) (lf 11745419399)) (node (lf 131405532717255) (lf 9150666042126304673878) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211053) (lf 1004423677142073424) (lf 7584211053) (lf 7584211053)) (node (lf 3162451) (lf 120960775323684) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13745036271623) (lf 113262784528408) (lf 8117450199120411656248) (lf 13745036271623)) (node (lf 1089973376620322978) (lf 1080949679992864796) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 135804250415315) (lf 91265840758820) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812229816) (lf 8707709954294892953608) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 116558702747794) (lf 1080977173353726030) (lf 8707800059272789360708) (lf 116558702747794)) (node (lf 106115557187757) (lf 819750796135940142) (lf 106115557187757) (lf 106115557187757)) (node (lf 12987084341976450695248) (lf 1062954526829281322) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1958079) (lf 8117396136133673811988) (lf 1958079) (lf 1958079))) (node (node (lf 86441664369572614215221262) (lf 16643981328) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 138554572243056) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 1004418178778546244) (lf 7181262891) (lf 7181262891)) (node (lf 3408175) (lf 1062947375842476068) (lf 3408175) (lf 3408175))) (node (node (lf 102815948431499) (lf 1116988373152940056) (lf 102815948431499) (lf 102815948431499)) (node (lf 6510223377) (lf 74773166325768) (lf 6510223377) (lf 6510223377)) (node (lf 16577896691) (lf 1099000918718709842) (lf 16577896691) (lf 16577896691)) (node (lf 3318163) (lf 7748569350945473429542) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 7748515309948968140842) (lf 1106053)) (node (lf 130304812884139) (lf 1080969471201902616) (lf 130304812884139) (lf 130304812884139)) (node (lf 8929206034056162730178) (lf 990866691188293640) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905641320661) (lf 7674512142180183867400) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11611119749) (lf 13087653934) (lf 9002956965054864048184) (lf 11611119749)) (node (lf 9076653869361651826838) (lf 11543511084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961242) (lf 115461539381284) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366077) (lf 9002947931467330224136) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269787) (lf 119852807421968) (lf 1098997069622706246) (lf 1269787)) (node (lf 516143) (lf 113261912113206) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 1098976173398679602) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 7674737328758622568468) (lf 3187075) (lf 3187075))) (node (node (lf 6509830173) (lf 1117005965339246608) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 8855392024062220468288) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177963) (lf 122610043633734) (lf 16175177963) (lf 16175177963)) (node (lf 3506491) (lf 1098981670956531748) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 7231952437086679138354) (lf 1409359877)) (node (lf 1071961176664260750) (lf 8043555121041219354652) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510599237843) (lf 1004400583371014164) (lf 121510599237843) (lf 121510599237843)) (node (lf 7986798647) (lf 1098953083654012936) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957257) (lf 14631329882) (lf 972886383780216892) (lf 5435957257)) (node (lf 33539064487979) (lf 7822347323339725979692) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398294557) (lf 882810541465698342) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104664527069) (lf 936830091722522644) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 33537051025429) (lf 819749693805658128) (lf 1062968273274765392) (lf 33537051025429)) (node (lf 1153027620231151776) (lf 119859653066816) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16443613413) (lf 1099000916973879352) (lf 16443613413) (lf 16443613413)) (node (lf 3326229) (lf 9002956945263654748180) (lf 3326229) (lf 3326229))) (node (node (lf 1315075282931302404) (lf 1117024657037197328) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1810629) (lf 1135020364117311566) (lf 1810629) (lf 1810629)) (node (lf 7584210991) (lf 1004423676739420234) (lf 7584210991) (lf 7584210991)) (node (lf 3227975) (lf 990902974870536228) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4765048839) (lf 10939531280) (lf 9002956961756329164850) (lf 4765048839)) (node (lf 1369155863667130384) (lf 138548935098396) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 121510330671253) (lf 118760074805268) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693423836756623416) (lf 7748461248061741924360) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 7748434236364146507923) (lf 954870335869190202) (lf 972886384317087812) (lf 7748434236364146507923)) (node (lf 1548349) (lf 9298276000423524368428) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 860288695306485802) (lf 14832803997) (lf 14832803997)) (node (lf 2105591) (lf 9002776801278559600660) (lf 2105591) (lf 2105591))) (node (node (lf 14832378013) (lf 1080959575597105168) (lf 14832378013) (lf 14832378013)) (node (lf 1630279) (lf 14362083414) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 891820491177246788) (lf 15503777959) (lf 15503777959)) (node (lf 3227941) (lf 882798990016725028) (lf 3227941) (lf 3227941))) (node (node (lf 1515687) (lf 927836086473162776) (lf 1515687) (lf 1515687)) (node (lf 8191291231262545068174) (lf 9298239996915272777818) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194349) (lf 1098992666073096272) (lf 16175194349) (lf 16175194349)) (node (lf 3293523) (lf 1098999263142838308) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9739988966106397196292) (lf 10939531288) (lf 7674737348549831868472) (lf 9739988966106397196292)) (node (lf 1499191) (lf 95669054717996) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 105015306240036) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255135803) (lf 7674728314962298044424) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237015) (lf 116561319559252) (lf 8707809066472044118084) (lf 1237015)) (node (lf 139100906021037) (lf 7896071250339426730030) (lf 139100906021037) (lf 139100906021037)) (node (lf 12987084341976450596896) (lf 1099000916034355242) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658067577) (lf 7305757411287486660628) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564833) (lf 100062001020944) (lf 1564833) (lf 1564833)) (node (lf 5436383241) (lf 864791190456238134) (lf 5436383241) (lf 5436383241)) (node (lf 15906726059) (lf 990899682979577924) (lf 15906726059) (lf 15906726059)) (node (lf 3309873) (lf 891813885987192868) (lf 3309873) (lf 3309873))) (node (node (lf 8633913991695816810658) (lf 13825064984) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16174948559) (lf 1004403881100640264) (lf 16174948559) (lf 16174948559)) (node (lf 16577880275) (lf 129756868477023) (lf 16577880275) (lf 16577880275)) (node (lf 3473761) (lf 9002947947960004640806) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597573) (lf 3277173) (lf 7674737340853250474026) (lf 1597573)) (node (lf 1433647) (lf 1117010363385823256) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 1062972116733624328) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641205973) (lf 9002677715489687502856) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 94568470102148) (lf 1080971124630487086) (lf 8707854095871248138296) (lf 94568470102148)) (node (lf 66524816023607) (lf 7084369473998944649260) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003407855819) (lf 14967046180) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658288700) (lf 990910674404868104) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107389979) (lf 774704900767711248) (lf 8117504252211544850506) (lf 6107389979)) (node (lf 1564847) (lf 136351656640566) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 1004410481391730744) (lf 1990819) (lf 1990819)) (node (lf 3260675) (lf 7748542319452104507412) (lf 3260675) (lf 3260675))) (node (node (lf 4362346513) (lf 1080980466318344208) (lf 4362346513) (lf 4362346513)) (node (lf 1712331) (lf 1116998268757999680) (lf 1712331) (lf 1712331)) (node (lf 16175177957) (lf 1062958370959122502) (lf 16175177957) (lf 16175177957)) (node (lf 3408193) (lf 945863679390810148) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3441023) (lf 9002857882564526833714) (lf 4630683653)) (node (lf 3154485265) (lf 7084333436405832597532) (lf 3154485265) (lf 3154485265)) (node (lf 134705007206611) (lf 882786897200971796) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130775) (lf 6789167505832317108232) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422724115) (lf 16107044931) (lf 7748569363040101335100) (lf 3422724115)) (node (lf 94905178124558541550665754) (lf 8043735273822407524396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 945860936248999974) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345131196) (lf 1062930883167944724) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85837127663781805736280084) (lf 963864884028997648) (lf 9003074071839315427408) (lf 85837127663781805736280084)) (node (lf 581699) (lf 138551351017536) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 909832140706365500) (lf 7449927719) (lf 7449927719)) (node (lf 3490073) (lf 8707854076080038838292) (lf 3490073) (lf 3490073))) (node (node (lf 10773348923200854310916) (lf 783712100156669976) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1695823) (lf 9298140914424935563348) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 1098989367538212938) (lf 16175194287) (lf 16175194287)) (node (lf 3244363) (lf 118761215098916) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13355786375) (lf 94568939094040) (lf 9003074055346641010738) (lf 13355786375)) (node (lf 11289668611578869858322) (lf 8043708243428550230044) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9003002018649834406036) (lf 990873288258060308) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130745) (lf 9002839845076273135624) (lf 16712130745) (lf 16712130745))) (node (node (lf 10182981046451145187346) (lf 1080969474624847936) (lf 7748542345840383574084) (lf 10182981046451145187346)) (node (lf 68723570860061) (lf 113261375242286) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 909832139498405930) (lf 1826911) (lf 1826911)) (node (lf 2056439) (lf 9002812830075578630164) (lf 2056439) (lf 2056439))) (node (node (lf 14832607389) (lf 12482723856) (lf 14832607389) (lf 14832607389)) (node (lf 5839052807) (lf 14630518874) (lf 5839052807) (lf 5839052807)) (node (lf 16712081637) (lf 909834883244310596) (lf 16712081637) (lf 16712081637)) (node (lf 3162407) (lf 945849385739436068) (lf 3162407) (lf 3162407))) (node (node (lf 1400875) (lf 94564442800152) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 1135043453861691488) (lf 1712209) (lf 1712209)) (node (lf 17248952529) (lf 122610043732050) (lf 17248952529) (lf 17248952529)) (node (lf 3473751) (lf 8707691956389057855526) (lf 3473751) (lf 3473751)))) (node (node (node (lf 2885902347) (lf 783715955829489692) (lf 972888582535069752) (lf 2885902347)) (node (lf 65424767508503) (lf 8043564137036567134252) (lf 65424767508503) (lf 65424767508503)) (node (lf 8191327264458147414166) (lf 107764957872164) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980598971) (lf 8707745983091911983112) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159251) (lf 119857706958938) (lf 1098997069488488516) (lf 12282159251)) (node (lf 139101174472861) (lf 9150512897748741242926) (lf 139101174472861) (lf 139101174472861)) (node (lf 876647) (lf 891810589130145842) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 972880883537641492) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564827) (lf 102261024309264) (lf 1564827) (lf 1564827)) (node (lf 1663051) (lf 8855401025763917086774) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 1062957271447494724) (lf 16846250155) (lf 16846250155)) (node (lf 3277107) (lf 118759604289572) (lf 3277107) (lf 3277107))) (node (node (lf 1417261) (lf 786456) (lf 1417261) (lf 1417261)) (node (lf 102158438020456222141603906) (lf 891817738707189768) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16309182643) (lf 134155385634932) (lf 16309182643) (lf 16309182643)) (node (lf 3162467) (lf 9002812842170206535722) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 8117477213021594533930) (lf 1597575)) (node (lf 7449468967) (lf 1135026961187029016) (lf 7449468967) (lf 7449468967)) (node (lf 51132995624981) (lf 105013292859412) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982863572) (lf 882780298319003656) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 5301985295) (lf 13087752250) (lf 7453367414664683094076) (lf 5301985295)) (node (lf 1405189058732695606) (lf 819749696624312364) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 9224371956933029675162) (lf 129755190755364) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245757) (lf 9003074032256896827400) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698127515) (lf 954848888546885648) (lf 1062968272872112202) (lf 14698127515)) (node (lf 4362543137) (lf 117660227125306) (lf 4362543137) (lf 4362543137)) (node (lf 7315693637) (lf 1004413779926663224) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 7748569341049868779540) (lf 3326211) (lf 3326211))) (node (node (lf 12886220956) (lf 1080981565829988368) (lf 12886220956) (lf 12886220956)) (node (lf 1810635) (lf 954876377143345230) (lf 1810635) (lf 1810635)) (node (lf 16175177901) (lf 1099000917913403462) (lf 16175177901) (lf 16175177901)) (node (lf 3547567) (lf 1098986069003108388) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 107214061027344) (lf 8707746006181656166450) (lf 13221568645)) (node (lf 7583686673) (lf 102265050841116) (lf 7583686673) (lf 7583686673)) (node (lf 134704470319253) (lf 1004411578487455764) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781975) (lf 8707628889501600137224) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 16912769148) (lf 9002947960054632546364) (lf 10403094675)) (node (lf 103916399583387) (lf 9298122878036193493036) (lf 103916399583387) (lf 103916399583387)) (node (lf 12839492372788973043740) (lf 118758396649510) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445872510601273245884) (lf 7674593213570546450452) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10537361557) (lf 1116987273641295888) (lf 8707854110164899299410) (lf 10537361557)) (node (lf 1630403) (lf 13825212494) (lf 1630403) (lf 1630403)) (node (lf 1958119) (lf 118760075132988) (lf 1958119) (lf 1958119)) (node (lf 3522845) (lf 846767993437601828) (lf 3522845) (lf 3522845))) (node (node (lf 10847144912193109418018) (lf 981870486713761816) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 114912858300615) (lf 9298140915524447191126) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911023) (lf 118761216008272) (lf 16040911023) (lf 16040911023)) (node (lf 3440975) (lf 118761349333028) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13355901063) (lf 100066497314840) (lf 7305793459875714990136) (lf 13355901063)) (node (lf 133603213631667) (lf 9298113862040845713436) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 1098983322371915796) (lf 1761367) (lf 1761367)) (node (lf 136905641107641) (lf 7674692286165279014920) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 117108525670547) (lf 981897981551394894) (lf 9002920942854914785348) (lf 117108525670547)) (node (lf 68723570745373) (lf 131953073193006) (lf 68723570745373) (lf 68723570745373)) (node (lf 778319) (lf 118760074985514) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 7453313349478921994260) (lf 2023663) (lf 2023663))) (node (node (lf 778273) (lf 14362001424) (lf 778273) (lf 778273)) (node (lf 1035945575865442498) (lf 16107044960) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136355549855972) (lf 936856481008582724) (lf 136355549855972) (lf 136355549855972)) (node (lf 3309863) (lf 846774590507466788) (lf 3309863) (lf 3309863))) (node (node (lf 90068884532266470469812234) (lf 11677319192) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62128917192783) (lf 860268901815189512) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852679219) (lf 1062964968028889170) (lf 7852679219) (lf 7852679219)) (node (lf 3178845) (lf 972885282792177702) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1400971) (lf 11544059948) (lf 7748569360841078079544) (lf 1400971)) (node (lf 93696104730989123407757334) (lf 9297942734051098345516) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136903762043093) (lf 108858027065380) (lf 136903762043093) (lf 136903762043093)) (node (lf 16846250171) (lf 7748542312855034740744) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429905047) (lf 138549404860512) (lf 972888583474593862) (lf 14429905047)) (node (lf 1135012671898730652) (lf 9150539919346505515054) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1892581) (lf 1004418177570586674) (lf 1892581) (lf 1892581)) (node (lf 8657969217) (lf 7453367392674450538516) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826967) (lf 981890277923356688) (lf 1826967) (lf 1826967)) (node (lf 12175328513094792527882) (lf 1116992771199860790) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930661) (lf 1099000917779185732) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424567) (lf 882808885621522468) (lf 3424567) (lf 3424567))) (node (node (lf 33538124898341) (lf 864791188308672536) (lf 33538124898341) (lf 33538124898341)) (node (lf 102158438020456222074355730) (lf 936823495659749384) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867093) (lf 1098999263142862940) (lf 68727597867093) (lf 68727597867093)) (node (lf 3342691) (lf 8707691958588081111082) (lf 3342691) (lf 3342691)))))))
set_option maxRecDepth 524288 in
private def p33236 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x992134c1ad04d1105e1a1841688230d0c2084365867e0d9223ec4e308f911ee271847a88f3138c23c4289862a0a22146c315051918960508624912f0c4c44b426d835a09b2133c1ad04cd09ae0d6826a83eb06ac0fa4367867e0d9a1b1c33f06c50d7e19f835e86c30cfc1b044158686105223ac4e308e911de271847686570c44195432d86220cb2194c3110651128e27084a2893f138424f449d89c21272250c4e10941496619f9258a45f0d0c917521b8356486a8fec19d23f9464e2719192a36b06b48da51a3862a468a934c52b0c39499e08592658fda1cce4118732a4c7030c07547438e86059a930c50b0c391f663f987d88eff208c3bf525f8c0e1e9c40c525d833a0cba92dc72d10314966030854f06cd495e05280a10055495626c870109d5494e929842508423c12929cf29085a43aa209c343082549460898136a49f1094876524d8df212d491d924b831e49263fa81370e7f1e7c39f5247822e19bc1fa848ea48b19dc1635225a44a3e5c754841f1f3513be26c84ee869b00fc1a652438b6616c428c524189b21be4275923f8c9248f63f688219046208291dc4d9031e12d427551419e7243ec2119140a4731b3c36b86b4882717dc209523786860cf422c52358e0a167435b4413819a104a919c3410af21462164c31305911d963ca8764a463030c20a522f89c2138c207454d8a9a1524375522d83c20b1a12cc1a704b148ae11f8af4a4530d0c0618412a44f19dc1645225a44a3ac420d8eb4a44b10a42118fc0a38f1c148e352238e0e0cb2910c3430825487e19f854306c50b2e18982caa43b0c4c33b82caa43715e404381f284630c5c1185219862206741945217845a48562df85bb0a31484e9099215161a0a6c58b5215852a0a6459a521393f627a414b89eca4231bc434b520f862617a42f682c6a41b069403c81dea417187c2f58454a413147c1a447a78fce1e9a903c0b9006a10948ca9205a31a0362396c7e70e591f3629281a10f9a202c3a881b4a4071acc74ec4430c3d1cbe3ca872e9d273a4c74e84211ce94806294854523b547fe38386baa3fb0bdc8fdc707065d47e637a8320a3ef136437e83eb09d9200e28e8031100545a628e9168a3eb1d843a551f38a523e728f8c5cb1cdd47be2e58f94a3db1dcc3944663a3b61c0c37546578cae198c37551eb80f207723b9c8290ee547a68f485250a4243f28f4cf9d0a3a3e7a8f3d1e721ce148c89b51e78a3a147c87451e5819a105a13ec30d04f9478e19f805b01520d9a7fac1a5034e3fd2130c02b22aa098414651e189c6455c01581190309477e26c84ed026a47763f5873b905e1cea8edc6730ce214628ecc5710b850cc61888330a3af19d426586baa3ab045424843d189ca02a41e851d38cf2101c24f51d18f361fc63f987f0a39f0bd435b51cd808245c401551cb8cde045c15b51c9862619fc8e3c5b10dd546ee30a86b8a36b17dc0668268a34b179c28c86350c41468627e91bb0b11416621680b701b51c863a6882b0e411c562db85d8836f146c2968f7720ca068401c8715036e3ddc29491a49007068438ec20b036d1c563a9871d0f4e1c548da90588e2b1d4c38e87a70e9e1c54401852d20ca0cd47bb80390a56425429490930a361a3c10583490b1246842b19076a36b14b4832852b066a3ddc01c90950a3646741a48ee5083201040a891b501d547160a880e2a3871c1435a51c18366161c8dfd1ab0e9d4686216842708423b948489089018614142818419084246828dec4fd2377200441487f6a3731a342158608a36f158c2c251b5866a46741a48ee50842030c84451b38d1e161a8d8c097027e051c0c251af857e06128d6c7a32357207440151a9829a025a8d3c68f0c11469610390928e331c6440b8608a347190c07f828ca343422424984148f6b1ed441487a0a33f00640088070a33b148c01b842d0691466e2e985cf0dd546662fa868104d5465e21280b901b5465629281b6a327190c07f8478a323063c0b384eb0e8220d43f4518f81b646363a8872b90161caa8c5c6530cb21baa8c4c0f30c56461e08691858c9e1cdc3f98826a3070fbc8c0c5b50bb145fe0b6816b04621b7c147517d8b6e08c28bdc30d01e218b413f864f0efa20d440f40ed8cea127a073c0ed0026039a8bcc07f012d45de2af858b8caa198437545878b1613cc2c35175a2e2038a8b9c5630b1145c605f80bd030945be3b9882910250f462e083d0845f0c5c11746bf89ca17041ea46bd8d7a1b3435f516d89ca0f423d5c8290f691c3e38787aaa2d70ec41d38fba9ea715942b18f528ec320a43b04007800e000c2b281dca2d31a3c2c45167812e0084071500b8aca158c80547ad8e321f323bbc7190eed1c4638887aca2cb1edc40e87ca8eb31d644158774a2c71ed44148800a2c320ac3ac515f8a5614b47cf422b862e08aa3b1c75910561d8a8aec44922b51d5e4148756a2b70cf41a65159818610d40754727901e1c9a8abc0f901fa00aa8aac0fb01ee00aa197c311065d454e33a811f093d236629485d8912f0ba40ce832e9127030413446258daa1b440f1822e8c3f1894281861e90a7419420d9088836706840d948498352142c12f81cc907f20fc46c8849047e224a41fc83f112e08ec429483f847a091c41f515180b201740c2514f847a091c4a8514d808203aa8a5c19b0641) (ReplayFast.packedGroup 6 0x4ad6380818b16960b7425b824709da2d94120823b15264a5c570859f164a078410a4b5383162d2c4fd8b5316d21c1c195829305462c5c07892b516ca0fbc5a1806d013a043439ac735257f1c9c05952b5962e03c437e92a096a74ad44fd816d02d2062c5a584b70de613b43f68733257e2d94385832b00da0a4c1518b5302194afe5a592c105be0b5c5498b25047e4afc57052c196960914549823f15c24aec59292bf83c24af641886d905954aee25b811324ed4ae608992b78cda0ae295acb4b065e0ca437692aca55f15bc0f7528f8a66456a5a5cb61251e2d2a946c7b30fdd2d2e4b38b6116962cd41208a9304762b840cc92af0b6e2cd438082cf117a22ec27787f50f3a0fec1499213038a4aac11686410c7a079494652ab838a0a3c0bd915c96974abc5a582f70e1606741988b6905260a8c4fd86f325554ace3ea8462a563047c94344e78fe2139a957cb6512ce4abc1238b34a55f2d2c1799282a55b27ec14982a325572c5c07892a1833201b494ec4ef24ca0432946c5590a3149ce11582310b7607ca5a5cb4b16c12d4e0788b169697259c94e92a116ca1c149398967253a4a845b2870509b229345a58a93031622f445d859b23062d0c04e8241046e2cd4570831105d616dc59289fb0ab2154c185811323b601b405987230e3e03cc0788b53162e138c94652a196964a0e1228a929697259c5b0929d25421c14939929d2542167438282ef164a0bd459a8a4d117a22ec11d8ae10b6e15642a991db250612ac5a58b5b0a320e2c0f2857aa5071c045268113031a0b3c94152a9a2aa0a3a953c79b254b1fc427752a3813e0ef2950cb65253a0bd459a824712cd4a765b48a4d16c227ec94e8966a53f1a04251529d896e1bcc1f3818f25370b3c0b1c4ed0fd61fbc39d87270272058c03680b28b33166428c529986a218c407a8462a52f044c25b862f831e49d22d5c7730fee096431785ab0ff549b62d6926ca52b004c13452938cf6048413182cc9063078411747438e761d0a39fc73f10614a4608b866f05712d2e25284b50d6a18445a54491822e1242947c3e712cd482690484eca51b190c375528b8a860f32944c5ad07754a1e1c284a0a50b46fc2c45277831e49da941d27509d94a060c889faa4ff04a434084a0a4fb035409b527b8dbe11ea93cc5a10c321ad293bd1f724eb477409c527387c20fac5b28b4324e3166c8c1526fa3a213b2936c09d077549ae33a84a0a48f16dc117522d8b8208ba90bc7ad0f49482634c9207902e1faa900c7fb0fd147e622280e6a3d71c7c3f451df80a2014c0c251d582ce1ffa8e3c6f3237712dc92a51b98b6e08b28d8c7910fe946a606685f704d54656007801b01d5464602091b084c30c54130517f89b246428bdc317242d452e0c791de89d71be427550598a3a46e241dc29922f520e626d9246906f19cc8e34835862e48b2419c1a9240120be18491f8905b0684903482b866a4822414c56723d5208e38585d8903b136c8ea480f82de45fa3f9c03523291f9e01d91a88f8700dc82c479f8e0646ea12bc1a704ad06be0d081ae83b706940ed41df834a077a0eec1a503b90e0e19c838289db1364276427f861a09fa0e1c1a3038506fe0d181be8383068c0e041bd834606f21bfc33906fd0a061868280844b0c3c11241b5834206d20d8c1a10361096e0d3825a87f70c248a5432186120c821a4c33506910cee19d83fa86b30cdc1ac43f786760fda1ffc33b07fd0fe619d83f88923136c24843bb89be0eea3a2c79f0e891e763cf879c8f231e7c3c847838f3e1e0a0b3c7f302cd1cf63f9873c8f2b1fcc3e147378fe61cda006c79500191dc63ca87708eab1e543aa477b8f2a1dea38dc7e70e351f963f387e48f8b1f9c3e247cf8fce1f3a406c80f10191f0640787c08f67203c3d947d590461f523d8c8230f61205e417882c8fbb20bc3ee478b905e1e2a3fdc8350ff51c7e41a871e8fb720d43ed47d3906a1f4a3dec8350f791e2641a87888efb20d43be480b9016205a3f1c80b0fc51e4e40587928f0f202c3c347e1903a1f823dbc81d0f6d1db640e876c8f0b20ac3c2476b90561daa3fbc8290fed1c36414870c8f8f20a43e346cb90761b2a3ffc8390d951ff641b86ca8ff720cc36544fd8ff613f23fcc7f909f91fde3fb84fc8e931ffc27e47478ffa13f20b3c74702cd1d163a481668e831d140b3471f8e82059a006c71f00191c6e38d800c8e2f1c5c00647138e260032386c70d00191c760d0851d0e390ad618582b4856f0c2c15b42b986160ae2247c4db091d118626e846088c7137423143bd89be0ef21bec33906f90e0619c838086f70ce41bd43fd86760ff292ac4d909d5139e26c84e689d31364274524583364952919c31324890d3619e834c81db138407652238622488a918c1ab2465489e1899226a41b0d0c91851f38a5a47ca8fbc19923ed47962b3920ca3a717dc8f2519d866a46728ccc1ad2331472e18591caa2fb13848e9515d862e45f28a9c52d22b9132e2659152845b0c5c1164233862e08ca1eac4e507a907b60d581ec83e306ac0f841ef835607ba24dc4e109350e3e1a0838e912706b444943cf89ca0f3a1e6c4e507990f4e27283d285170c54145428f862a0a3a148c3150521103e1a1840e859b0c4c16642c786260b1a162c313058907360d481cc83e706ac0f94265835a)) (q (ReplayFast.packedGroup 6 0x3094632537382a20bea9b8cb3304762b7a9b7c5ed04cd4db61698b26a6d71a0c311534786260c449a380e6952701145495369862a0c449b3c65f05554d669ac81b4997b14b48ad4c25984a32f418a83110cca0aaa9b2c52b0c414d8e0a9914ca6c317ac3578622a6bf290451f82d5149d4d7603f81eca69b00d406c918d0369332623292289987119465bc54306c932b62f280bb0675309665683150622484c612865b197932be06180e8995714cc223834c952714cc5494c25862a0c4465692130daa1b8c664866719863094655802d0072454c6574cab995a332418a83112426330c612934d1956177c2928647036a1d444058607083207549a5803d195e03a421080c3196d330e18a831124264d3465585df0a4a191c01a81b50ea2202c303842d085632bc1d78cc2a69b0c4c18a831104ce46d497285ed196e30946648425006a14940da875110164d3432382ab242632b29adc1b326b3181c9abc80b0ea14d56022915aa6a714cc1a653518bbe181a9a7c6b105f94d36189831504ce176c2f6860719914d2e296834ca69317ac90653478c2a0bfa9a2c30b0cda1fea9a1c50b06c64cfa9a0c1ab035208b299fc40d08f917c62fa85f0a67b2dbc1f3896aa67719b434c522d8056495c9165339806a06ba99bc6110c32485299ac22f046207940e48518a5d318ac32447d782e6128a3e0c199013a4ba427746c5813a1f5c3e987c10fd20ef43629324a66704a4340849ea5c31bcc970533182264cbe33682b6a65b1bcc25484eca6571c04992532983164afe95f87eea64f0bcc197532583320f9c27753238c6203d413f532185524c7295cc2df03b24ae298fc4b702714c763848330a6371fb43f78821101a193c36485cca6334c34015531789de4c4c3c1c7830fe9473603f81ab23994c5625884af17752f3e1f28bcea4eb063c08a84ab24ea495294ec29925394c4e14c80f10c5a09fa517ca2f158612ac5194a2f895212dc517531181fe11f24e2c4a913894c3e315864aa53b03c494e530d8196031c0c2530b880211d294ec6f91763065494e4bad8e16460a46cc6cd0cf619fc46c8518821b01b4086498f931e2f4c4d783e11761263e4c783eb07c62eb24c7c9ab07be263a984c5c101520f4a983c07f260b15bc0f8530380fe07c290ec2f1243912463378490a6030f9c1ec898ea5ff047491352fd8bda188297dc03b012d4be62008478a3d7136407991eb09dd4bde297861ca5eb01240e152db8b824b6a979c22b02f60a42978c57703e54bbe33586988f171e2c09b521189664842976c03d00e14bae8ef8070a5d30eec973c7c10fdd0466267811901be056404a82fca5cb030413252e381fe11ea908d211240e47da970d255240e1a5a904c6f324114b7e92b8230a5bb0d0c1a0849ca5b702a411852d787a2486c5a152c5807a01c4961c01b01c54af60528070a5670e1495e47bfa5661efa95ec6cd0da24ad6250928782ea45b2941c2a306621b3c3688b648e7f1cfc09c478b8e7a1e3a3b3c78b0ecd1d063998740a503010404b522d83c608ba5b4c1750941042e078810a96c30714116822b0dbe2d825b2c1c504622d860bd828e96b7153c030836496a70b9c5a94b4b83c22d0e054922c92cf17041f8410f821e259a59ac31325ad2c9601e91df00552c5e903925495c319d4943410f821e0f9c5b04a9388a2456a526c1e725b527ee3ea87ec9177035409a47dd8fba1faa40ec73d0f35043e4b3810f166a20741208a92903b02540878b3512ce2934123823b16ca2b8445d881d16d24ad45b0481d8e0a167438a410f92ce2d2c08792d516ca0254941410f92ce2d2c526810f16ca1c2c197832b02da2074549823715c222f60e7915c903b2d2c5b2870b065e27ec0b8816906562d8426c9281117620743f687e90efe22f4570871516a6167459292cb16d122f63de82930e160c445a5830f01360a8c58b80f10e3e04540898b5b164a1a041648253236a09f425186270d920ddc37583bb0b6a2d0a40ed2c116d21674961410f92ce4a0c5268b61117a2d2c11f8ae116a62c945b09281117647dc40e810e96a72d4c0f0832f02d205b495e48318db220c2087d1f70fd222ec5a590bb24ee4b74087811502264b145ad481d8fd24b7c3ed809d103a2d0a96fcb4b16c21364185811305ae1c7c5b4870713f60cac07882a3162d4b763c481d703c22c9408992bb05722da433784c716b522f625b8b690b4a22f240ec3d10b8202a41bb838510622d6c592866f103922f638388bca5b7097401552c5a58a2c9295bc113256d046e08c811b00554b3621a8488a56f0b5c95b410d81e2043290ec11d24394ab608c80df02b122ee4b388bb16964ab496a8b3504824b32956cb6112ce22ec5a58b65048e1bf459a92ad24314b6631d86eaa5af19ec16485f18be21baa96ac19d25a71c2c19752d18da208c2967c05700e14b3604a8a92a597062c964d2c1258f0b5c94b52c58d020b2a45dc8bb14994b0e45e84e8a58312dc37984ec96a7078436686d1059605d441848bb96c2259c5a98b350e02062c95a8b6925861c142cd88bd09da22ec5928b4b048208ec54992c115c122f65a584a509561aec33a8b5a91770b4c08992b516d2166c382818b169622f445d87eb0e7615642a991db0d76129409c52c392ce091c5b252c18cee16940f0921d02ea0ea441886d10d75) (ReplayFast.packedGroup 6 0x242a6cdcbdf052606e40ea44f9837e13e412c44cb9b36454c2654be5820e01c45f24c83806e0c4c18883490f521e8c39791ab01b6162416e82d716352e165ef81a30ac2142427e83650a7a31f2374c3b30742326464180790ace12341fe91650701132e9be8c7706260c5418b831104ca4b941338021183e14442f681f5194a31ac9d784cb05fe0bf40ab8213274e32643468c9e899732946478c77183e108c36e83130dd21b5418b83110d064e9c17d81570996326422d86b50742320c2468b8515f2076455b53a783ee084c64f8565274e201c2c453af8626144418b81f518d6323c63b8c1f08462f7c63a821906260c5c1888ad915a62b5422d82d505a62b8c2688a34a72f1d5c0e051539b36454c2918c76a2a7366c189831526de32926cdc2531b36149c29293ae9b37366c8a99397277d4f2e2b28584a78f00e40da5397a6fa4f14211842d272e378a9e2c0391a314f061a491ad0b094efe189831504ce4df4625939718be10842888d4f185600e40fc8c24a74f1e9c8ce4c25984a06ca9d1c529277d4e5e189831526dd454e6cd8c35006a4df46b1825322a607dc0d9874f23564e5c669820d1802353c6988d750ac235762c486931ade0ea45fe85cb1ab9469e21285dd234d4e5e5ef803504a64df46b1915303ee06cc3a8880b0ea61cb43a587c70ec202e40d18219105235549cb84250bba465c30483fd09620e7c6b7539784a64eba8a9cbdf062a0c5c188937519a607e410c892b14ea29c41238a7b0aba29f414b8d1303a62fc4036882d275d366e189831525c9360e14b829b13c1353e1898317275934660da8c25a70e1d4a609c21919a5300618983170ade4eb25fec1b117ef46fc2c2437f86fe1d2a579c23704822bca5f6c05525d90dfe3d5837e97bf30949cb81d117be31f45f2836b06da31dc1d38c8897bf2fdc61281d117be2fb4293852118022ff40d74c01984a07dc9c981f927960ec46734bfd984a2fdc18a831717da149460085210a4e07445ef8545039a003c9cb875317fa2fc41d88c1297fb34646bd8d4f278235d25f6cc2503a22fdc5ef8bed03692f7e01a93a317bd2fb65fe8c25039e07446c18bec9b2317ac9104d8b8a56111c8ad4beda78a2fb26c1c7530f4e2fdc61293972746362c1a4836b1b0630ec21483a91b21362e6128bf717fa1d4c6008315062e4e8c3a791ab0a8a073400793971a3235ec6a793c10a560db49e58d751ad2357432d855f0b8a0e5c2c285631aa93466396852d22b6346420c8df3189e10ec0838c0d1ba5346620c84470862317c6f18107181b02e406c4c01862a0c5c2a281cd001e073c696852b1a32344c8ad84471a492ff65fb8bfd274606d45fb8bfd0ea61e9c6c58751101630940e78c0d1a2614b418a8c25062e073c2a281cd001e456c69284191801362e6129397233a0dac61d4c0d8ea2202c606915317f930366128315062e15140e6800f0a5a456c20c85fb062a30940e786d50dc60c446008c078cce484a600c52d062a309418b817d0a8a073400d800f272e0c4c371915b086211f424386470c0e176c13693a697fb2fdc6128315062e15140e6800f03a22f7c01a81b50e961d4c3a887c70e5a1e9c405919d17e214b4603915b083210c42208c01181a177405c91970c1212c41fe4bf7984a07449cb8d9b278e14946c593d117e22fdc9ea81b50ea61e9c1a48369084e2ff41d48c0ca7a3366c9e38525006206d49e380311b16366c2928c25062a0c5c2a281cd0036003c3a987a722a64f441a451538e9e46ac2928c25272e353c9e5836d1aba0eac1cb83a91aea35546b7868d22e5362e6128315062e15140e6800f22a6362c603cc2503a2301a6c5c3a71b154f6634693909b17309418a83170a8a07340079153272e362c1b68dbea78f309418a83170a8a073400781d1272e31f49e38c7722a6324a9ebc6932721366e18a8c25062e15140e6800f1b36454c6f9801b001e11440744d9b9b36309418a83170a8a073400d800f039e31dc9e58d130622038c0a880951a620c6c5424d9b9b3630926c1c36b06de360a9eac03900662f926cdc315062e15140e6801b001e07446cd8c1901d2112c60353d388964f3e32d84889b374e5c9e7836b1b354f4620c80e8a79f0c5418b8545039a006c007939706d6362c22580e8a79b14440fa53cb83ee07e49c98cd2a78314ac1b68d5d278235a29e4c65b0abd4f1618a8311180e4f1460c53c786d62f929e2c65b24254f0e3238606a783196c9dfc5d50abd34660e781d117da4e5c1b58d18a77b191c90953bb85320a6c54b53b9925a4ede537823b15094e4e1898315062e07bc9c981ec95db091c11f8aeca76b202c30353b38a2218729d8c00f003603a29d7c313062a35ec9b78cf2a75b01fc0fa53ab86260c5c9d4c579010e07d29d3c5df0bba34042188cfca74b159c1bf53a3806200bc60f53a18e9606d29cfc5dd06754e7626f809f02cd4e6e485829712194e663e78752a72f0c5418b93958a9e01840e653938a1200640e653918a4206cc8df9172a71f11949c6c05706c94e2e03c856707014e262328482a70f1e9c1a45385825a1a0c18046038ea2202c3015383875e05629c0c5eb0c354dfe377883aa6fb0c4c18a80cd0bee09b29bdc04522a54de68d58582a6ef2e6414c8b70a6eb0c4c18b935c95432aac14a8aa098cb0c4c18b92ae984b))) (q (q (ReplayFast.packedGroup 6 0x1c3403c839f1b6930ae5ef8315062e34b4138821915a1309662a822318be313c2108c4b0a4e00e45ef81b5184a1d2c27b85350a7a1eac61d846506be0d941db801b0822122c2498c4100f20e0a612c52700720cd45ef81a30bbe06d43a587f70ace0e7c6204b0d903a30ac214842d19c6088c67549ff93fe2c3260fc31306221d4c3a8872d1016036c9c28608961b0c5c1888b2b15b208d454449ff8a4e00e44ff481d841a4dd2374c25904b609c41588139103a20ba110c0bb0441178e10085e18a4e095e01c8c2484470c4c18881570d660bfa110c5e507f904c600681311a6200e429381b50ea61e9c1118d471056088c6a380390a4e30cc0da874f2356108c2168d3b1a9617ac1108cd127564dd46a78d3703ee14049b59172844330cc1118d470072149c0da874b0ec22f7c0d18201044234dc10c8828844700e429381b50e963004668876117be068c0fc821910520e8469b422188520e7c6a141df86260c445418a8505a628aa098c00d09961ba40988c34837707dc0ff937519a504c62658cf317be0c4c18b8131191e334a098c0b7006a4eac6008d4f1aaa35d42b085010a220ce429081b50e961d543b981bb0d0604c20ddcbdf03460c5c3118d7b0bbe1a3c3a4825903762b8a098c03517b6148410581b50e961d443a787610ee61e4c8d5813119a64b946a74131816e2f7c18382af0aca076c0ef825b05c60b9412b85830446088403b85e10bc61bfc098827923a927fe0fb8c248dd31ba41898311163a2cac16882d31512025452146e98dd230b42168d0d084634042148d050a4e00e40da874f235627fc0ff8b0d0d061abc6838bd98aca1622586c65b0c3d27fe6868cfd0bd6333463993751a9e341c0fb85610a022f6431146e997be0c4c18a83110dd227fc211842d0852307c1388b0b161a454c16880951501307e6398527007231bc635820b03661d3c8d58c1e98e730046758cdb19c614bc9b04c6b9c0234a46ee8ded19ce17ac32f8c6b1a9d307e2b18c1e98df31bc9d58d4f1b6a369c68e85010a22197c3104c6f99c60e7c66b4c6b8a02188260fc5890d06307c6758ccf19be197c30f4c1f8b121a0c2c285c51a9e142428085110c4634b46f98c078cca157a4ffc527007230ac9ba8c011a9e07dc62c85610a0214440d9874f235645a42c4936b18bd1ba65ef8313062e323a006c4cb062a0c446378c7713fe31cc0068c07183e1ba42168c828dd331d463b8bdf06260c5c3748c6b191f0abc64746e998ea02dc3744c078626003463a84cb18de31dc4ff8c73180e31ac1578bdf062e323e10c8ad2980f01049ba8c011a9e07dc2b085010a22301c36a85df0bca3294647843f0186483431191d701d5301e64f851f18ea0cd418a8311180e320e652865d0555301e5ef81a30dba1b5418a83170bf61a3c35b8ae3234206ec58c4b85901620123e1c03b259d1ba69ba81f70dd11dee5ef8307043a087c8ea46e99802353c64f85610a3e320a006c4cb18de31dc4ff8c73001a323c05d85e5180e0c4c188877b26ea0bf417d8c6b02a2055c60f87c30dd2327a3e1c037180e1b7436a857d0a3e1ad41a487a7271d1dee63789ff18e6003464785e5180e0c4c188877b183e1f0c04a82fe8f8700dc1098c9f0a3e1a0c3e18ca526d218223e1d3870f4e32623bdc213180e0c4c18a83110082054417f877b268e0aaa3bdc683193e147c6378c8f0bca1b7436a86e30bf21ad48fc8ca5066a05f418a86e3062211e407182ab0052009c00d86470c0215542ad880b170a1462006c6dd06261b54188800d183e01040a880c305f60bfc0758213087e10e435a400d980e02dc3e18819271e32942ef800d0ef54e3e403831306224e1c9ba82fd18d61a0c3588c9f0a3e15940fe8588a70f201c189831103ee084c1068c9f18d6147c2b2809505fe2f6634185888f8700dc18983110e5a1e9c3e18ca519320bf41098bd899331ac45ecc82b193d1f0e18983110f86003409682fa8ef7148c01b8313062218243418301025a1d9606d872b0f4a0d22006c5df0a4600dc167833517b22f7c0fb8213041a327c635856504324da482c800d0f520d22006c0b717be0c1c39787650ef6003406d80d903b60964089818901e232629b4c0370099326638f8739027101369c38818801b068c03a804d0019301e9b48c8f08320c4c1888c071932055c17f86b3194a10b460f80c322994da62108c9326d232924ffc313062227fc9c793a7275e323c2118c1f02a20bfa9d7d3a7271e0c4c1888c0705fe055c64c53a7a74e31ba9c7cc6f271e4e9e63a8bdf04e20c54188831b16194e3e637938f191e2f7c1388313062a0c5c1888c071932055c17d820d15a208646354c078852307c6498041180d4e3e210841b194a1acc64c537d8a02144430d52e58ac216228a9c313062a0c445858b0d05a628f2603c15122b127fe6378bdf04e227fc28f8523193e301c6524d9b891a0ff2603cc0118d60c4c1888c07055e31d463ec6b104260bf2603c313062a2c2a4ffcc6f17be09c418a8b1118de27fc60f82930daa0c54371831118fa32946cd8c8f086a301a6cdc5df17be09c418a8311017609643b98813277a181a63ec44b192527fe4ff8c6e97cb150c9c749ff97be09c46cd803b18fa2f944ff4c7d9b362f7c01b804700ae31f429e81c3270e1d7a4ffc315062e0c444ff89e10476) (ReplayFast.packedGroup 6 0x107c9ab46018a3a1802275c6ef09d51b161ee86c48f830f843e0531f831e4c7a086c19102194a861f392a0a7f314fc9fc486b831e21aa9eec4ab27b9504601a81b4a81f107c6cd540d8a3e45ca9cec30f27394c562559314a4f3133493c53f18df220ea9a4c70b066103ee07d93f0a623190c9884c138a66304a99fc63b267d4cc616b9330999310d466452c1831e4b02570c4c715c14ac626492b09053069441447f383421fca1fdc70107f54c1e1089306887f10fc9a448a5914a0f644585005840a07e4802540b802a005c92142578a4e10a412b4c6f884a31baa04c03d01d14b8e32192e2a80f14fc2a086ea835f0684386874b035d4c9e0ce9326a8071314a01427d8c5a09f2a02c07f00f608baa01c4012803047c24f498993120f9c1ee8ba69313268c1ec8988a7ff3a5c1b6910aa7fb1434282855ea6874d0c1b7836d219d4d0e73d83691ce52eae00d80f9268526364c693fd07ba0fa45d553fd931a262c1ed89a8a7f715c41c753f98ad214a428c498d87ce0f941ec898ca7ef151c1b153f58dce1b7c27180fd08f64fce02d8184a7e3072c1474b8b87ba2e2a5b9c3dd16e54fbe4968a8707c22a3a9f6c5f104d54c4698880ff086611ea435c4ab24a921a6434886b0a314fae3f087caa7d3290459580d513d94f9e2dc8518a7cb1b648b653e3813a0f8c2d683bca7c301fc0f953df8da21b6435a432d833a0cb29eec11527b51f7641c87dd09d104de0c78136a65b06641f0932ca7b7063c09c53d5852e0a54511530f8df24c3a637c03518dd33be6dc8cd719dd4f462ef82589b3702e46cd53c382a201fc1069280a78317ac20b53bf8bda18728c7c035231e06d252dca5b14b94ef62238c98a75f1f4c40f53a7875632329c7c6f924e947d60d087f323ea20a29c3c41f1bad30d60da8751101630d29c2c65f1af54dae06080eaa31b46349a3536982a24a029b0c4250c0d4d5e099869118dd4d3e9ab81b4a68f00d406c4b9d973a12cc5d4415582aa039a972c09501cd496e04a914ca45f36cc2468de0a40710dc62546018d1a18028f6c02101d5475e06080e2a3a7111464c51538ade07ca6eec271196536d621c8c408823138c270843108211c5e19c8d6301761c5a660c4e309ca330492c8d8e98ab138c2708c549af7138c24345318a62456a6b7c41b193235b26b4c56f0b4d358e24682209a9f17b46a1c0c104d534de32487fd90421ff2637c5dd18de465a5e7cbcf17991c5e3d687169a5b4954694d23d0c9d34762ef86089a33039c04880e89a1b138c61acc350c0d1ed63da882a9a0f158c246837a8823104491780130a06456a682c4e309ca30ca38cc7190f49339e21e8c4099c7138452f8bb709562eea66bc4e109ca333e0438579071d33362f6826a8eb71d6c3d44ca58032025a64cc4e30905320e27184e1187531f627184e109ca0d7c1b0850900320e3a639c291055531be92d8608937f26fc6378a1b096e287a637c4ab09622892635c2190381315606184169883138c2708c40989717ac9174c418186104261dc34323a530d632384869867015c1b04c2d8f323096410864e94b7297c2548a5a983f1a0409482ca938b158c4e0c51f278113ae26c84b30bfe13ac91e864a937f26fc4e289c0982710ec1a64b0d816e177c06c91ed04b5224602781c08ef31f3c3bc488d8cea126a27cc4f904b51dee08f84a28eb71cbc06c46e98c864c422d5c0bb04b613e40d942b1838209343b6875a84f71d4c3d382558072149c1a441bb8e0213b2098c1bb02620034111c5270072106468c41bb8262106400684cb17be0c4c18a831119e630d401a80b7037609c413c827b1a26088c40e8cd304aa22346ba820103661d4c39680db025a0ac46bd82ff0c2a0aaa158c035099633cc05b881d19a608040d987530e5a036c06c81890e9e1db43a8880b0e961dcc2b282cf17b62f7c0d18307062e0c442ef825b0c12416415882b30d121ba409c877b11221ce42d5824a911b02dc109888d1af6177c586488d86260c449a7425586260c4429285211af631f46ba422399e62f7c61a81bb04e2344c01a8d31044606d42908d751802334c0ff9338844734c46798c35016e00d420c831506221d4c3a8872d1016036c0998d6f044635ec15585250bbe4f0a111c4431ad106ee05b80350eb235ec1118d3104aa06ec0d74255816e10643a587530ee61cb412c80db0bca04cc6b184371add088e01a80b717be304c0df4131801a132c5ef8131044633cc61a881d006a02dc6698255043206fa3acc5250bbe06d412c84f98ee61d2a0dfc4f90e9606d427a84f104b21d640df44f98eae1dcc27c4255801a30946b4881d19a6132c679803517b62f7c0d18313060e0c5c188827104f6344c60f8c2d1af6197c4468ad315aa187c08782b304aa1ac437d8d750c9614842b2881f036a1fec3a585370fed30b65ef881d19a6068c2158d6f02ae30b40fb87f30e961d84414839f1aa930b6189831105f5304e40e8c12984b307c18b8ad8983f207460cccd304322f7a586c0350a4a307c0da422382620034265822293ff197c901422393fe2c346168429085a34141118d0c961b27fc5868429084e106c62f8c4b1856313a586c9ff161a3094211842d183237f46ec8de9185714ac2f5865b0c41306621680b7161a149c01c833517be068c0da874b044630ac0e98c190092)) (q (ReplayFast.packedGroup 6 0x5214122946ea3c71224243842f08f924c68f1824328550c7618e92eb126152361218245130952260fe8f4aa90b043c484829912a951be0878b15053227e28d7c10f12c625849c7891a926346bc498850109fe0754296946f286252149819492a90b13fca18852d0452524aa37c52d0a025214a37822929120dbca464af395e6090c1228239128d524ea44948d06d6524a8d7c1d3235d5236a468f9ca9273d440fe8fa6a8d701f4a355491a7c20ba48bc52eba33e00eca35919f0dce1b9401d87e725d5523e029847ca8df14b428093032912520ca37836f291b07f47a7548b898e1ad2a40ce291f6e0dbc7cc546fa3e638b4a24c36f1f7546be49891af06390d9e2e0944906cd47be7e481fd1eb146bea37896528de47bc8d751858c5a4614086546f848a08e44a191ef92ce47baa25c0a1289547bea40832323de140429681cf28de26342e09458a91338b4a43c1fd1c3151bea41930328de50a2a42d48304524c0aa41cfbb03fa3d52a40d1ef15e614b40e785c1131a5204a145465985a0c82a14ce2528ca3e528f7d483064608e412281cf23de17044a151ef8a5a140427f85c328de47bc2e59428a3df47bc7dd54838a5a08e41228243128e073c2e0897907b63eec8f79481a8de512690f800f289151b631684eaa8af05d4a2b822aa8b346bc4b2446d80be11b41b242bd857a09aa8f1cb33048225928d7c23715bd2bce5798983046a253a1b3d459235e170437386e506ce478c00c946ca8b31704a2c51af8b821b9c372846d27ee006405291aea8ff2554484896328fb043c31681950dfa2afa94bd297264951ee31680f123a94a9e0cd83d9254d51e60578fbca8ef1be4a30c19509dd508e0a28ca5801e3292498ca910da21b7c498942328c20cc40b5855b03a20a3ca1c8f7b0b963dcc1f885c122bd51862ad943d28c1508e498852d03aa457c2e083f10b82071c4c6942327ee47baa2fcf6d28be386aa3ad19f25f551c63ca8826a8d7051404b4aad80822ab2498c1d3063a24c4191829305460aa40e7946aa85347cca148e2ca8d7043c37b946b0b9651c4a34d4690c5a193c413873728ea08fc08689c6a8eb241449d8195157d51ce11f806d138d51c6a3589670b9614b48f7915f28df1b9c37285c1243e0064052946d80be46be93991af045551ae8f98e2d06de0dac7dd8fa707860fc2a2cd3f706be006405293f524e60afc11547638ec60702498c931063951064ed819328b150c61e1806106c524c627385c105260b3ca1194432862172c4988193288151a6538823f125d508e4c69422922f245c49d92751271519e7148f9906d63e8a8f7ce2523de51961b58fa0a8c3139c2e09460a8c7106424454619ef6172c1f88f72a8bf0dac7b7545d852e272a946d28d09dd516e0178e1ea8b34a9c5635457857e021493954558df22afaa29c193254d51460628184a89f172c540929d151d51360c78abea89701fc1155441848e5102a24c16d029a45e41155447a4ce13baa22c35108c5510e4e6824712095106953893aa87f066c953543d821e2a1414d89c8a873043c4e48299150150de0a880e6a863091c54251d1a48a47441fd52a78e024a9c1fd542d848e24fa900c66f2401508649f9417847e29f28afca6f159f08fc4964aad82a2459a551c021012d160626686b489cf139c11f823d1261139e53a824712550c7636c86d1282e139c18e82091ed614ac35b85811546156ca104aa38da20cac59945818656160218ed41715221b44273832b0db21b7c2e585c922be14ac35b942d155a08f418d831d0ab629fc5678aa315922afe69484ee954718ac3168abf154603fc0e2828ea85b14ac2e586930d1e3f3c1d48fbca2bf1b4436c852b0d6e2a54295942d1f1d139e29584e68cbf197c244468b88321352273c2930db21b4435b9431041250dc566868b0d261a3c8af81d30ab638bc565836f0ca2209c2738ac4a86f1b6436886b72862082414985cb0b9250dc154832f0546061ca1c8acf15922a8c612cc2509dd50e63478fbd22be074c71783f107860dac7d454378db21b4435b9431286e1a3ca1c543b8c5a193aa1cc209152930963f6862d184950de2e485cb04120a4c2ad9437155a2b3c18e8651104e1fc42778ac8a86f172c7de869307523f3aa18c6d90da21adc28185011f1e14b47bf943103fa3d349f0807f03a64a5470e8581286e2e6c12089b0a86f1a347c583a9286b0dbc7c24581848609142c08986a867015c90f54318a5a3dfc0e98a911c3a172c7c283f107860dac7c0542f87523e2aa16c68d1f16172c1d48f84a83748f427754178db21b447c6852b0d6e505c1958f7b063650b454254179f1a140c28086d90da21adca0d81fb1eb601fc9f09295285e090ca0b52958db21b44197925d054605a404b9295059150be7c686d1285b505ca15c24512b150a61b58fa68ffb1ff4327541b95221b6436886b70a06506ca13ca85284b091c496542387e23eeaa0dc6d90da20cbc92e82a302d2506c16582c904d2004c8bc480d8fde20342e65421821e507e14d89f8a83b08ec53d541b9f1a2a5454182d505ae2a1492e8a2aa833015c1b1541796ce0b6c16f8a4b24ba2ccaa0ac0b727a1504e7dd82091f091c5e0d3871697fb14845fe45ab8bca16aa916d34124594cd690a933491b31b6446c51eb832a47aa130c51504c11f7625387dca6af) (q (ReplayFast.packedGroup 6 0x50024e5c0f528891f4e3e9925c936b220443f8518926711fc49945bf8b7e509a153c1c5054e245a49bc25f052124ce201885988f211d407e836290af0d0c19f847490234eec55047bd835a0d0c2fb85188b7f2a3c40786d10b7616fc2e0815b0b520f949419321055205ac0ce832b10b20b3c3de89cf1396215c48289b5013a20441de89d290231bf436f847d081249d44ea47bda642061c37e83e509de1fb43f487d50f7a28b44088933125e4a6449b481190222a2c94c8a86945b4c840c386fd07ca13bc3f687330da20aa419582cf033a05ac36f847b08fe526c516810900da24b2516c16101e22a64516924915354a0e2db85bf02b6157a407c2a3250607144074859a8320d8c0e381d490af215c42c8518a4cf065406a92672475123e3378117091d1f4e31587d3103e193aa71c4030911532e1ee809d077952fea4d89c88d8716dc5484651a2ae11ea326c6510d86193253ec93f047629f2a5bd4b71275520ea65948295e352fc11b8af0a9c32b54a6fc23712b11a5e2ff8696a9bb02ac0c254db8c5a1be4a2654d987b224ca317c62f09d149261ec818f096a4922a6bcfe90432408aa67c4a302e611f2a65c207299d47bea6591eea9ab035451a54d3832a03c4a5854d18e7604da1dec0f50779533e81381f91f75533616d943e962f2c5c99d54538536514a1dec3510c620ef2a61c48729861222a65c1f9040e40b2a64c6f31761531e05c918ea98b10c423e4c25831e3092a61c4010dd153060fc8e3ea97f2604a5ec2351299241e4838235121952ee120823715a904ee06a813aa973271c11d89cca96f2a9c11d8a7882b715640ad54b58df213ba559cab3021d492692484e8a967477427454b1a4ce13a2a57c0ff0521529607a8460a897512c93954a3949603545a4549b94560354544524ba49613b2a4cd15f047308e41228942a8e7477492a5469947a0354588545180ae0f3aa10d421048a513e11f8a78a843253411c893aa83b1cdc9f1c82728751efe9f18a0e877b1efc1de53e38482244a9cbc09d257d4cae090945105914c5e14d829517054bae25b82dd23a14a961f9929581a2116a92ec0f324b9452e0b0914a84fb03c413e526f8942126c0919220943b1c0493783fa938728844e19275143947c637c91f0a4bb0d44231c62b08c547c60ca931695531bf4277493d95e6139c49e941d1551056e294815aa03700e41a442c38dce1b9436f829105860612749c62d0532193a746c19507ca203637e880d09dd38d6064818495674a745404a9d891210042434a7b807206cc3a987a706923a4c20d8e9092570dac495882a94ef117c24343598a7a0d624b3c219105124ae887842722150dfe01c837f0365245e07f828e8ed7529444843bb888a05521b3c6f710750c769cb874a838309bc155415b863a4cac28084ff06ce056c102820703f207042e193031c7e24ac81383c3203507062e083f10b820d9ca57415b86ce056c18c851b13b224f40c8806d038229ec04d855b158a2b2c1a9c3e70df24afa0e0c93d0b52085c2e0824b15661da43b8876b07ba02743b0875710121d3405981b30e4600043de83bd07760d4c41481c1236e38fc1148e3486cf1b44975919f24ba4bea0adc15b0b92172c10386d10db20d9c1d4839712ce156ca108a9d06560cc41678169033a128453b823f122d29de53c8a29271e29da54ec293054651a24b3c96706cd204654c8a9d06a24f8a1b3c15b06ce081c8af436782b6172c10383190a36085c296855b06ce00e40d9874b0e9e1d843b691ab0492204474685c10452071c9fb8e3a9023156c10b82070a3615940ed8589055a1a0c4088e8d83aa0a8c08789c900da513a408c6d1039e17361958331033a0c0a1b3c52d0a56085c28185010a3613fc8f890e9006206cc3a5874f0ec21d5c8d585cd201a4f8403f822903aa526c1b392948b9b146c2b288290b124354346839f21c9056e2e681f90a0213fc40883a712ce170c98183c302b520462e681f90a0220449818e3f204e24ae1b794a2902317340fc8205296117362d4892b07ae259c2ad94210dee173440887f11d1a2414a30893a9d1b08fc9928a7892571404a4c93030ab6508437b92a5039e52b47468fed204e51cc10c892aa54b1b442d48331030e4a94a56c3e507d224ea952ce8d0b9a51cc40892a512755266281850109fe170429694b303aa512ca56910506ce526494a93e0a96717040e393f7131a44168828e8ca6f34de43a754938aca1614003c80110121d843aa800703654cae18e932b040a081c0fc8af3296617044c69492a96707e4103820515e617041f88af329631704a57c98d295d524e28092eb217a524c80354af89fe3a3485e9027045214b41b39105a1ce0dac88252bf83324afc27748918a7a2242995d427155224f411d8a7b127a17045598aa913b20f7404e819700da02cc39387ef26562b12a56c3e907b624ca837d0611c9a0dac8374e3ba01a405c1b58e3aa957032415e54a98ed61d340d954a7831a0b7441754a58eae1d2c0d8501ba0360daca51c52d20251cfe08a873f25dd13e674c90f506d644320adce3f20260dac80d413d8bbe13e209dc13b02b604f2a50c0350365527e25b92c123ba04f2a4ec42d0bc1526e8658fdb1cde012c29e81c0a933140427f85c3292f0d8c052822aa92b128c26a5493a33e0fc42e081f0a857) (ReplayFast.packedGroup 6 0x541637d8320a6571b9c36c86e5042a4caca7a53e3a7c62cc2a81c5ed04d1360e11e8d82aa03502c5994b958df21bec5ca54658df651924dbc23d032606344db4a9982262a629bbc6d9041a0b24a7a4b77843222422e6c10f16ee2c545af8b2314962d6418686f90b994c5e98b9376a9ff01742a654fd880a11e21bfc1f71d12438c8979115226200c42b1837f036601e43a79023235608348b490b896ef18ac3168b76a21706dc924502da1e63a5c1b5910a9fe73fcc10c902ca9f740ac10c8ff098e7073c63954f980c6537c0e79213036d53de37386e522e953d62b981f4a6874d0c74490e306d6440aa79c1071e4153c62959248a9df14b492454e58a8e0d7aa6fc01d0032003c0e5915500c553464f689f9047a277a9fbc06127ed530636f885908f61ef49fb806118e60752130c0fb04c1194642b8650a93f228c087829b10b9526e24393b78dbe11f49db8343248548062f69200a9331b6436884c30d7551ce0c7949ea8db14a49244a5d8dce1b6437286d1280e492428085c290d718b45ba4799a3a20fec252879927be208443549e394ba298453589e3095a4502a22c2dd15c5502e52582d31645153637386d90dca1b442a653e396be08f456e407d80fa01ec0c2539d80b60d8a95cd4c11c594a0e2b981f0a01307e4804454d8a9a0732933c3d9165149561ec89eea477115422e85eb0c39489e22980c301c548063de8458a00b40147c281fb1ea930b6201848695eb097c1554ad782ea0b324f1c5ff1485241e0ca92a290ef130424d486b8bf619323ffc29b1859089611285bf0ffe08dc48447ffa50608944ef4767920e08dc12089e2844b4a0c2df82250ece1ffc1208ad48fff1d9c94189428ecf08942df823529bd16ce2d9895104822bd22d9c237046a2612112c225021d131625a94b0844b16fc43b823712c653442da84c523fa16fc43b82372506065437c82250ece0bac48d94850b651d9e8fe85bf046e246c368832b0526089437c81950b6a16fc11b87670b67256c4ab8955022603c42d947678da20cbc0b485b50b620c3c36c82cb244e256c4aa81f1010e46d404f80f1094648ec4b042258b6a47f42df82370da216a436f87ff05460cc4195816b059e0a34147895b1236255c12981b9013e076408982250ece0ad23ffc6d105d60a8c19545cd89b2480443545b3a73a4f8a262c877098a16fc11b8962898b4a0c933887715ae53c42d885b50b6616fc11b815b0db21b442d492550b9a0a4c15189690df2065426c8237061e246c4ab895512b62104421866d0c5a03c4a36809f0a321ffc4ae8167098a045c4b05255846e1b4444b891a95af2b5c43b523b895604548bf4ea389824cca56bc12d0b7e08dc933928302b61b4436f94591d460a4ca42832b24ca210c1818ad724853a8e37c81950b7e08dc0ad89691082210c25b924324aa1fb43f488210f124ae44ab8ad72876255256bc6d10dbe0a8c12f833102d60a3243bd28315ba21dc8fe9283146a21dc933928315ae3a8c8f5c29915a13a8e75185b30b624a0c43b815b2476222c4478ad90b021462751d28324ce2b7a56dcea303fa3ada56bcadf0b6616d42d886f902b61b4436f82a301f60cc4195816b05d60a343de894315ae2b4c1f0809d0616044ca4d91eb15b521e6315864e90ef499c941887705260a64368832b066206740b585bf02b6516456886df24ca0a344479445060521de933928310ee21e254cc4b728e64c7a43ccadd12861be4a728ad090ef1b44a0594ef0da252640ad86d10dbe21e443b924305460cc4195816b15320c0aa05d4f1025a056c36886df05460cc4195926502d60c0c146825f2816490c0128096a9e351642df54ef947652660ce82a3066148ee37c923aa4cf4a0ca4c49d3946a1bdc56c89d315b948ee0ca84b501aa48ec93381358fd6058439d8134a9db2e5412089a8a9a3056c92453b7a76e11f2a18c1fd1e99493636c86d10d6e0ecc35c4ecd840e07e476649d3a4ce058492644c5898a274a926c0d52499472e14c91ca9a5352d43158d28a5e706ac0d481ad25e51b0e36f80fb234603fc9fb87bd08f916fe2df855d0d854b9e2a39430a5470f641a892a309dd28b625a80d5032201b41f384e9145a1fac0b094d0a5474b9c95154d987ce53621dec09f07b20ef24e5c62d139553a6212907ea9cf06a40ea54e38a1614442e147d38df61f4a616c62b032620be37d82dd185a20baa22c25f2485160630886d90da2166c2c054398db21b7c12f944505214edea71847a8d871b0c54851cb832a52d491e94ea94fb52e448249b594fa2aaa2dfc92d136a16fc9db49b5936a043a15bc78f056d26d6547892d29ce1b44195833102d605a40c386c302b6472ca1c89b51521472e36186d106560cc40c38a910b6a05ac0b4815b136a4fbca74923d296926d62d985b50b620b3c36f828d04a61ef44da86f90db216a454393ef15061f04a5a83770fd2128c3c491cb151953ae37c943aa9d31be4a1d8a80936b097c4da54e793920a4c37c82a3150224b4a72c0f12541526e1b186e8a88b05cc16653e7880e0e1424d44eb832a13aa696c1950c5a1bdc25b8d2ca777010407152758ad2169a932c1a9035a0a2a92ec57326051e2e99882d702261e2a924c53f0abd2a862de93e69533097c14646c3a93216fe2df86c2945b12d406a84e913ab499408449d3880e))))) (q (q (q (ReplayFast.packedGroup 6 0x24de9f182930db21b44244927912862564495c92b047a4bac49240ab844a0254055492b92a608f44d8490b843247d2432c90b047621945c6490b95ee219603683dd1d11218e5b38b15021a1bbca0e482f928e253c48c894512a626dc316882e815702ac42fc5cf28d9215642f88551295217e42f823f04762e4a42fcaef048e2c0242ac97d047a267a2e6cb0704762e5a2c0ca110476279a1dec3bd0b022e6411d8b088b03453c91543bd90aa26ba1bfc6f906fe066427787ed104250ec502823f13c10dfe37c8903184a242a172c62b12d902ae05581cf03a60a4c29f82250dbe218c15182e50ab21744046809306fe4d0c1de885b0ca10ef61d782250126456c1cd833d0b6a17440fb85a9077a16042e689f68b030cf42e8853f0db217ec21d864d0936209c3ec885f0b0226fc9ff912c90bf16d42d8924310d221944e5885e8b9b16d442d92430bb649542e648a587b226422e6cfb7225e3fa48989103222a44b40d085210a7a1a3419b856323410dfe2da86df06be0d8c42c85cd126e0b9c50b42e58a7e089452e94ef29e2157c1db851b0a06141c0468093120e22941bf86df07861944172490793ca288411f891085cb1b64368839707520f0c35a82e508ba40b493789be90c7074c29f89070ab216c42da892b044a14fc0e989070ab217442da809301560d7c9a1833d10c6456a489cb8b130121be4b1823b15b9218e2da8559039e0a4c112825f042a0b3c158924310de21949538862920f02aca6848a587ca0f9c4894855a29e26122e6c6d1042a0cbc03f893681571b7c42a8857039e074c29f822503ee1b4448385590ba216d442c808d0126281c1518937065e083417382f5142e0d8c05593b7268653dc28b839b0c3a22942e64a178dbe215c00e801b27ea490c204812a940f14fc0e985590b6216d449549679c520db47d1492b855603fca60490790aa089449582a3011a024c48389378dbe05a40b5832308f208548da937692572154112819f011a024c483c6df10ae14fc37386e514ba157c28391570ca211e41ae83cb26310dfe9a19481078e0dfa42ac1d300d10b9691380e684bf0aac36886e70dca1b64a0386df035615cc03f94f50a32097c9bb817318e50b0e34982e480d30b0c034859f0449213626686208a9b0cc41e0c16b051d01a61e082c30b6a53942e8848726860cf449585590b8a08940fb86df041a010c046839b00d207540d4924304c2153400d80e30ed2213448394848ed33a24a79908080d30c6424381cf00d221543b48251120f0f9c1ee8b3e90ab1d843ab885506da38f45bb8e3290ab3f9487f896720310f061e0892a909b24dc72847d387b2256a1e0c2c30b6a53942e8848726860cf42ac8225041a010c046915b078207540d492430b02241c17f43c18ba24d0c19e85590b6a171411281f70526073c03482b124860f041f383dd11c10f0642a884d108e1f4c42542b18b020f02034ce8922063fa4a6b806d00d214f4158492b858624ac11249e39ca202bc840492b8b6a53942e8848726860cf42ac86d90da2085402181ab00fe0ebc92194f50d76241c969832b02d205ac0b681cf0592018c131802a920f53942439343067a16a436f89071256274e7289081126f0db4838492b839e0aac8aa8936907f44bc7db90230aca2ff22e6cfb729ae408c88a8f2123ea44c21e0c2ff28720aaa161d46d29de08941618a5d076e492428d94f1041a0f04243934329022d6c1e3837f0b9a0f161e289648b9b0f941f485cb1fe625321e2c3e716bd0b0e1e08487044a1b9c36c86e50da2501c9248a5d042a4d0c03f94f50a061b441b28b5b0796006c02f81d505860cbc151816904d24dda161c19f05860aaa1e0c3f107860f04243822503ee1b6436886df07560ea41d3883f13c60b9c1e28293066205a40b5924929e2128428d850313a60a348d48d4309f2519ca8381b30ea61e9c49581070b99274e14992490a06146ca7881d5044a07dca42854d0036105ca33806d0b9b29ec73943c5844a20fc4f182e7074e0ea404983f1078a121c8858323054653dc16783f10782121c36c85a9249253c4281845d24de043c8d785cd047e274a4f1d249107e1b4419582a3044a0cbc0b4808d075608549bb91b507e20f041d486d909420a4c0c391ff074e0f0c1eb81f70a36140c449848708aa187c27c902d28ce541c0d987530f4e24aca51810f140e278c98a8a16940f2aa491e8a069257384c4958f04907f0894046809307e20f1436f819f107e288c14981d50352484c07d9155005638d41464a23844a288c41f819f011a024c1f883c5090e442c1559249039e140c28391550579288e41f819f044a02341d5809307e20f0c1e2848714460a4c10a932b03aa06ac015805d29f24922511c3ab107e067c112808d01260fc41e183c5090e0854995910b035600aca6f82aa942f268c5e4823f1605281e37c84f9205a2afca1d864d0c561a345bc431f8df20c7c5034907821e0a6c59b8b2916622b5459686ef120d284e36c86df299d281e4f989ef2546277a1deca23140e279c50983bd142d26f62b18bfc937726f414b89ba8c5f044c31753b7a2ae4edaa85d08120ca0da483842bd8dce1b9436f8291030a38d415e4b17896e2c5a8c3c6f71626292431680f10312461a71ac6e70dca031471a55098dfe0c82946d28d06e5541e01c80351e09) (ReplayFast.packedGroup 6 0x18dc23d51a7a686461e0218cbc907f1424288841500360d8a39ac83f0e69453e2b6838ea217501c2af51038a8a4e8a81dcb5b04621704a724233835208ca80cc45d278211527fdd42715213fce295855f1ebb142c9b24f5783aa15142af4f2b8a16157a747c9af04822b2a71acb2b15120b4458e4b99955652345cc4d838a164e726a1c4ff0a12169a696c5ad299534a61b2805b22d931ce17c85a50d7931be2b585a6984b134435e4bab899a1af25cdc6d90d9a17622a8c5570aa2476a5cac5530ab2476a06ec527084602e49a640d781ba001406b4b9396922cac123895c971f4d240b6915c971b02e405b903a971714fc9e44aef867e2bba5bcc6fd0de62e6a5b8c52518dd2c3e28e91a68873054c21c49db8afa276a432c19110c92c2637b8b94854f18e4153427d853209f2583c63b1755245e3218916960703e499f42f185e24bfa580c057291d2bf601b89c495ef015c029847d090d2bbe2a3851893ab06544ea4aed82e6127a3f0c7e10f452bae01b80391d5d2ba62b185651ff513160c780d509890f0e2a383c30b852afe2138348953301e49d24a7b9eba3d3c2108f5694bb3b6c77584211dc528de51b842d0846423a51bd06b084a418a21cc0410872498a511c80b142f17743044a118dd2121a503c2292505281675981071eed280e1e391d893cf00d470649e38a4206d24f0c0352721276e28f91e8939b38dc1008e1a902320444e6462f831e18ba4e9c81128ba276a4e5c489136f531424349b1852e0a6c5024953a7aa254c14d8a0290d73cac2108f068c5718ac4354997870a0f3a4c1c445091125c62448405090d0bb60f0811d05da0b2a4b6d2c123624ada4a9d3d516fd252629793be928b1be4a0d930e8987130c35a42b584a60ad249bc04f0385246625c927c91ab1bbc8dd42b1856224da44ac84f11aa08ec44a490792da258a41fcaed107e2e3a432c1930312247241fc23b15f91cd64bd8997047a2522361c19b09dd04d617a81348d2b205c34a42b18562091c4a241358b4a47fa058c19509d204d4a5840ab85ea169426691fe80d302ac087806913ed02ae08786f9120e089405886d101560cac17a82e7059e4c9c03489b913d64a5c4fe406990ca16d42e885c5120e089405886d101560cac109820d264e07dc034873512e20a6458783dd107d01a643280ab01621b4411293270dbe03ec361898700d12196483896d120e1b4405580b10662061c112832b05ea0b9c1679327021e1be44328b6716462a645254865847e0fac51a8ad310ca2b8a483c9630da20894058932701560cac17a8331030e043c17382cf0df2246c4ab8a9912d121be06093ba90c71be46944799829a067a2c0c23d12310c7e04a93ba816302ac36f80b101f616a439b85d10b6a1b0c3cc8987090e16044f1831f16622b545968b290df20664951431f85360c7c4fb47998a7e02ac36f80b101f61cdc2da83630d8617444c38799105f043c4ac829b12111e6624389d28e6f241c43145cda1d2441c1b58e8e86ff0bfc10a42b186fe2dc212fc5eb08661882058c0b1105e173c2da921304be173415885d1015625c484082bd87ce2e2a158c6d90da2065c11d8799059e1adc35d85fb094a193441387f10e6e4914573810d13c9097e41785cf2426089404a895905620b3c15e40b1905e16d42e892130156089412f85cd10de02c44a9933d13062e2a4a9c0b1047602544a945cd905e16d42e8921301561734980886e84bf20bc2da85d1242602ac112825f10df25c4840425f812a258c12f9266905f484c055853f10de20bc244499f847e28da4c8c62d052e5192432c4b70c5d0d6602783588b0321942c04987807601c2361c53f0ab216c42da86c2930b06dc2af482fa7c653441de894b105d25c6243853f0ab216d44b881d5233e00eca0c8071003e00749db49718b6a06a49fb94ff293520be29f8225077a4f8c417855e926f25ac49b8970905f1b64368809524f220ba4adc95b27360a6c14c896a92b7261448a829512e521be1de94d10abe06dc98b8d83053225ac1bfc23f15c902ae149837f01560a8c43786d1044a4c9c2da810f0e6b1cd44f4894b16251cd6316897d149227dc56e8b3f031601b4086809b07ba1cd2437c293044a043c4aa862d0da24c9c2da891b12b621bc4b140ab844a0254055497d833225f24c1c62d12fb1be41f38abe8f3351943cc862d15cd254e51a89530c5a2b9c9758aea92a75114a32486f8df20f64a2642bd821e097c3cc8962856316d4112810f056225ac4bc8981123a0f64a6d42b18db21b4412f92350d7617ec252864d104e1fc4922896284bf21bc4b492eb123502ae1bf80ab044a067c244848704be08342da85b10ab2073c29f86df0556254c07f939d05620af212fc37f0156173c112821504be0cfc4be425f8ab2097a4bec5b1090e156429f86df12a525b656e823f16bd254e15580ff0dd21ef4639492b8df61bdc4c1482fa9a220bc4958983123a25ac6968986928b08ec5744937847a25121bfc225012a0dfa431c8631285018e1ae8062920f4dc4123823f15a9218e4b2823d12b10dfe29f855f28da53c40558293044a24dc4a982a3129e043c1bf890710c601b48c3437f92960f9c1bf495385260ef49f194d112971be403683e72542059495f4937852624dc151894b12c5253e36c86d1239d252e4b283e528fd)) (q (ReplayFast.packedGroup 6 0xd0c0af83ed07ae22549c8915b070a005455083cca72335ac1b48d8c912b4cfc1c284070fae4cfc20083ed241a0f5c1e8840706ba0d6c3eb846f267e102c1a1815f07da13646b5836f181226748b6816d01464e440e99349112a00ec015539189b2157c99093e2933b1b442da924903a6199a203d33f02be0e144ce84070a864e349c44407a67e0e144ce83ed07ae150c203499d89ba13641eb899c880f0d94007805b22b6101c8b653899ad60dbc60447d789ba13643eb8b4ea3db05cc0bd93e509451f5e99f815f07ae23fc8f686df0db20f1c3eb8478a3db0f5c99f91ed02f646128f6c3d702be23fc99f84790dae2ee48c2c38522d92ee60ba83c9094523fe23b847502f61b7c1e948fb853246123c5c3870a31057e26d84d902be2d5a3bdc3cd079e1b7c0bd847c82bf4e6c8f683ed09ba13640af877b06861e2c47d8bc511fe4e8247dd39b23da0f5c47d84c716d123ee3bd8bb908324e223c5c4dd09b20f5c8b683cd02ea11945708bc48ef7057c9cd91ed07da13641eb877b14260cfc3c5916d272205d447f867509451e2e8f683d72736057c24e84d90f160fa426389ac8f1747b49cd85b502be0f5c24e84d9098e2f523bdc3d7093a137426c84c71789057e26e84d9169e47b49f583d707da4e6c26c8a13067e057c458939082bf0fb45dc939b07ae47b49db84a527d64a7c509833f08d61b643bd815f07d24fd20afc5b50db2057c26c88fb170e299c550878b14414fd636c815f09b2213c4918977154224443c5c5f901aa1e2a9f5c3d707da47b49cd84d906864f042328409079a16d455093e7909e0fa447d53c189ba13645a7499d879a16d44ce83e917814ede26e84d9093a2da42328b4e96d30f341e786d916d1127624d849d0db24a1a9cdc4df09b22cfa94fc129253d2ee626d84d916ae137c26c8b3f07ae0fb48f6939b09b22ee48b683cd02ea0cfc2329391093a4e9626088ec977347b49cd86d91772100443b4bb98b6a13645dc83e913294e862048aa0a737137426c8bb309ba13641eb91ed09be2e8c1f6840722da0f340538cb6880f137426c88f309be2e8c26d8bbd11ea1b64550840710ed1e2e129878aa7230f348b6846506b605d433c84a29427284c1e646798cf219f428c53718b6a45b29adc525083a1a4450b533f89b613645ab533da492157c2a183d2a3db13648f684db16ad47b626f84d9070a2cfa008c01123d94c662a0863b0a314c3e01f92cea5ff011421e915aa4c7109c6f547b9807a4b3a25ec7b90fc612f2906c04322b5159e3e788188707137c26d80790ace0e0a1f6c52d07d936066f2930f0fe535061af9419181211946014c5187924e725f0c20b22d121be0a8886e87db0fb46304bdd82a64a023f9c4db09b24d6a3e2c4db09ba17741fb43ed8a522f746bb8c7917c235441b68d6b17e61fcc3a587530e9e1eac3e291ab1bca355c10383ed07d2161c3468c5087db137c26c85cb07d91fce2948d7718f22f6c28385050a06135c01d82070fe630dc6c08d711a82359421a80c324c648840a3813f08d201f45924d4189b613742ee841d1a824fac1fb4d8182a647e26a0c4db09b21a3420e84ba97c32f745f08d650a5235dc63c851b0f862fcc01893a10bba136c26e87ab0f8e37941fb8d57083a31461cf8d7097c314a45ee8d7718f22f846b54bf980fe00aa5f0c5030a3613fc26d84d91992119461b8365006a006c9108419085e06d46b887530d1a1f9425d4bdd8a0e1414281851b09fe135c1b78369267a2f846048d8d17ba3254a19805700724bfc6ea847117f20d248ce8419084e31449068deb007a030c24a802b014606140a5926297f3015c28385050f421ea43d587551bca1c746d48d4107922fe4628803d01860e240154bf997ba141c28284d70fe607dc01d80810fce4c625f0c50309fe136c26c8d8117ce2fe401c92ff180633242328be106ca10b48ce801b0f4a48843f1842f26b6303a97fc4db09ba4bfa6c0c4db09ba1f0c63f80391b02361c97fc4210bba4bfc4154d818072136c26c933f10561e843d287ab0fc637946c0839f1b264d6e34684baa67f109c2168d93087230f299ec5290a3613fc26d84dd1b2e328460a8def271a00e42328ddf084217741a492ffa42e0fda8b2c07b1beb02048b64de589be136c6cec56306f5318697f8c6122ca35f401b836f06d2306c6fa8d9d0a864e342328de508464cac3d687a50692149c6535165a5fe31846fa852d00860ec470184df09b6456c1cd8419086236dc6f2856306f64594995c4db09ba02e41fc530f8f561f7a980c0c300554bfe97f930f2602306a987c03d06d24b3c6ce530186de4bfe6be937b1be909662f2825898e7134c63952f18e0e0caa95fc41b0bc10e062b18380a54f149c0d952a38dfa13b250ec19b14394a5e30686131541166618a86390dd516462c885988a9f01842a75151a2a207322a7c54f06c54a0e31f847aa4fb0b0497852278b6e4574913822ca4f317c4133526f8a4a4d6a933c8c1115217fe2ff810ea4ab0d445d445ef8be617bc375523d8c761bac2f9847ca46b10747cb522b88423f02913c0a103e547d690f8543273a01848ae424ba952092a8ecc5e90bce1baa8e7c67927cd349e06f80e124ad34966938d25030946ee294855e8c6b18d43198518a363422484a842120c9118e079846288e311c402f8364a35f) (ReplayFast.packedGroup 6 0x2f7c189831717724c1c66f85e3191e34fa2f1c3130622084c9b94493868a132a161c313062a178c6f982c326de3402161cc9305861d843a58bbd19be147c01c820103650b0e6498bbd19be147c1a28039040204c40d987510f26124c096815102a634fc6f482af0585124e5de8cdf0402147c01c81b30e9e46ac1a281310bc637cc5ec82010d062ecc69f82af0d2616ac8f28de91ba6369c249843e977b2ef401c8c92977b207469f831706264ea46d3856326ea324c0fb93d71bd22ff42e583a91b7d2ee61a2813097670c4c18882fe8bc7178c20c842d189e109c6f484211ba62db606193628bc7178c66f937503ee17846494b698a2210522f1c5e319252bbe17a832e95ab138c96c4a5d88023a8a1a6c19d0699284e8b880e8940300f49804745861a03c43a249d38e160caa4cbc67723fd23e617a92f0902328dc52e4259817609623b1c5550ab61462183c50f0a0e157a159c8f9102109e6832908908463b92119d0e32262108489241dd8ec6433a0edc5090a02157a03bc1ab046501d65ef8a1317e201242658cf313a635d45008cd30aca30644cb81f717b60c4c1838317062231dc09882150a42001c018815103ba06cc18e82ff00ee01d43a5853b0a6e1a0c3b087570b06076c0de85c9056609e43658a3515aa06343a24a1383a628042658cf318322f7c18a83171a2609c45684a0b877e50ca500c99718ee207469881f713a635d429081b10e9e46ac18b8313275235542b18d5c932f4dd44e98d7519a630640fe899693a70c5c4e98a0118ca334c60c81fb14dd28065008211183128064e98a010422334a500c313062e132c67982af15a5274e698821311fe34c24cbc31714dd23fe189831126e604c20eeccd317be30640ee48f98632274a47bc193032e24423ebc65b09011dee64e87d70ef635cc27283a7131a371a479c4e309ca049a3ebc77b1ae60ec43bd8d73074e1b9436985d88ef7149c01c877b09ca1f5c1cb83f10baa36bc2e28dfb0ac623b62c288090eaa06ca3ebc4e51b8e0da41b78d95286630423bdc77b03f233923bdc6e50306138c272877b260e08c41d883ab24b235cc6e383691b291e2e292934f142d1dee1038dfa8ec7443c21091088c7702e421284f38bba0ff2278c4f11dae108476a44f1885a108c82741dd8c7613cc278876303b918ee0d9831d0e9613dc3b081dc863b0c740d944d7896e063c970449d80da0422237c16b06610f2e31b847486b7185c3078518824f150c1af4123824e048a0afc15f27350d3617992d282bf18ec1eb834d267e0d6c0af92b30d4e1304311438d871a0a6c14b8a00871b282c14c8b6c86b74cfc0af85eb069a1b4436683d7070a0f345dc916c869b057c1eb88f3069a140c2f485eb0bce0d6c3bd933f23da2ee423c916d0b6a2e2a1adc4db09b20e145ab434d8796057c24e834d088613645a3434d8c760f5c479835b071a12741e584d709b24e941a6438d86860d0419f8a12869b2a841a687d70cf214641c6916d030211bc375435b893a23cc1e5815f09b6135c26c83d711f22ed447b8437088623fc1ad863b154214643c586d70dc618dc885858f23011e2e23c817b02fa45b42ba86ea893b4cfc47983cb02be13641eb8385093a2da41a185eb08020d6c4768997256a19f433c878b0a5e0ed24cbc15f0b7214ac57748f3932e0f2c26c84dd176623cc47a84db177a057c1eb8c61239e0e1424e843b076a14bc5509287173d318626d84d909ba2ef41c284db09b213745de83d70a862da25cfc6790a320e342504ae1a67200d405b9204932f137426c83cb1766136c2608bbc912b04a434082c887970f2c9e043ed8a864e321e5c3cb07da136c26c89a317960fa42ae8bc887db0f2c1f6841902be14ac0c084d702be136c26c89a307d22f242da91d90c8e49c430d446f8dae11bc5dc43cb87960fb40ba8ae10302135c0af91d90832101c1e583d7070a0f341ad833f07da060426b815f23b2029c20c86370dd619f43c5865b130e4e2242bc33105fd0f2e1f6817b02be1b7c1e5847b0cb61b7c1f6817b079611f454e847a87db4cfc1eb918507da4cfc42b846502be0f5c44a83c7093a131c74e489587da196c0af485787ae265a3c5c53322b6005428c44078a56186a1f6c15f09be136c26e83d707da101c36f85b90b821e2c2ed85ed0bd623fc23c83c702e636a46ea8d0301760ffc3e587b707060df4670807326ee4c0a3c5c6df10ae057c44a852b1541101e1f6815f09ae0f5c8b683d3080e0d6c44a852b06821e2a44ac4db09b223da1f6c3d707da4612203d1d90bd6179c0be847887db18ec0af83d7080e17ac36f88570b7216f41f685188c7714ac0af44078dbe23fc23c83c723d90fb62da84d927cd0d36285850f06b61f5a091c1230055057e99f815f07da137c26e84d9080e2e8c47088e3112a4e4431d8b9f069a1304200863f0cf2102428c838b09352e7e6c6836d181118ee0af84d909be101c44a939109ba2e8c99f83ed26164832204c4090c75225626c84df080e13745d1815f0a8622545cf863b8c7621625cfc4d909be101c47188e109ba2e8c99f815f07da31841b186790a32003c44a8b9f10ef0e2c43b4b9f89b2137c5cf915b1baa10846b5489586c6003c99f815f07da0fcc200915b1a820dbc6b547d795420f341e9838d02f64a0c28c44078fae4cfc20384090802))) (q (q (ReplayFast.packedGroup 6 0xd343ab874b254e081c1d584f883bb0a7c19981dd03a90cce19f834121fe0cf4a3385270e3e4d0c282850d0abe4e8c2e284f9040e158c5fb92a683bb0cf419f94670686442438f865d221e17740ee429f839e0cf419f94670a4e1c7c12d934306820ccc1b590ff20e2226c3ee81b5038a4ff43a8888f0f0e0a7a199c33f1cf6394419e833f28ce149c38f825b268614142868343113606d437481c50ea222ac447878706a2229c14f83ef0abd0a7e323855d053e08f445c425b867e0cf400f850d04de519c289825b039a073c01283331ca1096e19f833d0a2a09bc014826928ce144c72285270e3e096a289c343067e0dac884851504de00a413490430bca00cc289886103bb149c19f834121fe0cf49a183430fba06d49fe87510c8e197440581dc8a270cfc1b5826f003e14340e681cf004a41c4199c29510b907760ee8607221d096e1a18e91017617941a08e81067e39ec0d08513066638cc0da804f0e961c343ab877300f2224412d8e3d042e0ab49d64861867e21841b5904320e209c47f248619c8a39441388e328fbb17142ea910d0e87081c4de471f806600e471444c78dae1b34333434d8a7a24da197d25321ee3cd4211913c823f0fbc19f834111a90096451811f004a0cbc1a6887d108622e40ce84a523fa4c84460810f0c5a131c1228880898f1bc46f688a70b5a137c5a9889f11664d143f491f6869b21f43858513033a0d3444b8e9d26910cbe19788a28163067499040259146047c0588025065f203c44d402590ba00945a988431bda230444f80f1061a062c08982d7114e137c04e87450e3e1fd439c891911521304459932d115d00960968025002e025a058c12d004a005c04b88a30e0e0bd447c832f02da22f4451870705ea0cbc0b588f905262d4c08f8843031612946f685150a0a144c286833f0686131c266874309b2239c433809d016221b443a89f110c21f7433786fd0b5a47dc1858868816302c447588f1119e231c08a86fd061645fa058c0d501611d0e0c588e311a221c447784df013a0c2c08988850e8622ea442c33f068603c407988c90dd223d2434c8690fd211f431387fa90cf0cfc1a188cd11c6237c43388db0fba035446e94d30dd2231208fc843114622348fe811f110a067499093fc910b144c385834d1d45047e08f819d06521454282833d0686221430e8df2910b067498e4883833a0bdc911411f812a06748fe932124ce145428291fd033a4c8430d811f110a4d2419481511105221628a850523fa0674990861b023e00a4289801701d2220c3858ea291070cf41a1888322823b5444484ad11093b5612288b89107220c12288f09d47225c74ec1cf244d22364518025002e025c446887c91fb0fc41da488d96a622cc44f8ded11fa37ec74e84ab118222344574e9d82261364407818b1bda3a741678ea309da1fd444d88a710ba02743a24ea38dda1be419582a9021d3a76089818b24ee4f6c39d87eb09da1be4087855d117123f619e834107ae0ed42cf88e711fa0f8c47148e787c20fac4734e8f8d9a0cba446c341068622326fdd2c7258137ce0a8845a9bdb17046f646c586a21b1494c4ded867e0d0405483d49bd305cc0b5815891d344e48798421228923562da83cc823f047c96e48c7867e0d0c07880f3118d1afe05486be918f231c37488e88f0733348d480c901d909f60ca88d50f0609f26eac2dd26bd374e9b6935e9b8f13ec2c24dbf87de153a6d7c4cd08b5125e37584970829369e8c19432882b17bc20a4d95a1c644c42168f209aeb3c9c211912a9ae7152c31b938c858315dc16081f49abb15a42b586ea9aab01f4a6e4c7798ee0cba6a0c5a30b2a146269fd2150a3215bc1174d31a94627e2689c6cd0bf1340e1ce845c9a0314049d94325a4fa0c943754a3b924a08ec51d4cf3898e03b2672cb1513f20a545994c9381f2324a670c63729f9337e30686130a31334e179921897332e64747948d28592fe60d58057067e00ec5fc4c9d841246ca649c63708f1323e118915d02b649d2608c56f18212ee62888bb898ef05b41184c618bbe096a627c089002101a62db8068983301fc10a459d8b3a0852608d15303de020c1184bf1831e12ac2764aa98ade08449f0437387ca2aa43f687b107ca0dca5edc19929692ef632194ae977307948bd4bb3877e153a2abc5570c692db628585030abd20761df83628273044c16b81388e7f12c439f45e38b6a0d741e944938a02144431142c383a642020efd20b0c3903ae5d98ded192603ac69f881d19be0b0c03a8bdf074e36fc0b7c2010a4208642e5949281d70b0c03a816f02ee0b3c0758c4f2706077c099849283bf2db416786dd06261b541888a3f1482178c16886bb0b4a077a5b6c2c300ea0ebc0758c4f059e0c4c0b78177062237a40ac813326bd03ae64982c300ea124c161807501d6114429986dd02ee12945dc8b6d0d260ec46f64bb9858601d416786dd0daa0ec435d4b6d894a188c5a68b630bd6129c24f8b5c81d70c4c1618075008a0b3c36e86d5062237cc5dc8dd3018610f40758b6d1bd21ae43488b27166e0b4404a8a9496db0b0c03a8bb91ba610f45b64bb99be60c4c36e86d506222ee42f18de89773149416784a50d224d6c35c8b3710362c9c3aa82d103612ece16183b100e9178e16183af00e9124e1d78de88587124c68082c31bda) (ReplayFast.packedGroup 6 0xaa499c2972a0924660478089114d00261e8854e8003000400480d8920302e41fe48f79d3243d41b7912e91eb1f3c40348f19f3238a40198fc9138a3eb2477d333073e4a7a476c519106e157a475c045018610f407448e78a8a06a42958659231647642bb8518802f005c69f48e5802e337a471c0171a81238600b92de8aaf005c2ab48df802e2ee246ec01714011d8e00b876286b7005c1ad48db802e2e7a33cc0170cf1236600b93188247005c09148d7802e349a08dc0170235234e00b8b948aa3005c2a84635802e18d2468c0172551233e00b92968b23005c2c848cd802e2932465c0171541232600b93f8918f005c99b48c5802e48b2461c0172669230600b91cc917b005c90a48bb802e236245cc017164922ce00b92429163005c8bd4833802e20ca331c0170cc522be00b91e0915b005c8d248ab802e476a454c01722a9229e00b91568057005c0154519802e1462451c017231615dc1ad489f8d1a161a44ed1b70b0e437c34690da913700d4340c5df24dd14560bb85148c2f063c34045038a06185a11ec319047910262858408898719d426145178a562e2a187c07f061d098628b826085a318cc16840078402001a44bc039254d223e23f8ce08d871c0436145e3814e178a38ac70b0e29066e0cd88f6911b1c045bc46e980fe1ba20afc15f188d222e0af8d5e9113057c5ff488782be3712441c15f196922060af8cd890f7057c645487982be3722427c15f1b41211e0af8dba907b057c6e7479782be36123c0c15f1b811cfe00b821700ee495a372c18f24951a063798b168c2f142c900450583122462187d37724b9098631e826085a3142c49940078a42001a11ac20d2921008e0d582d100ee1e0434081d91e9a008c18782070c2d008e011830f23fa06ac372823500ee20f411f888685a31cfc3c0884f05a2141443f4781835a06ac187923311391cfe03b8841047e22d2372c2150b4a0c3a011c0230d0321fc441830e8c2f166c803402383ee008a187c30f0dca08d603b8235046e211a187c87f109e0c3c45f80950dea0a4c0d582150afa1e0443d818d294e1cfc3cb8817115a1a0444e866d0c2e22c23c0c2dd10f50c3e0d4887903a9087e31680f1061e136c08b816728f61e0410f827e909f2284372c6e5109e2102372c8b50a0a1b92439c2a904b5214616b92ba909f08fc03b40238046005404b450583561412372c023002a4b5404b450784560f7e368816d066101de44588b10a0e0f7c03b83e110962142283c8411116213c9a086df25e606ac0d4822b02da1b6437286d123720c5c283887311864c848854873911622c442788a1268206ac0d4822b02da1b448dc833126420a4c45a947d10b5213e458888b109e091c15683190356212c43982cf05aa2224440890090e74d0436f92f3119650fc14a8872909f222c12381ad035206ac9a091b904561b6456b88d280ef01dc0d481ab23722392425c1a9035646e21efc88b00ee212c1ef884e9097222c03b83eb07c623821efc3df1095222644388d705a2234a03bc0a90b8201da442d4311f191cfe0d582150afa1cfa2cec2f503561672441c1ab1103169410a446f85160a24367846e858f0b140b48e8f058d1a06094868090f3005400e807090bb11945ad484585920b142bb930288c721e49d7846290874bb48cf805300a246423c2c4af097212d45e6469985ae2cda340c1ad03561a041664617896e1a62012c0170c1e185c99a40178f0a009400b8843047e223a3c2c017048e210a3a6c2a911f1005e00b88b88e830dac5f746e9841a49f200bc55d002d14364e68e548a0b167c10a44eb87aa0fc2268c9fb25310776221848280531e143a6401f8c720a3a00bc029003e005c24481dc86871e848ce433f8c5a0cfa1a0c62d052e192a19fc29909d50cf637b88fa821b03c414c87410219047e37982db248a481c9774029821e22cc28680290682217408f83d728ee1fb4410833f06861ba437c833d0a0a03c414c84d101a218b432585fb1b5d14160368844823f22cc19f834300521ba49fe834110ba0f5c94e811f108a0f5c37c939711890d069fe83410a1913460ca9446805300a445541dd80e20772014c4d1002e00a4071845f090e0cf41a192370a0a1152268c50d10ba220426883d71166210c1f583411171134628684d1116603cc19e83430df206544a294470bf64a52440c2931106527a1a0c33d0682166c26683b48a1b2304087850d067e0d0c42e88810532284444d488190ba043c45984870dde0cfc1a186e9113603c4950884290fb0b5c92846958d2a1faa43ac70715dd21c63ca9288909b18e4333451582f21baa282c5150a0a213430e486d88321882434c26f04b1219e29393c690c318e414547dd8eae0d3238fca2310090ffe26e84db07fd14360ee801f002e01c211ecdd51ba5077611e81dd067a143419f9343274643d438f82071f311c7e19e834103ba436411e833f0a1a4d0c9d190f50ac614142af85c51ce63e64289c031053d0cce2b18207053f1484476423d867a07747cc855d053e4194154865d114643dc29288b9048608f4199429f867a0774014801705260a7c85291c5067a07747398f05020e2172199c33f067a077473990cf0096073ca338fdf006214f418e429f859e0c6c451825b8e120caa0eec25b067e0cf49a194670e3e0a7c0ee836b1c66)) (q (ReplayFast.packedGroup 6 0x1dd48b081c2977730e401a8c7a97732ee401b803317c52ee661c802f17e92ebe1008bd8974b05e45d0c65b1af52de64798c8111e6354c111c22305f1060e138825882f311740bf817117421b4c19886e116f20a3c2ae818302fe05c40bc92131a492e8627283f109ca26346e14b9d812a24f25bcc1b903a22de45ce8cc0973f081c2894b9d874e2e2e605836b1ad92de60dc8aa1198111760e7845c96af30743468c168e330e3c6ac445d88ba1c6464b445d88ba24a417c841904f635b222ec45d05f2111c4798d8f03a6302c1b683a71b851d1e2468da28e334e1422ec45d0e8e0be420c84e507e226346e88d61191a148c9e2445d8e8e1c641a7845d0baa24a40e993429543302c1b68dc28e8f0ec422e471991e624a46c7445d89c6139438c845d024e367a22ec71908ba0be43a38aa111e630fc2248d8e964b0e0456bc00b09e52a8627184e5024e354a3a3c71909c613943a3868d024e36623a3c7470a4a0be420c901b0f4a202c1a28719094a299c550892908a52a8627184e51906049c67c4a678a4a347238cc74708ba295c56b8a6712520cdc17c84a51542176c38c853d198e32cc01c88408e3314940d082f908321c6480d8d790c12204c3fb85630aca356466b8cd48e33149438c4a6788ba1d1c52b833703420be420c84a5199638146bf853d13b6406c3d089291542176c533492989c624a256bc4e3125211743a38a57066e068417c8419094a2a842ed8df113b61a346658d7f0a7a406c3d08a678fee158c2b28cee94af0be452b8c5d089237c252bc2f90da61b6c25286b509c613842728a57089210c4631868d14ce49545df4a67989a123452cc39b1885295e36986db094a1ad46fb84e109ca1a346298ce714ae49541cd8ad694af138c27084e5177e2f145d28ad707b20e446e1475b86a22eba3a3c45d05f210646548c691946308c28e875b034624843a38c8714b20ce43fb88130c02191c2718487192d1d1e6548ca30d1a1d6c28e8cd718da1d1c63e8c808e8f24840d183370a7a07f48d0445d88ba32a46348ca30a3a068c49084af14ae321c63e8c81066e14f43a387a7233a0e6c63d4a57995212bc0d18ca314b2295a257c5dd0bbe12bc6484a5989c6139429a853d06be320252bc339124232a428e87f710264162490c5630aca321c66b8c6c88bb117429085251c09117622e8e051242081c17c84190bc235fc2188df69243034417c84a509c6248222ec0d105f21294271845d07e62486494845688bb034417c84a509c6248422e89298cca121a490c2f9006a06d43a8874f101646ac490868d1bc210c46f8492185f2106430484fb0bbe248410385889243138c2708d09187637823ebc20b03621d443a7880b2356182427d91688eb7176c2ee8c55192112be6418c70882324a449084a912450f6e8ce80370eb509ee13d886685f32d5c1ed84e305f2107c20887d70a664d5462944119ade0be61ed8c4b05f210446b3842901ce3132208c3db189614cc2089355189910461ed8c4b277a4e1a1edc6d30db6129420883db0d69104617c8411164a338a208c4e10f0a104425384ad14d51046270878514ca12cc53043db85f213845ab841107b6295c2578a590f0a12d42cd8bc894b313841ec8a60895f129c25684af14d6166c5334a5794b212bc27084e514ae12d45d343db96ae104427084e516f212bc25a83db174d2de65ab841105f20f6c52cc4e109ca29642538a5688232e745bc8c41171610ac2084b8b98c637442148b8a973b107420d8dd117170e946bf4b799bce36f421383a51acd2d5e17c84e1168e2d142558a4285f313845bc82f909660fd62568b5685f30be41fa8b8b173a2d8c17b8b30973b09044b14b9586a22d3a5c5cb7909c2129c4b082f90482129c1fa84e116ba0bdc5974b79964a0be41fa8b7916560bdc5a64b7984822572592cb4709c22c5e2548b44882310446294aef8a462b0e92f901a8823318c20e8427189a104461c42f995de0fd456182f9151d2b0e5618b17095a2bbc5b14b17964a2bbe56183f509c212cc2538b5d05f22a32561c4e1168a2b0c5a683f505f22a22561c4a9168d2ade25984a715850fd655b83f515de12cc25384e116b92bbe55b83f515de12a45a64aef89c22d121facab715de0fd459284ad168d2bbe5778ab7094a05c40bc81591882025469e8dbd164a0e5c1d5922f0d262b241058c9095df2adc5778b25162e2d1a592c4e116ad2c5e27284ad07bb2ebc1ee89ac87eb138c2708bc5179a0fd45dd4aef89ca2bbc25384a917420f844cd4aef89c213944c983e11739264e4c984b3134d2ade252817102f2056462080950db61b4c27286bb07560e842cd83b1131a138469c8da31ac236f4646848d0836081455b4ad79b5612346eb4aa188ba315422948bf803a2d8a45ac5dd0bbe359c6418cf48b23156445985d90aa61642450c6312949165e2c785970a3122662c985a10c690b0e1618e8890ff0c4438585ee90b702e4211833a9083148c213868d0e3220aa2cec52b0cba4efa00eca4909622d5a00ac841002a01dc11f8237047621fc45a88a10b3a22fa00ac077108208ec11f88b5114200740d480150aba01c40ea810f10b60a8c37788fb1131293633a948a944718dc3334a0197b2458c9c549fb8de613ba311c52b0c45273629485a6937b017c9f94945810e15e40f84937814e) (q (ReplayFast.packedGroup 6 0x1342f846d3809a230234bc04d2619198e02688b88caf013459a4567809a477a272c04d2321138e026883689c3013432b44bf809a198a257c04d23151176026919a889b01348e44379809a45da1abc04d22e90d56026917086a301343754185809a061217cc6ef0d2d088e31a866682ff013409f917482f301344de836280e7172c5cf404d84460134039817f02f21dec27184e528660da43a38d8e844701cc111804d02fe1394a198369187d088e039804d02fe138c27084e506d230cc6c789291742346c6cf8523085a46740e187a519f2202c61d8d890bba3432026c2f90446138c03981790ef611746248ba1006e3744291842d06a210bc6de85dd009a121a1a8cc9904450be63ad822388ba370a0eec2dd143901ce0bc877b075e01ca0b8d1bf236d01ce6b681790ef6138c2418445187210bc6b380b90832121c323817f1a0a354c25f81dd1afe22d427084e5125205c463d835506a20d5c0d08525006a2cf430388130fee1c342b0807306f21c620b8c17f1a0a354c2b384e509c62cec1ec817f00ca1b4c0b883750f661fbc3618331165907760ee84e30446120c6b641dd82f21dec17c817f83ba05fc60581790ef6138c257817f183a1dd40bc877b09c62fd42268db5088a301437084810bba191c577444d82fe2fd43ba8c1d0a4a05e43bd84e317c6120c2438741085e191c60285dd158505fe3ba81790ef6138c01881dd089a1f3420c8441085e121c32388f302fe14949ac88b50bba0dac6c447cd993211320eec1790ef6138c0ee844c8eeb325c5f481790ef61dd42208c988eeb31ec479836b19011d6e0bc91d30ef51d1e22284828e8305e43bd842d084630749018c0488bb05e41d4877a889b1134479845d1542363a026c647009a181a370cc1d180a10845fa46db8b1e1762226c8f30899159e27184e5172a2cfa25fc335066e354a257c441090511760bc83a30ef505562278154889b2e2c6c742f9889a4d4a111c1790ef6110c2268d6c834f003c961417f983a35fc1b58d9e82f3069c1d8817f02f20be40d3844908ba088c25784bf182d12be257817905f2069c22482230db6159c3a086e114b11d060d3817f07362fea370c45d020e0e6c68f46db844605fc0bc82f9034e1124223845d16ae12fc3468d2f020e318a25fcc5d020e34aa111c17905f2069c22386d30db6129435a84af0862138427283a7073612fc111868d245e26246e544bf834e13841cd83a7095e139450a8a25143e0f643a344af82f20be40d3844908ba05fc218844711e6129436d86d309c613946c48c4d1a46301408384af0e821ad450a8351143112be0bc82f9034e10c42238de70d1a0ec46f0417f82f20be40d3843102fe32440bf84af097e159c3ba417f85f205e40d384310892111c479841902fe367c61f8d89006a12bc3c5417f83a21f343a0817f095e1d6c25f417f806a1174370817f051e05e417c81a70862111c20c8d231bce32ec6f085250d1a06d43eb874b0ea61d443a78d3d0eae1cb440591ab069a18243058a67175e176c14c8cff19ba4d1c15d80b504d91f3617c8179034e111c3a08a568eb7159c0bc82f9034e111c36986db094a15f435a875b073636e23adc0b905f2106427285dd16e2416440987c709e60cec255875a8acf05e417c81a7088e1b4c36d84a50afa1ad422488f309c61384272848d17522efc1a88d9f187e1774a07856720b11dd60d3839b190d12fe25f87418762069a25fc4af02f20be40d38449088e10647028c5d0bba328c2928a1710261f1c1cd940f1b6512be0d384af04461a341d88ca2895f05e417c81a708920ec41cd82230bba1a3462e8db3006a1f34a074223834e0e6c1d3817905f2111c27084e51ba236e42468988834f05e422e82f90832138c0d3844b086a088c6b38d7f0bba12bc01e84870c8e31ec292860710261dcc3a091d7097e1a440a88d34897f069c0bc84af007a117411182f9086a359c2258d7f18f6177427184870c8e1064292860710261dcc3a091d7025a20548d588190fca12fc2468d5919ae33545d783a11af11d0668b8cf503a2377412c44af84462fd40bc82f9034e112c6bf84351ace177420c84e318f600c42928c34803b007425b84a9148d088e3a081d10446069c3ba84af0a4605e427184870c8e2de417c841918d2181c29e81a3095e148c19b88130fee24846518369274d1dd60bc82f9089632a23a0c22316f20dac5f443db8f420a643ee41a796f2117417c84a5174a116c64181a707b61dd401b87411a5e33c42ef884106d234ac1d58d208e831dd401b8c8303a20be420c8b0d1a22332c13887410692149c6544b0d99060be420c852303864f1463841c3a33a1e843b980b703851dd622e8c8303a20be420c8c3118c630bc614852304e21d0480d8c228e831f743d043db834e0be42528ba508b62de45dc83db06d62f8a1edc45d0e82320c1ed80b706d62faa1edc3db0eea0be420c87290f4203648ce810718390f6e17c841917d6344408383da8eeb1dcc17c84190eea070e2ef81c328291dd61b58c1c8387148c8ce83db0f4a0a649da41a788ba0be42528ba508b6320c5bc8337083213842728d17187235fc67a81a7016e177c5dd81c317ea012c0838b0d01b20ab4394872d0e1a206403990591af2453c6ac8079155233520e1c0b708ba345c5bc81d1196614f4027827127a2) (ReplayFast.packedGroup 6 0xb823fccb350ff200d429081b30e961d5c59d8fef220e2ddc8144b3b806a14840d9874f23562cec81293d920392cee2908baf0d1a445c4858fea8ff33ee47d58fb51eaa3ef424687f8966b3fb489b91191f76242c8134a0586664d2c2238431002a023414981d10a5a00fc5028b350dbe1b644688987117a17e400d8264966b08c40288986940b0744046934b010e0344223833305260e9c00a83b10a5a00fc0fa94f50a1214442bb8a0504d6099c07b828f13c21b3c2c84a05802a07dc14984190e3600ac0298a0505122cb2502c647140a162a596c55f1046484a38dc01b130d011e0d0871b008e01c2592c47f1427031408049e191e6014c03849498bda1d8c4a448f3803e0a3c2a0855e90871a344f044f392d223cc59b433383a60e6c199447d88fe11f436786d70dbe1b8c2ec871886670ebc199808709e6210c1d38f729087210c1d88aa10e9e46ac50983a72109284e2928563040e162434683a72105210e1d3907489e70ebc19981d1010e4d2ca1984f310863dc483c8aa10e9e46ac50983b120f5284e34685cb040e161a421c3b110863cf43a18fd690870ec40d1853d10861d2c5098aa18a4a5042421c53d034610643e38a13108610c43a1909290871d0c8468843212d284e20c8f7b1ef23ddc27e84311ee9210e2ee8d9a89e741b41d884f286670e6c19943b98356333c2bc923126660d6c8be93a90abe05d48ae4333807e0ccc1be8d8b074e42021bec3a7210d0cce1d7803f066641f46c590768667021ca19934b068a0ec427983b906660df422384311efa426c84785cb040e1484596437d86fa304c84a433390860ccc84b44f39ede41cc199c0350b960cca1bec3b92112424c68385cb0f563ddc1038521100246da043c03f2696074c043837d09e63bac6c58ee489e71124228909486fb021c0e9934b06fa13cc4d8c39b1dbd13ce224839b20ed0df604381d326960df475284491eed0df604381d326960df42798449089e4242279c3af1dcd0df604381d326960df41c08ee5087a42221c0d37b08623b8a1bec1a1010e07440e9934b083250cc1be937b1d763b7429e83b109fa3ba21bec08703a2074c9a5841928660ec40d090711faa26c48494087a69650cc1be8449089e10f45098087076213cc3a1914322764434246837707ae0ee459e849b0d9a1b642ec898c80071eac3aa8381000606ca279d34b06fa13cc2288449074e44c2279c3b114264d2c1be843d089e112420c83a709e5021e9a5837d089250cc5508087073643fa550ca1315424d2c1be843d089e112420c8b2507220e64279d12f224a44b434684f2964b0e9c88a408794262a849a5837d087a113c22481d1010e0e6c1d8911e810f172c103883717fa1d2c3a785610aca1d5c8d5889f1fe244748158891010e333c10b933303e92a869a5837d08a211241cd912094274d2c1be844914260e6c7d64a13a6960df421e8451089e11240e8841928663f2c7e38fa307623efc7e48f45034626c629e84fc86fb0e9c9a589b108622a841cd837d1d623c5c1d887431e590df6a19934b083207444d8844708820e6c1be8eb51d563a8475c8ead034614f427e83b11d6d0df6a19934b03a226c4223844115420e6c01f83b103422c941be8f391e6e3b0c78c85cb040e284a1bec41906fa07dc10382051d9a45e462c8efb028a053456bc56700e10df65778b351e763c6c1dc848d03621d2c3d587c715ae0df259ac5cb0e3e3c741dc8b2da36e458c6834b259e221d0c7864b0da37e227a577c5210a4a3cea561c68d0f152a864d881d128663c3c75f853d15420e6c78a4aa1a69610c478f84471e4e068c2208f23083213f41d88f24936326c4790400b8f561f1c1c0800b07f126c61d78f3103a6074452c83b11d6600fc2968ec11e6605bc7658207131a154c03485d90e161c141ee86931dee26c410694d88e87172c3a14a598aba263252bc8a708ed289631b8858943f0d6c1114a1d87ce256a4d8c98d07ae0054038919f00a6263c14782610d9e16c428c498f92264f545b9895a9027263c4ad83e913624c5c50746db91b211f22d8c5b10db513ce292878b142e001440987c7073613cc24691149433177c8d047d38fa6258a50ac5f104d1284e29e87ac940b373467d8c891136311228ac575071d126624c8514937b1a4c2c349299f763ee43498f8487bb0f74452c3e711491fe628e868d1401128633c84a08e3f1474346871f113d1eb62b183390a3a17748de91b689fb14742b18339091a17743fc84fd0f6e1eb45924125824a048401549219cc60dac85748f391e6043c5b183e712420c6c4a589fc9243514c4fe48f3848e15745b348ed91b2194243bc40110ed0be625c82f891cf017402c81849183177442d48b9827e0612435c86b11723cbc2138f029173106c20e8f0a90d721ac79c48b5810a061226bc66d05ae135a419c529106631ba451ca051c5121fe30d887f0bce17a42e885d706a121fe795861a90873de41d78f6c906f14840d8404d809a21fa40cc04d1379205602688e68fef013447647e5809a210a3eec04d11451f3602692788ef701346aa4775809a357224bc04d092d10560268414864b0134192475b809a284a2c5c04d0b151d1e026923c8e8301349f64719809a442a03ec04d00f917be02685ee8e1b01348ec46eb809a45422ccc04d0b311b8602694068be3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x82446482b300aa07dc0fd8f5b260649740e98e2d00fe07b44a28b3510923e7402183af074e45e48b585b11f9a047405787051f924dec6c581591fa205b43488b70909314241b5836f1f4e3eec4248fc883fb0acc02a88c903ee3e340fe8f4d260649740e98e1d00fe07b44a28b3516ae3dfc02183af074e45e42d88f8b1f0a047438280af1f124dec6c581591f1e05b43468b71a2da22944d64b578a120dac1b78f811f0a3e24424c5d710921132464cb35056601542ea9307076240144648b7103f6074c5ab4b7185660ec498388c9166a17548028b7106de38725b8c1d300a92cd659a82b300aa07dc5b981fb04123d6c64f8b7096e70acc02a81f718ea3e340fe8f4d16e3497498185090a0215dc270855e966b01540e982b30a522dc40fd930707623864464836b1ea22cd47ac4b718a5201540e982b31c3a4c1c1d888c906d63e047c48b358a86301a56bc70d0a3128660fd82091eb523267bf81fb1e9d0ace10381f9040a01540fb82b3200e351c92e930300fe1424280857703da13842af81d31cce140428483db217a0e9c2eb90a9089a0dac86190b1109311ac1f7835e87b70dbc86190a926f6010c8ad8efb22f2362c20c8431025a431c8608525298d0ace0fc820500aa4c1c1d883ab200a40040e9836f1c7107be9cc8aa0810b538c4644055943207dc02a81d50a8a4c0c280884503ee286459a805503aa021403f81ed2606387449e81ef1f0a0e9c2eb8f7f089a0dac7c483db1f0107be1b7836d1efe07bc7c0408583ee02142a282071cce4c0c28082b3108b274c19587090abd0ace0fb807f03da4c0c042893d056642f41d385d7215211341b590c321620f6e2358b5a85670dbc1b690a9216207be0218061108902162a28023260a15bc2948019010a07bc28c88490cf60b2202ac1f714322cd456b82b318ea2dc449e9307260601547c6855d0a123cfc2d98b73074e0ea41f78f7f1f1650647c087e51d4e00dc214882b07b61d9a5b9c1f7143201fc01d8b71127a01549818501260e15741598945166a2b5c7c28a050b661d9c4c3895b053228741f38b7296e307dc5bb42b383ee28644a28b35040e2ddc49e9375260e49742ae82b3074e0ea485490c50a4e1f9477d842927890ace10390bd0f860f3485882b306d242a259ec3e71661015601d8055108b4c0c03f8509108a07b250cca19166a3d340fe8f8d07623dfc5b881d5167a38725b8ca19166a3d340fe8f8d03ee2dc45bbd21928e92dc61d88f7f03ee24f42ea8f850f860da47c04a19966a07e410390070762400450c81d51c722cf62a28b3d13a60cac38491ba967b07dc49e85d506de401250cc207166a07e480381f7007628641d8900103ee24f42ea90050f860da48014b35967a07ec1028b3504123d6c2ea8f5507623d3c1b48f510f862d5e1b78e18967b07ec1028b3504123d6c5798329065605b436883ab07423d548b6898c9677008c2a985290ba6195c28c4b35a60e2cd2422c02300560734090825d10892cd659a8ad70636538259ac1f700fe08241028ad724324a0497d8eb71c5a041c484823713bd2b5e56b820503f608247a593071ef52cb6060802a95af3dac0fc82071ff24c1c82e4a1d80a25142479c95d1212035448d47f9999a099c07b88f286671c0c45586b4808f0acc2ae804706660a4c0e8852d007e27848cf8071012e02c400d8015173a23842df832799ca1fe4121895885c319e428a42b38762011c199829303a20c9c17082b3131f274c4c79348856700fc2968293074e0acc8cf8a0485c30e9c1938ad70762011c199829303a214b401f919f140a28741704b0fa25e081c7db4ad7808e0e9c1d8948300fe0c9c199829303a214b401f8a05007e45e456b92d524252b5e03f8293143b1f9c9a492129027043c8f589de8a1f463499c4327874e0c9c29694ef0762011c19981d1007e157c2878509052627844c388130566006ca4188e126050c9e0238333052600fc1938a19a432467c04b4327862214b42af8a190dc20c9c023803f28d62b5a091c123093d28661998293008e1b34198898fa33e1f9a3fcc241048a2cca22bc5530b2d0b864c6829313a606fe50e898e808f011c1eb83b106660a4c0e8852d007e01c400c8a0514b2263403485531659021e33c849a808f0ec40fb833305260744043934b083250cc296803f075e0e9c1cd808d012a0b8450281bf0876115c023820d0ff200d47dc8f431f0a3d8c099827114791fe63fc8a190e521cac3e3875126723ee47b18d631f55286605c80db225a04cc85c47f9a24e44a47da911327ae42da023cfb726721d2c3a98757222a011c8808fe716ee4082023c339006a02e402380792045115e9a583af074e0e6c04a803f0a5a0a4c0468a05037e17b438d8268837f034422b912d03ee1fe41068b35236a06fa502c01511520a3c4f088438d9e1b7c2ec41bf9fea06fc7a18fa11f7a3d4c7b1853d066e14743468a18837f00d459d8fef2052413410c80b704e206fa3fcc6bd225e1fe47c290b3108642fa3fcc1330d26293a170c39b074e0ebc1d881f70666074404394332696111c21887f9041a281435e82ad24fe2c3c01a82e1226e44a489990bd0a4a4d5a587c9291f723eac7da848d16b90b8601a852103661d443a7880b0f2646ac1708b3d224e2c3c85d4b3d8d1a416427d858885c342fc89a831b0266) (ReplayFast.packedGroup 6 0x408c0fc8fb697ff0eac9a14bfb820e0372503c6e900fe281c2c548a3862e2d0c2e086e90b1504a645182070252424a5fbc22903a92fd65d08b35020e244a5f7c3a709f3519c10384f897d71b7c36886668cff3c441b58e14898319ec33f876281db122454e8a5d098203b41804b798a864a0a226c31306a211345bc4be9a20a081ca14447b8dc605f423d4bc58af6236257dcafb0bb1259e5878967040e1ca6886836d1d3104f63948bc5228e3f248288aa1016e04f25e2c2071eca3f2c5e28fc697c7520410388f6979b19ec1664bb38dae2eca5e2c0b70bbe41648b78c6092e325c40674bbf9f320da47d14bbba33e23249b48130919300eca35919f11912ee68ce92171181169e3ba85a6976715ec31e4ba9914e06125abc48716ae122259acb351ffe07e47bd4b35840e522200bc767002e16ca4bcd4bb105d22968d18b5a87b317bc910411f914a0f9c4c483d90952047c4bc4aff85360024167824116692bc6578824129792bee3828304847308e4a2c43c9903206141e4877a95f320641b24a3995f628e457f938f15f12e9624391ee97434ae410394868d5b1a8c3564b97801207dc1824b95972a3e6c2158f9e972b10a42168fce972310a44354b8b90d610b48a04b798cf6146231fcad50c7e14625bbc9f716e70a645894b6f92b2242414a895496af119c22d420996de08245cb4b3b821e27f49898b1892ef268c9488976966b47444c9c993094e12a44cd4ae58966482234bc5f90d2e100c0804adb8bde116a53dd293059a19fc28c412982523a62356c6ad06a10e369c7838c94bf055c8bc4a53857e05141804a19943210a4215906a9433419c2169098941f109c77349d5885a10ac87946419dce4264212908a8c7b190431e851892273b3456d490d8152089c477c3f1131a520a2bac57506a123263f38567130d1ca679982071d65090ea7682430e5122ee4ea9460910b41cc1038f6e9093424c1038f769067085c03b831703d60afc28c818515aa04023dfd2bd04611d7e608822c8e5309144c041f3842e01dc18b81f3114e0afc0c246d396e61b4c72d83691cb11b4e1b6836f2139195e8d1848688bb025c00c918306c50f6e46986ba84130a64506420586520cac0b692d083fb0c9c2ae921280ab015412187be8253041c7994055921a0914507401792b60a6c14c823715c9002602a8129001207f496d8017041208141ed8e1c840b0154094800903fa005c10483a71efe4b6c1b5875f1f01005e02a81fd25b6002400b8129040a38b41edc8c922ba0fc2102c0550252005c00483a703fa3e7496d836b0ebe3e9a0fec1f70012005c42483a70252015418b822703da07f41028f8d1efe00dc0e88e1d06d622147c0885d1766153c7c38f83076e108c41587a10f56341ca174205802e07dc02a83171092089c0f681fd00120e9c09482091f3a00dc0e88e2d06d622147d3885d17662d6c7e18fb1084602e422f81cf1ef6041c06c872907521f1c7e6848d07f1002602a845d0012081496d898d11924572102c1d100131174004820507b6015222ec0170252504a004c009040b005c094805508ba082470e8f8506de0db47bf82051f0111767168fbb06de0db47ce8fa7040b0e6c1024009802e0154094845d041238747c2836f06da3dfc0048f8088bb15147168fbb06de0db47ce91f31f4e3f24021915b0abe056e23f8b5a802f01540fb801716ae0eac02a801702b616dc8dc915d0ade117455441fb92260f644bc415b802e04a402a81f725b60ec459a80a5243e2634a1440178756005a0acc17502da056200bc1d1076204a40ad80171c3a50d47bf40178ba601542db83170a8a008c2cb870d0bde0ecc2cd94050a520ec409481f703f61b4c96a8017012205d40b68059044e00ac32b8a7b023238d2369c0550b6e501409481f72502489422d86d3039e274a0adc5450a520ec40948055062e07dc0ad88330abe162ca40488582523f241048f888817102c26a48498252286444240178b6e008c92380171552047432b46d38da60b6c16c8a5e8da72e4416f8a5283fb04a475b82091d4d07b603f81fd2501056e011815b044a15a40f6455780fe15e490d88ef071d0f6e96d898c840b0f448fa4129840e08140fc8129200e01540fb855725b61b4c854852d074e011c85e83db1ccd1b4e7ec92db0da6399c1b5836f216242f43afd1f507e11b4e18b8217286642c444883690ebe42f43d383a90fca095486284291df5155e18b822703a2399c2ab90a90a5a0e9c1ed90bc8aaf151403f836b2162430c42e846d2182139477d842304f500261cd800883fb01fc272814700ba1b4a094c20500aa07f42b788490b6e2aa4094915d08bb05d459d41298baa174c2948aa90b6e15bc18b80230a8a22ec28c845d0cae18f42ab8169023a04a496983a10b360ecc1e884f3003a073c85d81bf20b52cd60118b348c6b0c5c11485450c692dc61318518909307f42b7820500aa07dc1d8884925b60eac5ab85290b4e07545b88231014a487c4c68b73a15a397c1b590a096e3089432e924c96af008c4648b35991e08c42d08225117a183492648c9814a261a424c1fd0ade015418b802303ee08a429485450b4e18d62af85b18c6a12fa2a4c70718ed0ace352870c83fb08140fc83b1200201545a183ab200a0dbc1b48e392866400a0f6d2750a922394926405583fa)) (q (ReplayFast.packedGroup 6 0x442e78055020a0ec42a9855d062217541d985d30a5200541678331060605a40b683a10b2e12848b6804d0e1a301c22c832f14721da411b8989132a26649c7891e80ab00442ae80090b9e14a400a81f700aa03b40e780170ebe07ac8dc40ed83ee002400880550b9e04141d885d501da2d0c094d1f5268503b60fb80090022173c082805503aa50149b483170762154c2ea85d30a5200542b786e90a322b546038b5b234d01560fb80090022173c08283b10baa1d9c9a1805526d200648b2921e80ab00442ea9307180a157400883b301d62bc42d983b10aa6173c2e98529002a0f9c1d0859b0b2e1c342f78c07065e021c57f897a802f05ec0e782308023005c0ec801101da073c96d866507e22634587401183b203b418b8017001207dc46481d50022281c45188ee8023076400880b102521c240fb800901da0c5c4648054825307dc0ec80ed074e010c1cd917907a22964a41405583aa07640768317002e2f8c27c83f125ce2d6c5a18637102a199a008c0ed03ee00240ec8317119207540e2801700aa00445038327166900460fb800903b203b418b88c90ab6155400a812926d20544a0280110da216ec50f41eb855607ac15d863d052107660fb800901da08940ec81cf046202940bd822d25b6074c149801703b6487c1f8898d040e08d40218be8840f07dc5cc824300aa06545f48b0f28aa14b4021915b0c4e26da0ecc1f701da0c5c00488c908ba005c0768325101e50ac1038b3503aa15140dc8319042e00240ed84870912157c1c682350832146c29682e9005a087c0878a5d06921ea43b8824103b201b44b78367049d090600482cf048209144e141d98df220ec0ec445d802e03b4192880f285621221c6c1f7044a03b400b81db121a4f841174325802e24c20ecc955048a2c52076c239002f005c076800903ee06fe18b88c881db005c18b81f70aba08942ac8553001203b40df8293039e45748dc80a1064a46e438a92db22ba4e7404c800903ee515c1eb870b002a0e9c55683a9072e128431381d7062e07dc112801500120b3c27c848716ae23642fd8c1d03d647f40ec810f0c9a207c3c4824112fa286c9488a088483243c481938f122107660ec819100da02cc39288210c9a043a0ecc10f0c9a209c40f87f10f1251dc4bb41bf83ee15741128017062e03b49a4816d248e0024407870b0dd20d442a9871506062e3c0f683a9037e122420c83a716ae17ec31381d90632085c2e28241071a01b422e820716e6043a103ce1b040e395222ec62703fa043a1c6c10f03fa27da120d485049e22143b787a7043e0dac12a8e1a843f41a41038f6c83fb1be491f9324837f07dc112940508b905163868ada81db157400b83170ab2154c07681cf22ba4b6c8dc817b273a05142438489037e0e9c218847c837f122424380090dd207dc11281bf02ae500c66781fd06a2175c1da41fd890e190c15541bf843e121a0a2c01701da073c96d855322ba4e7427c83a712cd03b6076855d0aa6005c0ea81c5028a071c0df81fd166906fe00484870f3207dc1129405062e00541138091115d03b62ae85530ab2005c0ea81c5028a121c0e381f700120894a029369059e06fc9238bf5166a05d4087895b137603b4120838d041106fea02809700261e64374822715f6175c41982fa828b00243cc81f7044a501422e814508d20e9c1cd83d1109206fc5874469862e002427c8be323ea2d6c2eb80a916860614374847306a111760fb8097008607dc27c8be30bae0762181c19d2691087e17d82ab05762ef200bc1f70aba08940048017020b261c5dd805700a2011c1d383d2802f07dc2ae8225002e1c2c2ec83a706220024181814d02ae05440a291fd05d24d2460e935d05260a8c8f78ba1174a244c2448b5708b60d4423484010cd2061404c8105046e01b44ef4105821e250c484896912aa25844ab81050dde087a181c00903ee2ab400b855d0cae07dc0048015044a1c2c2ec83a9072e11742a983a7062215641818c1d16ae113232bc1f70aba089400b870b0bb2154c0ec8bee88bb1c2c18885590aa6234c35a82eb0e1a4d741e4c57b0a3107668c1845d001e487a09ec5590aa61b5c469844d0601005e09e85d707ae15742ac85530ece005c5d0806d0ece16cc0fb8225002a00241678af1174a1be4a3b94530fda1fa44a388210f123a4c4b583150c8611341a889750cf20764948897e802f175c1eb81f7044a0024374937500fe4d741a893690576189c3b385b315e20654a2a8293002e195c09442639822075209ec55d03ee08942ec87050daa1b3c5cd85590aa600243cc813d290647bc5d28ba109120dbc1b687d302f60c140488263136e40247c8426380f64da40bd81750f32005402d83c9005615ec4b8851904c60bf23e9c015060a0514048808b175104f6004879903ee005403f930326ba251452993690a220ab415d87d302f62e5c0ab861d027a1224243897112f226dc1da497982f20d74232802b0086116a3e9c1f7128a2bc43b385b3044a45b44bc894b12d225643e994cc944f14a42d349c39442270c37c8a2697ab1be43778bd4985353544ef49db8a46149c4ed8fd0984714ac34f8718983b14ac386861c88b3116419789f0982f0ec49a14c1381020f52608c5450dd5302ea1481f91c75301e38685ef08b11aae29491bb1a861aac3508718980b) (ReplayFast.packedGroup 6 0x2fc1624ab39686153c3cc8d8304552a8e39f822e89f3483c97b423d847a13e49af4a858d221e2a4d9c4b7136524de0518936829701641e941438296050c0c248a9a25a44c421390e2852322a41484a75950a29d455148e98bde48a2442c88511d12a8e91a8f9e950b3f3c9158f9a94f74664a004a5f962e2d32442c885084e297a442c88521ed29ae25384b316b9115e367845694c327ac4fe82d513d913ae53584ad14c10e561ca84ea88af1b5c36f845694eb109c20d8fc494cb2d8c52482d71641297e20e90ea94bb292c5b382d7164529660878a8f1502472c4e44a538cf2128a51cc6f928361be43244a1b91561ada40cc819030a05e4051802a9433159401b89c087b71c141ed429794ea0a5c53848b5810622d241bc587237e20da507c01315450b3650782cd1c3d283e1b4836f1c41282603e92808e8303043a04991832e26421edc01507b526de4db85d8940f234c8e1449788ce125a10fc0092971080e59e895881fb080c10f406381fa018a4e1c563173d26ee1b48e7c86a701b41a949b7a3024fea031c0a700c5267650c8edb141e3baa0ecd37503b24f824ccc565138108264ad83e7041125fe06f813f103200aa488c18b1221240e0cc818f120525f62588bca92f700cc01c8e1a8c372de428c88d90c3525e62f7840e92432484852497781be23124bac5b7106525c6296935492d7148458681b292cf34a4093471f883a1c7a1f0c3e1168d254e9bc81b280530a8401481b48fbb06ac3ee4947a61226323eec7dd1245170e1a886e10b8524c6963876e8c171b8428c428b8c7a0a2a257c5730aee12ba302c60b09ea1812491c6590ca612fc3868622923f12c44d1432d8e120cb2489c8cb079908de3c284b3046d243e7828f2908363cc2470d33311c1243633a80aa8243048453d490b8dbe2eca435c4ff24c1195e01580c9818a0322239c47310d610ac32b48ff8cee1b82477ca8f15662722470d40105fd237e48489f707d627e2180c707060123464a282e727512336a71870c8aeb15c42ba48c996d20e3a1efc3cf07be0f3216fcf7320c2421ca4e8ee085b30b7c16c8b3691871c24993454d8e1218e42a648b1862a18e43ba4239a4f608e235cc7030d71228e0b683d4838710b40e1488fa79a09b2442c41b227921de46583d2909722f411846458c7a19122a6c2a50a9907b69c981ec804b00540124849841a297a042c5cf01091bee2908bae86831bec1a04833a68223823f8c50111bd144642588d28a07144428144e78012139a3e9c01511851e6600a88b084930024124425180120942126c00904991de637b8bd48edf063c8e3467d8cfa21da1f1c3e324d91d9e07c888e8ebf1bdc98d47258dbe2672125c009049507e60fc890a8e2b06b446646e988664e022dfc0090b7d1aee03f820d275a00ac165c12105951a6687990f708563c1234acc1f18750f2600a83c8851b4184770842d210d096613d90e2844308843bc825885130a3493288a881db03b40d482888caf107c5c890f08c9b22cc2cc428f85120a3c0d6863c8c8b49944684643a0ca394431fc36b20e118d6909950a8c3717bc23c420992a6082230bcb3113ee0a54589451b91ca199a165c0230a360b2a064c0c9030916ce8da845a8b2f1864459451b83d22dc416444f98d322c6a0dfc5110aee06fc1a844ed914e11e21e4c8b3079111ce8a08b8b249e21aa234c6f30d2a13b222ec8d306a111662a78543122e0d7a22bc63f06a10b7654a82dd15090e3616b8616864f0c542e9858f0b2e18f42f88290864b1c349b242dd85ba28aa191c65b01d612ba180c67506a10ba636c86ba85b71b5c5e242cd86da3e42127c4ad1581090e52082db149d0906386861a84731d1c9418518843f087c7164237894e299210fc21f1c7d080e11b8e190406387211bc201041638e211ac487036d089627f850b0c35087e0ff8e66840f2ef424341eba01a3e5410090e683b315dc1a841bf8a82191209ec019243d004638286b6801307dc0048011037e07aa094c1911245015603e936880230154008800903ee04a409e83110d560aa40ea81d903d7015411c413d82520154008800903ee2bcc18b8b430d5615540f581cf0cca08ac9ce813c83d7004402a8af303aa04a40eccb430a9e0ec41d5898d181504f61d88bfe825301540088529002a00240fb8c650ade35a435581290c6a0754154893082534abc175893c823f21640bd916c81db18f414640558aba07dc00480110b9e03b4a02936907620c5c02a83b30ba612240a28011020b005422b40ed83ee0024008805501da2ab41d9855d09120ec42e785d3002a115c026c311009a1c3422d40ed802207dc1d8800911fe07dc2a98011260e01542e785d5001204a408281d901da45949b4410583ee157402a80110baa174c0049307090e2bc42e781050762154c294857d002a04f41d0859b0b2e0f3408f867915a904f600885d5181504a62a985cf0ba600540b4814d027a166c2cb83010be20b32076c3b10aa615741d985cf0ba614a400a8489090e11ac232877515ae116a02ac1f7001200441d085d50b9e0ec40828aad00aa0f440944055802207dc00485cf020a0ec42ea93430012015407683230aa607dc008852907420c442e785d5002a07648b6817502f62be40f5851911b2013423c41eb8b1e00420ecc1792846487a076c1f70012))) (q (q (ReplayFast.packedGroup 6 0x14f476b8035063a085c1b68e47008e074c1cd88d507be1cda0b8c521001205c443344b989721a1a40ec03d22b112e61cb8f69074e4104433874f23561d2c3d580090bc2411ca0683a920aa10a434984b9095a3b5c81b938b02a23fdc1068a2a8d0f0eac82b42a18762415a125c24b0541171e106822e8497073c2e3904500c215141b2824b001240cc8d18b0d00fe083434393691dad1a1e08389c88b8f0dac1b69041074e4132125c24b05430744723424b8496415c1d8904106de2e52125d03700123da4290824b20820e9c0e883af209a391c82a85cb00621a4c8e0424b8a8a092c0e88e47039e0dac8228061272a468c1b2424b9ed200e429090370012343c6858217039e07440e381b32066391c3a8874f06360dbc3c3876d2356092c124904d0b92171c1b5806d208a0a74150881d0c5a34dc823868728192e8e4b8844920a52e561d5904c852f0a5c4da400f834e0144007817f028e159a203c52b0cb6110c30584069637112ca044491963612445974a1b80461c0c2aa855b1435182e353869d0e1a182a008cb9b0021254e290895297231ad4339c67310c719c43b147e18fc20d22003c0070df5180e2928603036906564e4819517222a445ca83e510c52e565c88a910c8e50f44e482991502203c8af4b918df2272432380f3125a27241f3806d264a4a844778293287a203c1818a6f1456026c994458d88321632517c299145d16369108884871b08641c642b38e0a14ac34d858d0b9e0acc30542418a560d4446982408f37157449e43218f360c825c5c1d125b52e163d08348970318e45b245c38aea170a28dc7031132164c28d4b178a4a2c5a5bdc5250a4e41aa59ec52503621d44405860726a217748244b3980ea17840064b2da0ca17847bb4acb9ef21784833485390a64242174c6d105d1152617a85488b6314a42d891ba903b150c40e47cd88360952141c35105061f320f6c22703d92a5e32d887e91ff146447f93e082974e540a581cc94fb10642f04a039b2a096211dc9b5296e08ec94e8a7c847729c454b823b125d033e0ba80ce8c0b1a343028b8522e526063678d128337066c4c045478a8e280a560ca8115220d9c4e44a63949203544fb4a01891a2802528c6d10db21ada519c36f20811c8639084b5096628ca24ac4950769276e4ed91e8946306a4030802a8e432b2425c8a3085bb32dc9a1406f83621c84037424384860b72517cb8114a212c45bd4a0d945e298a0cdc19b176526060cd8a0d03222602172c62d05c9033e0bd80cf126d26ce4d989aa922306244884741889a1d02506c19b1766283214fc035053d1016010840509d926d600489b494f3071496d42d994f224fa121c2d9048529fe2df893d062e0d4253cc009282e2b2a539cb951d51046e00a802b0236025a50acb3d142929ae00493b887c32ce41f0895c945324e449d84a912810e3653f8a2914e60e3453c4335866a0cdc8644a5f89b2137426f8ba28597008416581f4850303c41404a5b832202ca425cbb316610fd652f8a6b07ea2d8a08dc11b019d05fe0bb817e8faf1a3c3eb42cd859a50a2275c015109504862758a5a804f009c09044eb894a13aa180c31106011fc600a87f08ff306b4596469782f61a5a1dcc52b07711aee0d586ba864f005419341f38bda1fe20f8c1f303e10b6e36f82da837f15cc0df4a6d8d52308a026c70b009925260d6894889fb107427e487f8a5621fa0bfc16902fd1f5e28e87d694d32efc7db4a5b868a2e2a275c345172108de52d823709d5297e52f8b4694c72b2456084b1146122a6454825892fb25f45348a6d0952298a566c00914fe250411f8acc97a338ac71784271c3d038654a8a2b096e2a3a06fc0e101be00aa4bec97d096e12ac5e84bef8ada27325f4c00917c7457c5484bd7a95a2a42130c26103992f56409946f047e52125e6c5bf045a24f2481c19512052f160048ffa977b071448b4bbba9d2421a5d9c19912b12ebe72b8e4b0842393a5d4d41f16652e962fb80cd1749267e123899e974b24dc465916c97433abc7da84251f7903a61d880e8932b071c4624993932626525ccc0c314ad2e5e8969131083a4492074c1d301d12e3e3cc822b02ea2f32508c23d03c21cda0a4c435142105060a481410acd2dc617382ca96d324dc1e943c5878a0fa41f28962967b0c4c132425984b23eda59ac02b126e37d258bc60303612c3e1b58fa480df00c40374b0d89fe4e52559c0eb180d1d7e4fc890905a308fc4ef42c796860fc2074c2130756073c16386650cba0aa49a18737002a4b6c3f88361131a487c3b18b0705a2003c0748d9517250b1e1d585290abe150c36993430b4a15f41498b0d161e0a8c24483b3042202541638ab30ebd2c3e39b8b0d90be073c108822c89ff2d0c27f4361a0760294054836095672c3c586475f821e2c3452e8779047e1d7c9928adc89ff2acc2a784ff292d2c3e1f48a5c95af08fc56e497f828e25fa163cad7058d2c364b1896912360e344ab45b3803a25a227cc69b0d4a1c62163c2c709f216ca57dca3d137247c4524473f8e7e08aa4cacafb132925f64be8bd695ff063c2774afb935a12b44d14af9961627ac8f88b208c971be43254af3806600dc7034af19662091c5af497781c225da56dc1432329195e0dc8bdf0356089c0e381e30cad0226044808f00552b5e02093bb23ae) (ReplayFast.packedGroup 6 0x1b5e22f88c081b3036419d46bb8d32275421491448d6f3be434bc3a91de50c5e18b8eaf005e3892345c5ed035a14ac32d87f70c3901be233848080030004037400f801a003a331c51f236d1016009840487b7018c1ed465f801a1f922eac2eb132d0ce60c78910866b0ce419a40978082025c2e9c147001a22e223ec17d0d2d11de23e84768b9f14ac49145bd8d764c0a0f9c52b03e5125e020897e88f7125c1ec423988f608e22d0c1ad1749015600680548a97150c4b3451b8a561f7228ad2c10fd61cec09c44e580c61762267c5a10e321b8428d449f81fe121a224c47908ee152c1b1438d94561c8455e84b715710c5e01880351c1d00b6016809685c3133c0ac41458b7a4a2a090cf350242051479341219d720e5c78e82e11e16048470b8033062e3cec1b58f130a860ea479c80090ac6147c0d985e10e961d3c3d591ab281a11cc256846506f60edc1af437991560de218bc14507563c9a0a2c2e1028a3c2a170c3a705c10c4e8be88da828b0dbc70b81219d720c4c78581451e4e0484a1983691e2504861898f0b03a23b14433874b0ec2002496d81211e764c1c767821910520e8478e412186263c2c43387530f4e00e40a28f270b9620ac1b481711e6a3c4c78e8be5073e0482189c14505c33c9c75c800907623cec57781b10e9e46ac0048eb90a42172c8db839b1e3905160a283a71e1505160a281d103a63ae47628eeb10ce1d2c3ab871b233e1f0c789804f0a7a22441a68c6b042e09bc1388ecf0496223c15d8bd504b61cda157c3930d7d05160e885d70ba2175479d82431e1605147898ec50a7a013c00485c518be074c2a985591d723bac44b81710e963c743ab834d18d609c4767824b0be248c2121c3ef008d05162ea8f3b0b8a282c75c81711e39018e1d98062820b20b487040638aba005c24481050b36018c2cf85cf0ba615f41d882af009a05141828243062e0c4c5ef8c6500120e3466842af8b3e052400b41eb92fa28bc4df4063820a07ac2e985cf002e167c03183b103ff04c40a241eb8aba122400b413d827a0b820bfc44b0cbd0526020916700c7112c2228435002a00340208151011625fc0318c250b26168407e848710c61e7a031c00d028e04fc00a808b01be239c020897f088a0544956866300c60754332814881fb229c36d4063801a0f841578449088a0ed40068147027e005404580df11ce01044bf8151255a10d403180fd0b7e2da207ec47f083200542ab898d01fa29ec24f86d70522115c0bf81eb04f624a207ed3fb0a2a162a031c2af089211141da800d028e04fc00a808b01be239c020897f02a24ab43318435090e018c4538557131a139446b8be303d603f41b581fe8bdf491c2a981cc899743e474d836b22210abe15780410042132c071457b958a513c49d44cb81160abe00680152502037c09f814711ce01044bf9369072e0abc3f284cb03aa05260a492d50555132e00a928101be003409f814711ce0e5c15787e5090e018c1f842af801a0054020855d07e20abc2658019194a25fc2df83d489970054020857b017a132c015457b801a010427280210997022c07144a3896e247a157c015001a05b40bd807b014e037c504424597120a645b5417f952a25a41228b6682ef05d40bf40e594aa267c48e4075872e15ea006c0eb0bde0eec2f78439106201d400688670ea61e9c2938039001217bc0a984cb0eca1b7436a817701ca20d41258d4b0b560abc6758c012756380435b84a30d1620aa41ac4210bc103964188075001a219c3a5877301d634ec41884cb19fa1d946f185ef02a61b7436a81770082111407280b518c20abc66d8c0127561adca4a45ef8eca20d46fe8831001201d40208b39083210842f74835906201d4006876510ce1d4c3d3800900822ce43e68419084e32bc6f14831a6f603aa3b2d3d301d51b7e22584888bdf32bc6ec424f956e093c56444f9806e1d92159c52f056613e21f0c5291a860f842af44758dce1b4436f85cf144d07fe856901703fe3e8222bca87125a2a045488d2d1515114e1b0930887c3198432a8a26832b043c547819515150a9638482a510990c9e4188834846717749b0414ba4922d9200bc59f002d047e5ad93090295005e1d080eb0baa174c2e78529002a04142c785ef002e115c08f8474802f173c2e980eb020a1c342f783a1002e154c2ea896711aa0c9c1d68233083200249f78258846700249f78233126a2a6c55c8ab50d8a2aba193c3a10baa154c2e7896711aa174c07581050e1a17bc1d8888508a60f84454401781d617542e985cf0a52005400b81050b1e17bc2f8919305162d6c0e88c16802f167c2e785530546073c2948327002e29aa30dc45708e9047e2a18967023e186a395c533088e4832392c0ff16191a1e2a184b98a564f2206cc5dd01721cac4058a1701b2181c377810708c50a8629281b5806206d2125c2a11c8e12e48268a331746092a150c24b097200f415090410a5a4dec278c0470e4a4b3c00a803d0e362da2150c24b007a12e48268369259e4112125c4b9209a0a8420c824b1c8e4d2c82084f120a62f941b49044849712e4826824b14650a867b4800904961784820424b84964c3c7b484b9209a391c1cd90470762415c2b1807284973da425c904d208a0da4820824b0a420a82125cf6909724134822800904963f4c1b49041009e)) (q (ReplayFast.packedGroup 6 0x12ec6d88691070635249e18ce88f8b236c2e98343006620f410087df0fe60dac3e387c511ce46743d48755154232823f9c5d3068600cc100852317091f7e41e820118ae1f8462d45d391b6235c41e82011aee1f7c6b8434391b6235c41e8201068635dc6b885d30fbf36041cb8d568ba70d0c5f988db1ae20804215841d1ad630dc2e98d648687236c1008343084e10844249263181e376c2e9d2ed103a014c02885d28687236c46b883d068637e464d80390f6a23a21a1c83d04021f7c01b87e1182a20f410080370fc20744662803b259e365c1ac870f06851f7e488883d040232846108be70fe64bb45f687df00ae319c387835918fd244641e820100721f8462d8c1511ff003c97648e9872e36b23f0c5230fc1239e100852306921e943f188d70f6a1fcc6ed8dad1b260efc6f547e18fc21fca3dac7b51bc9236e1d488d78402235c46d88e7108e23a4445842d0872057a474c3af11ad239e21088e691b7235c46d88e7875e222a46dc8d7040220f443c851d10f600e41a487a10f563794427c39f109d235e100883d10f2221c46d88e711161fcc3f187a511ad239e44388db107a21e4100839b1b02213a46dc201084e10ac445878126f6057a440c755112e32521acc4df09ba0d621dfc465077e297a41ec201107a0eac1d083b307622204427888b110e0e0c21387ab0f42235e12a887a9093109c2168c56907b00241d593070422137c26d83a107a22ac455483b324fd08061008e03075620f225ecde522c6198a100cca7107a08043a587ab1bca12f2100c2010062278a100cc1b107a08041d38d7c840320f410084bd872e36da100c03b0402137c26d856306f61eec3aa8896840320f426f84db09b207dc100820b072e33b46a68db722f20e9c0a888490ac604b46be8dff06f60c5425e48cd8aba1cd2272c06909c923061498cd29173015c5b448b58a66483214ac9f1052a2c42457c70506490ace3588023056522a629092850365223e290851d1ef921fe00a8a0f194a0e9c59a8362899f17ec35e400d801a133a390c00d0e411a2e006868a87c300341f042b3801a0aca0a0c00d0281218e00688b48c1700343054407801a101a30dc00d0c35090600682408b8700342e145b1801a16c2426c00d11fd21160068a96850700341414263801a098a3a0c00d0e81125e0068496906700344744819801a2b6a0a1c00d028511ee006847a902b00344bc4325801a0c923fbc00d1031173e00685ce87b300341ec451b801a146a257c00d095d032600680c88b4f00342d34575801a15d23f8c00d119906fe00681be8d5b0034356479f801a29b23cdc00d18391e160068c108d570034355477b801a239a3bac00d10fd05e600681788edf00343fb475b801a1dea3a3c00d0ee9105600684148e3300343ad458b801a162a386c00d15a91bae00687468dcf003438c407d801a01f2371c00d0e191b8600686ea8be300343704567801a17c2271c00d0acd138600684e2897f00342704357801a12fa1aac00d115d0d460068356861f00341aa42bd801a0d420c2c00d030907ee97c840115d906ae15e81fa81db14ac90680ec823b42ec85a90c50e863e2a076c00d0a5606ac30f865b095e19643b1870d0bda2fdc98193ad061e083444a8173023a07540769395046e13548164229801a08a440a4237846e4c543c28bb7096e2ed218ac429062918f61c286be8217062408545b784f22cb222ec1c50fe200542db845d0ab218f236ac9951065077625b81dc8d6f0a8c47c46978ede1fb441086f71d2504360c8810c88bb0034382845c8cf7004c12e828887270e5c1e44327801a14a432c86530aaa1dd447285a686232d6c3b38a30852f0a5c77683a71de60c4477d8ea707361d0c7784297852e0c9c0e88e0a852f0c9c70581d31d7a0a5c7778ed91d4e219c3a58757069a09c4768826f00120e4c8da879e87270da434b4297864e382c75e8ed91d4e219c3a5875707260c4477d83ed0a8650cc48b83b7052e086476386b7108a19ec273894502e23bc235bc5590ab62f5214bced9052e156c4094297864e382ca1983b70a863b6442280090cf61e6c14b467b9d4e219c3a791ab0ea61e9c3a587ab007200241938e0b06223bec10a8c1917f219ec2b085791de205c4a06882b06f6172c25686b68cf7008c28c81f50cf60b2a1c9cebd042e4b6c44894331ddd0c9e1938ea686f31a345ec432786de3bcc19383a91df10c9e006839300123bdc1b78ef3064e16fc01185e1084e1064090836b0a562a5c777854306f10e4e00683111df60dbc77980091dee225c3a791ab0b8a198c77883931df217842138587083204843418a96864f07dc1b78ef31dee003444b874f23560c4477d83970bc23bc420c940d0d060ea454b8ef9062b109c09043118762018c1d083ab1de626341db8eed00123bc41e893071d8e2a643dd8755112e3a9a162c5b50a9623520c0c47f079505f60f082c502ea0c9a075c751101608ca006c00d17be06e4373818102fa03ac0ea930f008e0e441ea40eb86220c54155866501d505f637386d509ca03ac0068bdf037205f4371852d109a0754332855f0a86272a426c00d0dce060498783d3008d20d62189186906318b4325413188ca1202006c00d02611f962328d908fbb3bb43cfcef9257e3bd23b2c8d909d91c862eb85d118391b76025853d18d5) (q (ReplayFast.packedGroup 6 0x16f416588b88b234f3c221839307b6196c390439380c6154c9e780150a56137c10685990e0a184446983930b211666295865b279e10cc30e85e715ee261a2c0cb01130d137e01d919f28d61f9c26f45338a663dec7b68ea514323d2a299c5e1205e2b8476d452f82d61b6a28bc55d0c3d1316457861e880f175c19241db8cb6145c0ed8b6d080d11762918abe8577267c2c042878e6e07845e24283a35a1bea135c6b10359099e46c8387089106b62f6815f04ce0bbc50782690d521a7c0d6826b0506184c326428384ce0aec13582830bda4d92141c6a90d3e17b40d68619116617c41c985d884d714ac141826b0bda057c13382ef141e09a435986a90d3e06b431086390b32233c45e85c311f90a0e45a826b8c321854354869f0dcd099e0af85ed04d6283c17a826701ee006ca5586a90506460c22e82868507057c2f6826b05060e5c507820d04ce06b4295890b0976232c1f8428382be17b41358a0f05ea083413380f7003652ac0d682830a660e6c48584bb119601dc143c19f0eb50a0e2f6826b0042004c359878304ce1aa434f83b5136e131425d8283050e075429589e0898b17b413586b3076a1e0c01081ad27f614ac46543bf802a22ca03bc21700ee22f2178c0091511057e0af841b23fa166c5ce415f898a106c29786b10d361a943578095002a47f40af80a1014a056406f859b0b2622b453f415f82be4874262841b0d621abc04a8015045e0bc446383be85e314bc00a8de902b208bca2588bd038e022c04885eb0bda046a0afc4c5083614bc3528095002a2aa42b782f10bda2132086c15f0219189e0af87fc8c37057c8ea45d382be1d1228fc15f2689059e0af816689b3057c36544d382be1fea25dc6a90d3e0af220dc0950836131425d86150c22186426984d923fa066c04a85fb002a1c142ec83db0aa60f5c167876f0c4e0024a1e851f28ca510228fcaa714722aaa25dc4d9098a12ec382855d064914467e684291d6d138e155826289bf138c4c344c598e6134c26242898ff20a2226dc3a10799131626291fd127a00540318a0689b302542df44c589a612ec2628511238513162cd84ba897b1c0c5c844bb812a106a235cc2d08b5106e8fe8bc4877f01040a3871886b31a6435d83151e610d0e00489c884bf1bf48a584c48017175c12f8563074e002c7cd857d0b8a2e7c6d38e74801715f412f83a70ac6150c2e885d70b8a00248c19419024e153c22f846503aa000c7cb848d0686002c40085850b0e276c341879a868748940bf8a74800700242b18521173e161473888011012123400142c18a561b8c28c425f8afa0e5c2a185d10bae17148c1921f2832049c8fa801908d60af41d390db1cda00247c985210a261374805874f058246ac4de909e8403250403689dc82bf0804295815f0a86097c387872b0cb6222c2af93a3077e0ea41a1425f84be1e041ac825f0f0200241cb8da91bca22043dd425f84be0ea426c425f84be057c100852b0a86196c2af80630b8a21e44438009097a213a12fc25f02be150c100852b0cb6157c25284d9001213942f087050832106c25d44d982be080429585430cb6157c03183bf0687175c00a815f0a86080429584df09b613641cb9183010e2e9a12fc15f040214ac2a1865b0abe018c2e2887b1942002425e851e82bf057c63f815f0f2e186c0af8d8d0402196c295834304be361a1a1c15f1b1a1e5c1d38d510402196c29587cd0f421f1c2e98343187a33dc22592fc8f5f041c05c841f26990efe1d482010bd610cc23287e5077e103c00d80cb24d608941b24711914a2c32387c781074e35aa06bc12d01ad186e1d48d9287f3017c00d8041027e051c3fb4359875637ba0afc15f07f235ac38883970e1e057c1ac87af0f6e37bc6f28da886b3057c1b583590c351c460af87808e1f057c1d5878089bb00c40d9415f84021b7c26e83f902be35941b58c03075607446ef8cb906b21ebc3db8de5072e369236fc4331855147e1cb8c8489bb08040af8847086613721fcc15f040214cc90683a70876211a0afc15f07f20e9c3c043f982be010c6c5820082bf057c1008d6b0a3e30dc22583f88a3f147c0af80b926561f2438883591962222c0e883ab039e2fcc6bb8d15020e31e4290934c8a3f10641fcc15f09ba35aa0afc3f90836057c3c083a91bd5057e1fc841b08460dac28f815f0e361ed228fc8890752303a0afc15f0752315a26ed3cf04010fe61fc87a10f521c3c3e3875506d60d6499586de87f3136c26e851f07f20fdc00284f506911ed658d82008a3f1f443e487550e220dac1ac851f0dbf186c1ac82010f6a196c0e886df184d1ed61b58889075630545f3803913c5147e1b587d10eaa1ed444483ab182a147ca088be68f6b1f2438883590f6a074444147b5806e1f24388835903a20eac4158cc48c3730240e88cbe8ba7108c99544bba702211a1ffc46b05790e0e30d83cb26f90d0e2f280bb07fd080610083a711ad080646b883d0402236c1a18383083212ec6bb8d71085630dc63c85d30e96200ca1b8d328ba71eac1cb8de51aad12ee1c184190686236c46b883d0402109c210884924c637e46ed8c9b09761d2c3d5836b1bca364c1df8dac8977200ca1b8d448707236c2e9834300661f1446b883d072e0e0c6fc87b51b590e0e100852306921e943f187a10f5620f426d84d90fc2) (ReplayFast.packedGroup 6 0x43347358efd105a00c40c3426780120c5c7378f0121c206cc416874f00da0a7a12ec1ab06da38347388035030e20b20f7d0e921a60db473c41e9873e235208ed0bb217e42dc0f48f8481170ebc0218267002a0fbc1cd9371126e02d4162845f11aa1564906843108321cac03191830e0a2eb42da825d26f6003c2a9808b10fe047479b9149227e3f342ee81ef067504760fb85c505c204747d78fc11f9e158c2ee833b0a3a23d42c24267874e099a14fc1870eda0942133c29f04ce097400785590aba018c2a980150e5648341cd8a070862021c1cd85c505c2002418193ef05fa04742a7836d1f490bf617085c5060602bc272870b03aa0a4c17e43039f72270c88b42fd87ba26240d5866b0dea0c242e2800927de04747d78fc11e8e3f3c0d1868f0f5a474429d85370c4e26aa08ec009006214845cf81b30ac615943a79123203e46ac64e820d02390b867158e8b0e863a0a14fc441061d09062ac855d002a0904382938084cf09749bd855d00c60b8414f830304cd0a7e14f8f3685c309742ae80630912111c2209148853f1104244426784ba15740318489090e1064220845f227e177405c833b0fa21d545508fcc84bb018c133825d053e0b841d38559241a10c417e842b015e44a40f48fba85fb099c12e806d053e1a342ac920d086212941cd8063074e2e6c24d80150bf6281c4df809500122772170c83500c60a7c12e826726f617141d38009015e3c7c38f8f24853f0c3c1d3826704ba111c1cd9479074e111c12e826700c60a7c0579136853f111c12e82670b8a02bc5cf8563223509769bd800f0ab2018c2e2825d241a0e6c21882e105fa0484717829f1d0d0bf62e282fd1cfe3844713829f8ac6002414f41e9806a07a217ec5c500121c7a170ce151d3e3a1474a85dd281e1f443aa8aa11c590976223830e8237129400a89b31356249c25489a50cf25002045c08b012a003c2ae8015058a4dc41e888a70bc605d40b682e1126e046c17e825d09c50c3e2ae848884cf157413383038862122217dc47b07b2105425084670931099e39584a50ab2018c2a98015140e091600484a5002a0e6c04382430822025451442438946269c25589ac8477002404a8941127212a4a5b41eb80d213120f4caa10ea61cb43a587c70f1618ec2589196830f2a843a8880b0ea61cb43a587c70a4a02e42ee878b0676465c3ff823282b302e42ee805394ee0cea007c18703ee018c007884302b207440e985590aba00548cf803b130e281402980570912121c4e591e3083216045038401080622cc4119213159613cc04a801c830f07440e9871b09be274c01d897514d5050601e92ed0282038a095c12b030e26441f38aa6830f0f9c563412b87ce2a7a007c55d090e1c6c0e881d3122e003c1eb80650aba00ec4c789750475003e2ae8487130e014c031801502b20ea450385d10e3600ec36a87c30bae090c1eb81d103a615642ae85530dd6146404a871b122e28544c3800f00a2014c8cf81f700ca00542e2848916ae106422d867d057a11341f9812b0aee06140c381e91596043c299801d117e252c4b441e99026521404d80b30e461c9c3ed87ef03d209140f58bdb12f90916274824516e6123c5e541e9937e13a44fb41cb820e2e349a641a78ac227020bbcfa7017f3e741b58e2c80fb157420340278032157401381490911009e00c855d0ab2073c0318553002a260c24484870896281c05f8095033e01f40468069004e069c0e64027812a01040e388c50ff205dc013837e80fb01040e580ff234601f43fc40bf8606274c9a4816d034e21bc9e191a30bdd0166507914c803301640d38018812f1ca4897401980322d6c02c855d0ab2073c0e880630aa6025c05f8195872e0e6c9a140bfa50207dc02080150056171405f81cd02ee17bc0b693492426424c7288f7715d2144a0bbc227041a05dc18740bf8082005401580bf017a4a040e282890d9e242c8c1820d0eb605de4e9819e81bf3a043318e72812f008402c93ba803301042ac81cf00c6154c00a809702d605b400c80df00fe02042f782db25c6464c8d184590b4216d42eb874081bf010400a802b01861124276826707de4dc200cc09702d201640208559039e07440318553002a00640308ca511da194452b884325fe0ea41cb84a105b610fc10681e9140e274c11e8920812f01040e7855302ee010400a877b012e01ec03f807d01fe17ba04bc77b114e1fe401581852346030c37080a9089101660a3813f0ef6005404580df05f601641d4855d03a225c403485d710660fbc2a79467001206542a98559002a0e5c04385d70aba018c04a8097064a281a04bc775046e22142f090f280b30bec1f7854f0aba01a42a980150726006400d805d00b2496c04b439380824b8c0e69405173200aa17dc55d03a225c40348063002a210c9a18b5b0a9e01848b2804109da030c0154207839e154c03188430d16196c10393670e161392165c063108605640ea85530cb614ac4ff868b076a0b2c2708d00859702044ff8843002a14642f582cb01220a449b342cb860a0bec3829333136d056632d852b00ca074c0e893cf088610cc22580630726274c165919f25f605646f48987090e457402b891708ee0f5c11dc00904750b2e0318393007608542a993cf0866110c0e88cab002a14ac2c88b9b076a15e41dc92db0b6a))))) (q (q (q (ReplayFast.packedGroup 6 0x276c0008005006601d43d191ab0cc6227c7d98fa9005e0dbc7de40758692117420c8a7502623ea2002c55d0b8a018c007808b0006002c02689db00020012029c55d0b8a018c007808b0006002c02689db0002014c1b580059c5e2f4444f8801100e1f1c3d38349233a001470392cd090e389c22f939e80a7018c007808b001602fa026c003001e002c0008e2b161e000c045800f0016000471580330aba01a40318fcd0aa6171402583ef005e0d7c7d7846514ea2712025c003001e0004715836f1f7100be2ac8553002a175c1f7835f027a0ffa016c3150bc1002e001855d28c61782001c00300c6022c0058f090aba00247ce8489090e106422f802d086643bc05c802f09ea0cec3e88755267100be045800300c61574244802d086643bc243845f0832002c7848f9d001e39dc0188009000243e40d987af0e9641a43e3825d195a40fa016c55d0116018c00184890832121c0058f091f3a003c73b80310012000487c8015140e276c22d81b3153a11943a990d10e5a0db487385d703f2035c4df400b80c6022c0018f9d001e39dc018855d0012000487c802703aa1224243817f083210d422f89db21fa43bc0d9874b0ea21f1c4058cad26b640fc43790a880070004045800f0aba018c00a85c5001200b450389db0016009c0ea8489090e106421a845f005e013487d8e791fc6000c01885130092137486f84f70aca1d2c3a7831d202a1d5c8d5821725ea012c46881c0809b17143eb804d1cea429c87684dd0ea61f3c656886f207901363468836805f00242e28f9b1c3e3e7c7cb868d113e177410088010f8e0cec05a831e8017022c01680150002157403485590aa6002c01785d7009a14642bb8b57057901360ff8488805f002c031808b005a276c2ae80090002003c2ac85530b8a0ed427292310e16176c01781330ea21d3c405876d2356012c167820d128a085c126804d025629e49f7404d9e0243a482c90e4809700242c381ab21f63274853402f801615642a9808b00c600041da9231002a00b4503855d001e3e6c70f8a731f3e3e5434680af08d6266a005c063011600b44ed80090002003c2e2800b009620243aa87710266387c7a78f95015e00bc12682191e8100be0458001001e0024031802d13b6171402588090eaa04cc7cd8f9f0d1a29cc402880b00160ed42ac8553002a00bc28c85db0c11012e9e58587202a1a34808402f8ac20e1c2c2854f10121d5409982cc8017018c045802d13b600042ae8009001e17140058397066a2274400880923561d843aa81331f36387c7548f9f1e9e3e447c9802f0d1a06940258a0100f247947cb8713055a02dc8d48f60805b15742ac804d005a01d437485170896014a03ac55d00d2018c2a980150e0a234c27280750581014e04585c50aba1564007800100120134016811b1d523e5c05c92251c3e3e6c9df8f610bca014c2c38801100e1f1c39683fd029a036c2458f9304860e5c0578f9480a7022c2ac855d277e3d847548f97017200049128f4f001e387c7cd806300a61f443e5872f0f6e036c25b84b127163e4c1cb8b9b09ca3e5438580af11c2268a06dc08b001e387c01780da80a73e5c2f28ea901724894029411b8a4204cc3a5874f0f8e46ac9e585870b0a40448078ec909f602e420f89010962463a026c55d00d20024000808b001e15642a980150b8a0f6c37485170832112c08f852102661d2c3a787c72356161c2c285610a320b042f6804d0dda175c0ac81ad023639d4876903d21ca429c2d580af05aa256208dc52100121a4c8508e59206a428c1b680af039632b45708463023506b63ee86931e0d04ce0d994a10062383208fcf9b1c3e3aa47bf8f97005e1a4c09980b90b0e201c39680da805b01fc2ae806900120004045855900c6154c00a85c52786083408f86830e0a057c0d6858709ca0b04507802d10020e5c3e381f10ac2254c7cb92251f363d846b18f9283e310cc17d414d9f363e5c9128d62823f15740348d010123145c2ac855d0dd208349e1807f0002022c0318553002a14641609303009a175c18283b5059602440a68557038a089c0f8811e83f3018c045800f1cee041c83481cf1fc243f47ce855d00d2034400085590aa600540ff851916ae0af42ba857721ba07e4809425d8002167413583da83d3157426241ab8d1a1a4c85540018752018c045830f0886276c21784450832171400481e900023aa47cb8f9f1f3a177405c81ab08be0cec3e591ab073e46dc7c941ab8aa606ac1af839f058900060f4830f088a022c007800102b300c44f3400183d21574004806301160c3c22189db085e111420c85c503661d2c3a787c72356000487e812121e202e4243845f1b8e0cea000c55d001e022c1878419088a10bc221800909ca07a403189db03661d2c3e381590aa606ac1a7870b0ab217140008f011e121d0c1cf8efe800300240d9874f0eda1d4c396874b0f8e1d4406c90e121de02bc3a1824d0002435c10b810720c6073c7ee8219201e48c49d48af5130103662ee80b901b105667068e7102b239e20f4c009061e10642f081e90012018c18784450832003c2e2836f1c0e38b401b89c5073e388a0f4c00900c60c3c2228419001e171418b8fbb138a0e7c7d541ab8aba1394385806301160c3c22189db085e111420c800f03d200242e282cd0bc207bc13381ab04ba) (ReplayFast.packedGroup 6 0x1a0c422407d80f20e9c770407980f23b6c4d880791db614b490680791db601f41c08ee480fb01e476d807d02421cac772407d80fe3b9c24683f306ee01e476d852d0bf60ec4774868d00fa005404380010abe12f45e7407d80f23b6c29a854500fa068c75d407f80f20ebc76d407980f20dbc704407980120d1403c407d875e0e6c77384fd1dbd01e676d83691dca3b742a18be500ea3a9440885e080eb000425c406f80122a42034c0d5096a097a028c41908e601441ac40638ca615d4160405992ae246c4b1896d12d1014e0f7836f13750146661846500360f643308480809b449489884251e41012e34e86a7057900ce15783f0804f185c4068ce480331ab425e400f80a20f52000c019001e00042a980630aba01a4013865f00662ab496a8058804f0064385855d001e00042728397074e010403185c5264e039c07184190e36009a00cc04b012a003c962855d00960254046800f0082000400c855300c600540ea804d0832014c1d388430556475c1484053833e01042e28027032a31441a8404da5ca003a025c00f0ab2154c00080630aba00542e2865f001201a401989710096009c02c841b027e054c25083b5049e01f487991431f8e3a5c1a3806e8097010400a8081032a4a041fc8c51028e0d541b24033802a171420c8033004e02040ca8497250100ce00480410b8a0e9c21e844f08a20e6c421804d00ea0d7c9f780971f6e3a24018806e805f2834896400f809600cc2ae802f09ca1c2c38280690ab2154c000806300a60d2c42180090b8a0e6c03a804700f20d7c04b8521001e46dc2b188090a261d54a508e1280f3011c1d7839b0696210c5cd8009002a171402681fb080614641e4856100fe19448fa808b00f22ff489780af1d31022e8a185131d2d01e611d85b280eb005403a4053809600cc1a58063005e210c2ae8069000200541cd805300eb45b41628405126d014e0008033075e3f1c0318fc9005e3edc2ae84e50e0a012c2ac8553008e0f74714868d015e3f2c21d82448067157401784e50e0a018c0258559000210642e28033073e48ea019c00900ea00cc02990e30e864362017c04b0832157403480090ab2154c0008063002a17142eb83a7156614642b08397005d014e0198f988097157403485590002018c02584c500a501d67e485e121e9014e00485c500a501be2898563224225ac88e4053a41a0ea41cb8359006643d47828f9921e643dc01a896a8097157403480090ab2154c00080630b8a210c029920d00ea45b4162804b014e09044c389db00de520447b950703661d3c8d580df236e0dbc86c407580c600042a980090aba01a442184e50e0a014c2ac920d00f2022c1cf8385132601d2045c08b126901e62ac920d00a61574272870b0e0a018c42180690012154c000807901162a944e88ab915760a6c4a5408b812a024c048839f070a08dc87985e11f8d01e62ac920d00a61574272870500c6210c03485530002022c03c809301220e7c1c2823700e9024600a916d076a0b14025840b126d01e604580530aba1394385870500d200241c680788117014c2ae84e50e161c140318b9b00d2002404a92b1049e01e603a839f22da0f4404c89b5296e0d4c10f40758ab2483403188430aba01a40008f3121e60d6421182412271014e2a9805306be1574272870b0ab20004031920d234e467c0e981d10076281431a40538aba1394385870500c6210c03480090ab2154c000801510b2090490680530a3201bc9f78095011a024c0cf8651107e05e41c5849480df438c7db8d950bc1014e2048b0700a64fbc5014053812a023426a88c90769013600a885909da0e24025c85908f205ec9b8402f805e00ce2f08fad1f922bf4759402f9f322ff487a4027801223c42f090d921ea270c739400fa22a0b142a5804721fe0db4740400b84d64efa002c03d11da1d9402b88dc80072c340ea4001800a000c2ae80090002178420c81ea8003002c00480050006003c2a980150b8a2bcc00080270bae17440f482c10832069a013c027040e0012000c06301160014013855d00d207a42198fc3001609747b3800f1c5a073c7a480490002000c2888fcd15e6154c00a94490bae0e5c1608fb1091a1c5c110807904de3d6c0df857707fe05da013c0030116003c03181d5004e00bc716944907de153c0bb402f804e003c0ea802f001e0004715800306d63e946df804a805f009c2ae800b00d20014000808b005e1064912806f048100be2ae800b0012000c007802715e601a400280010ab2018c2a980150b8a26644e0882b0ac21e843d1851905821dcc8d585ed0bd61c2c38285d70b0e1a4c01780911c320dbc7aa402f9ed624a47af8f8710d20822013c55d001201a400280030aa6149c44b874f2356009c017800b0012003c0ea800300c600cc0268f2d10ba19fa026d2bf000500ce017800904ae000a017c00b0006003c04581d50002018c0178f371d36425c5fd913f10ba132a017c0090006225c3a791ab0a4e157403480050aa6009e0138a7d0a2d009e00a85c50d061c1416085610b05002e002800f004e05fc0ea40058012014c2ae8063001e022c001800b009a01a44ed80051fa238b47d3842700660d243d087c72892000c21380630aa60fbc017835f1f62117c2328fc30bba12341fb40058b8a018c045800300160134029855d00d2)) (q (ReplayFast.packedGroup 6 0xde02e8e51002a00f4832934b008e00fc000839b006e051404885b906b62faa01ed081001201cc849801717ae017472880732126005c8408f7700120d1400a836920e2150c1f6943300ae46ec4718b2d00f242545f591b1293a1034016803d166901e602e8e510bd61ee42db407380ba39440e890810b960d1402e8e51002a06dc7ea8f772a1605bc0b8854307da50cc7fe907701720f1c96d8001275248c4260870d0e121cda02ecf7700ba4194039909306de42040328009112e1d3c8d5874b0f562cb41cb83a906d641dc84881d520e2158ca06854f095a0edc1bd407380e60eac840407380fa01761d3908107360ec483b90930ac601cc7bb4037812e0242009c05d0a8a01e400480370a5a02e4323808906fa00b401a8647002614b48ad889b24de177405e83a720fd02f60668431206102267be8f73074a0e441d18f7b1ee23de44478604806f006c0e8802d006e3df47bb945f1eda2d6c661845f17723dd201bc05d001200b45bd80370bc241aa01bc009003652843a8880b0e961f1c0e880370a8a073410b80b50372143c05e8089016a463c0c48e4b1c82033472785dd0f16216c11986ef231102f6340875926fe299a044c009016a143ca50874f0eda06e4036824d04921bfc0c385e120c60334817868110761d6203cc3d700ba006c0008545039a0744010801300f214b405c915b0622251a03cc009005a00dc03c8e1b0bc2392a03cc36d06de41948358f6d20be330c5bd94a120c61d2c3a887c701b1017600d8545039a017403c8419000200b48c38a37133a032c0448185015226341d4828c8113267420c802d029e0ea44798d3107d20a3203cc01b0a5610642a281cd002601740d48079117a4a3c03a80b9017e09e432c8323235e19e440a40798a8a106429580130bd6456c03a827880bb03dc0a380ef0192000403c80bd039e06e402e8013018e0254087802d1a621bdc0448cbd102102264f8883b1621017602e80f702e605ac3c2814701de00040e780bd02f606a40448133026200b2064c00101de03240b59321172503260778079019203fc24182a5038a1cda064c0c901de01e40a381cf017a00b40bd816b02e615140d487850ab61f4c31980f30bf219e445584c707ea11b41e2864100662eea079c14702d6017499080ef039e02f401681a9018e040448c8130819303bc0a381cf017a00b40bd816b02e60a14064826904ca1e142fa8b5305da04c2077c0f3021e03e40e2800101de06e408c862d04fe1df440f811d27e20d9c5af411d821e53ac4fb41199626000458a86f713d203bc950895481f3073c0b581730a8a1b8407f8235017103ce000816b26421cdc079855b0002074403c8147017a01740e7817b02d615140e287d30c6603e423e86cd0db2131c0ff846d027903e6592850281e7051c0b593210ab6000403c81cf017a00b402e817b0e6e07143e980f30bee284c0c0814d0696195a079c63302d6156c000841900ba073c2a281a908fa1b3445584c1098e17cc23f8441078a040408c83a710ae08f408e407982f605ac079800102b201e4990873681e7461c0a3816b02e605e407f80f901e61e120bcc52b028e05ec0b581730a8a03dc3c287d30bd205e419180b882f303dc0a3852b02f605cc0b587850fa615140bc860f017105e62a28075039e05ac02e80f70da20cc408080c7000202f413c8b9282ef17ac6c88437082e14642b884a081ef06a407b814700ba05dc046802a82ef024c0a3c001028e05ac9908bc4828f073c0a385451309056629581498a8a02e20a3c147093e051c0dc810f00122b020a3c1d1039e05ec0b581730352195433093210b7e022c0a3826303b208ba0a3c1c5127904f6019894720dd02f605e8d19035202f402e8041005604f40468148827b07440e7814702b242547289065027a18fa0acc147001207442fd81cf0a8a3ddc832864308e246c42f0414d8e4a2d6a0a3c001017a01740e78545035214b45498045017200ac5f5808d280a2fa209fc63d07e104f6295800100ba15142af8cb708e2464c05f413386620ca436885c6826323cc9f482471a6103ce2a280750a5600042af805d02f606a40e287d300f2040405f860d0bd60e0a03cc52b0452183c03b822e806f00dc01a945a80df142428080b880a7014c2e6401f901e2ccc1848bbd16a207144fc819301e601bc525896500122a4496d801f16c22d040eb81e1013a2c8ca05811300f2059c36083208257528c073829680df025403740c582be2d9a00fc96514f22d0404e880f1666065c5b081e116462ef45a881d7038a04c40af8b6705aa2ea4095810f022e218400f8b59235203142648a7a8263259453c8b41013a203c599819716c207845918bbd16a2075c0e28a4b2816044c095cb33061227e45d480f3021e059c430878f0569047e0048be915222724407833d1501046e5b389311645038e03689ec81bf2764482823f138d036e2f880b881af1c0c26140bfa72a08a458640b98002157a03fc015007e1c6c03f40b785b6194204bc3cd22da152c3b38936812314b4a77928b0abd022e260858a810f2d6c0ea404380860e9c0238a1d00e101fe2968047000224dc99e407d86de419203cc11302ce1e3c15c402d805a01e41d48ee0805b01e477083ab1dca01f47738ee91d4a3b6c01c80791dc20e5c76f85630012178401688a90832) (q (ReplayFast.packedGroup 6 0xed41c78cf30195026600c865b090e026437c865b00021a1c36f852b09120024037801526221b6c0b5809f125a2a4406f823f11f629c204fc0010cb603f204cc099001214ac32d800100de01d436f8687002a027c4c5893b01d24f8c24386db02d603f643a80ca813f01d42a28001002a14ac32d924900de1b7c343809f037608c204fc65b00021a1c244809f160a026c2438a21021a4c4447d8b7c813f000432d868709121bdc11f848713ca4c4447d8ae68133196c000868700ea021400a81db0dbe1cac1db83f1076a01bc040838f29864ccc1bb898d001215145b6852b0bf6045c0ae8099037e1b6c07e817b012649cc2bd40998132027404f84eb129906fe2fd8001010a00540ed86df0e560edc1f883b506ee196c343806f01020e3ca61852b0012263408b815d038206fc0868649104e1f643ca929925122f020e0cb7d12de2dd437b83e328e24ba20dfc62d0c5606fc54f415d8df205740fe86c90f81057600481c1147205740c78a91012a24920e0c0150c5a0b9449781bf812603f20aec6f90c9228e4413815d10e1045e00a8117037e26bc49f89730dfa0254049892701fa2bfc26889a0837f06ac5488b8301261b1407e8bc6822f00545e989ab16fe2b1c696809301fa2f0a086c0750a820004343865b091200540ed852b24920214363877916121bdc37c85d5060226a45c38bc9022e121c5109311021a2df20ddc17b0db6121a0bfce6f020e3c02009c0010a5600dc32d8f56800f15140d480070a5a02e41d78332800f001c009854f07a213fc106817e80a723e400cc0010e6d001e00380138002073c47c8736800f07449a18019000e294435e8093038a073c47c80950daa47e49098012800f00040e8868300a6171c9848217059a089c00340538002074416681cf2612085c3418bf7000f263488280071c7500660e8805326860b340d481f70d06191c50d855b0caa006403b85db162d05fe1cf86bc82fb00542a8832282632d1c439895d016204c417382f08263290c5a48131169a0bd4178413187d637ec58e412997d6199c2638103247103ce241803681df18b414c864a81d3072496d40c9800203240748bc481930aa407480ee80ff0cf408740478d06011a017c339120604a200bc2c10cb2015a006c0170007000c00685a501e5003600180e90262000e001859b25e21c1c35080150019000e001802f002e350a001c0790ab64c840b680150e1200bc001817d0ada15a42c788b10e8e35cc31b83d50012115a017c5950b4600bc00a817c805f084c2d1859f0006008c194832b02d605b4368871b010a2db403c819716f20e5443b807f0766163406440038a5200bc1d880030e163d5a017c52929ce02c4990817d02d205b4284856d0ad2164c2ca858f02fe0e941d6916d09422634004802e82ff1c24001c33102da14a4a7381bb02fa05fc2b4858f0ade22c40018394837714a40dd859f1ead06ee19580170d5505fe198816d0a52539c0be85090ada15a43a3916d0c6e0d7c9a1417d810a1c241114131802e273423a856b097e01ba064c98d04b102fe0e8934b000208dc05f811915b102fe073890f29f6061a042c0010a5606ec06586530cb2169c10980010376032c32c85550ca61d1c01182c10cb605fc2958a1f0b4e21cc4a480bf010a05f404a80e7047a04c414b40bf82fe00040dd80cb0cb2194c3a3852b0b4e252405f80870aaa008c32d8a1f075602541d0809301ce0322043c3ed010d02fe01187630bd6155432d83cb144a468c1ae80bf130e07520ddc001056616943588023064d05fe000865d056605fa0dbd1b52352245c34a41ad87a60e5c1ea418da3ba063425581ba834f18cc2fc40e5834e03920d5c5ad0dfa1f020d3c2bb147506964a5818081b7085403780db039e19dc96d93ac826f04dc03741a3822619b430d41418e360502038cb1900e22c4a0cfcb5f1646292c4b292cb16cd01c651e84d71615003e038800f07e1010e1cd8042832f150c03c4195a42600da0c9c54100f1042e14c810a815f064c05794b30275064e06a81090e621cec09d418996ee043a0c3cc2915b106064fb89b9096e27f20bfc65d019505e604a80f282e702545e241719f6e42e4744912d22622e5c8928031150905460a8821482df2ccc16a8b2282c31e7c065415981de24f206bc61501ad053e0049338829b008433d414b8fe214620a3d2ab02950516295860a80231c1400885d90c22165a09ec8a510c104de2b98577097d04ce23f80e6824311fc511411f80120b6208ec313203104664ae823f1691040e3818899057904062aa85ce81ff392c72b8baf084e10b47298439005903e628d866681ef183c465832281e700045e282a901df043c004811f125903ae19f89c881b30024a2189d8819f185426684bc819b1984045865503b1032e5b692688193244c1e785eb0bda033a063c0eb1541015e29580b8801f015c00740bd98260fc204bc52d008a13c202dc42f1992142c2368cc300b62062048c52b1ead02262a1846c80fb0e541e940798a5202e2013cce50c2e0f940134073a97e039c016405d82c2040c09b40478c3e17fc090403f84ea134a01ec25b040a2f5201bc037007a424c7bb8009074e0004832803910ce1d2c3a987ab0f4e0fc41db8b2d007e4244429845d08524254016843f09160e146ce9076807f0ea401b403d8756) (ReplayFast.packedGroup 6 0x153c027c029005e00f60ea8035971650ca017c019009e015401e829319a623e4014834f0002016403281d1006a0b9c040802f033e0dcc56b408180021d7a02ccf95007a002403181b10ea21e1c0278319052600a473781d500da4e54137829c809f015401e829319a623e4014834f12d2246c4b192c10fda1ec41b8403d80021d7c8308029069e00040e98e6f039e3f6c7ca80c90022479c0da874b0eae438c332803d06321d3c3b690e700da0dc412887b30b921fbca308962807b53441de806d06e224ac3d988251d26193c31492f4806b0a4c439832b0652036c5ea4029800200a40408736805300a401a81d320c100d61498029219607447ed853d009e00d4195832901b600f201acf9500c607447ed829300aa334c47c82e7006a05047804035801200d40cf831d047e086402c40298112439c7ca8521001239bc01881b30e9e46ac3a8880b0e961d5c3b0875503420004865808100aa356c05082cf041a40342b286dd1fb6073c83090e300ea43a405286850d1a1a2404190e50436055c05b80bf0052039406585fd0e69032e32383370c0e1d2429c84d30e7204eca6840298c8e39bc018831900520eec0bf40bf8bfe046205bc445085e3c040bf8104814b43a48738055041a40342b28521001239bc01881b30e9e46ac3a587610b06029411f8082814b001c4b440a18112439c7ca8521001239bc01881b30ea21e4c000808100aa428410a8c190142418400890e90d1e04dc0fa82ad05c60c6439b40a18a42002401881b30e9e46ac3a8879301020c6c871807521d21a3c17182ad275a15845f04089800239bc00a8055019214a404290e91f2a07547ab80310a8a191c87186610caa1d1c28c85db0c06084c1d990a10d224392040cf95042e432c00480810112018c0e8876b1fb502267ca821700aa002473780890e961d8487180a121ce08441d0900d10524352050d0611f2a01d48748e6f01121d3c8d5876d0e961d840ea8063042e01542be80070106428418d868f049201b44fe408380aa0024106900d1052435402a820d201a00241cf837921c9020686580c921ce14840e98e6f036a1d2c3ab8891039e3f6a031c5210a4a020a02ac0631f2a02dc8738521014a403402a81d11cde02243a791ab001200045488bd90d0624f4a1080a121ca0ed43468693096e020487490a1145601d429593690162077a05bc0a5201a01540318f9503a239bc044874b0f56151400081a90766439405b8bef21aa4e2c0048a91159a12a4a1040b7800216fc2c985b0814b01549838055128a0ed4050c0a102a647e487140a180c6073c83081d1001205fc4e4405580c63e540e88e6f011206a42df8009038a015487180cd14b102260da82a10a42020e874808521cd01562df822f014205ec0b6900d00c607440419309042e3e540e79061000200243a587510ec2202c41490e300ea43a4044817f00822a8c06190e117ba0154850935b21c902260048a91120a273c0d589d6810716fc041816d045e018c0e881cf20c20d0c0f6817e8107020c04490e2810716fc041822f00c6071c0e881cf20c200040d48185014a4b5c09282bf00820ca40bf80d8814b153c031408380c6071c054921e80c716fc0048fdb1f2a01c410b92db045a08c40b6817b014a020c03180c90022074c8f38e6f009200c418e853d243e432a031d2db042e00547ca8fdb20c20754a1990cb11221d743ab87770e96053c780804100c6237481c818321c101c60008be880c703043fc88630e7d003e381812880170044031808d0002003c03a80370a5601c4005846f17a9002e00592f1277d0236283822c80e3004403a80370bf6153412d80b103aa137c17388f926de0f140388fe904e2412a031c063000201d400880370a56023400a80b7242653c4065806f1fe61e7c1458145036e115205bc001002a018c00780750a56196439b84ff045a08ac2dd80a502f608e44c382dc814f1da4a68408d802223fc0ea40638086037a007c001001e2f34008808d00c6037a046c7090e0e032a031c4df0655003e00a83a7002201d42958063014e1964074825b07e2230c47c833104264b6c0b48093072e02341d480df0f861c6c0078555016e05dc250811d017d03a606f803b0e361cfc39b40a78022032c47c879f010a14ac05c854500de0c1c03a80371eae306401d86452425018e000806311fe00440484063802201d432c86530aaa23fca7380a701f20c8c03184c11a9e1c440ea40a7802223fc0ea94e707e21b642aa8041002214ac07b80a71196313c9d8826080c70044a7385550ca6196404280750a5603e4191806306ae13040a8821505fe4c8445183f081bf00440ea40db8d9e0f02053c5550ca6196400880751686170407c409f919e0d5a03dc60d00ee0d5a008c07b0cba004429580b910d6027c32e8001039e004496d8158813f073c96d80b90a7e150c03780c91832036c10a8093035a1b3438381f502ea029c15587150591004604f80990cba14ac05c8f5d10d601ec01180c90021027e04c865d0a5602e47ae841910d61a0c064829300ea2634004912f05863edc01885e11152438c2b1839b2229026600083f080f71974000816080eb196c03786df00021a1c00a852b00ea026408f83bd090e14bc04f407580ea1b7c000865b0a8a00540ed852b249201bc395808501d208c41f8817500f6)))) (q (q (ReplayFast.packedGroup 6 0x2e4c27983f5005e00f65788962805f00042be888d251a27ec57284690fda1fa453087b10fb601b41b8896112ae10842474021819200f400c4005833616a40018001019215f42e0802f20de2d8401340038756032400281d5000a000c2a78c168007003402c8005000603240428beb00020084053876907a2005c1ce83991a0601444f840218082006c1a2934316b6018404b80c31925001600081d1001a00840218005131a0f9c96d93e2800b14a40018085019200042ca80b50dda00348cf81d100ca2fac00580d1008200144f087bf10aa0ac49f194d101ea22ea010c0c9006d000e00080030192065400080c90a5201e40c9819700de217c0068545028e03ec147802102f6012c1eb933d1319012e00080c90096013c1d280a6809700041ca800a808714a44b18001019215f40258043122a26bc0c9800d1d1a256c2d7814712a1010e021800d16dd010e064808500862fac5c040438c7214a4064855501f6017c09e804306c9017e064808517d60a9431c80fb0002008402f898d07e25344005876880bf03245f583ab09b5008600080c900824bb4144802100ae028c05e80a080af26341f8801b068a4d0a027c001072a4d0a025c647001a20ba021d1930b2a1ef201dc8ff0015005e2e080a900f900561c886bf07e1002e01a80751f6e00d40008043002e00ec13d84190016194c29585552866027c1f686230bd61602005c0010086005c13d8419009600d400a80110076155432981d10a5602e400585bf00f6014a005c01704f610640008011007619642aa852b0172124c2df804f018e1cdc1ef88d10015013e04a804f05fe0834046404f83c22e3a025c0010086005c01a8075002200ec2aa8653010a14ac12d8bc50e6e085403d8095142242e201dc52b00ea015c5b6854314d221b413d4015806a0004021803b0a5601d400b800100ae49242a1854114d209ec20c82250096005201dc1d10a56004401d89e10bda14ac04484af0f32155400881f30e6e2fa4a8180b716e100d60e98043002e033406781d100be09ec4338419009e1d2c5f2875701ba00d406f80db1121037e883842d1e1d00d648b80350909036e0278001236a036c1388b15047e255206ecfef085a3afa06dc24b085a3b4a02fc0cf03a20334021801715d63ef47578f430a4646740e187a10f521e947b187570e5e202c06d8fa1069a09bc8da8fb500be0a6411940db8086005c8ce87a10f8e2f941f686d71f69033e0218a02819b010c00482de818b05bc0629500802b3c84214912c801f0054007407b802a01ea04fc015013d032e00a8672818f00540a540c1802a040a05fc015019d02e600a8100816f005426040b5802a088a045c0150115001600a8004814b005425e40a1802a2da204bc0151669024600a8a52811300543b14083802a19e202dc01506a900ae00a802a801f185400740558236292a01cc0390d1a109c02a402380b6008c1d38e588047020c000887300b600241d58023042a2a4416384e680470d140418023011239a403a80110a56196425789210a86239450f80ec8113016c1d58e67001238742938039112e1d4c3a787a723560282041c00100b638741d38e590106392443387530f4e0044734803908ba025a041ce1d00b60e9c72c852700720a4c0488e6910ce1d4c3d38083233a0d2422e8089052d020e70e805b074e396414980911cd2219c3a791ab0ea61e9c3a587570106149c01c8e5b069a38c42a280791cce0024050c0a109f60d242fe858881070a4c0488e6904de387402d83a71cb200e45b6810f0532020c72185df014209c473391031c61028602d8841012f0ea47324083912646d414b80dd1cc1016e70e805b1cd201d4731405b8106396413d8427084210b43698e631cca398402d8296811310847318e6500b63982041c3b11cce002472f85cb0a420e6c72e91b710121d540419411052d020e9bd8e6280fb000403e4063852a2caa02fcba1181a3ed202cc00107890156141882a809f35d4210842d1e3d012633682f8808b3c8c89a8fb9224e14940634035922e104c430403185fe08f414b402f8a86049c23f80b8805327dca1f89ec8037005c00d937b152600bc014809703a900be5498971089e10f40e981708053073c4b88a93087a113c0188023008a0024017887317d6131c35c8001178a13cc39b86d5038e25dc0608123003a00a200dc01700362a4c9bd913112e21064227843d225a44942ee8031076244bc300881b0eaa44c4897851d1f6e00240d840318c8e00be2968148805344d47dc8b971679006e00b801b0086075200dc8eb26f60a4c064801105863edc898912f224a00c40aa8b97158644b200bc02f042e00a42a18055000200d4737801720c2032400881cf1f2a43a48f38fdb25b606d4024874b0eae1f1c0de826f009e117c1b184ff273a006c02f81e121c619942328b6d21c209b481c8cad0832109420e8f0110324392027c02f002e41840e7802925b6049a00bc0290526021c017805500b22d0c0f181e50b8202a401480351cde0a4c0278f9500c606d43a587c70a86005422f801721d2020c51888a701120304061903921c232b420e90e321ca050c8fc40898526013c017805500b22d0c0f18029010628c405a8f950a8600542e081e5002e43a401a80091e0205fc416850f21c221746ca40838126015202cc0290526) (ReplayFast.packedGroup 6 0x63c0008059096a4a8c3f688210026000437e80091d26272201cc0130c8e063c0008059096a4a8c3fa879d0fda2084001800f068224cc1238029007200de01982d312ad000602c8001001e00240328013006e011c01e88730076043a01ec2e705e601446fd80568077004c00480650002003c01b804b28ee1fbc393804900aa00ec0098001001e002401b8047007a012c026804900aa015ca3b87eb0e7601140358067271e51cc98f8043020e034c0888895035e094c13e805305463daa024c001001e0024032817919a500f6000800f059e21cc087804b009a01b400994770fde1c9c0048065006e011c000800f009a00ec02f8cd3052600f4a64403b809a2d4c027809b14b500de000800f002601340cc800900ca23e43a6815f0526043c02580570df251dc3f687ef0fea1ccc393803700762ec401ec16514b500ee02680ad0546014c085812f0ba500de0af805700120194000800f00961d3408782f50026018c9c7890d008500ce1778032803f01845b0400180260c6400480650006007c000943e803f0c64149805d003e0062000c2cf000200ce0308214802b0044526401380fa00f401d8037167e004c024896313ee00540c4880f15ad00560248013052623e45b18075149200ec4b1932110e61c240b682e71642020c589823f01e22b745a181d7256e1e343c787330faa1cf403d8b47004a04840368b4f06c2114c318846100660054952810880eb2304009403b92c606444fb403792c6027402485ad00260a4c01b8b2119a6292447c8b6314ca1bc4042866d02260c2c01d827704ea059c15b403b8cda0c2c26c80770f2209cc998403796a600ea009c0130092258c01d803d101e0aa4589807f13ed004e01b801312c601b44fb4037810e00dc9628141065a00f201bc087009201644b18037000e2d8c00581d1007a0264004825b01624b6c54782e700e9021e0248963021e091c007804912c627dc19e80859626020e407803a80fb0024547407b855a1a0c5248a650226141203bc18b0345006e20c80e70c8e006c53184b3120623cc2ff9241047e18b40c3880f00ed01e64f580d5147d01dea3489e880ab01540244075847e00ec006c00d10a228d2020c041008d000600080c480ab000402a400d8002003200ac001002901be000813080cb00045484063800204aa00fc001003d00ce000803280c30004143403d800200f202fc00114b901760008ce480af0004525405380022c52028c0011645013e0008ade809b00044b2404b800227e2024c00116bd011e0008b66808b000445b404380022d62011c0010045010612389688077000448340398bfe13ca014c0011789008e5718969047e2d9a009c0591c9a004c1d38e4a8027004c0018e548027386c0098023041617841a28028802700ec70d80411ca64f0c71b80390026395a020c03b0afa01040098e1b12f6395c12a87a90eaa1c7401193c30a1a1782020c041068a004c5d74041887200ee1a28009005a386c7258013293a395a014c01301fd003e000895901c61cdc5e28b31001e080c42584ef00521fa459487db169600ec0b98a4080772ccc4258b3106e60d3c98486bf027e0ddc59784ab092100a6598800f0406212c27787ef0e4e256404e80b2801f256437c86f3021e2cdc007803b0002237c1498027059e00a2007c00700221c0c33386330c72000400184c70d6a288c01d815f001e039c526840f11be03cc031804d07460cba01dc001007a057c4328027059e00441f3800300761c04123855d014a12940b18a4a8077057c520800302be219401382cf0022157405284a5006a1bf4599403587ce058a003c0090076004400180a5000e009c351858a800f000c00893df00020f143a6815f0cca1cdc2e083f1000e47e401a81d48077057c0018a8f125a0f9c01d855d178900ee5158027059e004400082eb15222a0c05286fd0226129437280bf297d00be06a9250804f00440018a1a80231854017800300220ba405c40118076009c30686130ca612ec03b869f00221c0c0298a7e8077194c01d84ba805f184c306802f077e01dc39b803b8e9a16fa017c69d0645009e3068613077e05f2007c4cd001d008616b80488037106402340138022004a00bc003129d00365918ad3047e255a002c4b500ba02ba001c005000600044e6856f07c200340648009127a2f345eb8b4309fe07441f880570ed20362002c0050192000c00086ab25e22f12002c003019616fc0604003875600041e285a300060004064803b1ead000e06480030426096a001c0270006120c00087370006195433087470112008410880030002005c1f8898d0076106429481f707620ecc00d800503fd006e9bd801b0bc20b32013c021000619543308747011211fc5818019054e005c04280931a3200041f8898d033607dc064857d0daa14c42d4802705bd0086010802f0db2000c32a86610e8e022404280c9010e11fc23281a7042213fc049809507620ecc466936b08e500be2d280030cc2000432a8747010a155429486470192096c669931d041e05a427f80870a8e0f0c23f84650266024411b84d500b20112010c0030caa19843a38089010a155429485a5000203242c585670106008412d8cd3041e1c440ea83ed076223fc23f813109aa0142010c0030aaa14a42c580830cd2022c1a785a500020164010815b0336)) (q (ReplayFast.packedGroup 6 0x4e456982e7042a0cac0f380258d9e03ec0a680930055007600582d10001006e00582a30102001c00d80950029006e0008013096e08fc004c00b0002004c0048ad0802b002c000823f1469002e012800700360bd400584a5012a005402c8013003a293c2558b5d101e00b458c810f239627f200ec007001612940128095003a004c25b801b05ea005402c880f147a00b408791cb030100b6990816902da45f42ad87d28037002c0128007012a005402c8013003623e412d82050302043c0dc91f1101e2c6425b8afa802b129400380050026290c25584b7168a00545a6401b804a21cc0038003004a00a40878293000e002c04a81a50025005633a81348017002c000880f0029002e00380050006002c588801b16320094014c2f523f605b40558bab0ce218643e94025802a000200dc00b003628f4010c095000d006e00980010016001c123800f16a62144585400b8002002c00ac247001d002e0038b53002600048fb87eb0e761fb43bf8199000a016400d800b002a043c384874d11864c8403782a902da009409080210c622d545228515163d00860038b530026066400091f70fda1dfc3f5873b0036002c00a810f0e9a230c002806f05524c840b68709004a04840108b55148a214458f4021802600048fb87ed0efe006c0038b5303321fac39d800b002a043c3a688c310e60b3c01080f105021f5402c88a100522c9c3178a4e805302ec009800123ee1fac40b87ed0f62001437e8059005228fc99d806d117615fc27c83748053004c0cc80010dfa00d2010c013000247dc3f5873b033227ac4fe8139137100560e3800700b2004c00191f1002a06741798cd3264e08541498625044e4c8c047805b13e5005602c8647000e2d4c57c8afb02722cec0e788f88017006c009800123ee1fa40038059002a002c0874015861a0164009862d23e20052005d2db0015006e003805903724b6c00d800b91860aa40ea8099258a002a00dc1b9061a004c00091f70fd2043c3168009002b001c96d8b53000a004c00086fd000627ac4f889ef0b5a147c26989fd0cde0bd42a4949913e900268fb87ed10421bf47494007801224b44e4806d001200044968015000e003c02c823f11de203c53740158012004c4968001002a016437e801b1456001c00789c903324a6c4394015802a006e003800f00b2002403880b100350056003800f00b200240098003145603842558707151a0054038801b901e2962003c009125a091c00040058012006c0038a6f000a28ac0098021001e02c48fe880f021e2a540758a808043000400480072849005e5b08b6e800f02540008007001e00140164007812a001400d8a3516a628fc0048017021e001c527866d002626e40108001123647dc3f687b10e66066402c8873101e0b3c51e921101e21274036842d06e9005e0098005012a26e40108001123647dc3f68821003628d402c880f147a2bec19f8299106206e452785fb002e1522010c0050026129425984a7005200bc0108095149d00be01480050002003c04a802d848e246a014c013096600140048a2b02be2a52010c1350cea057c523401b8002001400d823f012a246a00dc00100122b3a003c0270e9a0bdc51540058036043c0028217000e00843a6807080430014000823f0042004c25a818f0002016495187eb0e7604b420c803312d1008600d810f000a001c0048021125a008e17388728043001400fc23f0001001e10b8018800b004c0c7800100b212d495187f50f3a000c0028007001e07741fd82470052004601b8040800f001400380090036043c0968419055201ca003c01b021e0aa409684190036043c00380e716a61d340028013031e000402c84b525461fac39d825b005a0b3c03c92c9005d001e00d810f001229bc3a68020800b0a4c0118007000a003c0008419048e04b4073829311e62dbc00f8030800b0a4c003801b021e004c0c7800100b212d495187eb0e7604b420c801116a6096c167802f000a00ce4ab88f310f900be593802f13f90016407801b021e0a4c008825b059e2d4c009818f0002016425a92a30fd21e2437e8005145a27a44f589ef061a044c336932f0b5a00fa002c01b021e0a4c008825b059e2d4c009818f0002016425a92a30fd61cec5a181d712da00144f54011852600441678009125a004c51689c88023006c12d810e800f006c0878013031e000402c84b525461fa43ed80090006009c38180070022005451180330e9a0bac5468a8b10722a0a019c013031e000402c84b525461fa43ed8003001e091c014803312c2257c41c89568047006c087800914de00843a6801880432b8c00080590026063c25a92a31286006c08784190fd61cec0048a6f048e003c096887305ce061c43e8ad2803700f401d82930c8e04b4010882f000223e400d8968804300f401d82930072004c0c7800100b212d495187eb102e04b4123800f11f2008400d80228043203c5a98b1900422c2a01ec03b0072002454080090c8e01c4407943c807700e40008009007624b45408247001e203c038403b807600e40008059002601a4040880f13d100ee009818f0002016425a92a30fea1e74001800f0076541412380368077016400981dd008100e6009818f0002016425a92a30fda208409686fd007200eca1d82930002016400988f92396006c4fe403b8026) (q (ReplayFast.packedGroup 3 0x2c087818f12861adc4aa91f1043a174a006c00b021e004c00480211236001c0008059000637ec4ab82e7042a079c484869712aa0a8c012832a8017004c00480211236001c02c800b12d237ec4ab800d0046003a006c00900b2004c18c81dd00320184149801680170024010891b000a257400380590026000c3a6802701ae003c1678961031a4f72004c00b0032007c006800b000e0164009800315c61d3417a810f13be51dc3f686b710422b4400480ef094a133a006c00b000e004c0008015021e230c43982e7003e003200ac00100b2004c00e94770fd61cec00d80072396334c00581990006005425b823f15a2) (ReplayFast.packedGroup 2 0xb000a0c6400980090042246c0c780070002016400186c30fea1e7497580112a11002e00283190016002441740058012001c007800512ba00344b48015000600a200ac009001a25a400389090026000437e80590042246c002895d121a25845f887f5022a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33236 : (runProg 6 (evenMask 217) (s33236,get4 s33236 0) p33236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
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
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h44 h70 h72 h76 h82 h84 h88 h90 h100 h102 h112 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33236 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,Z7434,(R u1 Z3 1)⟩,⟨Z1083,(R Z4986 u76 76),Z1083,Z1083⟩,⟨Z2110,Z6006,Z2110,Z2110⟩,⟨Z2986,Z6710,Z2986,Z2986⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4260 u26 26) u90 90),(R Z7668 u44 44),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1367,(R (R Z5327 u26 26) u90 90),Z1367,Z1367⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z6200 u82 82),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R u127 Z3166 127),(R Z6858 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4726,Z7776,(R Z562 u76 76)⟩,⟨Z1550,Z5496,Z1550,Z1550⟩,⟨(R u113 Z2526 113),(R Z6430 u44 44),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3274 63),Z7130,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4855 u72 72) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1896 u38 38),(R Z5649 u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2768,Z6571,Z2768,Z2768⟩,⟨Z3578,(R Z7239 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,Z7468,(R u65 Z28 65)⟩,⟨Z1141,(R (R Z5051 u76 76) u112 112),Z1141,Z1141⟩,⟨Z2144,(R Z6103 u82 82),Z2144,Z2144⟩,⟨(R Z3015 u90 90),(R Z6755 u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4378 u26 26) u90 90),Z7690,(R u79 Z340 79)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5350,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2345,(R Z6227 u82 82),Z2345,Z2345⟩,⟨Z3212,(R Z7037 u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z656 79),(R Z4763 u72 72),(R Z7811 u44 44),(R u79 Z656 79)⟩,⟨Z1629,(R (R (R Z5528 u26 26) u90 90) u112 112),Z1629,Z1629⟩,⟨(R u49 Z2548 49),Z6468,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3352,(R Z7153 u44 44),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4892 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 (R u70 Z1960 70) 102),Z5822,(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R u102 Z2796 102),Z6603,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3632,(R Z7258 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3994 u26 26) u72 72) u90 90),Z7596,(R u70 (R u65 Z66 65) 70)⟩,⟨(R u24 Z1196 24),(R (R Z5104 u26 26) u90 90),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2173,Z6138,Z2173,Z2173⟩,⟨(R u127 Z3062 127),Z6806,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4420 u26 26) u90 90),Z7721,(R u65 Z440 65)⟩,⟨Z1482,(R Z5408 u112 112),Z1482,Z1482⟩,⟨(R u102 Z2379 102),(R Z6276 u44 44),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3232 63),(R Z7063 u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z703,(R Z4798 u72 72),Z7839,Z703⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5563 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6515 u44 44),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3460,(R Z7178 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z4917 u76 76) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2006,(R Z5857 u112 112),Z2006,Z2006⟩,⟨(R u127 Z2852 127),(R Z6635 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3684,(R Z7279 u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4076 u76 76),Z7645,(R u65 Z130 65)⟩,⟨Z1277,(R Z5183 u112 112),Z1277,Z1277⟩,⟨(R Z2212 u44 44),Z6167,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u116 Z3114 116),Z6833,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z503,(R Z4634 u112 112),Z7748,Z503⟩,⟨(R Z1521 u26 26),(R (R Z5429 u26 26) u90 90),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6331 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),Z7111,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4821 u26 26) u72 72) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1813 u100 100),(R (R (R Z5582 u26 26) u90 90) u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2700,Z6544,Z2700,Z2700⟩,⟨Z3517,(R Z7217 u82 82),Z3517,Z3517⟩⟩,⟨⟨Z1051,(R Z4953 u76 76),Z1051,Z1051⟩,⟨Z2039,Z5959,Z2039,Z2039⟩,⟨(R u49 Z2927 49),Z6668,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3745,Z7360,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3817,Z7444,(R u1 Z9 1)⟩,⟨(R u24 Z1091 24),(R (R Z4998 u76 76) u112 112),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2121,(R Z6011 u44 44),Z2121,Z2121⟩,⟨(R Z2990 u26 26),Z6736,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u70 Z281 70),Z4312,(R Z7673 u44 44),(R u70 Z281 70)⟩,⟨Z1388,(R (R Z5333 u26 26) u90 90),Z1388,Z1388⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6206 u82 82),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3188,(R Z6864 u44 44),Z3188,Z3188⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R (R Z4737 u26 26) u72 72) u76 76) u90 90),(R Z7782 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5506,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),Z6444,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),Z7135,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4878 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1901 102),(R Z5703 u112 112),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2778 u38 38),Z6580,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3589,(R (R Z7243 u44 44) u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,Z7473,(R u65 Z32 65)⟩,⟨Z1168,Z5073,Z1168,Z1168⟩,⟨Z2154,Z6108,Z2154,Z2154⟩,⟨(R u63 Z3023 63),(R (R Z6759 u44 44) u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4396 u26 26) u90 90),Z7695,(R u79 Z346 79)⟩,⟨(R u84 Z1438 84),Z5370,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2351,(R Z6232 u82 82),Z2351,Z2351⟩,⟨Z3216,(R Z7043 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z660 79),(R Z4767 u72 72),Z7821,(R u79 Z660 79)⟩,⟨(R Z1653 u88 88),(R (R Z5534 u26 26) u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6486,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3412,(R Z7158 u44 44),Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4898 u72 72) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 (R u70 Z1965 70) 102),Z5831,(R u102 (R u70 Z1965 70) 102),(R u102 (R u70 Z1965 70) 102)⟩,⟨Z2806,(R Z6611 u44 44),Z2806,Z2806⟩,⟨Z3641,(R Z7264 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4008 u72 72),Z7612,(R u1 Z91 1)⟩,⟨(R u24 (R Z1203 u20 20) 24),(R (R (R Z5111 u26 26) u90 90) u112 112),(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨Z2177,Z6144,Z2177,Z2177⟩,⟨(R (R Z3092 u44 44) u52 52),Z6818,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4456 u112 112),Z7733,(R u65 Z449 65)⟩,⟨Z1496,(R Z5414 u112 112),Z1496,Z1496⟩,⟨(R u102 Z2383 102),Z6290,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3241 63),Z7072,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z709,(R Z4806 u72 72),Z7851,Z709⟩,⟨(R Z1737 u38 38),(R (R Z5569 u26 26) u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2633 113),Z6527,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3467,(R Z7186 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u84 Z950 84),(R (R (R Z4938 u26 26) u76 76) u90 90),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2016,(R Z5863 u112 112),Z2016,Z2016⟩,⟨(R u24 Z2874 24),Z6647,(R u24 Z2874 24),(R u24 Z2874 24)⟩,⟨Z3699,(R (R Z7285 u44 44) u82 82),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4098 u76 76),Z7650,(R u36 Z150 36)⟩,⟨(R Z1285 u90 90),(R Z5188 u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2219,(R Z6172 u82 82),Z2219,Z2219⟩,⟨Z3124,Z6838,Z3124,Z3124⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4652,Z7753,(R (R Z509 u76 76) u90 90)⟩,⟨Z1529,Z5440,Z1529,Z1529⟩,⟨(R Z2476 u44 44),Z6343,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3262 127),Z7116,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4825 u26 26) u72 72) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1819 36),(R (R Z5586 u26 26) u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2727 113),(R Z6550 u44 44),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3545,(R Z7226 u82 82),Z3545,Z3545⟩⟩,⟨⟨Z1058,(R (R (R Z4966 u26 26) u76 76) u90 90),Z1058,Z1058⟩,⟨(R u36 Z2049 36),(R Z5964 u82 82),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2943 113),(R Z6674 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3758,(R Z7378 u44 44),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3831,Z7449,(R u65 Z20 65)⟩,⟨(R u70 Z1112 70),(R Z5010 u76 76),(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2131,Z6016,Z2131,Z2131⟩,⟨Z2997,Z6742,Z2997,Z2997⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z4327,(R Z7678 u44 44),(R u102 (R u70 Z291 70) 102)⟩,⟨Z1393,(R (R Z5337 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2319,(R Z6212 u82 82),Z2319,Z2319⟩,⟨Z3196,(R Z6869 u44 44),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4747 u72 72) u76 76) u112 112),Z7792,(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5514 u26 26) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),Z6448,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,Z7143,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z763 15),(R Z4882 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1951 102),Z5737,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2783,Z6586,Z2783,Z2783⟩,⟨Z3596,(R Z7248 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R Z7573 u44 44),(R u1 Z38 1)⟩,⟨(R Z1180 u88 88),(R Z5084 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2164,Z6124,Z2164,Z2164⟩,⟨(R u63 Z3037 63),Z6768,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u24 Z373 24),(R (R (R Z4406 u26 26) u90 90) u112 112),Z7703,(R u24 Z373 24)⟩,⟨Z1464,Z5392,Z1464,Z1464⟩,⟨Z2358,Z6255,Z2358,Z2358⟩,⟨Z3221,(R Z7047 u82 82),Z3221,Z3221⟩⟩,⟨⟨Z683,(R Z4788 u72 72),(R Z7826 u44 44),Z683⟩,⟨(R Z1657 u88 88),(R (R (R Z5538 u26 26) u90 90) u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2573 113),Z6494,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3433,(R Z7163 u44 44),Z3433,Z3433⟩⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R Z4902 u72 72),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u102 (R u70 Z1969 70) 102),Z5835,(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨(R u127 Z2834 127),Z6623,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3654,(R Z7270 u82 82),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4038 u72 72),(R Z7625 u44 44),(R u65 Z115 65)⟩,⟨(R u24 (R Z1208 u20 20) 24),(R Z5123 u112 112),(R u24 (R Z1208 u20 20) 24),(R u24 (R Z1208 u20 20) 24)⟩,⟨Z2182,(R Z6151 u44 44),Z2182,Z2182⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z6824 u44 44),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨Z459,(R Z4500 u112 112),Z7739,Z459⟩,⟨Z1502,(R (R Z5418 u26 26) u90 90),Z1502,Z1502⟩,⟨Z2393,Z6306,Z2393,Z2393⟩,⟨(R u127 Z3250 127),Z7096,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u70 Z714 70),(R Z4811 u72 72),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u36 Z1770 36),(R (R Z5574 u26 26) u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u116 Z2678 116),Z6535,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3493,(R Z7193 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z4945 u76 76),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z2027,Z5868,Z2027,Z2027⟩,⟨(R u116 Z2891 116),Z6652,(R u116 Z2891 116),(R u116 Z2891 116)⟩,⟨Z3706,(R Z7292 u82 82),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z4108 u76 76) u112 112),(R Z7655 u44 44),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1343,Z5314,Z1343,Z1343⟩,⟨Z2230,(R Z6184 u82 82),Z2230,Z2230⟩,⟨(R u127 Z3151 127),Z6842,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4664,Z7758,(R u15 Z518 15)⟩,⟨Z1536,(R Z5460 u112 112),Z1536,Z1536⟩,⟨(R u49 Z2509 49),Z6404,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),Z7120,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4835 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z5605,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R u113 Z2738 113),Z6555,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3551,(R Z7230 u82 82),Z3551,Z3551⟩⟩,⟨⟨Z1072,(R (R (R Z4972 u26 26) u76 76) u90 90),Z1072,Z1072⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),Z5990,(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨(R u113 Z2953 113),(R Z6684 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3762,(R Z7388 u44 44),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3848,(R Z7456 u44 44),(R u65 Z24 65)⟩,⟨(R u24 Z1130 24),(R Z5046 u76 76),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2136,Z6026,Z2136,Z2136⟩,⟨Z3008,(R Z6749 u82 82),Z3008,Z3008⟩⟩,⟨⟨Z300,(R (R Z4370 u26 26) u90 90),Z7684,Z300⟩,⟨Z1404,Z5344,Z1404,Z1404⟩,⟨Z2340,(R Z6218 u82 82),Z2340,Z2340⟩,⟨Z3201,(R Z6876 u44 44),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z645 79),(R Z4753 u72 72),Z7801,(R u79 Z645 79)⟩,⟨Z1606,(R (R Z5520 u26 26) u90 90),Z1606,Z1606⟩,⟨(R u113 Z2540 113),Z6458,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,Z7148,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z767 15),(R Z4887 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1956 102),Z5750,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2792,Z6596,Z2792,Z2792⟩,⟨Z3616,(R (R Z7252 u44 44) u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,Z7590,(R u1 Z45 1)⟩,⟨(R u24 Z1186 24),Z5095,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2169,Z6132,Z2169,Z2169⟩,⟨(R u127 Z3051 127),Z6782,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4412 u26 26) u90 90),(R Z7713 u44 44),(R u1 Z415 1)⟩,⟨Z1471,(R Z5399 u112 112),Z1471,Z1471⟩,⟨Z2367,Z6271,Z2367,Z2367⟩,⟨Z3226,(R Z7052 u82 82),Z3226,Z3226⟩⟩,⟨⟨(R Z695 u6 6),(R Z4794 u72 72),(R Z7833 u44 44),(R Z695 u6 6)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5559 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2608 49),Z6508,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3451,Z7169,Z3451,Z3451⟩⟩,⟨⟨Z917,(R (R (R Z4907 u26 26) u76 76) u90 90),Z917,Z917⟩,⟨Z1978,(R Z5847 u112 112),Z1978,Z1978⟩,⟨(R u127 Z2846 127),Z6628,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3666,(R Z7274 u82 82),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4060 u76 76),(R Z7638 u44 44),(R u65 Z126 65)⟩,⟨(R Z1259 u26 26),(R Z5168 u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2186,Z6162,Z2186,Z2186⟩,⟨(R u116 Z3108 116),Z6829,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R Z483 u26 26),Z4544,(R Z7743 u44 44),(R Z483 u26 26)⟩,⟨Z1514,(R (R Z5424 u26 26) u90 90),Z1514,Z1514⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6323,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3254 127),Z7107,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z720,(R (R (R Z4815 u26 26) u72 72) u90 90),Z720,Z720⟩,⟨Z1791,(R (R Z5578 u26 26) u90 90),Z1791,Z1791⟩,⟨(R u116 (R u84 Z2686 84) 116),Z6540,(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,⟨Z3500,(R (R Z7197 u44 44) u82 82),Z3500,Z3500⟩⟩,⟨⟨Z1025,(R Z4949 u76 76),Z1025,Z1025⟩,⟨(R u36 Z2035 36),(R Z5887 u82 82),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2909 u88 88),Z6658,(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3722,Z7351,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4132,Z7663,(R u1 Z213 1)⟩,⟨Z1355,(R Z5323 u112 112),Z1355,Z1355⟩,⟨Z2238,(R Z6195 u82 82),Z2238,Z2238⟩,⟨(R u127 Z3162 127),Z6847,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4696 u112 112),Z7764,(R u79 Z551 79)⟩,⟨Z1546,Z5489,Z1546,Z1546⟩,⟨(R u49 Z2515 49),Z6416,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3270 63),Z7124,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4851 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1891,Z5642,Z1891,Z1891⟩,⟨(R u113 Z2745 113),Z6564,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3560,(R Z7234 u82 82),Z3560,Z3560⟩⟩,⟨⟨(R u24 Z1077 24),(R (R (R Z4976 u26 26) u76 76) u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2105,Z5995,Z2105,Z2105⟩,⟨Z2961,Z6695,Z2961,Z2961⟩,⟨Z3769,Z7423,Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3813,Z7435,(R u1 Z4 1)⟩,⟨Z1085,(R (R Z4987 u76 76) u112 112),Z1085,Z1085⟩,⟨Z2112,Z6007,Z2112,Z2112⟩,⟨(R Z2987 u26 26),Z6711,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z232 65),Z4288,Z7669,(R u65 Z232 65)⟩,⟨Z1371,(R (R Z5328 u26 26) u90 90),Z1371,Z1371⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6202 u82 82),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3177,Z6859,Z3177,Z3177⟩⟩,⟨⟨Z568,(R (R Z4733 u72 72) u76 76),(R Z7777 u44 44),Z568⟩,⟨(R Z1551 u90 90),(R Z5499 u112 112),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2527 113),(R Z6431 u44 44),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3291 127),Z7131,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4856 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1897,Z5650,Z1897,Z1897⟩,⟨Z2775,Z6574,Z2775,Z2775⟩,⟨Z3579,(R Z7240 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R Z7469 u44 44),(R u65 Z29 65)⟩,⟨Z1142,(R (R Z5052 u76 76) u112 112),Z1142,Z1142⟩,⟨Z2145,(R Z6104 u82 82),Z2145,Z2145⟩,⟨(R Z3016 u90 90),(R Z6756 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4380 u26 26) u90 90),Z7691,(R u79 Z341 79)⟩,⟨(R u84 Z1425 84),Z5351,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2347,(R Z6228 u82 82),Z2347,Z2347⟩,⟨Z3213,(R Z7038 u82 82),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4764 u72 72) u112 112),Z7814,(R u79 Z657 79)⟩,⟨Z1644,(R (R Z5529 u26 26) u90 90),Z1644,Z1644⟩,⟨(R u49 Z2549 49),Z6472,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3392,Z7154,Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4894 u72 72) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1961 102),(R Z5824 u112 112),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u102 Z2798 102),Z6604,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3635,(R (R Z7260 u44 44) u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3996 u26 26) u72 72) u90 90),(R Z7600 u44 44),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u24 Z1197 24),(R (R Z5108 u26 26) u90 90),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2174,Z6140,Z2174,Z2174⟩,⟨(R u127 Z3063 127),Z6807,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4426,(R Z7725 u44 44),(R u65 Z441 65)⟩,⟨Z1490,Z5411,Z1490,Z1490⟩,⟨Z2380,Z6278,Z2380,Z2380⟩,⟨(R u63 Z3233 63),Z7064,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z704,(R (R (R Z4799 u26 26) u72 72) u90 90),(R Z7844 u44 44),Z704⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5564 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6518,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3462,(R Z7181 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R Z941 u20 20),(R Z4918 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2009,(R Z5858 u112 112),Z2009,Z2009⟩,⟨Z2855,(R Z6636 u44 44),Z2855,Z2855⟩,⟨Z3686,(R Z7281 u82 82),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z139,(R Z4078 u76 76),Z7646,Z139⟩,⟨Z1280,Z5185,Z1280,Z1280⟩,⟨(R Z2214 u44 44),Z6168,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u116 Z3115 116),(R Z6834 u44 44),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4636 u112 112),(R Z7749 u44 44),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1522 u26 26),(R (R Z5430 u26 26) u90 90),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6334,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),Z7112,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R (R Z4822 u26 26) u72 72) u90 90) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1814 u100 100),(R (R (R Z5583 u26 26) u90 90) u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2706 49),Z6546,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3519,(R Z7220 u82 82),Z3519,Z3519⟩⟩,⟨⟨Z1052,(R Z4955 u76 76),Z1052,Z1052⟩,⟨Z2040,Z5960,Z2040,Z2040⟩,⟨(R u49 Z2930 49),Z6670,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3746,Z7361,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,Z7445,(R u1 Z12 1)⟩,⟨Z1094,(R Z5007 u76 76),Z1094,Z1094⟩,⟨Z2122,(R Z6012 u44 44),Z2122,Z2122⟩,⟨(R Z2991 u26 26),Z6737,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),(R (R Z4314 u26 26) u90 90),Z7674,(R u102 (R u70 Z282 70) 102)⟩,⟨Z1389,(R (R Z5334 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2295,(R Z6207 u82 82),Z2295,Z2295⟩,⟨Z3192,Z6865,Z3192,Z3192⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4738 u72 72) u76 76),(R Z7787 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5509 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),Z6445,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3299 127),Z7136,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4879 u72 72) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1905 102),(R Z5728 u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2779 u38 38),(R Z6582 u44 44),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3591,(R Z7244 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R Z7479 u44 44),(R u65 Z34 65)⟩,⟨(R Z1176 u88 88),(R (R Z5074 u26 26) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2155,Z6110,Z2155,Z2155⟩,⟨(R u63 Z3024 63),(R Z6760 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4400 u26 26) u90 90),Z7696,(R Z349 u72 72)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5371,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2352,Z6242,Z2352,Z2352⟩,⟨Z3218,(R Z7044 u82 82),Z3218,Z3218⟩⟩,⟨⟨Z669,(R Z4784 u72 72),Z7822,Z669⟩,⟨(R Z1654 u88 88),(R (R Z5535 u26 26) u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6488,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3417,Z7159,Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4899 u72 72) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 (R u70 Z1966 70) 102),(R Z5832 u112 112),(R u102 (R u70 Z1966 70) 102),(R u102 (R u70 Z1966 70) 102)⟩,⟨(R u63 Z2811 63),(R Z6612 u44 44),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3642,(R Z7265 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4018 u72 72),(R Z7613 u44 44),(R u1 Z92 1)⟩,⟨(R u24 (R Z1204 u20 20) 24),(R (R Z5112 u26 26) u90 90),(R u24 (R Z1204 u20 20) 24),(R u24 (R Z1204 u20 20) 24)⟩,⟨Z2178,Z6146,Z2178,Z2178⟩,⟨(R Z3094 u44 44),Z6819,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),Z4458,Z7734,(R u65 Z450 65)⟩,⟨Z1497,Z5415,Z1497,Z1497⟩,⟨Z2384,Z6292,Z2384,Z2384⟩,⟨(R u63 Z3247 63),(R Z7077 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z710,(R Z4807 u72 72),Z710,Z710⟩,⟨(R u102 Z1756 102),(R (R Z5570 u26 26) u90 90),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2634 113),Z6530,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3488,(R Z7190 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u84 Z951 84),(R Z4939 u76 76),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2022,(R Z5864 u112 112),Z2022,Z2022⟩,⟨(R u24 Z2875 24),Z6648,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3701,(R (R Z7286 u44 44) u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z152,(R Z4100 u76 76),Z7651,Z152⟩,⟨(R Z1286 u90 90),(R Z5189 u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2223,(R Z6174 u82 82),Z2223,Z2223⟩,⟨(R u63 Z3127 63),Z6839,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z510 u90 90),Z4656,(R Z7754 u44 44),(R Z510 u90 90)⟩,⟨Z1530,Z5442,Z1530,Z1530⟩,⟨(R Z2477 u44 44),Z6346,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3263 127),Z7117,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4827 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1822 36),(R Z5594 u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2731 113),(R Z6551 u44 44),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3546,(R Z7227 u82 82),Z3546,Z3546⟩⟩,⟨⟨Z1064,(R (R (R Z4967 u26 26) u76 76) u90 90),Z1064,Z1064⟩,⟨Z2050,Z5980,Z2050,Z2050⟩,⟨(R u113 Z2946 113),(R Z6675 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3759,Z7379,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3842,Z7451,(R u65 Z21 65)⟩,⟨(R u70 Z1122 70),(R Z5034 u76 76),(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z2133,Z6022,Z2133,Z2133⟩,⟨Z3002,(R Z6743 u44 44),Z3002,Z3002⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z4328,(R Z7680 u44 44),(R u102 (R u70 Z292 70) 102)⟩,⟨Z1394,(R (R Z5338 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2326,(R (R Z6214 u44 44) u82 82),Z2326,Z2326⟩,⟨Z3197,Z6870,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4748 u72 72) u76 76),Z7797,(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5517 u26 26) u90 90) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z6454,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3321,Z7144,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z764 15),(R Z4884 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1952 102),Z5740,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u102 Z2787 102),Z6587,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3602,(R Z7249 u82 82),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,Z7577,(R u1 Z39 1)⟩,⟨Z1181,Z5087,Z1181,Z1181⟩,⟨Z2165,Z6126,Z2165,Z2165⟩,⟨(R u127 Z3045 127),(R Z6774 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z375 u6 6),(R (R (R Z4408 u26 26) u90 90) u112 112),Z7705,(R Z375 u6 6)⟩,⟨Z1465,Z5394,Z1465,Z1465⟩,⟨Z2360,Z6256,Z2360,Z2360⟩,⟨Z3222,(R (R Z7048 u44 44) u82 82),Z3222,Z3222⟩⟩,⟨⟨Z690,(R Z4791 u72 72),Z7828,Z690⟩,⟨Z1659,(R (R Z5539 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u113 Z2575 113),Z6495,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3434,(R Z7165 u44 44),Z3434,Z3434⟩⟩,⟨⟨(R Z887 u20 20),(R Z4903 u72 72),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 (R u70 Z1970 70) 102),(R Z5839 u112 112),(R u102 (R u70 Z1970 70) 102),(R u102 (R u70 Z1970 70) 102)⟩,⟨(R u127 Z2837 127),Z6624,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3656,(R Z7271 u82 82),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4040 u72 72),(R Z7626 u44 44),(R u65 Z116 65)⟩,⟨Z1235,Z5141,Z1235,Z1235⟩,⟨Z2183,(R Z6152 u44 44),Z2183,Z2183⟩,⟨(R u116 Z3099 116),Z6825,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z460,Z4502,Z7740,Z460⟩,⟨Z1503,(R (R Z5419 u26 26) u90 90),Z1503,Z1503⟩,⟨(R u102 Z2394 102),Z6310,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3251 127),Z7100,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u70 Z715 70),(R Z4812 u72 72),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u36 Z1771 36),(R (R Z5575 u26 26) u90 90),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u116 (R u84 Z2680 84) 116),Z6536,(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨Z3495,(R Z7194 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z4946 u76 76),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2028,(R Z5869 u112 112),Z2028,Z2028⟩,⟨(R u116 Z2896 116),(R Z6654 u44 44),(R u116 Z2896 116),(R u116 Z2896 116)⟩,⟨Z3716,Z7331,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z194,(R Z4110 u76 76),Z7658,Z194⟩,⟨Z1344,Z5315,Z1344,Z1344⟩,⟨Z2235,(R Z6186 u82 82),Z2235,Z2235⟩,⟨(R u127 Z3152 127),(R Z6843 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4678 u112 112),(R Z7759 u44 44),(R u15 Z519 15)⟩,⟨Z1540,Z5461,Z1540,Z1540⟩,⟨(R u49 Z2510 49),Z6410,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),Z7121,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4836 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z5628 u112 112),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u113 Z2739 113),Z6556,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3553,(R Z7231 u82 82),Z3553,Z3553⟩⟩,⟨⟨Z1074,(R (R (R Z4973 u26 26) u76 76) u90 90),Z1074,Z1074⟩,⟨Z2083,Z5991,Z2083,Z2083⟩,⟨(R u113 Z2955 113),(R Z6686 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3763,(R Z7390 u44 44),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3849,Z7459,(R u65 Z25 65)⟩,⟨(R u24 Z1133 24),(R (R Z5047 u76 76) u112 112),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2141,Z6027,Z2141,Z2141⟩,⟨Z3012,(R Z6752 u82 82),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4372 u26 26) u90 90),Z7687,(R u15 Z308 15)⟩,⟨Z1413,Z5345,Z1413,Z1413⟩,⟨Z2342,(R Z6219 u82 82),Z2342,Z2342⟩,⟨Z3208,Z6879,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4754 u26 26) u72 72) u90 90),Z7802,(R u79 Z646 79)⟩,⟨(R u24 Z1617 24),(R (R Z5521 u26 26) u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2541,Z6460,Z2541,Z2541⟩,⟨Z3325,Z7150,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z768 15),(R Z4888 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 (R u70 Z1957 70) 102),Z5751,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u102 Z2793 102),Z6598,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3618,(R Z7253 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3886,Z7591,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u24 Z1190 24),Z5099,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2170,Z6134,Z2170,Z2170⟩,⟨(R u127 Z3056 127),Z6786,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4414 u26 26) u90 90),Z7714,(R u1 Z426 1)⟩,⟨Z1478,Z5401,Z1478,Z1478⟩,⟨(R Z2369 u38 38),Z6272,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3227,Z7056,Z3227,Z3227⟩⟩,⟨⟨(R Z696 u6 6),(R (R Z4795 u72 72) u112 112),(R Z7835 u44 44),(R Z696 u6 6)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5560 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2609 49),Z6510,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3452,Z7172,Z3452,Z3452⟩⟩,⟨⟨Z935,(R Z4908 u76 76),Z935,Z935⟩,⟨Z2001,(R Z5849 u112 112),Z2001,Z2001⟩,⟨(R u127 Z2847 127),Z6631,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3670,(R Z7276 u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4066 u26 26) u76 76) u90 90),Z7639,(R u65 Z127 65)⟩,⟨(R Z1260 u26 26),Z5173,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2187,Z6163,Z2187,Z2187⟩,⟨(R u116 Z3111 116),Z6830,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R Z484 u26 26),Z4624,Z7744,(R Z484 u26 26)⟩,⟨Z1515,(R (R Z5425 u26 26) u90 90),Z1515,Z1515⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6326,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3255 127),Z7108,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4818 u26 26) u72 72) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1808,(R (R Z5579 u26 26) u90 90),Z1808,Z1808⟩,⟨(R u116 (R u84 Z2688 84) 116),Z6541,(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,⟨Z3501,(R Z7200 u82 82),Z3501,Z3501⟩⟩,⟨⟨Z1045,(R Z4950 u76 76),Z1045,Z1045⟩,⟨(R u36 Z2036 36),Z5915,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2912,Z6659,Z2912,Z2912⟩,⟨Z3733,Z7355,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4134 u26 26) u90 90),Z7665,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1356,Z5324,Z1356,Z1356⟩,⟨Z2240,(R Z6196 u82 82),Z2240,Z2240⟩,⟨(R u127 Z3163 127),(R Z6851 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4710 u112 112),Z7765,(R u79 Z555 79)⟩,⟨(R Z1547 u90 90),(R Z5490 u112 112),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2518 49),Z6422,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3271 63),Z7126,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4852 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1892 u38 38),(R Z5643 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2750,Z6566,Z2750,Z2750⟩,⟨Z3561,(R Z7236 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u24 Z1078 24),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2107,Z6000,Z2107,Z2107⟩,⟨Z2965,Z6696,Z2965,Z2965⟩,⟨Z3771,Z7426,Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3814,Z7437,(R u1 Z5 1)⟩,⟨(R u24 Z1087 24),(R Z4988 u76 76),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2113,Z6008,Z2113,Z2113⟩,⟨(R Z2988 u26 26),Z6712,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z237 65),Z4296,Z7671,(R u65 Z237 65)⟩,⟨Z1381,(R (R Z5329 u26 26) u90 90),Z1381,Z1381⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6203 u82 82),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3182,Z6861,Z3182,Z3182⟩⟩,⟨⟨Z576,(R (R Z4735 u72 72) u76 76),Z7780,Z576⟩,⟨(R Z1552 u90 90),(R Z5503 u112 112),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2528 113),Z6434,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3292 127),(R Z7132 u44 44),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4857 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1899 102),Z5688,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2776 u38 38),Z6575,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3582,(R Z7241 u82 82),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,Z7470,(R u65 Z30 65)⟩,⟨Z1155,(R (R Z5053 u76 76) u112 112),Z1155,Z1155⟩,⟨Z2146,Z6106,Z2146,Z2146⟩,⟨(R Z3017 u90 90),(R Z6757 u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4390 u26 26) u90 90),(R Z7692 u44 44),(R u79 Z343 79)⟩,⟨Z1427,Z5366,Z1427,Z1427⟩,⟨Z2348,(R Z6230 u82 82),Z2348,Z2348⟩,⟨Z3214,(R Z7041 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z658 79),(R Z4765 u72 72),(R Z7818 u44 44),(R u79 Z658 79)⟩,⟨Z1645,(R (R Z5530 u26 26) u90 90),Z1645,Z1645⟩,⟨(R u49 Z2550 49),(R Z6474 u44 44),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3394,Z7156,Z3394,Z3394⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4896 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1962 102),Z5827,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u102 Z2799 102),Z6607,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3637,(R Z7261 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4000 u72 72),Z7604,(R u65 Z70 65)⟩,⟨(R u24 Z1198 24),(R (R Z5109 u26 26) u90 90),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2175,Z6142,Z2175,Z2175⟩,⟨Z3068,(R Z6813 u44 44),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z446 65),Z4440,Z7728,(R u65 Z446 65)⟩,⟨Z1494,(R Z5412 u112 112),Z1494,Z1494⟩,⟨Z2381,Z6287,Z2381,Z2381⟩,⟨(R u63 Z3234 63),Z7067,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u70 Z705 70),(R Z4800 u72 72),(R Z7845 u44 44),(R u70 Z705 70)⟩,⟨Z1712,(R (R Z5567 u26 26) u90 90),Z1712,Z1712⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6519,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3463,(R (R Z7183 u44 44) u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u84 Z948 84),(R Z4920 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2013,(R Z5859 u112 112),Z2013,Z2013⟩,⟨Z2859,Z6639,Z2859,Z2859⟩,⟨Z3694,(R Z7282 u82 82),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z141,(R Z4090 u76 76),(R Z7647 u44 44),Z141⟩,⟨(R Z1282 u90 90),Z5186,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2217,(R Z6170 u82 82),Z2217,Z2217⟩,⟨(R u116 Z3117 116),Z6835,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z507 u76 76),Z4638,Z7750,(R Z507 u76 76)⟩,⟨(R Z1525 u26 26),Z5432,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6336,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),(R Z7113 u44 44),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4823 u26 26) u72 72) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1815 u100 100),(R (R Z5584 u26 26) u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2707 49),Z6547,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3525,(R (R Z7222 u44 44) u82 82),Z3525,Z3525⟩⟩,⟨⟨Z1053,(R (R Z4962 u76 76) u112 112),Z1053,Z1053⟩,⟨(R u36 Z2047 36),(R Z5962 u82 82),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u49 Z2932 49),Z6671,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3747,(R Z7365 u44 44),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,Z7446,(R u1 Z18 1)⟩,⟨(R u70 Z1110 70),(R (R Z5008 u76 76) u112 112),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2125,Z6014,Z2125,Z2125⟩,⟨Z2992,Z6738,Z2992,Z2992⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),(R (R Z4315 u26 26) u90 90),Z7676,(R u102 (R u70 Z283 70) 102)⟩,⟨Z1390,(R (R Z5335 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2300,(R Z6208 u82 82),Z2300,Z2300⟩,⟨Z3194,Z6867,Z3194,Z3194⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4740 u72 72) u76 76),(R Z7789 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5510 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),Z6446,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,Z7137,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z761 15),(R Z4880 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1911,Z5730,Z1911,Z1911⟩,⟨Z2781,(R Z6583 u44 44),Z2781,Z2781⟩,⟨Z3593,(R Z7246 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3874,(R Z7481 u44 44),Z35⟩,⟨(R Z1177 u88 88),Z5075,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2156,Z6118,Z2156,Z2156⟩,⟨(R u63 Z3025 63),(R Z6762 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4402 u26 26) u90 90),Z7698,(R u24 Z359 24)⟩,⟨Z1447,Z5372,Z1447,Z1447⟩,⟨Z2354,Z6246,Z2354,Z2354⟩,⟨Z3219,(R Z7045 u82 82),Z3219,Z3219⟩⟩,⟨⟨Z671,(R (R (R Z4785 u26 26) u72 72) u90 90),(R Z7823 u44 44),Z671⟩,⟨Z1655,(R (R Z5536 u26 26) u90 90),Z1655,Z1655⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6490,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3418,Z7161,Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4900 u72 72) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1967 102),(R Z5833 u112 112),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2814 63),Z6615,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3644,(R (R Z7267 u44 44) u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4026 u72 72),Z7617,(R u1 Z100 1)⟩,⟨(R u24 (R Z1205 u20 20) 24),(R (R Z5113 u26 26) u90 90),(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨Z2179,Z6148,Z2179,Z2179⟩,⟨(R (R Z3095 u44 44) u52 52),Z6822,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z452 65),Z4484,Z7735,(R u65 Z452 65)⟩,⟨Z1499,Z5416,Z1499,Z1499⟩,⟨(R u102 Z2391 102),Z6298,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3248 127),Z7080,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u70 Z711 70),(R (R Z4809 u72 72) u112 112),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R Z1762 u100 100),(R (R Z5571 u26 26) u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2635 113),Z6531,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3489,(R Z7191 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z969,(R Z4941 u76 76),Z969,Z969⟩,⟨Z2024,(R Z5865 u112 112),Z2024,Z2024⟩,⟨(R Z2880 u52 52),Z6650,(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3703,(R Z7288 u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4104 u76 76),Z7652,(R u36 Z159 36)⟩,⟨Z1287,Z5192,Z1287,Z1287⟩,⟨Z2224,(R Z6176 u82 82),Z2224,Z2224⟩,⟨(R u63 Z3128 63),Z6840,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4658 u112 112),Z7755,(R (R Z511 u76 76) u90 90)⟩,⟨Z1534,Z5457,Z1534,Z1534⟩,⟨Z2478,Z6347,Z2478,Z2478⟩,⟨Z3264,Z7118,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z744 79),(R Z4832 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1825 36),Z5603,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2732 113),(R Z6552 u44 44),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3547,(R Z7228 u82 82),Z3547,Z3547⟩⟩,⟨⟨Z1070,(R (R (R Z4968 u26 26) u76 76) u90 90),Z1070,Z1070⟩,⟨(R Z2054 u38 38),Z5982,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u113 Z2947 113),(R Z6682 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3760,Z7381,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3845,Z7452,(R u65 Z22 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5035 u76 76),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2134,Z6023,Z2134,Z2134⟩,⟨Z3003,Z6746,Z3003,Z3003⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),(R Z4354 u112 112),(R Z7681 u44 44),(R u102 (R u70 Z293 70) 102)⟩,⟨Z1400,(R (R Z5339 u26 26) u90 90),Z1400,Z1400⟩,⟨Z2328,(R (R Z6215 u44 44) u82 82),Z2328,Z2328⟩,⟨Z3198,Z6872,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4749 u72 72) u76 76),(R Z7798 u44 44),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5518 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),Z6455,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3322,Z7145,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4885 u72 72) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1953 102),(R Z5747 u112 112),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u102 Z2789 102),Z6588,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3613,(R Z7250 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,Z7578,(R u1 Z43 1)⟩,⟨(R u24 Z1184 24),(R (R Z5088 u26 26) u90 90),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2166,Z6130,Z2166,Z2166⟩,⟨(R u127 Z3049 127),Z6777,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z406,(R (R Z4410 u26 26) u90 90),Z7708,Z406⟩,⟨Z1468,Z5397,Z1468,Z1468⟩,⟨Z2361,Z6267,Z2361,Z2361⟩,⟨Z3224,(R Z7049 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R Z693 u6 6),(R Z4792 u72 72),Z7829,(R Z693 u6 6)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5540 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,Z6496,Z2594,Z2594⟩,⟨Z3436,(R Z7166 u44 44),Z3436,Z3436⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z4905 u76 76),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u102 Z1971 102),(R Z5843 u112 112),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u127 Z2840 127),Z6626,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3661,(R Z7272 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4042 u72 72),Z7629,(R u65 Z117 65)⟩,⟨Z1248,Z5145,Z1248,Z1248⟩,⟨Z2184,Z6154,Z2184,Z2184⟩,⟨(R u116 Z3105 116),Z6827,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z472,(R Z4538 u112 112),Z7741,Z472⟩,⟨Z1504,(R (R Z5420 u26 26) u90 90),Z1504,Z1504⟩,⟨(R Z2397 u112 112),Z6312,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3252 127),Z7101,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z716,(R (R (R Z4813 u26 26) u72 72) u90 90),Z716,Z716⟩,⟨(R u36 Z1773 36),(R (R Z5576 u26 26) u90 90),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u116 (R u84 Z2682 84) 116),Z6538,(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3496,(R Z7195 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R (R u84 (R Z1017 u82 82) 84) u88 88),(R Z4947 u76 76),(R (R u84 (R Z1017 u82 82) 84) u88 88),(R (R u84 (R Z1017 u82 82) 84) u88 88)⟩,⟨Z2029,(R Z5870 u112 112),Z2029,Z2029⟩,⟨(R u116 Z2897 116),(R Z6655 u44 44),(R u116 Z2897 116),(R u116 Z2897 116)⟩,⟨Z3719,(R Z7338 u44 44),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4112 u76 76),Z7660,(R u1 Z206 1)⟩,⟨Z1345,Z5316,Z1345,Z1345⟩,⟨Z2236,(R Z6190 u82 82),Z2236,Z2236⟩,⟨(R u127 Z3153 127),Z6844,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4680 u112 112),(R Z7761 u44 44),(R u15 Z531 15)⟩,⟨Z1541,Z5462,Z1541,Z1541⟩,⟨(R u49 Z2511 49),Z6412,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3268 63),Z7122,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4838 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z5639 u112 112),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R u113 Z2743 113),Z6562,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3555,(R Z7232 u82 82),Z3555,Z3555⟩⟩,⟨⟨Z1075,(R (R (R Z4974 u26 26) u76 76) u90 90),Z1075,Z1075⟩,⟨Z2084,Z5992,Z2084,Z2084⟩,⟨(R u113 Z2956 113),(R Z6687 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3764,Z7416,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,Z7461,(R u65 Z26 65)⟩,⟨(R u24 Z1135 24),(R Z5048 u76 76),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2142,Z6028,Z2142,Z2142⟩,⟨(R Z3013 u90 90),(R Z6753 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4374 u26 26) u90 90),Z7688,(R u15 Z309 15)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5346,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2343,(R Z6220 u82 82),Z2343,Z2343⟩,⟨Z3209,Z6880,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z647 79),(R Z4757 u72 72),(R Z7808 u44 44),(R u79 Z647 79)⟩,⟨(R u24 Z1620 24),(R (R Z5525 u26 26) u90 90),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u49 Z2546 49),Z6462,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3326,Z7151,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4890 u72 72) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1958 102),Z5818,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2794,Z6599,Z2794,Z2794⟩,⟨Z3619,(R Z7255 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3986 u72 72),Z7593,(R u65 Z63 65)⟩,⟨(R u24 Z1191 24),(R (R Z5102 u26 26) u90 90),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2171,Z6135,Z2171,Z2171⟩,⟨(R u127 Z3057 127),(R Z6788 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4416 u26 26) u90 90),Z7716,(R u65 Z434 65)⟩,⟨Z1479,Z5402,Z1479,Z1479⟩,⟨(R Z2370 u38 38),(R Z6274 u44 44),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3228,Z7057,Z3228,Z3228⟩⟩,⟨⟨(R Z697 u6 6),(R Z4796 u72 72),(R Z7836 u44 44),(R Z697 u6 6)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5561 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),Z6512,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3456,(R Z7176 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R Z938 u20 20),(R Z4910 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2002,(R Z5853 u112 112),Z2002,Z2002⟩,⟨(R u127 Z2849 127),Z6632,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3680,(R Z7277 u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4068 u26 26) u76 76) u90 90),Z7641,(R u65 Z128 65)⟩,⟨Z1273,(R Z5174 u112 112),Z1273,Z1273⟩,⟨Z2188,Z6164,Z2188,Z2188⟩,⟨(R u116 Z3112 116),Z6831,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R Z485 u26 26),Z4628,Z7746,(R Z485 u26 26)⟩,⟨Z1516,(R (R (R Z5427 u26 26) u90 90) u112 112),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6328,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3256 127),Z7109,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4819 u26 26) u72 72) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1809,(R (R Z5580 u26 26) u90 90),Z1809,Z1809⟩,⟨(R u116 (R u84 Z2691 84) 116),Z6542,(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,⟨Z3503,(R Z7201 u82 82),Z3503,Z3503⟩⟩,⟨⟨Z1046,(R Z4951 u76 76),Z1046,Z1046⟩,⟨(R u36 Z2037 36),(R Z5935 u44 44),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u49 Z2920 49),Z6666,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3735,Z7356,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4136 u26 26) u90 90),Z7666,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1364,Z5325,Z1364,Z1364⟩,⟨Z2241,(R Z6198 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3164 127),Z6855,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4712 u112 112),Z7768,(R u79 Z556 79)⟩,⟨(R Z1548 u90 90),Z5491,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2524 49),Z6426,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3272 63),Z7128,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4853 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1893 u38 38),(R Z5647 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2753,Z6567,Z2753,Z2753⟩,⟨Z3572,(R Z7237 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u24 Z1080 24),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2108,Z6002,Z2108,Z2108⟩,⟨Z2971,Z6698,Z2971,Z2971⟩,⟨Z3773,(R Z7429 u44 44),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3816,Z7442,(R u1 Z6 1)⟩,⟨(R u24 Z1089 24),(R Z4989 u76 76),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2115,(R Z6010 u44 44),Z2115,Z2115⟩,⟨(R Z2989 u26 26),(R Z6731 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z239 65),Z4302,Z7672,(R u65 Z239 65)⟩,⟨Z1382,(R (R Z5332 u26 26) u90 90),Z1382,Z1382⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6204 u82 82),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3186,Z6862,Z3186,Z3186⟩⟩,⟨⟨Z579,(R (R Z4736 u72 72) u76 76),Z7781,Z579⟩,⟨Z1553,(R Z5504 u112 112),Z1553,Z1553⟩,⟨(R u113 Z2529 113),Z6442,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3294 127),Z7133,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z758,(R Z4858 u72 72),Z758,Z758⟩,⟨(R u102 Z1900 102),(R Z5702 u112 112),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2777 u38 38),Z6579,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3585,(R Z7242 u82 82),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,Z7472,(R u65 Z31 65)⟩,⟨Z1167,(R Z5054 u76 76),Z1167,Z1167⟩,⟨Z2153,Z6107,Z2153,Z2153⟩,⟨Z3018,(R Z6758 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4392 u26 26) u90 90),Z7693,(R u79 Z344 79)⟩,⟨(R u84 Z1429 84),(R Z5369 u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2349,(R Z6231 u82 82),Z2349,Z2349⟩,⟨Z3215,(R Z7042 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z659 79),(R Z4766 u72 72),Z7819,(R u79 Z659 79)⟩,⟨Z1648,(R (R Z5531 u26 26) u90 90),Z1648,Z1648⟩,⟨(R u49 Z2551 49),(R Z6476 u44 44),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3395,Z7157,Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4897 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 (R u70 Z1963 70) 102),(R Z5828 u112 112),(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨Z2801,(R Z6610 u44 44),Z2801,Z2801⟩,⟨Z3639,(R Z7263 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,(R Z4006 u72 72),Z7611,Z88⟩,⟨(R u24 Z1202 24),(R (R Z5110 u26 26) u90 90),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2176,Z6143,Z2176,Z2176⟩,⟨Z3071,Z6817,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z447 65),Z4444,Z7732,(R u65 Z447 65)⟩,⟨Z1495,(R Z5413 u112 112),Z1495,Z1495⟩,⟨(R u102 Z2382 102),Z6288,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3236 63),Z7071,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u70 Z708 70),(R Z4802 u72 72),(R Z7848 u44 44),(R u70 Z708 70)⟩,⟨(R u36 Z1727 36),(R (R (R Z5568 u26 26) u90 90) u112 112),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u113 Z2632 113),Z6526,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3465,(R Z7184 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u84 Z949 84),(R Z4937 u76 76),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2015,Z5860,Z2015,Z2015⟩,⟨(R u24 Z2863 24),Z6640,(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3697,(R (R Z7283 u44 44) u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z146,(R Z4092 u76 76),Z7648,Z146⟩,⟨(R Z1283 u90 90),(R Z5187 u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2218,(R Z6171 u82 82),Z2218,Z2218⟩,⟨Z3120,Z6837,Z3120,Z3120⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4640,Z7752,(R (R Z508 u76 76) u90 90)⟩,⟨Z1528,(R Z5439 u112 112),Z1528,Z1528⟩,⟨(R Z2475 u44 44),Z6342,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3261 127),Z7114,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4824 u26 26) u72 72) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1817,(R (R Z5585 u26 26) u90 90),Z1817,Z1817⟩,⟨(R u49 Z2719 49),Z6548,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3538,(R Z7225 u82 82),Z3538,Z3538⟩⟩,⟨⟨Z1057,(R Z4964 u76 76),Z1057,Z1057⟩,⟨(R u36 Z2048 36),(R Z5963 u82 82),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2940 113),Z6672,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3756,Z7377,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,Z7447,(R u65 Z19 65)⟩,⟨Z1111,(R Z5009 u76 76),Z1111,Z1111⟩,⟨Z2130,Z6015,Z2130,Z2130⟩,⟨Z2994,Z6741,Z2994,Z2994⟩⟩,⟨⟨(R u70 Z290 70),(R (R Z4316 u26 26) u90 90),Z7677,(R u70 Z290 70)⟩,⟨Z1392,(R (R (R Z5336 u26 26) u90 90) u112 112),Z1392,Z1392⟩,⟨Z2318,(R Z6210 u82 82),Z2318,Z2318⟩,⟨Z3195,Z6868,Z3195,Z3195⟩⟩,⟨⟨Z618,(R (R Z4746 u72 72) u76 76),(R Z7790 u44 44),Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5513 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),Z6447,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,Z7138,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z762 15),(R Z4881 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1923,Z5735,Z1923,Z1923⟩,⟨(R u102 Z2782 102),(R Z6584 u44 44),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3595,(R Z7247 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,Z7568,(R u1 Z37 1)⟩,⟨(R Z1179 u88 88),Z5083,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2163,Z6120,Z2163,Z2163⟩,⟨(R u63 Z3036 63),(R Z6763 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4404 u26 26) u90 90),(R Z7700 u44 44),(R u24 Z372 24)⟩,⟨Z1452,Z5390,Z1452,Z1452⟩,⟨Z2355,Z6254,Z2355,Z2355⟩,⟨Z3220,(R Z7046 u82 82),Z3220,Z3220⟩⟩,⟨⟨Z677,(R Z4786 u72 72),(R Z7825 u44 44),Z677⟩,⟨(R Z1656 u88 88),(R (R Z5537 u26 26) u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2572 113),Z6492,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3420,Z7162,Z3420,Z3420⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z4901 u72 72),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u102 (R u70 Z1968 70) 102),(R Z5834 u112 112),(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨(R u63 Z2815 63),Z6616,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3645,(R Z7268 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4034 u72 72) u112 112),Z7622,(R u1 Z104 1)⟩,⟨(R u24 (R Z1207 u20 20) 24),(R (R Z5114 u26 26) u90 90),(R u24 (R Z1207 u20 20) 24),(R u24 (R Z1207 u20 20) 24)⟩,⟨Z2180,(R Z6150 u44 44),Z2180,Z2180⟩,⟨(R (R Z3096 u44 44) u52 52),Z6823,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨Z455,Z4488,(R Z7736 u44 44),Z455⟩,⟨Z1500,Z5417,Z1500,Z1500⟩,⟨(R u102 Z2392 102),Z6302,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3249 127),Z7081,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u70 Z712 70),(R Z4810 u72 72),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1765,(R (R (R Z5573 u26 26) u90 90) u112 112),Z1765,Z1765⟩,⟨(R u113 Z2636 113),Z6534,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3491,(R Z7192 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z4944 u76 76),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2025,Z5867,Z2025,Z2025⟩,⟨(R u116 Z2886 116),Z6651,(R u116 Z2886 116),(R u116 Z2886 116)⟩,⟨Z3704,(R Z7289 u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4106 u76 76) u112 112),Z7653,(R Z162 u20 20)⟩,⟨Z1341,(R (R Z5313 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2229,(R Z6182 u82 82),Z2229,Z2229⟩,⟨(R u63 Z3140 63),Z6841,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z512,(R Z4660 u112 112),Z7757,Z512⟩,⟨Z1535,Z5458,Z1535,Z1535⟩,⟨(R Z2479 u44 44),Z6348,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3265 63),Z7119,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4834 u72 72) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1831 36),(R Z5604 u112 112),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2733 113),Z6554,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3550,(R Z7229 u82 82),Z3550,Z3550⟩⟩,⟨⟨Z1071,(R (R (R Z4971 u26 26) u76 76) u90 90),Z1071,Z1071⟩,⟨(R u102 Z2059 102),Z5984,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u113 Z2952 113),(R Z6683 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3761,Z7382,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3847,Z7454,(R u65 Z23 65)⟩,⟨Z1129,(R Z5045 u76 76),Z1129,Z1129⟩,⟨Z2135,Z6024,Z2135,Z2135⟩,⟨Z3005,Z6747,Z3005,Z3005⟩⟩,⟨⟨(R (R u70 Z294 70) u72 72),Z4360,Z7683,(R (R u70 Z294 70) u72 72)⟩,⟨Z1401,Z5341,Z1401,Z1401⟩,⟨Z2338,(R (R Z6216 u44 44) u82 82),Z2338,Z2338⟩,⟨Z3200,(R Z6874 u44 44),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z634 15),(R Z4752 u72 72),Z7799,(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5519 u26 26) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2538 113),Z6456,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3323,Z7146,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z766 15),(R Z4886 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 (R u70 Z1954 70) 102),(R Z5748 u112 112),(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨(R u102 Z2791 102),Z6595,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3615,(R Z7251 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,Z7587,(R u1 Z44 1)⟩,⟨(R u24 Z1185 24),Z5091,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2168,Z6131,Z2168,Z2168⟩,⟨(R u127 Z3050 127),Z6781,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4411 u26 26) u90 90),Z7712,(R u1 Z414 1)⟩,⟨Z1470,Z5398,Z1470,Z1470⟩,⟨Z2364,Z6270,Z2364,Z2364⟩,⟨Z3225,(R Z7051 u82 82),Z3225,Z3225⟩⟩,⟨⟨Z694,(R Z4793 u72 72),Z7832,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5541 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2607 49),Z6502,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3437,Z7168,Z3437,Z3437⟩⟩,⟨⟨(R Z889 u26 26),(R Z4906 u76 76),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1977,Z5846,Z1977,Z1977⟩,⟨(R u127 Z2841 127),Z6627,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3665,(R (R Z7273 u44 44) u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4058 u76 76),Z7632,(R u65 Z118 65)⟩,⟨(R Z1256 u26 26),Z5167,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2185,Z6155,Z2185,Z2185⟩,⟨(R u116 Z3106 116),Z6828,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z482 u26 26),Z4542,Z7742,(R Z482 u26 26)⟩,⟨Z1510,(R (R Z5423 u26 26) u90 90),Z1510,Z1510⟩,⟨Z2401,Z6318,Z2401,Z2401⟩,⟨(R u127 Z3253 127),Z7106,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u70 Z717 70),(R (R (R Z4814 u26 26) u72 72) u90 90),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u36 Z1774 36),(R (R (R Z5577 u26 26) u90 90) u112 112),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u116 Z2684 116),Z6539,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3498,(R Z7196 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z1023,(R (R Z4948 u76 76) u112 112),Z1023,Z1023⟩,⟨Z2030,(R Z5871 u112 112),Z2030,Z2030⟩,⟨(R u116 Z2902 116),(R Z6656 u44 44),(R u116 Z2902 116),(R u116 Z2902 116)⟩,⟨Z3721,Z7341,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4130,(R Z7662 u44 44),(R u1 Z211 1)⟩,⟨Z1351,Z5322,Z1351,Z1351⟩,⟨Z2237,(R Z6194 u82 82),Z2237,Z2237⟩,⟨(R u127 Z3154 127),Z6846,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4694 u112 112),(R Z7762 u44 44),(R u79 Z550 79)⟩,⟨Z1542,Z5486,Z1542,Z1542⟩,⟨(R u49 Z2514 49),Z6415,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),(R Z7123 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4845 u72 72) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1871,Z5640,Z1871,Z1871⟩,⟨(R u113 Z2744 113),Z6563,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3559,(R (R Z7233 u44 44) u82 82),Z3559,Z3559⟩⟩,⟨⟨Z1076,(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),Z1076,Z1076⟩,⟨Z2104,Z5994,Z2104,Z2104⟩,⟨(R u113 Z2958 113),(R Z6688 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3765,Z7422,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,Z7464,(R u65 Z27 65)⟩,⟨(R u24 Z1136 24),(R Z5050 u76 76),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2143,(R Z6102 u82 82),Z2143,Z2143⟩,⟨(R Z3014 u90 90),(R Z6754 u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4376 u26 26) u90 90),Z7689,(R u15 Z320 15)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5348 u112 112),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2344,(R Z6226 u82 82),Z2344,Z2344⟩,⟨Z3210,Z6883,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z648 79),(R Z4761 u72 72),(R Z7810 u44 44),(R u79 Z648 79)⟩,⟨(R u24 Z1623 24),(R (R Z5526 u26 26) u90 90),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2547 49),Z6464,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3327,Z7152,Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R Z4891 u72 72),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨(R u102 (R u70 Z1959 70) 102),(R Z5819 u112 112),(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨(R u102 Z2795 102),Z6600,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3620,(R Z7256 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3992 u72 72),Z7595,(R u65 Z65 65)⟩,⟨(R u24 Z1192 24),(R (R Z5103 u26 26) u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2172,Z6136,Z2172,Z2172⟩,⟨(R u127 Z3061 127),Z6791,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4418 u26 26) u90 90),Z7717,(R u65 Z437 65)⟩,⟨Z1481,Z5407,Z1481,Z1481⟩,⟨(R Z2373 u38 38),(R Z6275 u44 44),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3229,Z7061,Z3229,Z3229⟩⟩,⟨⟨(R u70 Z702 70),(R Z4797 u72 72),Z7838,(R u70 Z702 70)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5562 u26 26) u90 90) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6514 u44 44),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3458,(R Z7177 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R Z939 u20 20),(R Z4916 u76 76),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2004,Z5856,Z2004,Z2004⟩,⟨(R u127 Z2850 127),(R Z6634 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3683,(R (R Z7278 u44 44) u82 82),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4070 u76 76),Z7643,(R u65 Z129 65)⟩,⟨Z1274,Z5177,Z1274,Z1274⟩,⟨Z2189,Z6166,Z2189,Z2189⟩,⟨Z3113,Z6832,Z3113,Z3113⟩⟩,⟨⟨Z492,Z4632,Z7747,Z492⟩,⟨Z1520,(R (R Z5428 u26 26) u90 90),Z1520,Z1520⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6330 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),Z7110,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4820 u26 26) u72 72) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1812 u100 100),(R (R (R Z5581 u26 26) u90 90) u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6543,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,⟨Z3505,(R Z7216 u82 82),Z3505,Z3505⟩⟩,⟨⟨Z1048,(R (R (R Z4952 u26 26) u76 76) u90 90),Z1048,Z1048⟩,⟨Z2038,Z5958,Z2038,Z2038⟩,⟨(R u49 Z2921 49),Z6667,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3742,(R Z7357 u44 44),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4258 u26 26) u90 90),Z7667,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1366,Z5326,Z1366,Z1366⟩,⟨Z2271,(R Z6199 u82 82),Z2271,Z2271⟩,⟨(R u127 Z3165 127),Z6857,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4718 u112 112),(R Z7771 u44 44),(R u79 Z557 79)⟩,⟨(R Z1549 u90 90),Z5492,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2525 113),Z6428,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3273 63),Z7129,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4854 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1894 u38 38),(R Z5648 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2764,Z6568,Z2764,Z2764⟩,⟨Z3575,(R Z7238 u82 82),Z3575,Z3575⟩⟩,⟨⟨Z1081,(R Z4980 u76 76),Z1081,Z1081⟩,⟨Z2109,Z6003,Z2109,Z2109⟩,⟨Z2977,Z6699,Z2977,Z2977⟩,⟨Z3774,Z7432,Z3774,Z3774⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33236 ok33236)
