import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s18859 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 828737101985349640) (lf 57349) (lf 57349)) (node (lf 127554691580040) (lf 7453331383668640809016) (lf 127554691580040) (lf 127554691580040)) (lf 1990887) (lf 3178845)) (node (node (lf 13624270987) (lf 8560117989505461846028) (lf 13624270987) (lf 13624270987)) (node (lf 4362543159) (lf 8560235117180634153034) (lf 4362543159) (lf 4362543159)) (lf 16040714415) (lf 119857237147676)) (node (node (lf 14161240211) (lf 8117414150532183326740) (lf 14161240211) (lf 14161240211)) (lf 1468229558850871302) (lf 16846250171) (lf 891787499385962504)) (node (node (lf 1319055) (lf 882808885621522480) (lf 1319055) (lf 1319055)) (lf 16443482323) (lf 3522845) (lf 891820484734795844))) (node (node (node (lf 4630585349) (lf 7453313342881852227592) (lf 4630585349) (lf 4630585349)) (node (lf 1540236) (lf 8560199078488010473528) (lf 1540236) (lf 1540236)) (lf 134155989721284) (lf 3539313)) (node (node (lf 5301723147) (lf 8560226075896518934540) (lf 5301723147) (lf 5301723147)) (node (lf 94905178124558541550665754) (lf 1099005860212736104) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 132507124957392) (lf 113260972589096)) (node (node (lf 3825377289) (lf 9002947938064399990804) (lf 3825377289) (lf 3825377289)) (lf 5436432397) (lf 1153060609606975676) (lf 76973062479884)) (node (node (lf 1319069) (lf 945866977925742640) (lf 1319069) (lf 1319069)) (lf 14094483606) (lf 3195179) (lf 945866978798223434))) (node (node (node (lf 4764803079) (lf 8560226073697495678984) (lf 4764803079) (lf 4764803079)) (node (lf 35737416572945) (lf 8560172059089269456956) (lf 35737416572945) (lf 35737416572945)) (lf 7584161833) (lf 3383707)) (node (node (lf 44533509398541) (lf 828743699055116308) (lf 44533509398541) (lf 44533509398541)) (lf 68723839311901) (lf 16577880243) (lf 131953610063926)) (node (node (lf 14698373275) (lf 7231925408891845099558) (lf 14698373275) (lf 14698373275)) (lf 7315628045) (lf 2023615) (lf 1098983322371915796)) (node (node (lf 100616656707719) (lf 134148204101680) (lf 100616656707719) (lf 100616656707719)) (lf 1126020317460381850) (lf 3506497) (lf 1044956072647655516))) (node (node (node (lf 92918464454789) (lf 828739301008605196) (lf 92918464454789) (lf 92918464454789)) (node (lf 1089973376620322962) (lf 8117504248913009967172) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 16846250155) (lf 113259361976336)) (node (node (lf 936836693155233932) (lf 8560090972305744085012) (lf 936836693155233932) (lf 936836693155233932)) (lf 1564847) (lf 974953) (lf 119859653066816)) (node (node (lf 103914654638221) (lf 8560172049193664806954) (lf 103914654638221) (lf 103914654638221)) (lf 1513271052884099088) (lf 3219847) (lf 882803388063408178)) (node (node (lf 57727112241161) (lf 7674755359649806499890) (lf 57727112241161) (lf 57727112241161)) (lf 14832771233) (lf 3244363) (lf 666607514862911496)))) (node (node (node (node (lf 155659) (lf 936823494652854280) (lf 155659) (lf 155659)) (node (lf 1342130966160039946) (lf 7305793459875714990136) (lf 1342130966160039946) (lf 1342130966160039946)) (lf 7315726437) (lf 3318163)) (node (node (lf 1155085) (lf 7674728317161321299980) (lf 1155085) (lf 1155085)) (node (lf 4362543145) (lf 9003056054142271029322) (lf 4362543145) (lf 4362543145)) (lf 62129856946225) (lf 113260167282716)) (node (node (lf 1243008891726479364) (lf 7674728321559367811092) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 13893165191) (lf 68727329366077) (lf 990866691188293640)) (node (node (lf 1564827) (lf 103361341259824) (lf 1564827) (lf 1564827)) (lf 16443400341) (lf 3178789) (lf 990899676537126980))) (node (node (node (lf 172037) (lf 8560117987306438590472) (lf 172037) (lf 172037)) (node (lf 96218744414351) (lf 936849884811231288) (lf 96218744414351) (lf 96218744414351)) (lf 7449927751) (lf 3342709)) (node (node (lf 9731956871) (lf 8560280119092047478796) (lf 9731956871) (lf 9731956871)) (lf 138001394393267) (lf 1990771) (lf 100067235512366)) (node (node (lf 466953) (lf 9003001981259928535060) (lf 466953) (lf 466953)) (lf 7315628107) (lf 1056863) (lf 801722101760671764)) (node (node (lf 19596115972) (lf 990906273405468720) (lf 19596115972) (lf 19596115972)) (lf 1794139) (lf 3506479) (lf 111057922941002))) (node (node (node (lf 11208302727) (lf 9003001974662858768392) (lf 11208302727) (lf 11208302727)) (node (lf 11216124835161333678120) (lf 936852083834486844) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 131957033582820) (lf 85771570872336)) (node (node (lf 82209907429036952849072136) (lf 936830091722620948) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12685107357) (lf 2007157) (lf 1572928)) (node (node (lf 18143888187405) (lf 7674728331454972461094) (lf 18143888187405) (lf 18143888187405)) (lf 100949364644900102929432590) (lf 8658067569) (lf 945847187588923430)) (node (node (lf 1035927981531660455) (lf 7305793456577180106802) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 8389369885) (lf 3195205) (lf 127550597431391))) (node (node (node (lf 92368171745412) (lf 990868890009862156) (lf 92368171745412) (lf 92368171745412)) (node (lf 101717107957911) (lf 8560235113882099269700) (lf 101717107957911) (lf 101717107957911)) (lf 13429788193594314408036) (lf 102264245534736)) (node (node (lf 3422724115) (lf 7305739396888977145876) (lf 3422724115) (lf 3422724115)) (lf 96718788228421268019740704) (lf 860217) (lf 131955220676686)) (node (node (lf 121508719730837) (lf 945853783786012720) (lf 121508719730837) (lf 121508719730837)) (lf 16174948497) (lf 3211529) (lf 1098976173398417458)) (node (node (lf 3825541129) (lf 9002920932959310135346) (lf 3825541129) (lf 3825541129)) (lf 17181573280) (lf 3539279) (lf 7453151213295266594824)))) (node (node (node (node (lf 1204357) (lf 74774038839304) (lf 1204357) (lf 1204357)) (node (lf 15772016811) (lf 8117450199120411656248) (lf 15772016811) (lf 15772016811)) (lf 7315693637) (lf 3178857)) (node (node (lf 9731940491) (lf 9002893890470824935436) (lf 9731940491) (lf 9731940491)) (node (lf 105565532897448) (lf 8560280156475442823248) (lf 105565532897448) (lf 105565532897448)) (lf 62129722499121) (lf 95668786282536)) (node (node (lf 1237015) (lf 9002893894868871446548) (lf 1237015) (lf 1237015)) (lf 12175328519692063694858) (lf 139105067245789) (lf 1098953083654496264)) (node (node (lf 270365) (lf 990899676335603760) (lf 270365) (lf 270365)) (lf 16443285653) (lf 3309861) (lf 909835982755938374))) (node (node (node (lf 10000343173) (lf 7453367386077380771848) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664260750) (lf 945857084065988664) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 15638257863) (lf 3539321)) (node (node (lf 13892706443) (lf 1098955282677858316) (lf 13892706443) (lf 13892706443)) (lf 7010609527555859234970) (lf 7852679219) (lf 138550143057966)) (node (node (lf 10537361555) (lf 801731996492890150) (lf 10537361555) (lf 10537361555)) (lf 7315529797) (lf 2105595) (lf 891794096455729172)) (node (node (lf 19596607492) (lf 1044950569250865200) (lf 19596607492) (lf 19596607492)) (lf 138003542139083) (lf 3162419) (lf 1044949469739343952))) (node (node (node (lf 11208417415) (lf 666609713886167052) (lf 11208417415) (lf 11208417415)) (node (lf 1378164161762451474) (lf 9003056046445689634876) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 131957033566376) (lf 8855193839290336739344)) (node (node (lf 114908697059465) (lf 1098959680723877908) (lf 114908697059465) (lf 114908697059465)) (lf 1135012671898730652) (lf 138554908754148) (lf 1966192)) (node (node (lf 85837127663781805736280084) (lf 8560226090190170095654) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 131405666967751) (lf 17249050865) (lf 105015708942384)) (node (node (lf 1384489) (lf 8117450195821876772914) (lf 1384489) (lf 1384489)) (lf 16980353243) (lf 3162439) (lf 630578717843881992))) (node (node (node (lf 1812045835) (lf 6789203536828359393292) (lf 1812045835) (lf 1812045835)) (node (lf 100617327796375) (lf 9003056050843736145988) (lf 100617327796375) (lf 100617327796375)) (lf 16175194347) (lf 131951059927056)) (node (node (lf 5570453523) (lf 8117396136133673811988) (lf 5570453523) (lf 5570453523)) (lf 1153027620231151776) (lf 8255135803) (lf 630578720997998600)) (node (node (lf 8117414157133615939732) (lf 846777889042399280) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 185825116184594) (lf 3457297) (lf 891813887665029176)) (node (node (lf 57727649128457) (lf 9002947954557074407474) (lf 57727649128457) (lf 57727649128457)) (lf 876647) (lf 3195219) (lf 9002677715489687502856)))) (node (node (node (node (lf 80273610948740) (lf 7748434226463977652232) (lf 80273610948740) (lf 80273610948740)) (node (lf 12684976269) (lf 891813888537444408) (lf 12684976269) (lf 12684976269)) (lf 827461) (lf 3244397)) (node (node (lf 10537246853) (lf 8560199054298754662412) (lf 10537246853) (lf 10537246853)) (node (lf 105565532897448) (lf 9003056057440805912656) (lf 105565532897448) (lf 105565532897448)) (lf 132507192074449) (lf 100066832859176)) (node (node (lf 12282159239) (lf 909808495837659156) (lf 12282159239) (lf 12282159239)) (lf 128656686538890) (lf 141304224719037) (lf 945832893937762316)) (node (node (lf 532513) (lf 909835981346619440) (lf 532513) (lf 532513)) (lf 134154513055892) (lf 3309863) (lf 1044943972181205062))) (node (node (node (lf 13221666949) (lf 8560199052099731406856) (lf 13221666949) (lf 13221666949)) (node (lf 62125695688745) (lf 9003056044246666379320) (lf 62125695688745) (lf 62125695688745)) (lf 16577781959) (lf 3416479)) (node (node (lf 7600842263877932630150) (lf 9002758786880050085908) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1548349) (lf 16846332147) (lf 119858445107246)) (node (node (lf 12550627475) (lf 945847186716229670) (lf 12550627475) (lf 12550627475)) (lf 7315529741) (lf 2056439) (lf 990873288258060308)) (node (node (lf 10847144912192706764806) (lf 120953527566384) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 1126020867820241098) (lf 3391803) (lf 1044950575089516626))) (node (node (node (lf 1122313) (lf 8559955859918876213260) (lf 1122313) (lf 1122313)) (node (lf 102266796662930) (lf 8560199085085080240196) (lf 102266796662930) (lf 102266796662930)) (lf 7181262891) (lf 8855220860888101011472)) (node (node (lf 114909770817673) (lf 7453286327881157722132) (lf 114909770817673) (lf 114909770817673)) (lf 516143) (lf 16577880247) (lf 138554572243056)) (node (node (lf 103914386186381) (lf 93465736511530) (lf 103914386186381) (lf 103914386186381)) (lf 1712209) (lf 17248952513) (lf 114355585286192)) (node (node (lf 7046766631) (lf 7748524321546269409330) (lf 7046766631) (lf 7046766631)) (lf 16980353181) (lf 3293511) (lf 8559919828922833928200))) (node (node (node (lf 10403029131) (lf 7453313345080875483148) (lf 10403029131) (lf 10403029131)) (node (lf 9076653869361651925142) (lf 909835983628353606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040943823) (lf 102265050841116)) (node (node (lf 14161191059) (lf 7305757411287486660628) (lf 14161191059) (lf 14161191059)) (lf 15369543813) (lf 16980598971) (lf 74773166424072)) (node (node (lf 778267) (lf 990893079265738800) (lf 778267) (lf 778267)) (lf 1990867) (lf 3326229) (lf 101162318291000)) (node (node (lf 128104447402121) (lf 9003001997752602951730) (lf 128104447402121) (lf 128104447402121)) (lf 1892581) (lf 3359067) (lf 8560036922513145774088))))) (node (node (node (node (node (lf 155653) (lf 846751500763267080) (lf 155653) (lf 155653)) (node (lf 1044936279962468488) (lf 8560136028093227171896) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 1990891) (lf 3277149)) (node (node (lf 11476885643) (lf 828739304498331660) (lf 11476885643) (lf 11476885643)) (node (lf 4362543159) (lf 8560280153176907939914) (lf 4362543159) (lf 4362543159)) (lf 8855513644349823500462) (lf 131951865233436)) (node (node (lf 14161436819) (lf 8560136008302017871892) (lf 14161436819) (lf 14161436819)) (lf 179227241013254) (lf 16846119099) (lf 909801897895477256)) (node (node (lf 1564833) (lf 891816085010481200) (lf 1564833) (lf 1564833)) (lf 14832787605) (lf 3408159) (lf 909834883244310596))) (node (node (node (lf 1409392645) (lf 7674674271766769500168) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 909828287046959160) (lf 1433647) (lf 1433647)) (lf 1892455) (lf 3178869)) (node (node (lf 3154239495) (lf 936825695555420172) (lf 3154239495) (lf 3154239495)) (lf 94905178124558541550600218) (lf 140753663541456) (lf 119858042454056)) (node (node (lf 172041) (lf 8560235087493820203028) (lf 172041) (lf 172041)) (lf 6241738821) (lf 1153060609606779068) (lf 1098955282677751820)) (node (node (lf 12953329809) (lf 990902974870536240) (lf 12953329809) (lf 12953329809)) (lf 16510501014) (lf 3309867) (lf 990902975072010314))) (node (node (node (lf 4765048839) (lf 9002947931467330224136) (lf 4765048839) (lf 4765048839)) (node (lf 62126769446953) (lf 7674737350748855124028) (lf 62126769446953) (lf 62126769446953)) (lf 13282160193960349040680) (lf 3408255)) (node (node (lf 44533509398537) (lf 846758097833033748) (lf 44533509398537) (lf 44533509398537)) (lf 1423205656064114716) (lf 16846315731) (lf 1523770)) (node (node (lf 8043618171440365453450) (lf 9002812839971183280166) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1695823) (lf 1958079) (lf 1098959680724262932)) (node (node (lf 127005875314855) (lf 7231952437086679138354) (lf 127005875314855) (lf 127005875314855)) (lf 1810525) (lf 3522881) (lf 1044956066809110620))) (node (node (node (lf 756683911430455428) (lf 882782497342357516) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1499191) (lf 8560226106682844512324) (lf 1499191) (lf 1499191)) (lf 15772246187) (lf 119856431841296)) (node (node (lf 936836693155233928) (lf 9002812830075578630164) (lf 936836693155233928) (lf 936836693155233928)) (lf 1581121) (lf 1056885) (lf 131954281152576)) (node (node (lf 121506840682637) (lf 8560226092389193351210) (lf 121506840682637) (lf 121506840682637)) (lf 16174948559) (lf 3285391) (lf 882803389875388466)) (node (node (lf 3825606697) (lf 7748542335944778924082) (lf 3825606697) (lf 3825606697)) (lf 17181671632) (lf 3359055) (lf 6567707497755597504520)))) (node (node (node (node (lf 1161938600137375748) (lf 945830694041813000) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1342130966965346314) (lf 7453367412465659838520) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 7047258181) (lf 3514795)) (node (node (lf 1946263563) (lf 8117450174931155845132) (lf 1946263563) (lf 1946263563)) (node (lf 532537) (lf 1098989367538319434) (lf 532537) (lf 532537)) (lf 70926084186217) (lf 119857237147676)) (node (node (lf 10537312403) (lf 8117450179329202356244) (lf 10537312403) (lf 10537312403)) (lf 126457663250566) (lf 68727329235005) (lf 1044909887320743944)) (node (node (lf 1237135) (lf 1098981670956531760) (lf 1237135) (lf 1237135)) (lf 16443482309) (lf 3195173) (lf 1044942872669577284))) (node (node (node (lf 4630683653) (lf 828737105475076104) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971431) (lf 9002947957855609290808) (lf 131403384971431) (lf 131403384971431)) (lf 6912794663) (lf 3252619)) (node (node (lf 11745239183) (lf 990868891083964428) (lf 11745239183) (lf 11745239183)) (lf 103916399583387) (lf 7986913395) (lf 102266258800686)) (node (node (lf 3959660571) (lf 1044916484659019796) (lf 3959660571) (lf 3959660571)) (lf 6241738765) (lf 974943) (lf 801722103908155412)) (node (node (lf 19596607528) (lf 1044949469739221040) (lf 19596607528) (lf 19596607528)) (lf 104576584825608357357895706) (lf 3178801) (lf 1098989367538212938))) (node (node (node (lf 13355786375) (lf 1044909887589253128) (lf 13355786375) (lf 13355786375)) (node (lf 11216124826914795094032) (lf 9002947960054632546364) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 1080992019110461608) (lf 6420223621556246741008)) (node (node (lf 82209907429036952849055752) (lf 990873288056373268) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16980091067) (lf 1675407238955417700) (lf 131954281152576)) (node (node (lf 33537050976269) (lf 8560172046994641551398) (lf 33537050976269) (lf 33537050976269)) (lf 114912858300615) (lf 1056881) (lf 990883183862710310)) (node (node (lf 1035923583082487942) (lf 7453367409167124955186) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1567320846287716380) (lf 3260741) (lf 1099005865245966440))) (node (node (node (lf 92368641532038) (lf 1044912086343614476) (lf 92368641532038) (lf 92368641532038)) (node (lf 135802102669491) (lf 8560280149878373056580) (lf 135802102669491) (lf 135802102669491)) (lf 7584211023) (lf 105562780467216)) (node (node (lf 5570207763) (lf 7453313349478921994260) (lf 5570207763) (lf 5570207763)) (lf 106115557171361) (lf 13872528069060857757752) (lf 131956025983066)) (node (node (lf 121508719730829) (lf 1044932977064558640) (lf 121508719730829) (lf 121508719730829)) (lf 131955422773392) (lf 3293449) (lf 1098983324385181746)) (node (node (lf 7046897705) (lf 7748569357542543196210) (lf 7046897705) (lf 7046897705)) (lf 843877) (lf 3211601) (lf 7674512142180183867400)))) (node (node (node (node (lf 1138823) (lf 1098953083654111240) (lf 1138823) (lf 1138823)) (node (lf 12550758539) (lf 8560172056890246201400) (lf 12550758539) (lf 12550758539)) (lf 893029) (lf 3211625)) (node (node (lf 10537246859) (lf 8560181039900245147660) (lf 10537246859) (lf 10537246859)) (node (lf 105565532897448) (lf 990906274479308880) (lf 105565532897448) (lf 105565532897448)) (lf 62129454063665) (lf 8855220874082240544808)) (node (node (lf 450583) (lf 9002902902068126203924) (lf 450583) (lf 450583)) (lf 129207314768011) (lf 139105067245757) (lf 666609717040283660)) (node (node (lf 2214830097) (lf 1044942872669356080) (lf 2214830097) (lf 2214830097)) (lf 134155184259268) (lf 3326245) (lf 936857580520210502))) (node (node (node (lf 13221568645) (lf 7674728314962298044424) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664227982) (lf 990893080339775544) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 15638257831) (lf 3187075)) (node (node (lf 11745222791) (lf 747678905225494548) (lf 11745222791) (lf 11745222791)) (lf 9224227824150620029082) (lf 8255332435) (lf 105564793733166)) (node (node (lf 10537361547) (lf 828753594659766310) (lf 10537361547) (lf 10537361547)) (lf 5436383245) (lf 2105591) (lf 909808494965243924)) (node (node (lf 1368103) (lf 115455969345584) (lf 1368103) (lf 1368103)) (lf 121510733373595) (lf 3359031) (lf 114356457824336))) (node (node (node (lf 13355901063) (lf 6789068428839538032652) (lf 13355901063) (lf 13355901063)) (node (lf 1378164162030886930) (lf 7674737355146901635140) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 1925227) (lf 95667175669776)) (node (node (lf 88520417976457) (lf 6936777493816350752788) (lf 88520417976457) (lf 88520417976457)) (lf 532543) (lf 974951) (lf 2064508)) (node (node (lf 85837127663781805736280076) (lf 9002947947960004640806) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1071971074416656526) (lf 2105597) (lf 107758515421232)) (node (node (lf 3288670247) (lf 8560172053591711318066) (lf 3288670247) (lf 3288670247)) (lf 2072797) (lf 3211591) (lf 6789032397843495747592))) (node (node (node (lf 2885787659) (lf 7231925394598193938444) (lf 2885787659) (lf 2885787659)) (node (lf 135801968418983) (lf 1098986069003436100) (lf 135801968418983) (lf 135801968418983)) (lf 16175194343) (lf 138548129792016)) (node (node (lf 10134659219) (lf 8560117993903508357140) (lf 10134659219) (lf 10134659219)) (lf 1153027620231119008) (lf 16980599027) (lf 666607515869544456)) (node (node (lf 270351) (lf 882806686598234160) (lf 270351) (lf 270351)) (lf 1522279352254488594) (lf 3490065) (lf 945857083193573432)) (node (node (lf 89464347826477860678582280) (lf 8560235103986494619698) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 942183) (lf 3277139) (lf 747672308155727880)))) (node (node (node (node (lf 1089541) (lf 8117369107938839773192) (lf 1089541) (lf 1089541)) (node (lf 12617859212) (lf 9002902921859335503928) (lf 12617859212) (lf 12617859212)) (lf 16443580645) (lf 3285391)) (node (node (lf 702640716170477700) (lf 909804097791148044) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12886417576) (lf 1098992666073202768) (lf 12886417576) (lf 12886417576)) (lf 141303419314385) (lf 102265856147496)) (node (node (lf 1237127) (lf 9002920916466635718676) (lf 1237127) (lf 1237127)) (lf 128657491845258) (lf 141304224522429) (lf 990868890211549196)) (node (node (lf 4362346513) (lf 108858899480624) (lf 4362346513) (lf 4362346513)) (lf 1098999269451923604) (lf 3326247) (lf 108858899685446))) (node (node (node (lf 882786900221427845) (lf 909801898767892488) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 35737416622097) (lf 1098979471933669432) (lf 35737416622097) (lf 35737416622097)) (lf 16577781927) (lf 3506557)) (node (node (lf 1187857) (lf 765693303735009300) (lf 1187857) (lf 1187857)) (lf 35738222026781) (lf 16443662547) (lf 131953073193006)) (node (node (lf 14698111123) (lf 1044926379994775590) (lf 14698111123) (lf 14698111123)) (lf 7315628101) (lf 2056431) (lf 1044940126843371540)) (node (node (lf 100617059377319) (lf 1098999263142838320) (lf 100617059377319) (lf 100617059377319)) (lf 990912328639266970) (lf 3506491) (lf 1044950569250971730))) (node (node (node (lf 2751602697) (lf 9002677717688710758412) (lf 2751602697) (lf 2751602697)) (node (lf 133053390700723) (lf 909834884116725828) (lf 133053390700723) (lf 133053390700723)) (lf 16040943819) (lf 100065222246416)) (node (node (lf 720655664502898824) (lf 7674647256766074994708) (lf 720655664502898824) (lf 720655664502898824)) (lf 1581247) (lf 2023655) (lf 105565330604086)) (node (node (lf 121506572230797) (lf 7231925411090868355114) (lf 121506572230797) (lf 121506572230797)) (lf 7583965263) (lf 2105537) (lf 127550328922160)) (node (node (lf 31339370061863) (lf 8117459203021131530290) (lf 31339370061863) (lf 31339370061863)) (lf 778331) (lf 3342663) (lf 630578721870413832))) (node (node (node (lf 11476770955) (lf 7674674273965792755724) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651826838) (lf 8560226109981379395658) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16040943791) (lf 105563585773596)) (node (node (lf 12013723795) (lf 7453331363877431509012) (lf 12013723795) (lf 12013723795)) (lf 15302434948) (lf 16846315739) (lf 801715506838388744)) (node (node (lf 86441664369572614215221262) (lf 1044936275599491120) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 1728659) (lf 3375389) (lf 882808887433527356)) (node (node (lf 128105521160329) (lf 9003056040948131495986) (lf 128105521160329) (lf 128105521160329)) (lf 1925349) (lf 3391835) (lf 9002758780282980319240))))) (node (node (node (node (node (lf 90119) (lf 882780298319101960) (lf 90119) (lf 90119)) (node (lf 127555698237576) (lf 846777892263657528) (lf 127555698237576) (lf 127555698237576)) (lf 133056612319460) (lf 3293533)) (node (node (lf 13624369291) (lf 9002839847275296391180) (lf 13624369291) (lf 13624369291)) (node (lf 3825655849) (lf 990902975944425546) (lf 3825655849) (lf 3825655849)) (lf 1974385) (lf 138548935098396)) (node (node (lf 7748434236364146507923) (lf 846758101054357524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1468229558850871302) (lf 9298289549712696230074) (lf 936823495659749384)) (node (node (lf 1269911) (lf 936852081955274800) (lf 1269911) (lf 1269911)) (lf 16443400389) (lf 3490079) (lf 936856481008582724))) (node (node (node (lf 106501) (lf 7748461248061741924360) (lf 106501) (lf 106501)) (node (lf 26941189349415) (lf 9002920936257845018680) (lf 26941189349415) (lf 26941189349415)) (lf 7047274567) (lf 3277173)) (node (node (lf 5301985295) (lf 9002947933666353479692) (lf 5301985295) (lf 5301985295)) (lf 103916399648939) (lf 1153054011731804368) (lf 131952670539816)) (node (node (lf 466965) (lf 8560280123490093989908) (lf 466965) (lf 466965)) (lf 7315480645) (lf 1139548161054572732) (lf 747678908379611156)) (node (node (lf 1319057) (lf 1044946171204288560) (lf 1319057) (lf 1319057)) (lf 16510402710) (lf 3326251) (lf 1044946177043005514))) (node (node (node (lf 9597689991) (lf 8560235080896750436360) (lf 9597689991) (lf 9597689991)) (node (lf 62125695639569) (lf 8560199080687033729084) (lf 62125695639569) (lf 62125695639569)) (lf 132506789404841) (lf 3506559)) (node (node (lf 82209907429028706310520840) (lf 882786895388868628) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 12953559227) (lf 16846315699) (lf 131953878499386)) (node (node (lf 1286173) (lf 8560118003799113007142) (lf 1286173) (lf 1286173)) (lf 44535523139655) (lf 1153058960071049406) (lf 860288695038050342)) (node (node (lf 100617059360903) (lf 7453313365971596410930) (lf 100617059360903) (lf 100617059360903)) (lf 8389369947) (lf 3547567) (lf 120953527591004))) (node (node (node (lf 79174032212100) (lf 909804095509233676) (lf 79174032212100) (lf 79174032212100)) (node (lf 93696104730989123407757334) (lf 936856481880997956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1126030764498567338) (lf 131951059927056)) (node (node (lf 936836693155217544) (lf 6936804515414115024916) (lf 936836693155217544) (lf 936836693155217544)) (lf 96718788228421268288241712) (lf 958569) (lf 138551351017536)) (node (node (lf 103914386137229) (lf 882803388063301680) (lf 103914386137229) (lf 103914386137229)) (lf 14027448465) (lf 3293443) (lf 936846585403932722)) (node (node (lf 3288670217) (lf 8117477217419641045042) (lf 3288670217) (lf 3288670217)) (lf 14765654176) (lf 3408207) (lf 6789068426640514777096)))) (node (node (node (node (lf 1106053) (lf 990866690986606600) (lf 1106053) (lf 1106053)) (node (lf 12550791339) (lf 7674728341350577111096) (lf 12550791339) (lf 12550791339)) (lf 860261) (lf 3162467)) (node (node (lf 1946296333) (lf 8560172032700990390284) (lf 1946296333) (lf 1946296333)) (node (lf 466985) (lf 8560235120479169036368) (lf 466985) (lf 466985)) (lf 62129722695761) (lf 138548935098396)) (node (node (lf 10537312389) (lf 8560172037099036901396) (lf 10537312389) (lf 10537312389)) (lf 1663051) (lf 68726792364093) (lf 74774039224328)) (node (node (lf 1564823) (lf 909834881834975280) (lf 1564823) (lf 1564823)) (lf 14832672917) (lf 3227941) (lf 107759388057668))) (node (node (node (lf 565253) (lf 9002839845076273135624) (lf 565253) (lf 565253)) (node (lf 855780147877691534) (lf 8117513249515194957880) (lf 855780147877691534) (lf 855780147877691534)) (lf 16040927463) (lf 3449251)) (node (node (lf 13892722831) (lf 1044912086612508684) (lf 13892722831) (lf 13892722831)) (lf 138001394393259) (lf 8255348851) (lf 1425454)) (node (node (lf 6107144219) (lf 9003056024455457079316) (lf 6107144219) (lf 6107144219)) (lf 7315480589) (lf 909407) (lf 828743701672427540)) (node (node (lf 160535408869380) (lf 114356457701424) (lf 160535408869380) (lf 160535408869380)) (lf 121510733439179) (lf 3211569) (lf 945870277333106768))) (node (node (node (lf 11208351879) (lf 9003056017858387312648) (lf 11208351879) (lf 11208351879)) (node (lf 11216124835161333628944) (lf 8560280145480326545468) (lf 11216124835161333628944) (lf 11216124835161333628944)) (lf 128108541542568) (lf 7084306408210998558736)) (node (node (lf 79724190736521) (lf 1044916484390125588) (lf 79724190736521) (lf 79724190736521)) (lf 12953559197) (lf 16980549875) (lf 1687630)) (node (node (lf 51129237020685) (lf 882796793678037030) (lf 51129237020685) (lf 51129237020685)) (lf 131405666967755) (lf 1056833) (lf 1044926379995160614)) (node (node (lf 1035927981128999046) (lf 7674728338052042227762) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1810651) (lf 3293509) (lf 1099005860212703327))) (node (node (node (lf 92368641532036) (lf 76973062094860) (lf 92368641532036) (lf 92368641532036)) (node (lf 101717107859607) (lf 990899677409542212) (lf 101717107859607) (lf 101717107859607)) (lf 7449927727) (lf 8855301925681393827856)) (node (node (lf 5570224147) (lf 7674674278363839266836) (lf 5570224147) (lf 5570224147)) (lf 141300197728441) (lf 8389615707) (lf 138553095848026)) (node (node (lf 6936696433977169445004) (lf 97863783039024) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 185825116242003) (lf 3375377) (lf 882810542673657912)) (node (node (lf 7046766601) (lf 8117504239017405317170) (lf 7046766601) (lf 7046766601)) (lf 876645) (lf 3342673) (lf 8559955857719852957704)))) (node (node (node (node (lf 1204359) (lf 7231925392399170682888) (lf 1204359) (lf 1204359)) (node (lf 15772115115) (lf 882806689282687032) (lf 15772115115) (lf 15772115115)) (lf 7852564549) (lf 3309929)) (node (node (lf 9731940485) (lf 7674755338759085572108) (lf 9731940485) (lf 9731940485)) (node (lf 12886417590) (lf 9003002014245277368400) (lf 12886417590) (lf 12886417590)) (lf 111225898279995991998988336) (lf 100066832859176)) (node (node (lf 12282159251) (lf 8117477200926966628372) (lf 12282159251) (lf 12282159251)) (lf 128657491869899) (lf 139105067049149) (lf 882782499154460684)) (node (node (lf 4362346525) (lf 107759387836464) (lf 4362346525) (lf 4362346525)) (lf 120960373522580) (lf 3162407) (lf 945864779774967878))) (node (node (node (lf 10000375941) (lf 8560172030501967134728) (lf 10000375941) (lf 10000375941)) (node (lf 35737416622121) (lf 9003002001051137835064) (lf 35737416622121) (lf 35737416622121)) (lf 16040911047) (lf 3219847)) (node (node (lf 13892706439) (lf 6789149498030877360148) (lf 13892706439) (lf 13892706439)) (lf 9224227824150619963546) (lf 7718199347) (lf 8855301942174068244526)) (node (node (lf 12550643867) (lf 909818389160394790) (lf 12550643867) (lf 12550643867)) (lf 7315628113) (lf 2105583) (lf 936830092729516052)) (node (node (lf 10846928735012546469894) (lf 1098993765584617520) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 138003542139035) (lf 3408183) (lf 1098992666073096272))) (node (node (node (lf 13356032135) (lf 6936642381429482881036) (lf 13356032135) (lf 13356032135)) (node (lf 102816619585683) (lf 7674755369545411149892) (lf 102816619585683) (lf 102816619585683)) (lf 7315742795) (lf 7084333429808762830864)) (node (node (lf 114908697043081) (lf 7231925398996240449556) (lf 114908697043081) (lf 114908697043081)) (lf 516155) (lf 974903) (lf 138552290541646)) (node (node (lf 86322065875085) (lf 801734195516145706) (lf 86322065875085) (lf 86322065875085)) (lf 1071971074416623758) (lf 17249050817) (lf 108858027065392)) (node (node (lf 3825541159) (lf 882803390747803698) (lf 3825541159) (lf 3825541159)) (lf 1810589) (lf 3227975) (lf 7231754255613330292744))) (node (node (node (lf 5033517067) (lf 9002812825677532119052) (lf 5033517067) (lf 5033517067)) (node (lf 135801968320663) (lf 7674755370644922777670) (lf 135801968320663) (lf 135801968320663)) (lf 16175194319) (lf 92369446043676)) (node (node (lf 10403094675) (lf 828743702544842772) (lf 10403094675) (lf 10403094675)) (lf 1613893) (lf 16980599019) (lf 666607518017028104)) (node (node (lf 778273) (lf 909828284765110320) (lf 778273) (lf 778273)) (lf 1522279352254488594) (lf 3277077) (lf 990893079467360312)) (node (node (lf 101716168335497) (lf 9002956961756329164850) (lf 101716168335497) (lf 101716168335497)) (lf 942187) (lf 3293523) (lf 6789149491433807593480)))) (node (node (node (node (lf 872488965) (lf 9002812823478508863496) (lf 872488965) (lf 872488965)) (node (lf 1540266) (lf 7674755362948341383224) (lf 1540266) (lf 1540266)) (lf 15638241477) (lf 3457393)) (node (node (lf 3154255887) (lf 9002920912068589207564) (lf 3154255887) (lf 3154255887)) (node (lf 1531963) (lf 8560280157574954451026) (lf 1531963) (lf 1531963)) (lf 1153054011731804368) (lf 105564391079976)) (node (node (lf 1499287) (lf 8560226080294565445652) (lf 1499287) (lf 1499287)) (lf 5436432453) (lf 139104664395965) (lf 1044912086343737356)) (node (node (lf 10805813393) (lf 1098987168514752560) (lf 10805813393) (lf 10805813393)) (lf 134155184144532) (lf 3424553) (lf 1098987168514957382))) (node (node (node (lf 1105927) (lf 9002920909869565952008) (lf 1105927) (lf 1105927)) (node (lf 62126769446959) (lf 7453367414664683094076) (lf 62126769446959) (lf 62126769446959)) (lf 15503777959) (lf 3539325)) (node (node (lf 9346855575561) (lf 6936741465019331723284) (lf 9346855575561) (lf 9346855575561)) (lf 68723839311931) (lf 16443662515) (lf 105565330604086)) (node (node (lf 12550627467) (lf 91266713255974) (lf 12550627467) (lf 12550627467)) (lf 6241689613) (lf 2056383) (lf 1044916484390510612)) (node (node (lf 96218610196615) (lf 127550597431344) (lf 96218610196615) (lf 96218610196615)) (lf 1126020867820241050) (lf 3178813) (lf 115455969452114))) (node (node (node (lf 9740061023700435124228) (lf 8560036924712169029644) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 133053122240658) (lf 9002920942854914785348) (lf 133053122240658) (lf 133053122240658)) (lf 16040943787) (lf 102264245534736)) (node (node (lf 7674566190327676371080) (lf 7748434233061047418900) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1564859) (lf 16577781943) (lf 131953610063926)) (node (node (lf 88521223348365) (lf 9002812842170206535722) (lf 88521223348365) (lf 88521223348365)) (lf 5436465169) (lf 3162371) (lf 7248535600)) (node (node (lf 26940786663433) (lf 8560181060790966075442) (lf 26940786663433) (lf 26940786663433)) (lf 778319) (lf 3162443) (lf 6124985639985762959368))) (node (node (node (lf 13624254603) (lf 7748461250260765179916) (lf 13624254603) (lf 13624254603)) (node (lf 9076653868811560468630) (lf 936859780415881290) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040911055) (lf 1277980)) (node (node (lf 14161207443) (lf 7674692292762348781588) (lf 14161207443) (lf 14161207443)) (lf 179227241070663) (lf 16846315707) (lf 828737104602660872)) (node (node (lf 1319067) (lf 101162317971504) (lf 1319067) (lf 1319067)) (lf 14698569875) (lf 3473693) (lf 1044938474623066172)) (node (node (lf 101166412513416) (lf 1098976173398786098) (lf 101166412513416) (lf 101166412513416)) (lf 1990885) (lf 3490139) (lf 9002776794681489833992))))) (node (node (node (node (node (lf 155655) (lf 909801896485978120) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 9002857885863061717048) (lf 1400875) (lf 1400875)) (lf 1876069) (lf 3342685)) (node (node (lf 13624500363) (lf 7453367388276404027404) (lf 13624500363) (lf 13624500363)) (node (lf 466999) (lf 1044946171472969802) (lf 466999) (lf 466999)) (lf 62129856946281) (lf 105563585773596)) (node (node (lf 1220629) (lf 7453367392674450538516) (lf 1220629) (lf 1220629)) (lf 15503843527) (lf 68727329366109) (lf 945830694914506760)) (node (node (lf 1269903) (lf 1044938474622779440) (lf 1269903) (lf 1269903)) (lf 14161584277) (lf 3522847) (lf 945863680263340100))) (node (node (node (lf 4630618117) (lf 8117396129536604045320) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122137102) (lf 8560226100085774745656) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 7047274535) (lf 3309941)) (node (node (lf 9731956875) (lf 8560235083095773691916) (lf 9731956875) (lf 9731956875)) (lf 103916399648923) (lf 140753663492304) (lf 138549740404776)) (node (node (lf 270345) (lf 990873289130475540) (lf 270345) (lf 270345)) (lf 5033730061) (lf 1153060609204125884) (lf 81370236190740)) (node (node (lf 1581217) (lf 111057922768944) (lf 1581217) (lf 1581217)) (lf 135254024700054) (lf 3359023) (lf 1044946171204460618))) (node (node (node (lf 10134560903) (lf 8560280116893024223240) (lf 10134560903) (lf 10134560903)) (node (lf 62126769446929) (lf 8560226102284798001212) (lf 62126769446929) (lf 62126769446929)) (lf 132506789388457) (lf 85771570872336)) (node (node (lf 82209907429036952849072140) (lf 909808493555744788) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 139101174472891) (lf 16309182643) (lf 138550948364346)) (node (node (lf 15944730714125) (lf 7674692302657953431590) (lf 15944730714125) (lf 15944730714125)) (lf 100949364644900102929465358) (lf 1056893) (lf 882796792805621798)) (node (node (lf 819750800968704134) (lf 9002839868166017318962) (lf 819750800968704134) (lf 819750800968704134)) (lf 6241869853) (lf 3178821) (lf 1098999263142862940))) (node (node (node (lf 756683911430455428) (lf 936825693676109836) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 101717107957927) (lf 9002947964452679057476) (lf 101717107957927) (lf 101717107957927)) (lf 8389533805) (lf 138548129792016)) (node (node (lf 1204243) (lf 7231952420594004721684) (lf 1204243) (lf 1204243)) (lf 96718788228421268288176160) (lf 958521) (lf 119860592590926)) (node (node (lf 121506572181645) (lf 909824986230177840) (lf 121506572181645) (lf 121506572181645)) (lf 132505178595473) (lf 3350935) (lf 1044932977064927282)) (node (node (lf 7046832169) (lf 8560199075189475590194) (lf 7046832169) (lf 7046832169)) (lf 17181671584) (lf 3490127) (lf 6936642379230459625480)))) (node (node (node (node (lf 1138821) (lf 1044909887320358920) (lf 1138821) (lf 1138821)) (node (lf 11745452171) (lf 7748515317645549535288) (lf 11745452171) (lf 11745452171)) (lf 7852630117) (lf 3342691)) (node (node (lf 86321394720907) (lf 882782500026875916) (lf 86321394720907) (lf 86321394720907)) (node (lf 106115288719529) (lf 9002956978249003581520) (lf 106115288719529) (lf 106115288719529)) (lf 62129722695729) (lf 7084333443002902364200)) (node (node (lf 85771907383428) (lf 882786898073387028) (lf 85771907383428) (lf 85771907383428)) (lf 6107553867) (lf 114852675792889672121417788) (lf 1098953083654234120)) (node (node (lf 855771900466610318) (lf 936856480001851440) (lf 855771900466610318) (lf 855771900466610318)) (lf 16443482261) (lf 3260709) (lf 1098986069003329604))) (node (node (node (lf 9463472261) (lf 7674692286165279014920) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176664260774) (lf 8560235107285029503032) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 16577798375) (lf 3473785)) (node (node (lf 11745222795) (lf 9003056020057410568204) (lf 11745222795) (lf 11745222795)) (lf 102816351084699) (lf 7852679251) (lf 131953073193006)) (node (node (lf 6107389979) (lf 1098959680724369428) (lf 6107389979) (lf 6107389979)) (lf 6241787973) (lf 115457138689183988937637950) (lf 882786897200971796)) (node (node (lf 160535408869380) (lf 1098992666072973360) (lf 160535408869380) (lf 160535408869380)) (lf 121510733439131) (lf 3244337) (lf 990906273606893648))) (node (node (node (lf 13355835527) (lf 1098953083654602760) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 1044938474891575356) (lf 1466419) (lf 1466419)) (lf 131957033582760) (lf 92368640737296)) (node (node (lf 114908697059469) (lf 81371108605972) (lf 114908697059469) (lf 114908697059469)) (lf 16980123837) (lf 16980549861) (lf 1785946)) (node (node (lf 51131384569877) (lf 909818391442309158) (lf 51131384569877) (lf 51131384569877)) (lf 114912858300559) (lf 8657969217) (lf 882798991828877354)) (node (node (lf 1035927981531652230) (lf 7748515314347014651954) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 16980353243) (lf 3342661) (lf 134148204101727))) (node (node (node (lf 1138699) (lf 1098955282677366796) (lf 1138699) (lf 1138699)) (node (lf 135802102669479) (lf 1044942872938086468) (lf 135802102669479) (lf 135802102669479)) (lf 7449731119) (lf 119856431841296)) (node (node (lf 5570256915) (lf 7748461254658811691028) (lf 5570256915) (lf 5570256915)) (lf 1153027620231151800) (lf 8389615675) (lf 138554572243056)) (node (node (lf 8117288054694580748428) (lf 1098976173398310960) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 185823505571858) (lf 3440913) (lf 882806688410271800)) (node (node (lf 31339370061833) (lf 8560226096787239862322) (lf 31339370061833) (lf 31339370061833)) (lf 942181) (lf 3162451) (lf 666607518889443336)))) (node (node (node (node (lf 1204363) (lf 7674647250169005228040) (lf 1204363) (lf 1204363)) (node (lf 1053944579064422538) (lf 7453376419664914595896) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 958565) (lf 3342697)) (node (node (lf 10537279629) (lf 8117477196528920117260) (lf 10537279629) (lf 10537279629)) (node (lf 12416630952) (lf 1044949470007853136) (lf 12416630952) (lf 12416630952)) (lf 111225898279995991730552880) (lf 1376296)) (node (node (lf 1237139) (lf 8560199058696801173524) (lf 1237139) (lf 1237139)) (lf 119860593516682) (lf 141304224719069) (lf 936825694683004940)) (node (node (lf 270353) (lf 1098986069003108400) (lf 270353) (lf 270353)) (lf 134155184259220) (lf 3211559) (lf 990900776048754758))) (node (node (node (lf 13221601413) (lf 882780301003620360) (lf 13221601413) (lf 13221601413)) (node (lf 26941189333009) (lf 1044936275868319800) (lf 26941189333009) (lf 26941189333009)) (lf 16040911015) (lf 3375485)) (node (node (lf 13892968591) (lf 6936723450620822208532) (lf 13892968591) (lf 13892968591)) (lf 9224227823600260169882) (lf 16577896691) (lf 113261375242286)) (node (node (lf 14698127515) (lf 936839987327270950) (lf 14698127515) (lf 14698127515)) (lf 6241787917) (lf 2105535) (lf 945837291984273428)) (node (node (lf 10847144907794660253702) (lf 1044956066809086000) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 138003407790235) (lf 3359035) (lf 990907373118521426))) (node (node (node (lf 7305658333200028598407) (lf 7674512144379207122956) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 133603213598867) (lf 8117477227315245695044) (lf 133603213598867) (lf 133603213598867)) (lf 7315742763) (lf 95667175669776)) (node (node (lf 114909770817677) (lf 7305712375291212873748) (lf 114909770817677) (lf 114909770817677)) (lf 516151) (lf 2023667) (lf 138553095848026)) (node (node (lf 103914386186389) (lf 945849385739485226) (lf 103914386186389) (lf 103914386186389)) (lf 1071970524325265550) (lf 2105585) (lf 111057050353712)) (node (node (lf 2751782921) (lf 9002893911361545863218) (lf 2751782921) (lf 2751782921)) (lf 16980353181) (lf 3260743) (lf 7453115184498247565320))) (node (node (node (lf 9597722763) (lf 7231952416195958210572) (lf 9597722763) (lf 9597722763)) (node (lf 7010591510958326464662) (lf 8560199086184591867974) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16175194287) (lf 95667980976156)) (node (node (lf 12013707411) (lf 7231970434992514236436) (lf 12013707411) (lf 12013707411)) (lf 178127595151364) (lf 16980599003) (lf 747672311309844488)) (node (node (lf 221199) (lf 936849882931986480) (lf 221199) (lf 221199)) (lf 1794259) (lf 3293461) (lf 1044936275599810616)) (node (node (lf 128105521160359) (lf 8560280139982768406578) (lf 128105521160359) (lf 128105521160359)) (lf 1594336947366314084) (lf 3342675) (lf 7674593206973476683784)))) (node (node (node (node (lf 73733) (lf 7231952413996934955016) (lf 73733) (lf 73733)) (node (lf 1392780) (lf 8117477220718175928376) (lf 1392780) (lf 1392780)) (lf 16443547845) (lf 3482023)) (node (node (lf 5301739535) (lf 8117504218126684389388) (lf 5301739535) (lf 5301739535)) (node (lf 33539064487979) (lf 9003056064037875679324) (lf 33539064487979) (lf 33539064487979)) (lf 140753663541480) (lf 8855301938875533361192)) (node (node (lf 188437) (lf 936830093601931284) (lf 188437) (lf 188437)) (lf 7315529803) (lf 1153060609606975708) (lf 1044912086343999500)) (node (node (lf 12953329821) (lf 936859778536783920) (lf 12953329821) (lf 12953329821)) (lf 16510501062) (lf 3162411) (lf 936859779543466058))) (node (node (node (lf 2617319431) (lf 7748569334452799012872) (lf 2617319431) (lf 2617319431)) (node (lf 62125695688721) (lf 7674728343549600366652) (lf 62125695688721) (lf 62125695688721)) (lf 1908841) (lf 3359103)) (node (node (lf 26939175837705) (lf 801722100888240148) (lf 26939175837705) (lf 26939175837705)) (lf 68723570860061) (lf 16577880275) (lf 1490998)) (node (node (lf 14698111115) (lf 1098969576328527910) (lf 14698111115) (lf 14698111115)) (lf 7315431437) (lf 2023663) (lf 81371108990996)) (node (node (lf 127005338443943) (lf 1099005860212703280) (lf 127005338443943) (lf 127005338443943)) (lf 1126020867820175514) (lf 3350935) (lf 1098993765584724050))) (node (node (node (lf 92918464454791) (lf 8560054939110678544396) (lf 92918464454791) (lf 92918464454791)) (node (lf 133053390676114) (lf 7748569367438147846212) (lf 133053390676114) (lf 133053390676114)) (lf 16846250187) (lf 1179664)) (node (node (lf 936828446616682632) (lf 8117369114535909539860) (lf 936828446616682632) (lf 936828446616682632)) (lf 1564855) (lf 2023607) (lf 113262583201856)) (node (node (lf 103914654638229) (lf 7674728333653995716650) (lf 103914654638229) (lf 103914654638229)) (lf 7583965201) (lf 3187075) (lf 134148203995184)) (node (node (lf 57727649128487) (lf 9002902918560800620594) (lf 57727649128487) (lf 57727649128487)) (lf 17248788689) (lf 3195211) (lf 6272559592575707807752))) (node (node (node (lf 11476787339) (lf 8117396131735627300876) (lf 11476787339) (lf 11476787339)) (node (lf 1515577) (lf 9002947967751213940810) (lf 1515577) (lf 1515577)) (lf 16040911023) (lf 113260167282716)) (node (node (lf 12013756563) (lf 7748479269057321205780) (lf 12013756563) (lf 12013756563)) (lf 179225630400518) (lf 16846250203) (lf 882780300131205128)) (node (node (lf 1319063) (lf 1098979471933243440) (lf 1319063) (lf 1319063)) (lf 14832787653) (lf 3490077) (lf 1098981670956818492)) (node (node (lf 127555698237606) (lf 7231970454783723536440) (lf 127555698237606) (lf 127555698237606)) (lf 1925351) (lf 3539291) (lf 801715503818473480))))))
set_option maxRecDepth 524288 in
private def p18859 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14ec15a4b8789de0a8a5c2c5930b9d0eae278830f07552e0e1088464869302941a44b8186b20f8a5bfc095012200625bec03501352dee055863d841a08c231dc4670a920f2409684ed061e143c31d83aa8bf317e42bd45818a1e160431e457182a615c40634b79842e087a5bbc049039505de0bb815296eb10cc0e54b7383420fa25b8c46b068d18ee2df863a96df050428183be96db14fc1d24b4b815608c21ebc3d716212d1e19888628c43170c3104b41834a0f9a58bc1a507d12c460d083e69613178c2b64b03890208c2573c46f044d15f6218844c8ae315c42be4ae58ac6172a179c2db05e52b260228047031d227e0bd860c8cab004c031449d88ea1272322c4ed0c15190e04f80c88c8311dc117463f8206131c12f4527806a149a31cc2e1169518d62078ae48c67105c570462b9622227a312c32d1681187e0108b468c3b091432a45b188b216c2305c3db162d060e0c18ac88c13155c58445fd80522b422e2c02b16050ba62068ae685a70b4c174426585ae0992113c2d9044d0b9616982e487570f6c1d5434787ba0d1a2b2c5c50ac9170e2e285c282f7182c0bd457f8c1615fa2f3c60b0bcd16fe30585fc8ae7182c2b945938b7e164a005c6090015181630486048beb18242fa461b8c3e18722fdc6390bf516e631c85b88b0f19042c345f98c8217e22f1c6410bc516de32085b68b6719042d9460f8c361892301c61b0c05178631585e08b5f18ac2d745eb8c6a17aa2d6c6350b590fde31983f68abb18cc2ae45ef8c6617ba297c6430a5d1836322852e8b0f18fc29743f78c1a0fda2c2c60f07ed05ee2c2817a8acb161c0bd400b8aca002a2aec55d00152dae20781b085430b5415042a385aa0a8a1a4c3dd06910bce0d382f295c7104c5714b0d83422c32036c2e100d908be170822e84f70b7c13d427d85be09f215bc2dd056d0ac616e82b084ef0b7c13b427985be09e2177c2db05dd2b7616f8adc96d300dc55b4b67883613422c1c58302f52d9601582f68c5b1004268459d8c5a167236dc04d031d1a6623b849e82db04d40b646278aee189a144c0b3015e0062142c3d307cd0a06142828905021a62142c6db050a1a725b1c0a7031d16062e2858096c310cc2264b5f88e611c42024b5d8866112a44ec325067e22725adc5330a72147a5acc133012605b25abc46308090ace16e82b296ab115c03983f70412183c2d2c5bf0b492d4e00a806296a301240e64b4f887610dc2a246158c2a15ae304856a969b10cc0e442b585ba0ad2119c2e104652d2e1178b4988fe11ec2024b4580e6082a179c55b05e5225e44b8b4511160c944554b45912e2d14191888e968f102c17b4b458652225e44d88970676221a5a1c8c10246200235ec28705161af25a0c32b064e29b21cac4bb0729173630485cc8aef18242bb45f3882e17cc30d858f051a06ba2bcc5cf0b7e15e259fc3ff0802141259ec3fb07fa1412558c43d15612cee2aa85229673156c0d382f0966f02ac0704b358aaa0bc2599c1a305e1149e04b80930a4e013400c4b31881e007c0d84b2f8826115c0398ae304122cb62cf85889657069458d4b278ab62c9a2d8c0750411039631985b081bf03940c080de9653048c46246558472090c32a4b27834e0fa206ec0ad01b917262e48a65082a2a6a2e4c40f0822299a2b4c5690b912c9603e8316964704dc099831696432acc00c8131031d169e32085a6963f075c45944f389ea13cc2024b1d83462c6e05580e2926f24dc0eb8808962b01f418c48a3935a0c944cf4895912a299458a8a54912b225419383251145225653e833f11292c6616d82f282ef05dc0634b17825a0eaa58ac32d064a22222eec0b70bb92c4e03e831a96232c44532833d11452c4619d83411111227e44f8a93067e2982587c2dd0a0211c42a24b0d87aa0f9a585c03905f52c260d382f2960f131c081825c960b02ac0d180da960703a40844b01881a06ba57fc42b00860c0a57ec1ad15f701742c585698c6a15a257cc47709452bde01a810e95eb035404d4af381ee2bc601a8165021d2bbe2c481ae95db154428f4aeb83da06b2574c55f0b8d2b9e0f381ac95cb141c2654ae3804a06c230cc62b0c312b8628484ca95bf00bc56b4add89be047413c4adb8026003c0324ad98026003c56bc0d500c92b56262850304bd2b4e075810895a3105c0d84acf89be04741d145758212163c30d8574959b00dc17d4acb88ea128a564c18102fe08cc29f827a80db11dc119406b80da00340354ac7886607dc562c26d158701440e644a79546043a250c4a10a6a129a560c463010e0c62551c0f501e6063a2eec48106a508c617082308b3712041ab452782aa0574049818f01e6166a292c5250a62149a2cdc09b003205540ae8aa28acf159c2cd45d98c1217622e8c6330bb9157e2af85d0957f000455ec427036d167e319859e95770ca44c845638ac617ca309c425060115862b086128ba715842e94ab989ca21ba2cbc6350b2d2ade20e82fa845b0b841164ab58b2e18d42d045958c6616522b8c61f0ae12ace08b811b0031046608c811500310bc616d82f0956301540e642e785a60b9a557c05f00c20062556c0f7155712f412e4aa9826604dc18d4aa7954e288c19f8a0a954f0cb41938a14949f099c14a4989931212442468986931326242498a4e954b0134551c051031d) (ReplayFast.packedGroup 6 0x5ba575c43506152b4e027818e95a3130412f484f815a063a424c2cf166920f623c84048ffb069c5e647fb8a6a14ec28f417b805205ea3f7c4b104a11fa602480648fbf000417b45b18bfa2cb42d847dd8bb21642387c02f00f62bd2379c02d1751189e0fa8b508c17310c30b45ff881a079c61f45f5881230a22f4c22516a916ee00b810e8acb03dc08742e9804a0ba21a2c345049d1576213803f03c206da2a3c40d15d50d1e2f4834689a7012403444b3897a03dc12f446d88323172150c41f17e9093e021842b060105ee2578ad30c4e132a0a5c4bd09a105260f88c20823f17d41b840ef808606da051c11f0146006c077858915a1051e2198c6681df03bc0518039006603ac20b84af003606c42c7860f0996051c28487ee828f00e401980eb028e139c3f24147802200e401980eb01e21f8c2cf87e70b2a001c0a38c6d0fdd051e01980390fce0be401b8011001e100427287ed089a07440fb87dd043e0a9410b82590446098c0da40ef814600cc01c80ef023e03ac3f4832d0fdd047e08f80a281df051c127801b007200cc2318453095e105c08f81b101d603bc2c4858f0dea1bcc3f787df0b3e0fdc3078633165e2d14265846d09de151c269852f0b720a820a3c0330072047c07880eb0fc5047e20b801b095e31240d840a385f200cc00d884f0826028c2c481ad18ea21340e88b610ff6074c40940a38bde167c019801b00721fc4075884f0826052c63b883d0e1e1c4400785750292051c0a68849023e0f3418d84630ffa01cc6018b2f0aba028c0bd85650b7617fc259860b06e531de019832d109d12ce25984b505412b8e218830a8aeb15d45714c75881a06c20a5c14b0aea06c2639c463063531062048c4117272e4c0d64c7187ea0c42637c1e5119901c607780710ab931b612f829d054a300c3ef4c6b884a31a6020830098cf099c0e64c6589f214825e8c42717a1318e3098c2506dd3186133825c9847308c2fe4a5789be295a62fc3fb07f20d2c18580130631317601681b098b7009400f87d48563084c09e82b098b3106401681ac98af074c0d64bdf805a2f7a623c419005a311c3a242e781ca16220cac19505cd305620c802d1829315606a8c1a8c6303c425a83728b87170c31845bd81ca16f2629c34b00fa0eb418b4c518ace173a627c595036d306e0178c1a989b004400b809a989718cc5fb8b6a989316242f7837095c312bc5704c47835e074c0ea8750988b08941244ba997522c02621c59303553106212848d088530fe2498442987b1094221456980420bdc2b4805c986700b40e884191865022e045855c97f72fec364476d85be0b6c35e82950ed930ee20184d0970b00b40f68b8505ed30e603d8216986f0c641a18612986b00b4619cba9035930c61ff81ce970b007c5c24c2f88c6021c10b4c21891e110a3a2c745184230b62a0818d074930ae5c984429853115c1fb4c2787fe0c62612c5630bad308e2fa859098430b7c1708c1f887a01540e74c1d883a2c2a60dc0651833004c04d4c1786962b0260acba90361304e21282fc98230eb45894c0f8206131c1304c0d883a2fd2605c61908d13026365823b0d5d301e25e825a980b0aec3634c0388ae2d1233dc67b0cf20af43424c0185b60b7c14a4bff884a01041814bfd896a03c41b84bfb8d5a08f43684bf985be0b6c35e474585be0b6c14a86bd0e892fde307858e97eb00cc17d4b8b85be0b6c148458786c62e2a16ac2d509de161a5f9c6c9057a1b0a5c2cb850359130626284c08a1f13bc2874bb780320a245db41a9805206a20a9c08d0326054a5f8c41f159906fe1188233042206fc2024bef8a660e925f6c53507d12fae0d2836917152e5e0528b9697d314cc29f849e97cf050428183bc97cb029c054801897c7137413e42f1859a0bc22c2c5930b092f864de81e510952f7e20c82f68b030afc2c04bdd97ba07b40f2897a97bb20040f3882897930afc5e44aa195660e92132c287022613541324a85950a28dc2738aa0950b13942748a3a94af04741d34101912e189452b833f150903f608080fd031d2f6e019806897b30ddc1cf4bd783420f541f24bd585be0a3c304457f85ba04d40c74451890202dc1aa444f889e0fe42284177832615cc2bf8176838b02cc0e2823297a70ddc1d14bd1807e06e25dfc481177d2f3e0c5827c979b156c1f34bcb859a2ce20a8cbb902a12f262338580978f0b1459c4bc58062019213bc11504ed2f0e08e83a497830a241194bbf816e08ca5dec015021d17a62b285e8977704ec0c74bb98afe16ea2c0c12b09de16040a94bb7841e08c22dfc5bf0b752ed60dd822f045a14fc0c5827a97130b145c44bb3841a2c0e05b8b02976300c45648018975f061c07148a39146263a5d6c1a51757154c1f443d784260f5a173c2e702a615fc2e040c7813e031a5d4cb8505ed2e2e2ab83e897132e2c10682f102fa06045c4460b89e2182a1ebc255003104ce2a983d6826304c40998aae974f04e45bf4b8782562e1a5d2c131026600625c3c2bf170d2cd60d18b348bcb17ec2f24ba38a6614e42914ba18aa613e42914b9f841a086a5cec32713292e6e26b854497330c3c5cbc46f068d13062608544972b15641784b938ac2162a5c8caa906ad2e3e0258064879f13dc1e78522971b027411d80c6971708342988535056a061c31e4b898c7a)) (q (ReplayFast.packedGroup 6 0x191e32388288cb707a40f681d71289194e2068413083229ba323c1d90fe9132e25884ca8b6f191c2db880e8c8f07b40eb893a8c4b07ac40745bd8246232a2dbc1ed03b21fca2c1c4af099515ee348869d047a1a922a7c31f06622632141c2830db910d629f8435197d150e2a782d2892b153c24a44739a021b22101c54308ba085c677807f031d040644b81010c4a0d0419e8a5a822304442bd858317aa2ce416281a7040616f42398447043e33bc67286db15b608022c1c57b08ea11cc238853f0b06330420245838af611d423984470b06334c65d8b548373010c0dc457b8a6a2c342bd8c090b670a3c179457b822219a415c8c09058a0b3c2db857b0d8208fc354457b8c8e1a0c35786c50db204ac2d9857b1951191e11f8677047e152c0cb87fd0786023435545b78cb619943fe86670c8e0f0c2a586530cba16cc31b850f88ce143a2d9c5b30b6e09941128b868cd32ce45b1811116722fb2101c2030a6a33f40888669040611c435881a11456281461c821c940b150c09a8ceb15923062500c9ff140a0c945004ceb840a33ec0c38cea945714d410182f10d62334a101c6690d6204441018bd51455340e017809a9a0308ec356420382222ccc358866908ea306c1018b3315d62d5267fc20504da0802675c205043a01ec6754c8580f60872101c295040519a6642866899fb05ac5884cdd859e2ce2669c29519b928ae5998cd318360802513ca2709ca28aa67dc09319f604d40ac8ce5043933ee100826d0126150c675818f02c2087267cc13505920aca66ec20503fe012466946db8a86337436d81ce99eb313457b4cdf96c62fb2654c3c902a53066017806496770b3c59d46b18a6a1ac460c849916e5306629a86b105e22d8c29a86b105e230625e4c2250b611ac633484470b7919a6044811118122ce43fe82c5059e0f0c33483c30da2065c11f854b0d5719dc3558bc90d6119a6338854b0c9219cc33481911791302660c8b6396c6302260cc11117db19ac338823d0cad2d8e123823f0d652cce0068c1882232fac0884583888e1282241c0d5043d0b6607d8ca882232fb424181a30a6a2ccc162821f16c6044442482f119ee087c10386cd0d5a1b0c369867d07ba029416c812b170e06442c14483990a120a66dccdb146d2d8e2a18ce519de2d8a66dc881067e284a241ccdf0905324609e8c908907336c5f68cf700c20884168853f043e117410982a519ea120a67bc1a5015a0d940704cf583ea0a54679c11904f933c613c81f504f933be0418ce489073364241843703fd03fe07f8aae97db336c06a8bec99db29242478a4699d733ac133820099d714ec10c82b319c933a6212814899cf010457ec01f15f933760288cd299b714d458b8beb19b60d9466c4cdb8a7e336c04a809106ca33745504cdb86ca2fac66d4ce588ba085a66dc5430a7614d41008b4f19b5338e20d8afa99c3067404b80da99bf14d41e98b40990705fc6414cd787f2335a02bc013001a070408c805699bb10d465d4cdb8906117410f4cd98a8614ec29a8b5115f6335e1fd848299ab133c3fd4cd38a8614ec29a8cca99a30adc1684cc588b60c62101c2031989333e03c8077031d333607f82a704b1013e027830a99972d3c0e74203885a10dc1014baf82fa2eba663c17f198d16f623984750a7e16f2664c2870d51321629a8b0c8fef07943fb452f886a3212278c3dd075613c429745bd99822d7a161c5bd0585331e0c580e086f30de41d14cc5839e080a2fdc63f159d14be2fd852e998710b42254afb885a112241ec01f15f6151a23ec47d107933061bc8cbf87460e7c08d830a830706ec0c14b99805e01a22f2c5e51731160e2dc8582997b079c0e987f89977321463a82009973047413e4cb783ce2a6265ac1bb03fd32ce0be83bc9963079441a4caf83ce07944204cad840206ec14a82049957328461e46158c2a30f231dc63b0d9d32a607f818e954f2b0443ccaa7110621dc1928878994f08040dd82949097212c41c832d0fb1329607583709947007c2a3804115f53286308859501dd327e08e827a989f313c2c44c9d802a0192605cc0b0b1903be21580ee993705fc1f44c998b5a162c0d64c97834a036a64aca2901aa20aa5f6c1a517d9324e18580b30459324609c8aae991f0a1c32d4c8d850e1b02645cc8b1052077c3fa4c8b83e207744a24c89879a1ff2643c03300c92ad602a81ca9257123c532491f923e124c248892a923f247c247891c913f003c009806882271354089889e8bb32b1c0c741b7956a06da2ccc5990bb22bfa642c35100aa0c2a2b4c0c30ad1320e0c580da8c2b185402e4c8183462c6263fc34d158131f60258ae298f702ac1164c798456120a539c17d030e036a458ca7315160c9c4584c77869a2c5263ac04b0615094e25880e904a5319e0ce80da8fdf03a43f7426187fa0fe41338c67002a09822bac0250ae906fe5a481be98db009462046f388161bca0a4c4090291317601281ac835f00a40d74c5b88162d925ccc0a517310eae09783aa971b066c5c64c498ab22c622a3c01f0a8d2f460f08bd0988700b462d4c3f8aa60a12304c2db0c1130a64b1822512a130860f18bdc979b01cc22b82089787105417b4ba9875a0c6a5aac4df17852d46216842f0a890bc60cf82f0968b01ec03b8230826f04dc1de4b2f83420f92596c18502fe) (ReplayFast.packedGroup 6 0xfac0db82088cff06b42e1858907e2167c10445c3989e06b22dfc559093d11fe170847f0a8912965af84a489770f940be83850b7d05d60ba83dd07b61b9c1ac8377097605f41e685bf877a14c41f144bb879a0f9209fc13f0b7d0656017867e82f30b345ca417582ea05e429983590d3d05d60bc817507b6156c14586e082eb05e42ab83db0dd605e42ad819507b61b8425d841f083605d43c687c908821bca0bac195099214ac0ba8529091a12442e144bb832a12ec0bc855309a11ae60d283e4897705e42ad86b9032a12ec29a853306b20e8c567817f03160f941a98403032a0d641c582950d7a2c4c36c87788d73065425d81790a620f341de817d06b20f920bcc6b901762e041e183db06b20fa45938b7303020f341b081788d732e041ed8359079a2c5c33745038282140c15945c385a6170c275419586b2065435c83cd07c51ae61ac81950a661a7e1e68bd302fe0f922dfc13b003116ee00785ba86c3154c34f4195923216fc1b083dd07b60d640ca85350aae154c37386eb0dda0d54233830708921f220cac91906b22c9c1ed83e3162e2dcc34f83c302f3249c1ee83db02f214a437386e10dda1a2c3378475058202341a98195097208ec58186b8924f249c375491986b206041f4855707ba0f6c48c86e7015a249e1af866e92330f6c37544ff87061e8227dc4fb09fe10123bec4170a16160a3adc0ad06a91d4e61282fe8dab105436a46c7885e135c2024685806e01f404d45ed96160e5a22cc3dd07b601d422c83108b7f13942df43618b7e13941b045d98f7a0e0c39f43618bb210743e4836106721c7a1b0c5d9083a1f241fd85bf06c2051419a831f0f861e9c608816702d61eec39e877d0bd714240bd43618bb200dc20e87c90b7e0f743ad84910bd6026c05d83610bda164c2fe873d066a0e343e145eb80fa0c7c3d345d987f616fc1ee86c70ea61e3419c831f0e2a1e0c60887870d0217dc2f885ef0b2617ac31186850bb20d82342c0bb07f6101c03e8c110f0e1a1404d801b005e06b402d86fe8ea71b1c3c683350f111d0e3ee86628daf10fc21046c78b7e101c199832f06620c7401686c70dab0bdc57286808d8f0fec3e287210f5230443de468582d619dc3bd4681895e0f6c1b6467f80fa006233cc07b0031176624887528b7f17642df878e8bb317643a1867902461c4233ccbf507f61f3c19c8335063e1c8c3e387ab079a2c4a333c07700fa0d4a331c3dd182519861ed80eb06dd197607c80188bf3010417f45d98bb216fc1c6878e8bb31f1c19a87ce8b7f0cc43e74251896a0942177c55505dd161e20c8c56844f16242a340a5814a089a276cc2f06a512e60438c7285e3015417843ab954a073a059c55901661a62178c43d06150a1626d83a4825b0ffc1fd844c816711dc1798b39034e161c3fe8beb0ab20b3c5c482f1016607dc1178207025904be260825a825b0f0c15c812c816711dc17981a70ab20bc45c487fd05b602cc5b4841d05f6087c1e6800f00222b440a185d9083a0bcc0c58229052e2f8c22640b38ab211dc142812f05e62b1c1788b8916720b3c3fe81a705b60f34059820f0452063c0a180f5054703f41cc40b388660b6c11884b901662cf40e6815384de1512097c477034e161c2ac82f116722e2416787fd07862fac15c822f040e04b61e6812f0dae1b1c33386d50d0a04b41d585f902a504be09782a30cc6198432e83ab0b7e2e1a097c6810cf219fc276812e85472464361412f825e0eac2df82a2923304ac5c38bb902a5243e02d867482a304ac0a88b868bb3176403644c3924e243c1918918815f2b040578318897f130c25f85449813135c2a284c3074d0a1623b81a70ab20b6c25b8bed08360a125f6c5590d3102be057823084930ba40f3858d0b5e09225eacae30862013c02a806c96c732641244b198866073225ccae7045d0a1614284d0896f12e425b854495cf07dc5b0494596261406280846305691b8e0528ae68dbb06942ad8b188d3f0f4c1f1469386c611d42ab84a4847b08f4349865104761a7a347c6dd03d61b8a326cb510891192e570844e847b1934123823d0c951936347823f0c9916a600c8289009208ca237c1d303c62512113c46f172e16a41134ae183fa10cc2244ab58802013a515c067008a012c1aa46dd8dba25ea502c80d0652201a4c2c53b0a62127a49dc5fb15b9232e4c489848b53179c2d4489b888a111c279489783ca221a30ac041091e10240f8861481d303ac07489ce8d371a6c33a82bb0d3905ee20b817a8cef103c570445d88ba19da1bcc4d706f10d262378348912b00845e148878826317243dc4df193d1fe621e8ab48fe7116c63b434787ba0d1a08fc0eb023d1b8e0ea893a8dbb076449946db92fa25cc19f88608d072254341833106720c7c44346c18d821b6636c8331067221da36cc87b067e2832360ca29142a0ccc44146bb863e282a358c4e709d226fa357c0d509411aae008801500d10ebe1d781428d53035411046838d060c841998a5a8d07223c18e889a8af7012c5754243982a263a11cc57b04721aec11a86e2847308e412186b28ccb06141de40dd834a0d9406e45b78156036a21bc4370391150e33285b6892b12542a14677886e31e2334c80112f60784499462183da204224ac621092919960f28cbc8cb707a43f946478cb6191c0f581d50ff1))) (q (q (ReplayFast.packedGroup 6 0x2b0411744918922124c495449194c61244537456b8a660e8a278c1a501c113865df8ac0890f2624676446f8aaa3192214c5610db1100e025802f0cf10ec61128457157a0014104434d86620c7c52c403b880600ea13ac61d04ea08dc11a866c84eb196412086b481db02b40538318814b079c237408b88ee0442040cc85044101ce20c8c3480e302ac119405d89be32e201dc2110c71002e038833f12ca00ec4a0800b05d2002c0ef848f084e1024615403b80161024196833f00e2272c19c89cd12ca123c4b282e903ce03b44e48023884a30aa00ec01d0c29002e038833f065a272c19c89cd001625041a089d113a60174011843311aa0224045803b0026021c0e580a5046100ee19f807113a6017446a800b12820cb44e58339139a022c01d8081025a113c1b3831880770cfc03889d300ba23540058941065a272c19c89cd01160d044e8802308661db404481cb01d20eb41d9807304ea2b1c09d818f0032036401d427591aa04944e1408b83f207dc045881481db0d2c178408180e20cfc005894100ba23544e98049102a02040fb808b8242270a040c08100e20cfc0058941007a0cb44e5834113a2274c02e843311aa072407483ad139e11340458b8881d312e45818316810301c419f800b12820154024832d13960d044e88339139a274c011805700e604b418d4073867e01c419689cb0682274419c89cd13a601740058941004623543b683b1076601cc1a684330eda0f7c1f08545031e09d40918ac303f22052039c3b3076210cc5608cc506d608c424d83e10756151413a818e80470f341a3400b80e20cfc02e88d500460ce44e6834113a20cb44e5842901020d3c1a3831915820eb41ff895b01d2013c03989c90086002c2d180ec88530cfc03884291392010c2438343085625940e98887091716242af8304890f0cfc0388429139201c419f832d13962b044ad80730086017446a802313a60d044e8896516e608942d185a10016165c07480ef075a07440968314885301c419f89d3067227343b6834113a20cb44e5834b15c6004c029831707660f840c7434781020d3c18b40ed96e6259205ec40107fa112202ec33f00e201744e940a598fe087a02ec33f067201c44e6834113a20cb44e5838f0706275c4e7840f095e017440a86eb1392259405280bd12810296215832d067e01c44e580a506862b042f4895a817b00c402481f900d10296196833f00e2272c2158043060a176c2eb85a50ac62dcc1b6895b075212e202ec33f00e20d044e88383139e0e3c4eb84af0672273419689cb00ba272460b834b12b62b8c178801312820c5c1d4836d0bee25942d28b7280bb0d0419f807113a20e0c1c789d7139e12bc19f80710ec201740f2896480e30d0403880bd0682029403880ed090e1ca446f838b06fe238c46e84af00ba079445f40ed817a238460687e2817b2c2c1c6841d13ed01c6052834100e2237c1c584e511c501c61c8838d09ca27e202ec041004a0ce419688870b1216442af85ef00e215ac18182ff06e2017421480ed024e02f41a34487814a0ce41968341090e122c17c89ed071a236a245c8d7071a276a243c9e5071a236217ccc5f06960bec006800f184e0c2a052c339065a0be400780a5090e0bec20e89dd13de317c4f3448786820cb419c82f9001e029417d841f17c6121c62f84e513e1121e27289d8814b029440d837f05f2003c2fe85890bde139424380eb095e0dc2243cab713e5029640d837f07160be4196834113d21da44fa808701d6048c4ae881d181a2fd44fd8407084a029430b8887187a1624245848709c2167c2af85ef18060bf4278836e8c2f079c4b740a5884a0ce419686110c2e167c2af8593179a2bfc17e82e90149206e17c800f0682206c4fc89e1883e0bea40dc3410246206c20e84e513ed27664ed838b13bd20661a5830a85f3048c1a082f907f6206c1bf838b17ea206405182fa90372fd440d42f986820be44ec8bf50246206c1bf881893b30be419c832d068203ac4ec89e513da0c6c18c8bf507520d0c1a5881b13b61d4e020875293b30e2c17c82fb0246028a3a9c75306dd0be619c832d0682107c20e82f91752006401e89d913d227c44fd89eb06360c6462f89f507520d0c4ef80eb18c5276617c8ba9003200f420e8339065a0d045dc89e10bfa16242af89d906fe27944fb8c371825276620e89e313e60c6462f83430c262762609c9e518be276a5dcc2f91752006401e808b81d6008c2fe8575011616225d4c41d083e0cb41a08ba91772279c5f1c4e513d12ee6083831b022e04ea5d4c37f06fa0c6c4f249eb93d22ea44fc49e193da27845d489ea972b0d0c6354b89883610744eb4b8183da328a1cac39509a12dce1128bcc8cbb10041fe844c82f3067c0bc4399873a2ea41cc417383760a6a065c0310cb903160628173019509ee14d827a95770c9455d4933859e0bba447c2f116a9143e2a4850e83ab07540eb88008cb7196c4994337866e0cd4447425181e2094259ec40d03551abe19886ae95cb10642068a1288970ffc1fd844a924f0ffc1fd844892332d543fc887a91570b842ab84770a8915f620e857c8de72d7c24f46eb869631f236cc42708851abe17a862b06660cbc455469f8d5e306230ac0bf0c290dce07584af06e519fe059836a87db00dc04d413b827604120dbc67f07da) (ReplayFast.packedGroup 6 0xb42433cb6d16c921961d083a506fe14cc5a0432190ce2194190886c90cb0ce418f886490cf219c4cf832d1359313e430833912f90c8619089a6988321ac19f89bc984f0d2c6138c74987730b429149ed85be27b2228c21f08a2268261bc22f0a052e7661b8b9d10d930de1928c368c2f185c2284c37865a218a61acac11695140e25c8503185d25fe0148c4085cf0b9c3f746b18d6225ec272897e96a707145db4b4f80222d4a514c53f04f915e620681e716c5077601f81dc898b00ac2bc403b87f600ea12dc4c504b50afe0d98b4e82a30afc0a84597982a25ca12bc2570662165a12bca23063a28a209cc13904ad30964b9897d18430c944ba4c0997d601aa11ac235046e090435945e98bd230224d4c33b1351304e08c827898132fcc3724c05843e0a9410b4b47980a21b45a38866980b30144c7833f1359301619c83331329300e0f28822854b087c152822097df2b0410f4be380e628325eec28d0d2d2f3e5278200977b2da41024bb98596085a50fc325143d095e12b82b49753207c19f882a8cd3322c3344b9b918e0cb44284b899922020a5bbc4cf16bd095e10a825705652dce60f820090772acc1d147db89ee050a3ebc83b0fae0c943ed483b867e0c9c41d40838106085a160c67d0d920b0436949dd913615123fac88f10f5196e06c80d1031d148e4ee8544886f154429142a988ee10da0eac65b03aa07940f187f484b70aa412d4085810a0c5a568c2a915a10b962a682e488cb14e42324a35910a0d0451a4b4f8e8a2d3a312c62517b92d966048285080921c643e825110e10a8e55182a2876701f41d983169647223c02e480d850a073a2dec5bd10192bae0698aea961f049409487e095f3062c563823295eb2f3c03644dd89ba09f20cfc19f1891297652e81fc95d703345518aae95a7106c289864c89a3106c25b84d094bb10cc1d5422b845607f22d0c5a115b9278e21882848d8f2c3c4f1446588ca1b1a528c551093d03ee09c818f01f60ada526c9ef199e050a515c19d02dd281e01b8a0387f60bea4fbc539055209f24f9cb4f075527be06b80cf031d27b626e854493d714e4154827893cf01340e645a9802616a24f2caa31761045e583811693c713f420245a9801a16a24eecb9b09b6101226ec4dd09b2101222fc45f0a8918ee33e86d30da218ec36649db93b613a42738a5093b7281c2728a0293432b04341499983661d140c78119075516a600a85a8925707e44954171830e06040b8496782c6056c0c7425784ae101249ac1f516ed23664d08999126a23644b344fb89e6147a1dec13f07790ee627d83b88aeb050c0c740eb81d615d2285c50d0a162a6a155c21f0556088232bc413082e24ba11ac6570cd608d432749d9898209724eac44d025a2d4416e8216827b04f409c801891470f941f1817f17dd0456451854f134e0c744ca4105822a04124e8c75b145526264c481e503ce21322e2c2a50c7d11e60c38b23155211e41aa44c78206131c6304415882a2d922bcc5c50af22f0a4e7c155031d272e01884a69393020c0c74989937e07b4409443986320c5c22f83bc861714fc21c82d30615189613f81e9184218924adc155094d250646a830a925700bc26945f5895e17d246fc2cd0535237634b86c90482197a46dc1d70359051e0fb81468ad300345de41dd83ba15a246ccaff184a2ff2087c031021d132e20b84ca8cab157c5ff44d7801e195208bc4d7022e0e8246bc3411329125623384948c8b0ddc1d045e58bca191246ac05315a505de0468176917f29141948a4c91632e940b7489d8636117c29140b5816a0062439c09901262aca26bc39f16aa135c12e484f97ee06aa2ccc0f502aa043a27bc4f70a4108ee1e683e702fe2f4a0dcc5990371066e0cd823a8c8b0f14322467b805e19ea2f4c2e30bd11abe1ac86ae83ab074c0ea4587805a161a1e7c4d7079d095609c82548f6b156457c473582ea1cd23acc1750eb11e160ba87848e0b05d438247b182ea1ec23d7c1750f5d1d960ba87648e2f05d438b47b382ea1eca3cfc1750f3d1eb60ba87ac8f2705d43da42d782ea1e4a089c2d7022520f60f6883c879f1004660435393aa002c43942d3815a0d4a11dc23b05a503fe2a983ce81c3155c5864079815a0b7c08e84df19e2213c07f807901c1095612a82b69123059c13ac07d16f9019e0198066847b09d411e481b90ca263419f89a68cb7075432d481593722aec4d147e39162227452e832d11211da6045849e8ec317bc31185828e53067404b85b68d6b0f5404d46ab863a25d2347c221043e0b1410b4645861e191233dc16b15e918561ed83748b0b104c22a8585036117a630a85e888572ba417b41b9885606e233cc5390a410296052868e8cdb08645a54659812e0b34110461d859e08820c2c18502fe05c22cdc0b70b35185e5588bbe8c2b0b0433d45e9980a19ea252c5570d310d9e1b3804b094a15ec055806a8af72efc5758232894b0bc4035804b173233da1b3c36700d50da634e823b0d210b262ab8b1082db0b240b6436780962e641b3857b19ee0c2c1fc840104720da42ab84a48af71fe416d86ab00962e642ad8b3905e633dc1628aeb052e2b4402e4367889e31f42bd83670aae128a2d2c21f08c3118415682168af711d42bd422f977e331411745a387f630ea2d0c103159d165e1928a1c845f)) (q (ReplayFast.packedGroup 6 0x123c125419d833a087c15c8a7304022fac14a889f04de06941b280db158211742d285450aa60f7c1df8beb0c75067610f8c8314e608040ce8c6714561ca40b680a70b4a080c56a83ff075609bc1ef8544961f0e74559896695db0a9c13e4ad582da2de24a0c6d308ce1b42290c5350a7614823fbc1d30fed232e053868e89db061c67784ec890f121c46547d789f2154c29045a5814e16923eac7d70fa920de41b894094bb29741024a1180aa00623edccd719850b1e16387da90772fec41d462b8c5621e2334c669065a29624ecc11f0b21265e23386a6898b26544e0896d098a233a48ac07313290cbe1978994906f079c658483186760c9448a47d5906e20c419687d490772844272899686f7005c1bd883a932f01cc4cb411796aa045a16ec1bb177d07a616e89d883c707a40f18c0295a7210c45280bf135d2b0e15f81ce8273005c09c821684372c5410d4a4d8fce07b4481495b9602103461541898312256a1d8c1df07610656599819488df14c4561416d812e05b2163c2c708dd15c606b8a4c8327064c2b844658a7e1192568c51915a5256e0be895a913b01f444e4ac38a762b42086c10d0216006211fccc9191a08fc6474ab9837621ea558cb490461149e0d987450a4d1a6e299869a944f2ac45134ab58c4a2d740ea4ab189ce13a454c49ff982a27fa357c83b15661aba523ca4709ca292a4f9ca9509ca2a4212dc25b199a27ca451cab106fe228a558c39f074214cc64d48578052009442b4aa7957221aa536c1bd176d28ce5db81ce9317261c272898a87af07ec04242b187ae0acc29c82b082bf197c368823f0d59055e0af81571591287e0088c9c86ab02c41aa4a1180e6264a505c09115d50b7616e82588513083c14446af8a661aba0cacc4d032928060fa808493c7012c60c49d58aa62d0231ccb030c720bc41fc8c9293a32ca4402493f927e075c40944d382ba134a270c4e1185d0a26144822c93930a3c5b9421b9582086a4d2c1a50b6d267e36983c90cf925ee5df807106d525de653829a9283264c0f688048d77043435d42478da21b24123865e92332bdc079ccf501e603d44f742bb8d861b2415d867c91572b3c60f463996060bc431c8ab504590ac61588cf2913f06ec100488b98a22f4226ec5a309ba0a52441c201053502d665789ab03da2022058c0b1016921fe621841703622fdc265486596820daa357c69b074504de56a8136818b0234062469b8a7214fc2a085228cd30c9c19f8a868cbb23540c789410162006203fc07f1391190644d8aec85170a2c364454d810e30da282c16716f912665d487d2862b0c5424c833d067e28ca24cc883067621fa0cdc19b09320cec50f44d38216055446a8018833728545198323144501b60fe806d17d226140cd88ab0235066e5ee806d17d2261445582f30cd2155c0368b0d0335127626684cf0809066e5f5869d0c9e1a4433a808d0a9a066c2e08573171a0d641ae849d0d411266508832914150da6667809a862b2854508834110ed01b6036841d0aae04b432e844d16c22d7c2178acd05f60c54007821f044208d623089d480db2f7403640af987e134a036c557161a01b4432812d06c612641798beb046a2f54057836916aa2c64599887886d30754320820d10f21a6c10c8a00846b0fe41b481d5046a1abc0e5436986d211fe0398972862b155c320847f046608340c083e7187e0f34282406d8aae2194226842f16c204b41b182f30476278c18a818b00da2fac0ea8369184921962ab83e315960f343608b2504ad200623b8b5286d30da432746bb82162eda357cb330db51aae60581ac84af095c50a86bb14191a5600a81428c5b2f74400462b89ce1f8a269c3cd167d028e3e880a3101510ee5878b4287d30c8c4d343c197d6113a1d9c2f110f50ebe60a880483d320240f48976866f2d4420242df883a2d72142c013002a0ebc46a41438026050c55241c9959e2ac41cf83a108762b0a08dc919038e1fe40e4811b05090a9e16c825e84f712d42c2426997e61b4a11cc62b0d5e0cdc53683391115058613482a7031d0216035808505c20b6c5f58239010a0b7c16d816105021d420b0cb8b010b0584042806b01aa2c9a0b0c161010a2e640358beb01aa034c11c83e90a6a16a20b0c06b010a2fac2278b99008e034c06a802f09a605845f883e90a6609ec14c86b082c301ac04280d317322b2402580d5005e2f741f483e50a6a27441d9829b12e61aac4bb413f827e0f020acc16102b2063a13bc2df05b209da146c3f90c590a1e14682870d29021644f806b17b602141b3804710c9227e44f8b6500d60d945ee8aa7043d227e14b808506ce2d52436c21f133e0882052c1e700e5021644f80850542302422784411882264a042cc09089e21b401984d3010a0a5c05284410d2a0a1c4bd408596ca21b45ed8c09089e01ac06c82df010a2b2246bcb390535021622086b110d626f414d832d134a0d943fe83cd010921b6604844f10da0a5c35844418d2e1104368486d96ca206c6138b5488b7116c18d457585b60bac162857490c721b443188d7132121b65ce833b067a21b25cec9b9067e21a240dcb9d10352606039898098af30242274b6596ca01ac67b8bee97272c9c14d445f858a30ba22dc45b08bd05b60ce816c96db10345c94b6580d60c845938c0909e202ac11c499f841a) (q (ReplayFast.packedGroup 6 0x277c005c48f187900162a689e9001627f420980691286074c2cf85950bde03bc4ef82f9182e0d2c4eb895d005a115c5e6820910ea00140048b250b860ea41f9837513ea0eb419d89f88a9b002c4fe80691286074c33c8875064a275c5b4803713f615342c4858d0b2a16bc55e855d040600f440e80bb00c915364fe832513ae0ca44fc841300d2250c0e981af071a238a060c0d513c5002e4fe80c1001621d2060c9fd018227ec24780691286109c112895d0826074c615807b13fa104c034894303a61dac2a381af103a238c3878189021903060348943044a25744fe8b6913ae08642a6832513d101a631289fb12de01a424789fc80d327f42d6862513f603044ef864f103a00cc03480bb0fd103062d6896f0c4a27ec0f3840d018227a4346881d0a8e16242c583290bde15844fc8443071a0dfc1f988e3194a27d2346c5ad00aa01a405d8c868183015403480bb12de0be44f880c1018621d440e803700c916b64b7862513f602944eb406992de18944fd81e7081a1a3440e89fd091e01a44eb8c590b16158461e89df0b5a0d9a034c9fd0d1a2074024803300d21aac0058adf10e91aae31289fb12de27f4247868d103a079c3b589f1094216b44ef8c6d0c9a19c443a8a0b11c516b6346881d03ea18944fd896f13fa123c0f3840d15ba307c111824b0b5a162c0d5468d8ed601643468625040a020c4fd896f1702277c17889fd091e1a4c338468d8c4a27ec4b78b8113be151c2c685af03ce1fe4111820313f918963128875001627f233cc32d13f9189631288e30cf224ac40e467992de079434b81f70242271a336c1f9010918964fe862516d2275a327c40d03da008c2a3464d881a008c0d746258ed6002c198833b10ea27c40d189f88c3b0eb425c41898ad20114006818902ba2b222fdcc6b090a0d0c1b545a5933207fa27ac4f51705145e2a6821c8a2314cc33c43378a2e144425b83368ae3104c35544c3898620c44858329120d159614a8057053514de0ff8084892b07440428624890f02143f481fe88bb0f841ce43e5977e2f521e4c5fb00b90f161b18aca877f15fc57643ab8fee24da1d3c3e507ce155c1b542b781c20daa159c1f9177d0ac61c787fc855b11ac1ad84948427017c042420b8ffa0a5c1c18ace8347059c48c40db84160b6c01880350346036c582800f0442087c2d2829705da0b1467284df0a89082e16d8031006a2c1400780830c3a168c347416d88ae082a07dc21f0102084c16840af81f6303404281fb015e106c06a821f06ca2b0406a862a815f03ec1b280d5043e1aa45f581a5089205b429882ad015e21920b6cbeb089210bc07d8afb06ca2b044938c7d181a05b429b8c3a82db03540b6854481f703ec158821e81f702440428aaf056603340d28bad0562021410e809703f60bcc16883a701f50ac615882b38a6e2c5a158c085056603340d282b1181a08640fd81f904ee0bcc16c854d0d7a095a159ccf7181a2682158c06117ca2abc03d84f0855f2fbc40d426f86620c9453a426b97d6193a12ac431103108ee1e6837704760f9c29c8cb2825f1514135812e8173011405c4153860e0e9207ac0e30d1903764b581ed0ffd02a65be85051621029e5df848102a5023e0b289188107023c0548a731906020c0d1818f014e2c145f589270d1d020e0548083011e087c60e8beb01ba26945608bfb103502a604780df011e0884041808f14e6320c0d2818f014e02a408689a501ba0ae45f58201043e169422e8ac101ea04fc0b6c3df020104fe2a2826f199503d606e81a514e62fac1c3838d077630fc31d40e387920f14345408f8106025c071808f006a15940fb805d16720a52047c083011e038c04b80350aca2ebc5f581a516722c5c5d58531056617a424386d0811f020c01a80cf01ae24640c4818f011e2aca071c08302ca246407182ed162d038e0b28af315ee03d410c81a5162e2eac2988cd0810705b4110816d1672069409f8beb124e02f40b681f7012a087414a8083175e038c58d80a9056230e2041c091012a04640d280cf13de020c157805c8107020c1538a2900e105b60b6813f04aa087c1658beb034a26942a980db014e169410b83fb0c9905b609f825517d605b40d18b0501b6249c465416d827e09545f5821f056e319c394816d014e249c10b42b7827e09540fb825b85a20a54152805c84ab096c04b8091012a09541628b270ffa033c0d283cd05462acc2b84255827e069404b829504aa30fc1684255834a024404a8119043207dc4fb825517ca058402e425b96d204fa0a1c1a5015a0d94071413f827e037c04b8143027e2eb20a1c14316722f3c12d414384b604fc1008a4f04ce068c58e814284b7096c09f81d104022ebc59c8295113e07045bf810517d61ae41bf883a84b704fc5d7821904b60a3c16882b7074f14c458b425b827e2c9c14a419d863e268a0a1c2ed04b504fe0ce828f0346080409f8a73160a036c1108aa50b4a0bb4665413f833a2ce40ce82c5027e068c04b82010ffa0e9c00a83cd02850e9e06782a316fd04fe0ce81a3051e0b1404a8097109208041b282fb07f20fec58a813f039e00546448142827f0d9415c8095012e033c1008beb037a0eac5bf80fd027e18ea0cec19d0402035c067829503822dfc07e820106ca0bc414a8cff04de0e9a1d5c53b0cd906760ce82208407) (ReplayFast.packedGroup 6 0x1614111842313262f244a5893509ce284a047c303064a0c7c32b8a630eda166c0b380f3021e104c3b6838314d212bc41a801f106e06b42c7860f0c66023c520465786060c7c2cd838b0cae2a641c6837f123a0d3454646578b36195c1c5838d000a0e2c3348123109919a61c587cb0045195e2cd86570cd20dfc1a680d50f7211ea04dc081013519a62cd837f0cae0d3409188448caf104c2cd838d0e762b341fe837f1246008c3f68acf0cae12bc2c485ef17fa0dc447080e704b9195e00f8c6f0359166e1818329063e2a441928a6b065a22a43e084130b360e4454f8679108e023c45f8b310a12163c3078583070e2a722cdc3030652249419688a9064a29ac18f8a910246211c06a80c31836306403582b7008a166c1ab8111136d0a7614e863e86070c0c44c8341150619a41c68303113219a41a08a83122e195c1bf8a808caf0e2c544834d823e17f2181c657060629641a68a7b06762a0c0d189170f4a048c23d88388caf0d3453d80d510720c0c52c833b1506068c091891686070d3453d8303122e0e1c540838d15060e445448657107219e606a867183122f1232bc7a5003e023c5228b6b17ee1df2181c34d14f6195c3388a83028a0c0c5f88a88860700a42fe85890b22163c2af85770c1e042431a800702460fcc41c830301aa030c53b4671828a0e2c1bf816b15122a042f58a448caf0d3453d812318aa20e208fc591095e047a1a6c31f069a0cd4541838b15120dfc54084af071a245c4ec85fc831b063457541a3831a068a0c4c18d031114f62058c3c86f700441bd446f85c611ca1e2c5570789054e26d8152880314f423741c7839a10041fc8ab1038d13760ae818d139d052e0a584dc8aeb0b342ba462583a22ad2305c9c90409134e01a84d28bdb30b44334579831a2462239c47317d62fea239c4730cbd10a65f586d086a326142a8851f099a1bca11bc6970d5a08dc32f41e1969e07a20e9c083052102c61108bb9043d019e033892d11a20014052891080cf074c3f888d1000a00f4488402381aa11ea00ec34b18e90016497800516d2216c01181d1110e16242af841d05f6003c006801d123600140e987f106720d04490892904aa0f34489831700820d0c17f4023800a008c227401d925e00145b4832d10b500163a080050fe2007442d8067004603541b58acd07f624bc0198a1f1832306c23d80b1008e0684494818f15520ca448d40c380662e3a033c921125e019c18f891a80cf007442d892f159a0fec5898335079a24a200ec01d0af2248200ec92f003a221c2c585610852244c497892d081a30f424788d0803b00142ae87f0800b234400e885b00ce030c49080bb125a24bc247803703e20164011836b003e193c48982f906a21a9448d8bbd000a0ca466f8929168a1ad2033c92d003a216c497848f03e20164011874100ce052635280831779019e0118670803b24b4497801d0292244a011c06710b624bc011833f1221008e468806710b6008c3f88657017e078448985c3808201a20f0c92f00ce216c0a4c32d12360be419c892080cf019c2e1891a80cf019c488803700461fc446881e50cae007c0d6858b0ac224bc5f58485063e0ca4490892916d224b45f4864f03c20524489804d084614bc1bf837b159e28ca2e1c0671222008c3f8848516d224b4250864f05f2244a033c8d100461fc401ec1e500e5008e01185c31221008e0e9892d081a2fac242892f0bda216c2bc832d1242246c17c8913007a019c0e88023110d00f60e9892d084a103401e8049060622e42af81d90c221b622f6cbf507f624bc5f587410bda01140238b3312ce24a41948335123624841b18b148bdb074c34f45c385ea170c48985ed10b60cfc49745ed80962fac60c45c39222074c496848511a216b6016840d03ce008c5804579867224ba2aec1d10109074e05781d303f201aa0e9cc0d122222e446881d300e5078645c892f03c2109c00f8b010b1615840a488d088530be4196891a86bf103400f81e1007e20f4580858b06be10a22a6c431089115062ab876889eb109c4ad447b9832306c022804712cd01360d9874516660134028896682df061c0c0816e88f3307c40643e986760fa222bc0930b750e8e23d84f4831b30040c6876d188e16442e68bde831b06342a0838707450e4e6188216868b103430585fe86673064024853683d71f4c0f2886083bb020c10240b98bda0e4a034c1e515f9006e0f58072800b0b8c4e482230af100060348943000a27c40ee89fb03b2109c000881d003e115a000c9fd0a9a009443a802911c600b44eb800100360ccc034894303ba27ec21381d9081a00144f8876b091a110c308855f0b2a2afc1118b8f13be0d1418089e9068601f434280b908f205744f2454d80d2250c0ee89fb084e0764002845713e10cce2a6833313ad1536034894303ba27ec21381d9000a27c40168456866701a44a181dd13f6109c0ec800513e20ccc471802908af25bc5b685fe866700141c686b883bb25bc22b800513e201a44a1854d13ae10640ee8333103a21d405789e28a9b30340348943103a00fc00289f10186074c4fe841315f9115e22b841313f9115e00289f113be25bc034894303a601cc4eb804308ae303440e445781862bf2002c96f00d2250c0e989fd082615344f480050b1218442c3888713ae21d45b482f913f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e7417c87ab08aa0c4419480090f8e0dbc1bf87be808300141ee814f0f3a01042c28005112e1d7a0a7c79305f20cb43d540058e220014391814f067e1e3a0a7c0050e461e4c60687cd029e1eac17c879d0ebe1d0c1744043884a0f740ec8043091606b20a7c005065a1c8a002c79308da1e3c33c8005029e1dfc28287ab0aa20ca43e3455180461e4a282c79301aa15440ca414f8052104c1ed81b10b1216442f786050cc21efc1bf87c70a1a053c1e5446d805e1e4c06a82f5064a1eac03e819506761f1c28282c300ce1efc23685890bde19822c2c7dd05fd160e24785ac8aa31e4c5b487cd05f21e740b2875f00ce123c0f3864c8997141c26545459056208c19c87d28a871b6c2a1807310ed150e5d480bf0a86106419f8ce71431150e50a8a090826170a279c08f152d128e2ab849e850b022c25141bd857206f415d41c397d602bc041844e838302ac178863900e215ec1068285086904fe0e181c109e604fa16dc5a900c9008e16d802283a70b6c0e942c385b60b0a0eec2db03b911ee16d847a82af0b6c0ab407f85b601fa19bc2db066d0efe16d83be81070b6c041452385b6148a097c2db025d058616d8160814f0b6c053413f85b604fa29ec2db14b9134e16d84d28a770b6c32e42a785b60a9a29cc2db0d290a1616d828488b70b6c22d42a385b60a8a16cc2db05b1056616d81588a2f0b6c32d44fd85b62b42268c2db09a1138e16d8aa489bf0b6c4e544c185b6235225fc2db199d12de16d84be895b0b6c25b44ab85b62eea253c2db16a1122616d84c081fb0b6c07e443d85b62ec2201c2db15910ec616d8b2086bf0b6c253434385b62a8a14ec2db0a89063e16d818e85132f4c1bb866484ef14e4363423f801e08fa0dec0ab037908ae0558bb5037609dc1078071155e08aa0b6c16d05a108fe00b8288846329b45e041db883a2d820b6c2db0aa2277424f4149919a0a74033414783a202142a1401d8292240c00e88f716d20524481801d11ee21540a38c0d0fcd051e4828147112e230a0a3c905028e0ce447e4147803a23dc482814711f20be419688fa828f007447b8149120616242f7855f02da240455b837f001a23fc5fe812915fe234c4728147116d05b61a089048293007447b8149120a10fc0b687e7149a08fc47e823110aa221c196858911f6157c17c81db0bf623e2118c23f11fa08c4480816d0fce007c21f8a4d120a007447b8b010b12157c56683fb065223ec17c8b15172a23e211fc90504620cd44804231803a23dc112c38b01e5076e0b687e7003a23dc17c823082db007447b813982da2fd200ec9050956230c0ed8903027212243f38905091e16b447c843d003a0d7a0edc139091219b43f34139916e241446181391206109c0ed88f90b0e0c942c4858b11f6167c2ca8561076217fc45e8c1711f9077e2cf85950761076e482848f03be010c15a853d044a184445e855f0c260c941a1823e8273230c45b84890fce04e40fd836703b508fe56088fa827322dc09c88c303b7161c2c4855f15fe23e209cc4890fce22dc46188e503b6161c2c48595095a05241b3843110f604e4223823e827312243f38905043a088404084030272118c1af4139880a085c27e8138895b22dc1118bbf01de31f447c4489807a230a0a4c8c3029223dc48284890fce1aa4255c33111f9122610e814911ee241420880bb0662079447e8ce711f2305c1afc32511f505260a484231205052616d8beb120a0d7c47d831f065a0ca447e8855120203541c588c30fce123c0f8814886bf02ec482835f10aa0ce447e82f911f21aa4244435f81760d7c17c80d511f212265c087e686bf024404a835f14060c621afc90511fa0cd4056835f120210fc0a1838b010a07d44ed435f85b602441af87e7010a034c55782d90a2d0d7e1af88b6856b328429e42318c9e23e20dec20d046208b40de853b173e2e9c15a446985961f5a1b4c2db006e0da2211cb6904410dee0408d0304410d1e209840d13790b861bd8b7e85b70b8416d847317f230043a8430d811616fa14fc2cf0535094e284825284d709ac3284253853e094a161c07d075a0d1c58742538586094a181ca7f15360cb44524301921e192213ec4df04f90a760b684c90dad05b620f80f389ca019a050c0a111420cd445480f30142228419a88a9053a05b41a688588413104c2fb859303610286050885902db0e444578413071a0e1c45488a70a0e12bc2c186230c5217bc2c98371000606c2050c08f05f2224c1ac84130e3a1c7c0b688af0bfa16242c7858d0b3e157c3078619023e229c1bf88a90a0e18d41fa83f3095a12ac27384e308d2220443584890c1a179c0508c6906020c0c3ec40a1861a0d0c5b88b9715820284104885e8607010c04281f510b905b620f8bf502461f62047c303064a0cb4047888d0b3605b41c6885882db05b414ec38b115d05b62fe811f01e70dfc453408f86060c9432b806f006a243401780f280df0c0c1928657063e298c2cd806f01aa1db423d406f86060c9432b806f14e2166c047838f1219023e18183250cae03ca037c303064a195c047859b063e01bc48680f3824620d2037ca6301aa243407984af096229a44e984230e1e340c4b0806f0bfa16242cf829d02d9108e081876d02b6058c0b58ac916b20062079c02901e605ac6258a4081e700a438789610b62) (ReplayFast.packedGroup 6 0x1f1212ec00507122b3a104c109004e0cfc3d9414d8a620a22078cb57043d009e078810904120534013810904a70f741ed83cd0d161b9c1b2808d0cdd05361ea825301e3009c161814d078603c45968005070a15ac586414d858600141c58739000a107c5fa832281e30424002841f17ea0e2c17d838500220c1c0a686f50e721cdc078872b097a2b3c12e40f187ba0f6c07887530e620be41958732829b0534191c1230e110c1e002838b083e0f741ed86890d16136c18382f90771009e1618109000a0f6c3c287350646009c3d7814d09761a2a191c323004e1eba191c3c3165d0b0e002838f000a0e44129c10904131e241a0878c83b30e443c041a3849e01043a3866d0dfd05ee33180410e15042600281090e2605ec1c8871482f7068c0848713071e00120b1c55f0b8e2f7a085c4b501e21852084c1090e2a068c0848715005600141c087190cc2158c2e5872108220bda084c005083e2fd409186f0820711b462d402787160016013810902161c4c081800509ca048c38f8c0d0de1042e0138109020600142728c1d0e3d0426002810302160dfc27281090412040c5b4800507b61f2439e87c30a0e0ca43d381230e1603540ca8145084a17f2085c10902062da408581d90aa1042e08483970412008c002810316d2042a084c209020619e45b480050212058c0ec87c90d0205ec2fb41d989ca00120b1c005021713943854109820604242af83870412040c33c8b690e0e1ef43dd8bff0f2a0be41c687a106521eda084c103041219e45b4858902121c1c2a387ba82130e1c081cc15004e1c54002878d02061e2419487830a0e04241ed810b0796051413a8162821700143c6810b0c0e05ee2c98b30821704240818027000a0f6c08587150f1a1e2437f850706521e0c0ca814502f60f2c0ec872e82f70f6c0a2815502ba0f2c20186010ba217bc03d868101961e1a0adc047008a1372085c15b0212040c0bd87c50e12094c39c83250f4601f413a815502ba042c21e425382061f14104800500560c943d1807d184e1e5c24587c312561d2c127855f0b8e10520bdc209000a0cec386802d09ca1f242cf879b0dd60c8c3d4415b8206094a084c10302f60424161832702b60822193c02706761c82161c209004e1c6c06a870882f705ec0818209004e016416187150e5e035c067803519c20d7a161c2c3000a1394094833b0eea070c3e142c3800a1d7444a85cf0b26079462c415b81aa056a129c02703471c8419d871a82f7041c0b1c1030739056e384833b0e19042610480270e2a035437f410384120c9c1d081090e5e040c06a815a8207040c19380050742042439785fd0b12174403d8d0302b7048c37f407b80fa01ec282410987060c9c1d081090e5e068c1044109800a0e843c386810bde188c3c68327041219dc3bd84e50246139c3c586ff0ede07ec06a84d70cf5040e1d080050f1a103c19383db02ce05ac397877b0a12040c3c3876106e5040e1d08005064e05ac3bd81670e5e1e340a281090e9e094c3b180990126025c0ad816304120b0c08187830032116402684c10bbe1d1c3c085d3049d042628483dd07b600a45b5817b0b1216442c787870ba215dc307861d021218cc3c1800918e10e861d08327041213fc0d185d908960eb438181230e65112e010802b0de90eb65f5800509ca1b5427383ad0246154439b872d1822020c22544ff87420c9c2ec84ff0e0622441d6c6f5000a00ac272870b0412105436a85c70e0e157c1d68c11164a0fec273834b0dfa1c041278ae70ded13fe10480050042225409185c70daa157c02085a909fe1ccc629873689ff224427f45d9800a16b40108123064a1b542ec45ad864a1c322d4c79111221cc21d0c20900460c9e0138c150e2908261938005182a1e141d082090f590e861938c1506fe1e12193c7b30f5e0c9c19d8784864f009c38b800509ca2da43d84027804e1ecc19383410f5d0c9e01380050f660c9c19f8784864f0c9c1bf87ac864f0cfc3c283410f5e08261c6834d0e69009e013833f07420824013837f070e0c9c1a08738864f0014013832704120e841bf85a90b5a17f42c4855f05f21e5c1ee84e50f8630342fc87088b5b0d0401345a986821e8a0ecc1d90bf90e861048327004e00141d087a10d0217dc2c983410f460e342fe87328743082401380050b520e8226dcbd90a6608ea1d0c2f907420d042d643a18d0217dc2c983a1073e05fc29984db07ce0e342f38731004a17cc443824f0e5a074456287248bcf308c34045ad94ae1edc3ca838d049e1cdc1cf87490246049426d87070c4e1dca2d4c5db0bae164c2b1868106821edc2fe838d0e6d08260028027064e1e0c104878706821e24044861d043d082601282090d010c9e1968026849f0f741274027804e1e3400283270e1a13943e4841d004e2fd43c64327804e1e340028327083a13943e4458782461cfa193c12316161cfa013c005004e0c9c3d4859f0f36161c36a87bc8b3f001427287c91786171c2af80410e1a139c2cdc3d70ef1161e1ee83db069616161bb86e68aa3048c39e45058e9e11643c1448b978611b65748662884b164430283ca83b3164c30340058f9e00143af404187ba17e2002c0410f1e00f4002414f83ca06b2020c005003e104c020872316d21f340f68aef0f262da43e683dd07b6157c2e885ef18d6)) (q (ReplayFast.packedGroup 6 0xa5426c8af50aae1222021c6ad0da61b342f286ce802f00140218beb088e2b341e2847b002e07f2052c20d08e5010e0028557050a0f841e2821f15821824110808b088e11141ea83d305a209dc1068215055627b435e853d181a21e2002c08b088a029455b8b69001e087c1108557078a2c441f387fd02fa02e43208385000a010c23940b9888e11141688277042a148a052c0b9014a03c40fb84470216040c1ca410b888a226c24e8b3b007611ca05cc447088a042c11c8101093602e2085c39d02072fac1648cf481e32fac078810b0ce20e745f580f1021619c4223812502060652092cbeb01e2042c33884c3024a066a085c10b00d903c611c849b014a040422384450173022c05c84b701e1044e013839482170f1400b410382660e52052c0a5043d01560228158802f0bc45aa844715ce0bcc00b81f903a21af403988e70246207a00bc10b002e111c57381f9043e074411080551616150a02ac10300a9042e2238ae70c120a2a081c0cb033e3124162817f030216ec2b48379037e0e4a02ac2f100aa11d40658c1f0d760844106869b02d9032e56785c515b9005e0658beb16fa005c57b80cb806a111c573816502ba05542718527012621cc10e80f90b421abc1088478814b111420d886304720404045849b095a2d5a03dc20d19bd01a6527888280c7018c1658c0680c72b3c165863e808710e41d14041857e072a001c003022500ae00182d4804f1464289829c8027004c4d6832f1371004e009898f066a2642009c3311351002646288c7064a233a003cae10409001620d84ad0809000e0018007004e00243858431000a106c0158012800f009c00380130246029437c40278082004c01380630f61009e01380c100050106001804b004e00bc05780648007000c0048701000e004c092877107ae01043cc40138006009c002801317e21e02009c02704761e1400480c10dfd00260918007804e0014003800917e21cba004c007004e115c002800907221e142bc80268013002426980268013000c0ec8004800f00140038389000e0f741ed858500061cc439a834b0e660c9439f40078006009c00387310012278c00380030e620014009873d083610c4015cc330899004e00386f50e6e004c094872c802700141ed861f0b8e16542f7836f0216039c3958aab04c6099c1044009800e000c398800517d61c9c03d80a50e79001e0018005099214ac294802b0832010c09480cb08362f7c2e385d10bde13ac31780130c3602ec5f58103000e15343ca4007800605d429683dd07b614a41b7836d0012001c1fa806906221d543ab849706961ba2081cbeb000a106c001854d05ad004e5ef85c70bde174400280cb0836009c01a800307ba0f6c00987ad05ae0dbc1b6810b0862002407383f509521d942cc8af10622101425985010f3d004e00280cb0836009c0018bdf0b8e17bc08187950862004c224836315c5040e1ed836f06da039c2548027000a2bdc0998b66819700ac0138035000a0f741ed87bb071e2f7c2cc85c70ba217bc1b7836d0216002407383f50ece2bc457b8311096604dc4a287a6808700ac02180cb004e02bc06a87b081972fac00180050e161c0403dc41b0a99014e4558b451421010e001802700861c2c38287010862004c12a85ad0e05004e00980528087000c5e2804b00860b5a029cb7d00a6005401a815502ba14ea021c02715b2340c0ad8bc4805700ac01380350312010c031c0a50eb1010e56b8026808302943aa402b800a0f6c015870717be171c2f7836f0216039c37d825d155500ae2058b848007000c0158041008605ec2af85c700c61c1c30f87ba80c70a240218041089600ac0bd855f0b8e0bdc205873d02461c2a021c02b0006001402180630f760e2439e40638082058c33140438082040c0158bdf0b8e04942af8777049e28043a6404184760014001878704a608ec3c2802b0f16198c2ea85e1004e01ec001878701aa340c020872f02b6032a020c23b00061e1c015878b0cc6009c2ea85e100f601043a3840d0052010a020c785004e035401781a300921cbc092806303ea1dba015c02b00820b0c38682890e7e04942cd42c3805601042c3828987120012020c02b00061ef2015c23b0006009c020802b0f0e1eb419d80230f6d00ae02080af0476009c0158785064a1e7c5eb819480570104013892b015e000c00283810586104419d82890e9600ac215824e858700141c0802704760f6c3a38789049e175c2ea86030bc201ec6818145056e0f2c194850d0f061dec1a7887302b1010611d8003000a01043c382538dfe0e24091872e8083104419d8003000a094c22582f70b8e157c020870707021c22144c253000a1cdc1c0873884a700141c783890f6d068e07c852716f9042600f88da8007000c01381090be2174c12781a304761e14397874702461bfc01780d50fd108ee002841f159a009a0d1c5f10ba6000c00283910cc6068c3c5410980060f741ed866102160dbc1b6800701ce0fcc25483050bb6159c013800502121cbc395841f16d21cf45fa84e90dea1cb45558c6104c608265e88724821300141c8876304ba2ab2001c3dd07b608241b7836d00060422104c3dd0be2158c2e985cb05fa0bfc1f587de8213001c1f7842b05fd009e104802707be04245868252829b08ec299814c804f009c084833f067a) (q (ReplayFast.packedGroup 6 0x127c5f68ce4814b00d406581070072003c110823902d22c9c10f8221014a049c11c82d1042e268428a851b014d032e01a821f0442032c083412788c61a0a083c031006a0034113810703fa0bcc1028433039e0844112886c820f0a545e582b100222ce41628259044e07440188039006a041c10f82070ffa0f0c1e684b90faa1f8c039835310fe19f409381510d85089e113829705e5089e1488281007200d410f803103b10896007800d0219085611e820503fa10cc0e74211807200d435e83d3062908261b589a0838700141b5402d800a01aa012c02d004a22220c8c02b053504466568472815b00142a0402b96720bb405682c5057210a408885490cb221245f5867d0d8606440e1828f0d7e13544cf89410a1e160431b8089005633dc23586cc83872fac04284410d2e25045f0411190921b4a056cbeb038613f467184d080770a8401d8c0d015a1aa452340ad815a28046068359162e2ce429a898b00e211ca01dc03b17ae0dea01dc03b056e0dea056cc0d00660bec20f89da80772fd41fd8111015a088406a8c1901862b6c023803b0c8a0c6a088cbf50902021420e841f022102b61108209015a2b3420e8481010a0446088898a815b0884333803317ea0fec108804b00322acc06180ad05a6034c2558b1284231d6c50f835484132fc411041eb8836069a01dc04b007505b60f588c9041205b44d782a1048505b60f588c9041215740b68211181a13944d5421183d62324104c123101107ae0f589ab041213944d74209872207ac0b6820383a2021405a41eb983a090a0f4c88b0c3d05b6039898e80ff2abc06682d8809300cc0248023010a0e341c881d103f22fd41fc84070cf20e1c0b68c8701b203441a18aaf168214c429a83bd1466087c25c826300fe09c454281ab0b1203944388251065a27120f0c01516e9076e21981a683b31b6c43c86c1182e150c0f581e5175101460288b75158e0054227414d879a05320e5c3ff07f6069a0c1c1830455071e25381a682c3058424d8005038e107417d800f16d200542118235043d05860b081c7838e10745b481a707fe10b4573897b05f6003c602868f00ba0a520e3cb69044210740d3849b094e00145f5842f15ce0bec008800f16d2100410f8461177e2bd433f82928383107421881a682c310745fa864a81eb058415340e381c60f1c07a40e381c61bb20d8cbe7185e13b41dd41a7889a001422441a3806e026a02bc3b300ad01ee54d88a5004a2a642508cb71602123c2c685af0606068c56980df04060934111821f05c601ec61741a3914a009454c8b010b1615842508a9b08262a6435286d912a607d4513419f84c60a620bec02f044100562ab8015000a0624036843302fa2b744f3417d800a05f423b8beb0c7a067c6248bdd11ba165a0cfc00517d624ec14385970d2e197c0d382410d9106260028c5682fb001423b857d083a076c2268233085e062c1d24015800a11dc0be818903d2005458c806c8313001423b8beb03c105f60028c5700da11dc1388273053a24ec10689eb043905d629c81cc80a702740648b09172d008e02982a10045014e01e81750992014a0bacbf506fe101c60680290362047c2728a2e82db21f451883411459014e0298033072e05b406c80d1010a017c07e88b1155e0bcc4ea80fa82db3034033c033090d014e5b48052804704e44168a3b0046303451a805381aa0cca011c03d00ce28ec09c882d00a6008c442405382da0cb4029416d947202140e8864d091e1ac209cc1230079019e01e8c0d024620b2029ca2505f2286a01ec8f50826230401e88e700ce1f940298b6902da214a033c03d11ce303409c405391e6014c01e822511cd00f647a80670fca00f44604067867e214c0ba88ed0046014e029885311e20d0447a405391e2014c473833b11e9014e478805311d60ca447a405380a6281c589405382ea23b45b488f317e2019c1bb805282eb05f4473817503122da4429417582ea23ca0c4c33911e905d60be88e706b210fc0ba417d866223d2029c4c911ea014c3f28023072d014e033817d11d2089c17c88eb08aa23bc2578037081217bc1fb8427116a14bc1b880e700a505f632a861119d223020bdc23f045d04e609c88f282eb23d447688f3066a0894478416d817e0cb42e188eb11d20be419c88ec82c709fc0cf828a82b72a4c2848a94826f00145288cd506a1049600284a08237265455d898c821700141004103838e051a078c1a506ca14d45f580f10206025c08582f102361f6c0e083e6823702bc04181fc8217040c04880950a7e2a82081c1a506ca02bc5f585b719b103c65f58ce280ab2ccc02380548147046c323403b808a0d5a00bcc2f0201002615282d0800b111c01d8acd078a2fac2ab8b0d16662b8c00b83cd164a0f4c002844503a20f3c202847b01e211941cf838301460022078c219042a2ce42f489808147048c1d7403b800a0f1415783c5002e00142238c0d156e2c2c1c5837f001e0f3418b80a30076048c5cd40178aae001422381d117d62c4400b8863181a2c2c02185bd068202e6428808b82461f42021c8110077048c4674017959a306c48a8abb00e6263413a89d0800b155c00b81f70116111c0028af900760f942f6400588e602e466e867d0aae0a141ac83c5000a0f3402140b9802e07dc0458447088a05e4239803b080a) (ReplayFast.packedGroup 6 0x21403080d5052a035c040402b81b230fa00bc0fb090600ac5008107002e168c14682a1010a018406a80d101b20c5435e818302022e24043899881f700ac50082f28057035410f80af0a6e00ac14a808501f604c408e851681f7034406c84df015e14dc0158295002e168c042805f00c2035411080fb10da002400c8b8901fa0412083c107140203543548017051a021403080d101b20bcc1ea82d101f621b46488998820f03543548017010a0184057853700560a541ea82d101af03ec64881190a2d005e26784cd010a034403080d505f606fc110821f0a3a0b2c00b408185a20542013c41b034e009c14680810aa6045a040c1cb0836069c216828d020e154c3fe89d507c6070c14d40278836009c0d340519066048448440118866069c02681f7053e0042026c011083a0fec0288081000a035c0dd811504322c0c58a819b04ae01340788b4a822b020410f81f9083a01440ec40d780221074028808103a20b3c239847e81030204227805100220b3c20e86db002a11ca040c44f026624ac01ccbeb166600e2028c011059e0a2a026c51b0a2a01341b58b031585004623483fb002207dc1778221043a30e40dd86bd002207dc23482ef083a04cc15d89fe8023055c10e83fb08d2088461c8229010214441fe84330266004402880d7012a0a9c60981750aa613da028c5250a220ff4219804d189a073412f805080230884292821d02661c3c1fd8469187208a40408521086605740e68167189a0f842908011022a0a6a0b3c221083a035c1518b7e82af235c0ab415d838a013459a81d282af0fec2348221043a30e40ab8511083a0bbc028861704360a0412b405180a209e20abc52508d21074130821d17ba095c1e884b882ab0b2c5d041518bd200ea0a7c1ed119903763f780dc8237061c5c840bd8d7a11cc4b840b182362052038c0b1017a24ac01780af1832306c0388047008a01540d0857f043a072c61c40bd816202bc29a847b1622306a058c0af181a0f5c3368adb029e08845df810f039602c405e8b67073218aa0a7c209043d046e1f4811a822f088410e81cb038e2b9c27c8bbf1871043e50f8bc502ae043a03dc07b02d901c603882da81430284456410d8cea0f1c0654027851a10bc21680268207074408140a583ce1882049ccf5006b05740aa80a5006a07d427181f7012633fc25f810c81270a540b28b38806b059459c816702ba0f9c2998093006a0a5467984d3022d02960b380a4825f08740b2821e825b1b2c15e86c480ab084c02a4127803e053a08ac555058d041e20d833681b7079458f40cd8a4213345bb40cb829a1a8a05bc55b00563202052c7fd053501e620b84131535002e042800b01a6017c06682d916fd002e048800104fe00bc005811904f214cc03c407f88e605b203cc0d5162d002e000827f0dba1af2000c085001601f40ca80cd00be034c03c807f09be000203fc0fd16fd01e6069807e8003002c0ca807d010a01e40fa822f01aa02bc0e880a5019605b41a380db000222ec4aa80b712ad00061a38001116624c449c80b7816e06ba000c347084e04540d781070b1225a44b685f5066200045f88964822b233c19888c5159a2fc40a44107884e01f40d785890bde041c4d984b507ee114c18d83a90c61041e014848d09e9036e4b589b1119a06a405bc0b70b11032e005807d032a021403c81f5045e00ac23940b78bde2ff2052c2190a0501e6069805f019a02bc03e81d1005e006403f818d01fa01e405240a7849a092c111846e814b00f457281af0b1217bc03989c317fa283a03cc07d159a2fc41fd8397079a0c6a037cbf10d61002e60d808500be035405280d5015e002c01780b709e601bc543831d14dd002e60d800b00f2035408a4079810a002c03c80a7019603540e8831d04ae07d44a684270689032e06a81d104862f8c06a81f5005611cc63d81bd04322922053c07901aa29f403c80850016029c0fa8a22814f021402f80cd087e07440ff802b134e124c23982230af6296c4a782b514f101e606a80cd0016021403c80a704ae0cc42a781f5005611cc63d81bd043228f2053c05f143a295412181f50056160c239857b04dd01e606980d5010a017c066800b063e095c1928b7f03ea03f41a182d91292297c48489cd084e00a413d400b801601e460d8beb01aa0c7c0b6848f0da101e6053843f010a030c56683f918ea2fc406a80d3150a01e40158294814f029c05bc0d51145029e5998c868017002c5f884e51515002e00580c300960354052c30b05c1002e206843f010a0744052870f09422cf42c58561014e29d4005816c814f123436840a5810a074460d80cd01aa034c048818d00fe2abc07e80a5143a285c4bf803c814b07d4015822d08e62362020c22316e900e60f0806c806300141024011846609b40c7400d801a11cc0658011020e00340b94011802200c4085800d0536032a008c00d019600c401c80350442087c112801110da01045df80a5089e13f40418208814b032c018897680830034065801102e6041a008c473001b032c0838035001e00341478221043e0bb4162801108c20104672812f00b9004606580350072049c11082eb05da041c06d80a50022003c1b580a7016e2efc1368151031d049e0658107051e00d40078221043e0b14093812d01661a3a0a8c575076e0ed408041278ab2)))) (q (q (ReplayFast.packedGroup 6 0xa6a006c4730006155c00a86988007091c00186970da2091432f40038006001418640038b662f1c00686cd0cbe1b443618bcb0d7e027c66e819708d6152c33e86d3025613bc001400d82be2c0c1038bbf03662ecc16e8bcb0d7e1b0c33e8cdd04ca1b4c2da85b9170d000600b802500b2037c01280170096009402c801700020144039800c8003005c0008b69001a31642c885cd08320084012400197d61a94012801702da0004006865318b216442e6802080030bd40008123123d01465f88b6903b9009660a805700a2005c006802506fe1ae2012c017001a2fd420f8407181a000442b8025035a017c079891c80bf005c02f8a8d09ca2a3a02fc017023e01ea028c05100af005c60a800d17e22da4005884309ca2102028c01701bd008601082f6807f270401dc4e51379007e0528be0802f00fc00b801f016e00ec23980570396325c076881a807f015c01f803b003e02dc1b28017040a2f7466d849903da014202bc03f002e05841028161007e00ec05b8365002e028c028cbdd08e606945f586a50d3a1a840cc82ad187e1a9a027c34903721b8a01fc0170322020c01380b706ca0a540348b228077007c0d280170b6d007e05b803b05360254048801f007e00ec05b804f08e62f744be404f807600fc05b836508e60c641fd82fb062e2f744b9833b079a25e200fcbeb0076113c0d2801f17e2125461f86a5132e2a1200fc03b17ba005c01d804f17d6113c0288a23104228840f8801e80a30d9400b803b009e2fac227835900a2325451b81f10d420c3c0654051811e0c94247805f103d013e5ee8c24807f0d943f98c348077005c01d8083004e08041b282f10076005c06781a5016e0a542b28b7f01fa2b3a01dc017040a00ec0788017177a033c0d280b7007e013c10e81cb086602540f58c39054608c2027c09705a2275428e8010807f025c06781a517d600ec219836501e2005c04a8091016e2dec4cc813d0282015c0f58469007e0ae431d403f886607ac2348b7b058202f201dc01703f90006000800d004a0e441c6803f070e00ec0278c1d0a4a05b4250805115322a6c24786ee80a313940288079109d014654c8a910efa2a3201dc03b105e292c5248947081e291c0b681c1024e00ac521404f8a16056a01fc04f172600fa027c03f14020e4404180930441000600680250002013c01fc391007e289a027ca01007e1a5c0b68b27022100fe20e81da800300940068c1d000225441c884e512a5007e24786a48003007c272801f07222a6c60e816d094201ec247816500021a9200fcc1d0722007c10c8a9711420e341a089f2803f05b460e821f12c604bc61480011532105c5138085108200fc00f8109036e162403a859514f606d434282630416074a000c1ff00020802015c5890abe2bfa012c025001a00ac0e883870391012e0f2816c805700341018c0d0755009601281d1001a05b42ae80b503c60eac013802b03ca1fac42185fd0b12047c072883f098e205c0cf87ee805707443da82de804b0744042816d03ca074405a81e307561fac0138b4d1086098c13385fd05ce205a006c00d004a113c030802500fe0f145ea400d804a003450681f700fe01842188bbf009e08cc31c820d1292012c419803f044607440b680270b92049c2c48595036a098c2c7860f14ce299421a8c0f139a132c530812307062422006c07f014e2c0c10785dd00c20094025883302da09fc040802b024e16242f7843103d6299c0068a1101ce014407b80f9139a297c2588375075203a2028c07f00c200940258050801b0184012807f009605b40068050814f018413f82f101030184012807f03fa012e1598c7c804b12840b68491004a012c53180a702da1a0c04081d11112088c174858d0b5e092c05f883303ea05ea053c04b14c600944448081044605b45068ab905060922012c061004a278c0538219147e012c1068a6302da124404081d114ca10241118833003e049c5b1858b0ac2110c17181d107e204b42b840a780c218e4025408180c205b41b386a503e220ca025c04b02da009466f404b81020184305804b03ea0bca025c0610102182c171816d092229940e88a631292029c4af804b08be0864341404b80c2012c012817d00c9029e62281df0b550206030816d0ff2051c24886a480ff05b4593847280c32c9c03f806103a211441118a53004a02040688333005607e44a480ef0b2a16240d5408183a2294c0b68a650826020441981270b12162c2ca856101de33a44a481f714c50206529816d07ae2804531849119562522030c0851066031c14d8a5302da02144198a650826049c2c5856119d21ed42278a62804b020406a80d3004a05b403081d1015e298c580858d0b5e02ec24880a681ab018405b816d01a2020c013811081a320cc063c12914190206040800b018d000613f8000818f02dc0b68b3708e502060b68b1b016e11ca005c097001501860b68085106607945f586a50782124202fc1f10d4900ae2098a6480330d74063401781aa087c05b80d5002e0884042806105f60fe4015805f01a20364057801907620b44040886d1922169200cc0f501ad005e06b8017010a017c03080d101b2006407ac20f08e50066151801881af035406b881b19ee2b0206bc017015e1ac406a8221010a018417d83fd01a20364500829500bb03d402e40818056) (ReplayFast.packedGroup 6 0x5e0fd8c0d12fa2654002801b00e226f2006cc330109001600684a106b2005c002400d806a003400c8161007100660068035007d001601a8005001a000c019400589d2006401e8035001a0014242804102c2023c05089bd03de02fc0294041801a00fe001881a8033003401a8019007a1f540b084e9109500f601a800d0073000c1904035878a2b0410f800d801a00660028084801b00340098b3900310036002800d006a058c01c4035800600d42cb400d89420d640368005001a0aa4251403580062da4037403392fa21841968974802b00540248c0d0a6d00564158033103e00f43e9803713c2005401a8828807b005401e8828802b0054411803302c2207a01ec033103e00d41c58341104d00d6272882c802b00cc40f882b06b20cd418f8545104e20841c5837f008a011c4168825028a05ac01e85eb002900ce17a8c15103d00c6042843a804302342338020804b106c0264023806a012a00fc1bb027d004e0018033002612841ac8017890a003400b8296802700c400f813302d6010403e8023007e004c1a78159059a026408c82948047007c01a803102d6008c0198133028a0e6c4a08995137a204426284c7160e009449e4041803e05ac01880b0807f168c58a4033803e00d4018802702d60e72018cb69003e2fc401888df003d00c60998005128200fa011c0550061007e0258003005a007c5b48bf1159a008c0a4401f8006007c025802d03a200ca00fc003003d00ce03989d08047048c40984e5101d007e34b801f010a012c10c80230066010402b805d00ca01843f080db00c6053a032c98900c624fa030c0770bfa1624072806106fe018c08f893903ae202a031c03716ea2c6440082de80c3051c081826304ce037202bc04b010a0ebc0918c1511890106013838b182a20da00fc08500960864019800300c2018c022805d00ee007c0138147020609b402b82eb0535007e02081ed03ae019400f88ce80cb023c0b0816d066a0672020ca051021007e4e08959003e269c49e80410b61018e60a8837004e0e72030c10d0096000c04285bc80bf30544ca40018002026a02ec00107d9016e000821480b300040d1405780020da2029c00104d5014600083a6809f0004054404b800233d2023c00111210116000868480670004599403180023062017c00115b5008e0008c4c80430004339400b86d600065f586d10002002c1ad86cc8017002c0a140098042008c15080088047002c0118065008a011c035802103ea1ff414a802d02662c440d0814b0a660ff41df402d8016306a011c021005e00cc00440218016008401880230ffa01ac025800b005a337a018c02d00e200c4005806710c5012e65a86bc806300b400580710665008e011800312f225cc19d897c80470e4401140098016002408782208013002c03587fd009600c402783e70a6601440c5816f04420a540048cf080a3002c03581f50442044c14a83fd00b9013e005806b03ea1ff40d0825b044100c600587fd15b6154c1f3817f009e03fc018404f801601ac0fa806304fa0a52025c7fd0a7e14d411083e7162205fc14a8cf100c60022018cba308b60402010c02d00e1007600580c2802f001436840158006200a006c00d06c61b34000865f002a02cc0068363000a000c1318197003a1a44010800502f2005a010c56d0b4e178c027401d801a0d8c002800100d6000c02d801d111e051a00ec16103962044402833f064a1f4458a8806802b0014000800d002a01ac1b180030d3a19ac36f819700b6027c064856f0ada16742d3801d004200c40b08811100a0cfc19287d100a6201c3598b25162a0c4c117403180020054006800506c61b7c34e866b00b6027c0018197019215bc2ce856d0b4e00740a3802184fe001434e800303661b8c0f986b3087e129200ec001002a19ac00180050d3a016c035862c802f000c00080170602190c34440178006005c0624015802a0b8c00cc0050535005e001801900b61a8200ac00d06c61fd2002c0050aae0082002c0e1002e007400a82e3000a087c3498ac100620f0c09b804b05a100c600b812505720054171828b00a200c42e0404b87862dbc071403180060d6415c8beb0cbe05dc33e401d800a12841ac8beb01120054171828b002e0ae402885c10ae6197c5c686ac802f07445f580030442005c00e81a31301007600b80050096000c00a82e3051625c4092822103a2121401a801d0c9a260c060810b0d260bc200bc221000a261400a82e317d6005c02b82c1013204d467c805900d200c202cc0650342100a02bc005019a294200bc01505c60aec00b826880a3000c172401787b210da00ac017002a155c01086b3000a1a4c36f86e5024a0d640a686e10bca0384343401596720b145e587fd07862ce415c8005094216fc23a835917da2fac001865f0cfa023400a819302561b0a00bccdd0d91002e0058003002e2d1c19080850016014410f8087155e07d400b8cc709c205ec25c8ac1054a0df40d8838d0275014600580010006313c05b828a8097000c4c3402d97d600b4250804b02c22fac033404b85e60a2c0c483630aae127c238800312e625f419f8861162a3082012c26303d1006604680188043001434c4015813a027c35b400d82da000e001800d08e6005c0558b2b001613c2006c0b70007000c0568237000602cc0068003015a)) (q (ReplayFast.packedGroup 4 0x4c2a983e702fe1494167815516b62efc1d283c906120f4c2a983e703020d8409980170032013c02e845c802f0a5401785bb03fa005c018401380160d82003c013000d0066292851f0ff6087c1198460800b00143684007800a001a00bc00500b5002e002800a801f003400e800f002e006c00c8aa680370074007801b06720cb40b680210a8e16242af8bff00460be4272899c8047048c1c688c680430074007801b00420dfc0114021800a00740078017003613944098bf5071a1b441e98149004203aa011c4e5136900661c580188037006c00ec38b001d006e00b800f06fe26c44df834d071a233200bc005001e01c41c6816102da0ce45b480b8801f003c0b0816d06720cd45b48868801f003c01b89e10031003e00780170722107c4288bf50115005e553800f8682006c00b800e80370e4420f8bf50b790066358803705f6008c00983fb00b20f540b8818503422c34028818f0a6a2e94184811a802f00341a084e5136d003e43783411375000600082cf000a021414d86970c4a125401281d480030f4c2a980ff17460004007803708b62ce414d8bdd033500060998000801b003402f8391138200ec02f8c1d001b010c0428017137a0034274897c801b233c0148a01127a021400b89bd001a00744cd81d100562c02006c00d1329) (q (ReplayFast.packedGroup 2 0x119c001800c80031b4c00784cf07a6154c09980090016004418a819b005a000400380ff1139004600489330515002e0048933001e0d841c8828b02720052004c00f004e13342678361001611f41e985530012337414d8295003e0802007c3d30026154c1f3817f002e00440a984fb0842000c007401787a6) (ReplayFast.packedGroup 0 0x50002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18859 : (runProg 6 (evenMask 217) (s18859,get4 s18859 0) p18859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h118 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4381 u26 26) u36 36) u90 90) u100 100)
  have u81 := (R (R (R (R Z4382 u26 26) u36 36) u90 90) u100 100)
  have u33 := (R (R (R (R Z4383 u26 26) u36 36) u90 90) u100 100)
  have u97 := (R (R (R (R Z4384 u26 26) u36 36) u90 90) u100 100)
  have u12 := (R (R (R (R (R Z4969 u26 26) u36 36) u76 76) u90 90) u100 100)
  have u38 := (R (R (R (R (R Z5542 u26 26) u36 36) u90 90) u100 100) u102 102)
  have u60 := (R (R (R (R (R Z5549 u26 26) u36 36) u90 90) u100 100) u124 124)
  have u43 := (R u60 (R u44 (R u12 Z2252 12) 44) 60)
  have u42 := (R u60 (R u44 (R u12 Z2258 12) 44) 60)
  have u48 := (R u60 (R u44 (R u12 Z2261 12) 44) 60)
  have u106 := (R (R (R (R (R Z5544 u26 26) u36 36) u42 42) u90 90) u100 100)
  have u107 := (R (R (R (R (R Z5545 u26 26) u36 36) u43 43) u90 90) u100 100)
  have u112 := (R (R (R (R (R Z5547 u26 26) u36 36) u48 48) u90 90) u100 100)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s18859 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6794 u88 88),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z7635,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,(R u113 Z2531 113),Z3742⟩,⟨⟨(R u65 Z233 65),Z6979,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u12 Z1400 12),Z7805,(R u12 Z1400 12),(R u12 Z1400 12)⟩,(R u127 Z2852 127),(R (R Z5110 u26 26) u90 90)⟩,⟨⟨(R u65 Z450 65),Z7124,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1788 u33 33) u36 36),(R u127 Z3165 127),Z5995⟩,⟨⟨(R u79 Z744 79),(R Z7512 u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u106 Z2168 106),Z3458,Z6535⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6821,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z7664,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,(R (R Z2593 u82 82) u118 118),Z3832⟩,⟨⟨(R u15 Z315 15),Z7019,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1470,(R Z7852 u118 118),Z1470,Z1470⟩,(R (R Z2908 u88 88) u118 118),(R (R Z5269 u36 36) u100 100)⟩,⟨⟨(R u12 Z579 12),Z7157,(R u12 Z579 12),(R u12 Z579 12)⟩,(R u38 Z1928 38),(R Z3225 u118 118),(R Z6095 u118 118)⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z7540 u88 88),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,(R (R (R u107 Z2237 107) u108 108) u111 111),Z3519,Z6607⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6866,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1199,Z7694,Z1199,Z1199⟩,(R u60 Z2665 60),Z3881⟩,⟨⟨Z369,(R Z7083 u88 88),Z369,Z369⟩,Z1516,(R u113 Z2953 113),(R (R Z5518 u26 26) u90 90)⟩,⟨⟨(R u79 Z660 79),Z7322,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u38 Z1944 38),(R u127 Z3259 127),Z6166⟩,⟨⟨Z951,(R (R Z7566 u88 88) u118 118),Z951,Z951⟩,(R Z2347 u111 111),Z3618,Z6690⟩⟩,⟨⟨⟨Z179,(R Z6947 u88 88),Z179,Z179⟩,⟨(R Z1287 u81 81),Z7750,(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u113 Z2744 113),(R (R Z4818 u26 26) u90 90)⟩,⟨⟨(R Z403 u88 88),Z7104,(R Z403 u88 88),(R Z403 u88 88)⟩,(R u127 (R u79 Z1599 79) 127),(R u60 (R u44 Z3079 44) 60),(R (R Z5712 u36 36) u100 100)⟩,⟨⟨Z711,Z7450,Z711,Z711⟩,(R (R Z2055 u36 36) u48 48),Z3320,Z6409⟩,⟨⟨Z980,Z7605,Z980,Z980⟩,(R u112 Z2495 112),Z3665,(R Z6734 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z6799 u88 88),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1046 u17 17) u22 22),Z7643,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,(R u49 Z2542 49),Z3756⟩,⟨⟨Z247,Z6994,Z247,Z247⟩,⟨(R u12 Z1411 12),Z7816,(R u12 Z1411 12),(R u12 Z1411 12)⟩,Z2863,(R (R Z5149 u36 36) u100 100)⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z7130,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,(R u107 Z1809 107),Z3195,Z6015⟩,⟨⟨(R u79 Z749 79),(R (R Z7520 u88 88) u118 118),(R u79 Z749 79),(R u79 Z749 79)⟩,(R u106 Z2172 106),Z3488,Z6555⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z6826,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1167,(R Z7671 u118 118),Z1167,Z1167⟩,(R u49 Z2606 49),Z3849⟩,⟨⟨(R u79 Z331 79),Z7031,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1480,Z2912,(R (R Z5418 u26 26) u90 90)⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z7169,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,(R u38 Z1932 38),(R u63 Z3235 63),Z6117⟩,⟨⟨(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26),(R Z7548 u88 88),(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26)⟩,Z2295,Z3542,(R Z6623 u118 118)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6880,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1204 u22 22),(R Z7716 u118 118),(R Z1204 u22 22),(R Z1204 u22 22)⟩,(R (R Z2694 u100 100) u124 124),(R (R Z4758 u36 36) u100 100)⟩,⟨⟨Z378,(R Z7088 u88 88),Z378,Z378⟩,(R u86 Z1534 86),Z2965,(R (R (R (R Z5532 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z682,Z7355,Z682,Z682⟩,Z2002,(R u63 Z3266 63),Z6271⟩,⟨⟨(R Z965 u81 81),Z7588,(R Z965 u81 81),(R Z965 u81 81)⟩,(R u38 Z2368 38),Z3633,(R Z6703 u118 118)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z6955 u88 88),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1370,Z7756,Z1370,Z1370⟩,(R Z2775 u22 22),(R (R Z4839 u36 36) u100 100)⟩,⟨⟨(R u1 Z414 1),Z7109,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1631,(R u60 (R u44 Z3091 44) 60),(R (R Z5765 u36 36) u100 100)⟩,⟨⟨Z716,(R Z7495 u88 88),Z716,Z716⟩,(R u112 Z2076 112),Z3352,Z6445⟩,⟨⟨(R u18 Z984 18),Z7611,(R u18 Z984 18),(R u18 Z984 18)⟩,(R u112 (R (R Z2505 u108 108) u111 111) 112),Z3688,Z6740⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6804 u88 88) u118 118),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1053 86),Z7648,(R u86 Z1053 86),(R u86 Z1053 86)⟩,(R u49 Z2547 49),Z3793⟩,⟨⟨(R u86 Z276 86),Z7000,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R Z1441 u76 76) u90 90),Z7827,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,Z2875,(R (R Z5212 u36 36) u100 100)⟩,⟨⟨Z512,Z7136,Z512,Z512⟩,(R Z1897 u33 33),Z3209,Z6027⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z7527 u88 88),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,(R u106 Z2182 106),Z3495,Z6571⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6840,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1179 u88 88),(R Z7676 u118 118),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u113 Z2623 113),Z3864⟩,⟨⟨(R u79 Z341 79),(R Z7036 u118 118),(R u79 Z341 79),(R u79 Z341 79)⟩,Z1494,(R u49 Z2921 49),(R (R Z5430 u26 26) u90 90)⟩,⟨⟨(R u79 Z645 79),(R Z7307 u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,(R u38 Z1936 38),(R u127 Z3248 127),Z6135⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R Z7554 u88 88),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,Z2329,Z3553,Z6643⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6887 u88 88),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1259 u17 17) u26 26),Z7731,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,(R (R Z2699 u100 100) u124 124),Z4781⟩,⟨⟨Z386,(R Z7094 u88 88),Z386,Z386⟩,(R Z1549 u90 90),(R (R Z3013 u90 90) u124 124),(R (R (R (R Z5548 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z694,Z7380,Z694,Z694⟩,Z2009,(R u127 Z3292 127),(R Z6354 u88 88)⟩,⟨⟨Z970,Z7593,Z970,Z970⟩,(R u106 Z2380 106),Z3642,(R Z6717 u88 88)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z6959,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1381,Z7767,Z1381,Z1381⟩,(R u127 Z2834 127),(R (R Z4865 u36 36) u100 100)⟩,⟨⟨(R u1 Z426 1),Z7114,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1656 u88 88),(R u63 Z3140 63),Z5955⟩,⟨⟨Z720,(R Z7501 u88 88),Z720,Z720⟩,(R (R (R Z2107 u33 33) u42 42) u43 43),Z3395,Z6459⟩,⟨⟨Z989,Z7617,Z989,Z989⟩,(R u49 Z2514 49),Z3699,Z6747⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6812,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u86 Z1110 86),(R Z7658 u118 118),(R u86 Z1110 86),(R u86 Z1110 86)⟩,(R u49 (R u18 Z2551 18) 49),Z3813⟩,⟨⟨(R u86 Z290 86),Z7013,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R Z1445 u76 76) u124 124),Z7831,(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,Z2891,(R (R Z5237 u36 36) u100 100)⟩,⟨⟨(R u79 Z555 79),(R Z7150 u118 118),(R u79 Z555 79),(R u79 Z555 79)⟩,(R (R Z1920 u97 97) u102 102),Z3216,Z6079⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z7531 u88 88),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,(R (R u106 Z2186 106) u108 108),Z3505,Z6591⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6860,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1189,Z7686,Z1189,Z1189⟩,(R u113 Z2634 113),Z3875⟩,⟨⟨Z349,Z7067,Z349,Z349⟩,Z1500,(R u113 Z2943 113),(R (R Z5468 u36 36) u100 100)⟩,⟨⟨(R u79 Z656 79),(R Z7314 u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,(R u38 Z1940 38),(R u127 Z3253 127),Z6155⟩,⟨⟨(R Z941 u17 17),(R (R Z7562 u88 88) u118 118),(R Z941 u17 17),(R Z941 u17 17)⟩,(R Z2342 u111 111),Z3591,Z6662⟩⟩,⟨⟨⟨Z141,Z6898,Z141,Z141⟩,⟨(R (R Z1282 u81 81) u90 90),Z7745,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u49 Z2719 49),Z4810⟩,⟨⟨Z397,Z7099,Z397,Z397⟩,(R u63 (R u15 Z1573 15) 63),(R u127 Z3057 127),(R (R Z5585 u26 26) u90 90)⟩,⟨⟨Z705,(R (R Z7409 u88 88) u118 118),Z705,Z705⟩,Z2030,(R u127 Z3299 127),(R Z6375 u88 88)⟩,⟨⟨(R u18 Z974 18),Z7599,(R u18 Z974 18),(R u18 Z974 18)⟩,(R u106 Z2393 106),Z3649,Z6728⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6974,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1390,(R Z7774 u118 118),Z1390,Z1390⟩,(R u127 Z2846 127),(R (R Z5103 u26 26) u90 90)⟩,⟨⟨(R u65 Z441 65),Z7119,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u106 Z1758 106),(R u127 Z3154 127),(R Z5975 u88 88)⟩,⟨⟨(R u15 Z734 15),(R Z7508 u88 88),(R u15 Z734 15),(R u15 Z734 15)⟩,(R u107 (R u106 Z2112 106) 107),Z3420,(R Z6487 u118 118)⟩,⟨⟨Z1006,Z7629,Z1006,Z1006⟩,(R u113 Z2525 113),Z3733,Z6776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6795 u88 88),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1021 u88 88),Z7640,(R Z1021 u88 88),(R Z1021 u88 88)⟩,(R u113 Z2534 113),Z3746⟩,⟨⟨(R u65 Z237 65),(R Z6980 u118 118),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u60 Z1401 60),Z7812,(R u60 Z1401 60),(R u60 Z1401 60)⟩,Z2855,(R (R Z5112 u26 26) u90 90)⟩,⟨⟨(R u65 Z452 65),Z7125,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R (R Z1789 u33 33) u36 36) u43 43),(R u127 Z3166 127),Z5999⟩,⟨⟨(R u79 Z745 79),(R Z7513 u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u106 Z2169 106),Z3462,Z6539⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6822,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1129,(R Z7665 u118 118),Z1129,Z1129⟩,Z2594,Z3842⟩,⟨⟨(R u15 Z317 15),(R Z7020 u118 118),(R u15 Z317 15),(R u15 Z317 15)⟩,Z1471,(R (R Z2909 u88 88) u118 118),(R (R Z5272 u36 36) u100 100)⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z7160,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,(R u38 Z1929 38),(R Z3227 u118 118),Z6099⟩,⟨⟨(R u79 Z792 79),(R Z7542 u88 88),(R u79 Z792 79),(R u79 Z792 79)⟩,(R (R (R u107 Z2238 107) u108 108) u111 111),Z3524,Z6615⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6868,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1200,Z7698,Z1200,Z1200⟩,(R Z2670 u36 36),Z3882⟩,⟨⟨Z372,(R Z7084 u88 88),Z372,Z372⟩,(R (R Z1525 u22 22) u26 26),(R u113 Z2955 113),(R (R (R (R Z5522 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z669,Z7331,Z669,Z669⟩,Z1977,(R u127 Z3261 127),Z6167⟩,⟨⟨Z952,Z7568,Z952,Z952⟩,Z2348,Z3619,Z6691⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z6949 u88 88),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1341,Z7751,Z1341,Z1341⟩,(R u113 Z2745 113),(R (R Z4821 u26 26) u90 90)⟩,⟨⟨(R Z404 u88 88),Z7106,(R Z404 u88 88),(R Z404 u88 88)⟩,Z1606,(R u60 (R u44 Z3083 44) 60),(R (R Z5714 u36 36) u100 100)⟩,⟨⟨Z712,Z7471,Z712,Z712⟩,(R u112 Z2064 112),Z3324,Z6411⟩,⟨⟨(R u18 Z981 18),Z7606,(R u18 Z981 18),(R u18 Z981 18)⟩,(R u112 (R (R Z2501 u108 108) u111 111) 112),Z3680,Z6735⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z6800 u88 88),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z1048 u17 17) u22 22),Z7644,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,(R u49 Z2544 49),Z3763⟩,⟨⟨(R u38 Z256 38),Z6997,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u60 (R u12 Z1413 12) 60),(R Z7817 u118 118),(R u60 (R u12 Z1413 12) 60),(R u60 (R u12 Z1413 12) 60)⟩,Z2870,(R (R Z5152 u36 36) u100 100)⟩,⟨⟨(R u106 Z492 106),Z7133,(R u106 Z492 106),(R u106 Z492 106)⟩,(R (R Z1814 u97 97) u100 100),Z3196,Z6019⟩,⟨⟨(R u79 Z751 79),(R Z7521 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u106 Z2179 106),Z3489,Z6559⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6827 u118 118),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1168,Z7672,Z1168,Z1168⟩,(R u49 Z2610 49),Z3854⟩,⟨⟨(R u79 Z334 79),(R Z7032 u118 118),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1481,(R u49 Z2914 49),(R (R Z5419 u26 26) u90 90)⟩,⟨⟨(R u15 Z621 15),(R Z7170 u118 118),(R u15 Z621 15),(R u15 Z621 15)⟩,(R u38 Z1933 38),(R u63 Z3242 63),Z6119⟩,⟨⟨(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26),(R Z7549 u88 88),(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26)⟩,Z2319,Z3545,Z6627⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6881 u118 118),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1205 u22 22),Z7717,(R Z1205 u22 22),(R Z1205 u22 22)⟩,(R Z2695 u124 124),Z4769⟩,⟨⟨Z379,(R Z7091 u88 88),Z379,Z379⟩,(R u86 Z1535 86),(R (R Z2990 u26 26) u42 42),(R (R Z5539 u26 26) u90 90)⟩,⟨⟨Z688,Z7359,Z688,Z688⟩,Z2004,(R u63 (R u60 Z3269 60) 63),Z6279⟩,⟨⟨(R Z966 u81 81),Z7589,(R Z966 u81 81),(R Z966 u81 81)⟩,(R (R Z2371 u42 42) u48 48),Z3637,Z6706⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z6956 u88 88),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1371,Z7763,Z1371,Z1371⟩,(R u63 Z2814 63),(R (R Z4849 u36 36) u100 100)⟩,⟨⟨(R u1 Z415 1),Z7110,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1644,(R u60 Z3093 60),(R (R Z5780 u36 36) u100 100)⟩,⟨⟨Z717,(R Z7498 u88 88),Z717,Z717⟩,(R (R Z2079 u100 100) u102 102),Z3357,Z6446⟩,⟨⟨(R u18 Z985 18),Z7612,(R u18 Z985 18),(R u18 Z985 18)⟩,(R u49 Z2509 49),Z3690,Z6741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6805 u88 88),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1057 86),Z7649,(R u86 Z1057 86),(R u86 Z1057 86)⟩,(R u49 (R u18 Z2548 18) 49),Z3794⟩,⟨⟨(R u86 Z281 86),Z7006,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z7828 u118 118),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,Z2878,Z5219⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z7144,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,Z1917,Z3210,Z6031⟩,⟨⟨(R u15 Z760 15),(R Z7528 u88 88),(R u15 Z760 15),(R u15 Z760 15)⟩,(R (R u106 Z2183 106) u108 108),Z3496,Z6575⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6841,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1180 u88 88),(R Z7683 u118 118),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u113 Z2624 113),Z3866⟩,⟨⟨(R u79 Z343 79),(R Z7054 u88 88),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1496,(R u49 Z2929 49),(R (R Z5454 u36 36) u100 100)⟩,⟨⟨(R u79 Z646 79),(R Z7308 u88 88),(R u79 Z646 79),(R u79 Z646 79)⟩,(R u38 Z1937 38),(R u127 Z3249 127),Z6139⟩,⟨⟨Z917,(R (R Z7555 u88 88) u118 118),Z917,Z917⟩,Z2330,Z3572,(R Z6647 u118 118)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6889,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1260 u17 17) u26 26),Z7734,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,Z2700,(R (R Z4799 u26 26) u90 90)⟩,⟨⟨Z390,Z7096,Z390,Z390⟩,(R u63 (R u15 Z1563 15) 63),(R u63 (R u60 Z3023 60) 63),(R (R (R (R Z5550 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z695,Z7382,Z695,Z695⟩,(R Z2027 u111 111),(R u127 (R u112 Z3293 112) 127),(R Z6363 u88 88)⟩,⟨⟨(R u18 Z971 18),Z7594,(R u18 Z971 18),(R u18 Z971 18)⟩,(R u112 (R u106 Z2386 106) 112),Z3644,Z6719⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6961,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1382,(R Z7768 u118 118),Z1382,Z1382⟩,(R u127 Z2837 127),(R (R Z4867 u36 36) u100 100)⟩,⟨⟨(R u65 Z434 65),Z7115,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1657 u88 88),(R u127 Z3151 127),Z5957⟩,⟨⟨(R u15 Z728 15),(R Z7502 u88 88),(R u15 Z728 15),(R u15 Z728 15)⟩,(R (R Z2108 u33 33) u42 42),Z3397,Z6471⟩,⟨⟨Z995,Z7620,Z995,Z995⟩,(R u49 Z2515 49),Z3703,(R Z6765 u88 88)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6814,Z35,Z35⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z7659,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,(R u113 Z2569 113),Z3823⟩,⟨⟨(R Z295 u102 102),(R Z7014 u118 118),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z7832 u118 118),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,Z2902,(R (R Z5248 u36 36) u100 100)⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z7151,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,(R (R Z1922 u97 97) u102 102),Z3219,Z6087⟩,⟨⟨(R u15 Z766 15),(R (R Z7537 u88 88) u118 118),(R u15 Z766 15),(R u15 Z766 15)⟩,(R u106 Z2187 106),Z3506,(R Z6595 u118 118)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z6861 u118 118),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1190,(R Z7687 u118 118),Z1190,Z1190⟩,(R u113 Z2635 113),Z3878⟩,⟨⟨Z353,(R Z7068 u88 88),Z353,Z353⟩,Z1503,(R u113 Z2946 113),(R (R Z5470 u36 36) u100 100)⟩,⟨⟨(R u79 Z657 79),(R Z7317 u88 88),(R u79 Z657 79),(R u79 Z657 79)⟩,(R u38 Z1941 38),(R u127 Z3254 127),Z6158⟩,⟨⟨Z948,(R Z7563 u88 88),Z948,Z948⟩,(R Z2343 u111 111),Z3595,Z6663⟩⟩,⟨⟨⟨(R u12 Z158 12),Z6900,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z7746 u118 118),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u113 Z2738 113),(R (R Z4813 u26 26) u90 90)⟩,⟨⟨(R Z400 u88 88),Z7100,(R Z400 u88 88),(R Z400 u88 88)⟩,(R u127 (R u79 Z1589 79) 127),(R u127 (R u107 Z3061 107) 127),(R (R Z5598 u36 36) u100 100)⟩,⟨⟨Z706,Z7413,Z706,Z706⟩,(R u38 Z2033 38),(R u127 (R u112 Z3300 112) 127),(R Z6391 u88 88)⟩,⟨⟨Z975,Z7601,Z975,Z975⟩,(R u63 (R u15 Z2417 15) 63),Z3651,(R Z6729 u118 118)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6975,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1392,Z7800,Z1392,Z1392⟩,(R u127 Z2847 127),(R (R Z5104 u26 26) u90 90)⟩,⟨⟨(R u65 Z446 65),Z7120,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1761 u97 97) u100 100) u102 102),(R u127 Z3162 127),Z5979⟩,⟨⟨(R u15 Z741 15),(R Z7509 u88 88),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u107 (R u106 Z2113 106) 107),Z3451,Z6495⟩,⟨⟨Z1016,Z7631,Z1016,Z1016⟩,(R u113 Z2526 113),Z3735,Z6778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6796 u88 88),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z7641 u118 118),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3747⟩,⟨⟨(R u65 Z238 65),Z6981,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u12 Z1402 12),(R Z7813 u118 118),(R u12 Z1402 12),(R u12 Z1402 12)⟩,Z2859,(R (R Z5114 u26 26) u90 90)⟩,⟨⟨Z455,(R Z7126 u118 118),Z455,Z455⟩,(R (R Z1791 u33 33) u43 43),Z3175,Z6003⟩,⟨⟨(R u79 Z747 79),(R Z7515 u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u106 Z2170 106),Z3465,Z6543⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z6823,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1130,Z7666,Z1130,Z1130⟩,(R u49 Z2597 49),Z3847⟩,⟨⟨(R u15 Z320 15),Z7021,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1478,(R Z2910 u88 88),(R (R Z5274 u36 36) u100 100)⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z7167,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,(R u38 Z1930 38),(R Z3228 u118 118),Z6107⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z7543 u88 88),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,(R (R (R u107 Z2240 107) u108 108) u111 111),Z3525,Z6618⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6871,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1201,Z7709,Z1201,Z1201⟩,Z2680,Z3885⟩,⟨⟨Z376,(R Z7085 u88 88),Z376,Z376⟩,(R u86 Z1528 86),(R u113 Z2956 113),(R (R Z5529 u26 26) u90 90)⟩,⟨⟨Z671,Z7340,Z671,Z671⟩,Z1978,(R u127 (R Z3263 u111 111) 127),Z6246⟩,⟨⟨Z960,Z7570,Z960,Z960⟩,(R u38 Z2356 38),Z3620,(R Z6695 u118 118)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z6951 u88 88),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1366,(R Z7752 u118 118),Z1366,Z1366⟩,(R Z2750 u118 118),(R (R Z4823 u26 26) u90 90)⟩,⟨⟨(R Z405 u88 88),Z7107,(R Z405 u88 88),(R Z405 u88 88)⟩,Z1628,(R u60 (R u44 Z3085 44) 60),(R (R Z5716 u36 36) u100 100)⟩,⟨⟨Z714,(R Z7491 u88 88),Z714,Z714⟩,(R u112 Z2065 112),Z3325,Z6423⟩,⟨⟨(R u18 Z982 18),Z7608,(R u18 Z982 18),(R u18 Z982 18)⟩,(R u112 (R (R Z2502 u108 108) u111 111) 112),Z3682,Z6736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6802 u88 88),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1051 86),Z7645,(R u86 Z1051 86),(R u86 Z1051 86)⟩,(R u49 (R u18 Z2545 18) 49),Z3765⟩,⟨⟨(R u38 Z262 38),Z6998,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u60 (R u12 Z1414 12) 60),Z7820,(R u60 (R u12 Z1414 12) 60),(R u60 (R u12 Z1414 12) 60)⟩,Z2871,(R (R Z5156 u36 36) u100 100)⟩,⟨⟨(R u106 Z503 106),Z7134,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1871,Z3197,(R Z6023 u118 118)⟩,⟨⟨(R u79 Z752 79),(R Z7523 u88 88),(R u79 Z752 79),(R u79 Z752 79)⟩,(R u106 Z2180 106),Z3491,(R Z6563 u118 118)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z6828,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1176 u88 88),Z7674,(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u113 Z2621 113),Z3861⟩,⟨⟨(R u79 Z335 79),(R Z7034 u118 118),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1482,(R u49 Z2917 49),(R (R (R (R Z5421 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R u15 Z622 15),Z7171,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u38 Z1934 38),(R u63 Z3244 63),Z6123⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R Z7550 u88 88) u118 118),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,Z2326,Z3546,Z6631⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6882,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1208 u22 22),Z7727,(R Z1208 u22 22),(R Z1208 u22 22)⟩,(R (R Z2697 u100 100) u124 124),Z4773⟩,⟨⟨Z380,(R Z7092 u88 88),Z380,Z380⟩,(R u86 Z1540 86),(R u106 Z2997 106),(R (R (R (R Z5543 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z689,(R Z7360 u118 118),Z689,Z689⟩,Z2006,(R u63 (R u60 Z3271 60) 63),Z6283⟩,⟨⟨(R Z967 u81 81),Z7590,(R Z967 u81 81),(R Z967 u81 81)⟩,(R u112 (R u106 Z2375 106) 112),Z3639,Z6707⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z6957 u88 88) u118 118),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1375,(R Z7764 u118 118),Z1375,Z1375⟩,(R u63 Z2824 63),Z4856⟩,⟨⟨(R u1 Z421 1),Z7111,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1645,(R u63 Z3127 63),(R (R Z5782 u36 36) u100 100)⟩,⟨⟨Z718,(R (R Z7499 u88 88) u118 118),Z718,Z718⟩,(R (R (R Z2104 u33 33) u42 42) u43 43),Z3392,Z6454⟩,⟨⟨(R u18 Z986 18),Z7614,(R u18 Z986 18),(R u18 Z986 18)⟩,(R u49 Z2510 49),Z3696,Z6745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6808,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1058 86),(R Z7650 u118 118),(R u86 Z1058 86),(R u86 Z1058 86)⟩,(R u49 Z2549 49),Z3799⟩,⟨⟨(R u86 Z285 86),Z7009,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z7829,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,Z2883,(R (R Z5222 u26 26) u90 90)⟩,⟨⟨(R u79 Z550 79),Z7148,(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1918 u97 97) u102 102),Z3213,Z6063⟩,⟨⟨(R u15 Z761 15),(R (R Z7529 u88 88) u118 118),(R u15 Z761 15),(R u15 Z761 15)⟩,(R (R u106 Z2184 106) u108 108),Z3498,Z6579⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6845,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1187,Z7684,Z1187,Z1187⟩,(R u113 Z2632 113),Z3868⟩,⟨⟨(R u79 Z344 79),Z7056,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1497,(R u49 Z2932 49),Z5461⟩,⟨⟨(R u79 Z647 79),(R Z7312 u88 88),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u38 Z1938 38),(R u127 Z3250 127),Z6143⟩,⟨⟨(R Z938 u17 17),(R Z7556 u88 88),(R Z938 u17 17),(R Z938 u17 17)⟩,Z2331,Z3574,Z6651⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6890,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1273,Z7741,Z1273,Z1273⟩,(R u49 Z2706 49),Z4802⟩,⟨⟨Z392,Z7097,Z392,Z392⟩,(R u63 (R u15 Z1569 15) 63),(R u63 (R u60 Z3025 60) 63),(R (R Z5565 u26 26) u90 90)⟩,⟨⟨Z702,(R Z7398 u88 88),Z702,Z702⟩,(R Z2028 u111 111),(R u127 Z3294 127),(R Z6367 u88 88)⟩,⟨⟨(R u18 Z972 18),(R Z7595 u118 118),(R u18 Z972 18),(R u18 Z972 18)⟩,(R u112 (R u106 Z2387 106) 112),Z3645,Z6721⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6970,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1387,Z7769,Z1387,Z1387⟩,(R u127 Z2840 127),(R (R Z5063 u36 36) u100 100)⟩,⟨⟨(R u65 Z437 65),(R Z7116 u118 118),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1712,(R u127 Z3152 127),Z5959⟩,⟨⟨(R u15 Z730 15),(R Z7504 u88 88),(R u15 Z730 15),(R u15 Z730 15)⟩,(R (R Z2109 u33 33) u43 43),Z3417,Z6479⟩,⟨⟨Z1004,Z7622,Z1004,Z1004⟩,(R u49 Z2518 49),Z3704,Z6767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6817,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z7660,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,(R u113 Z2570 113),Z3829⟩,⟨⟨(R u15 Z308 15),Z7015,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1447,Z7837,Z1447,Z1447⟩,(R Z2906 u118 118),(R (R Z5258 u36 36) u100 100)⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z7155,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,(R u38 Z1925 38),Z3222,Z6089⟩,⟨⟨(R u79 Z786 79),(R Z7538 u88 88),(R u79 Z786 79),(R u79 Z786 79)⟩,(R (R u106 Z2188 106) u108 108),Z3510,Z6599⟩⟩,⟨⟨⟨Z88,Z6862,Z88,Z88⟩,⟨Z1191,Z7689,Z1191,Z1191⟩,(R u113 Z2636 113),Z3879⟩,⟨⟨Z354,Z7071,Z354,Z354⟩,Z1504,(R u113 Z2947 113),(R (R Z5510 u26 26) u90 90)⟩,⟨⟨(R u79 Z658 79),(R (R Z7318 u88 88) u118 118),(R u79 Z658 79),(R u79 Z658 79)⟩,(R u38 Z1942 38),(R u127 Z3256 127),Z6159⟩,⟨⟨Z949,(R (R Z7564 u88 88) u118 118),Z949,Z949⟩,(R Z2344 u111 111),Z3598,(R Z6667 u118 118)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z6929,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1285 u81 81) u90 90),Z7747,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u113 Z2739 113),(R (R Z4814 u26 26) u90 90)⟩,⟨⟨Z401,Z7101,Z401,Z401⟩,(R u127 (R u79 Z1595 79) 127),(R u127 Z3062 127),(R (R Z5614 u36 36) u100 100)⟩,⟨⟨Z708,Z7422,Z708,Z708⟩,(R u38 Z2034 38),Z3317,(R (R Z6395 u88 88) u118 118)⟩,⟨⟨Z976,Z7602,Z976,Z976⟩,(R u63 (R u15 Z2421 15) 63),Z3661,Z6732⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6976,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1393,(R Z7801 u118 118),Z1393,Z1393⟩,(R u127 Z2849 127),(R (R (R (R Z5105 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R u65 Z447 65),Z7121,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R Z1786 u33 33) u36 36) u43 43),(R u127 Z3163 127),Z5983⟩,⟨⟨(R u79 Z742 79),(R (R Z7510 u88 88) u118 118),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u106 Z2116 106),Z3455,Z6523⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R Z7632 u118 118),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,(R u113 Z2527 113),Z3739,Z6792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6798 u88 88),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,Z7642,Z1023,Z1023⟩,Z2541,Z3749⟩,⟨⟨(R u65 Z239 65),Z6993,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u60 (R u12 Z1404 12) 60),(R Z7815 u118 118),(R u60 (R u12 Z1404 12) 60),(R u60 (R u12 Z1404 12) 60)⟩,Z2860,(R (R Z5138 u36 36) u100 100)⟩,⟨⟨Z459,Z7129,Z459,Z459⟩,(R u107 Z1808 107),Z3194,Z6007⟩,⟨⟨(R u79 Z748 79),(R Z7519 u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u106 Z2171 106),Z3467,Z6547⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6825,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1154,Z7670,Z1154,Z1154⟩,(R u49 Z2598 49),Z3848⟩,⟨⟨(R u79 Z328 79),Z7024,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1479,(R (R Z2911 u88 88) u118 118),(R (R Z5276 u36 36) u100 100)⟩,⟨⟨(R u44 (R u12 Z583 12) 44),(R Z7168 u118 118),(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,(R u38 Z1931 38),(R Z3229 u118 118),(R Z6115 u88 88)⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R (R Z7544 u88 88) u118 118),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,(R (R u107 Z2241 107) u111 111),Z3536,Z6619⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6878,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1202,Z7715,Z1202,Z1202⟩,Z2686,(R (R Z4754 u26 26) u90 90)⟩,⟨⟨Z377,(R Z7087 u88 88),Z377,Z377⟩,Z1530,(R u113 Z2958 113),(R (R Z5531 u26 26) u90 90)⟩,⟨⟨Z676,Z7346,Z676,Z676⟩,Z2001,(R u63 (R u60 Z3265 60) 63),Z6255⟩,⟨⟨(R Z964 u81 81),Z7577,(R Z964 u81 81),(R Z964 u81 81)⟩,(R u38 Z2357 38),Z3632,Z6699⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z6952 u88 88),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1369,Z7753,Z1369,Z1369⟩,(R u38 Z2767 38),(R (R Z4825 u26 26) u90 90)⟩,⟨⟨Z406,Z7108,Z406,Z406⟩,Z1630,(R u60 (R u44 Z3087 44) 60),(R (R Z5763 u36 36) u100 100)⟩,⟨⟨Z715,(R Z7493 u88 88),Z715,Z715⟩,Z2066,Z3328,Z6439⟩,⟨⟨(R u18 Z983 18),Z7609,(R u18 Z983 18),(R u18 Z983 18)⟩,(R u112 (R (R Z2503 u108 108) u111 111) 112),Z3686,Z6737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6803 u88 88),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1052 86),Z7646,(R u86 Z1052 86),(R u86 Z1052 86)⟩,(R u49 Z2546 49),Z3774⟩,⟨⟨Z275,(R Z6999 u118 118),Z275,Z275⟩,⟨Z1425,Z7822,Z1425,Z1425⟩,Z2872,Z5211⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z7135 u118 118),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,(R u38 Z1873 38),Z3201,Z6025⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z7524 u88 88),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,(R u106 Z2181 106),Z3493,Z6567⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6832,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1177 u88 88),Z7675,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u113 Z2622 113),Z3862⟩,⟨⟨(R u79 Z340 79),Z7035,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1490,(R u49 Z2920 49),(R (R Z5428 u26 26) u90 90)⟩,⟨⟨(R u15 Z634 15),(R Z7172 u118 118),(R u15 Z634 15),(R u15 Z634 15)⟩,(R u38 Z1935 38),(R u63 Z3247 63),Z6131⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u26 26),(R Z7551 u88 88),(R (R u18 (R Z888 u17 17) 18) u26 26),(R (R u18 (R Z888 u17 17) 18) u26 26)⟩,Z2328,Z3547,Z6639⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6883 u118 118),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1235,(R Z7730 u118 118),Z1235,Z1235⟩,(R (R Z2698 u100 100) u124 124),(R (R Z4774 u36 36) u100 100)⟩,⟨⟨Z383,(R (R Z7093 u88 88) u118 118),Z383,Z383⟩,(R u86 Z1541 86),(R u106 Z3008 106),(R (R (R (R Z5546 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z690,(R Z7375 u118 118),Z690,Z690⟩,Z2007,(R u63 Z3273 63),Z6311⟩,⟨⟨(R Z969 u81 81),Z7591,(R Z969 u81 81),(R Z969 u81 81)⟩,(R u112 Z2377 112),Z3641,(R Z6711 u118 118)⟩⟩,⟨⟨⟨Z194,(R Z6958 u88 88),Z194,Z194⟩,⟨Z1376,(R Z7766 u118 118),Z1376,Z1376⟩,(R u63 Z2826 63),(R (R Z4863 u36 36) u100 100)⟩,⟨⟨(R u1 Z424 1),Z7112,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1654 u88 88),(R u63 Z3128 63),(R (R Z5787 u36 36) u100 100)⟩,⟨⟨Z719,(R Z7500 u88 88),Z719,Z719⟩,(R (R (R Z2105 u33 33) u42 42) u43 43),Z3394,Z6455⟩,⟨⟨Z987,Z7615,Z987,Z987⟩,(R u49 Z2511 49),Z3697,(R Z6746 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6811,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1075 u81 81),Z7652,(R Z1075 u81 81),(R Z1075 u81 81)⟩,(R u49 (R u18 Z2550 18) 49),Z3800⟩,⟨⟨(R u86 Z287 86),Z7012,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z7830 u118 118),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,Z2884,(R (R (R (R Z5225 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z7149,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,(R (R Z1919 u97 97) u102 102),Z3215,Z6075⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z7530 u88 88),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,(R (R u106 Z2185 106) u108 108),Z3500,Z6587⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6846 u118 118),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1188,(R Z7685 u118 118),Z1188,Z1188⟩,(R u113 Z2633 113),Z3873⟩,⟨⟨(R u79 Z346 79),Z7057,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1499,(R u113 Z2940 113),(R (R Z5465 u36 36) u100 100)⟩,⟨⟨(R u79 Z648 79),(R Z7313 u88 88),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u38 Z1939 38),(R u127 Z3252 127),Z6147⟩,⟨⟨(R Z940 u17 17),(R Z7561 u88 88),(R Z940 u17 17),(R Z940 u17 17)⟩,Z2341,Z3589,Z6659⟩⟩,⟨⟨⟨Z139,Z6894,Z139,Z139⟩,⟨Z1280,Z7744,Z1280,Z1280⟩,(R u49 Z2707 49),(R (R Z4803 u36 36) u100 100)⟩,⟨⟨Z394,Z7098,Z394,Z394⟩,(R u63 (R u15 Z1572 15) 63),(R u127 (R u107 Z3056 107) 127),(R (R Z5580 u26 26) u90 90)⟩,⟨⟨Z703,(R Z7405 u88 88),Z703,Z703⟩,(R Z2029 u111 111),(R u127 (R u112 Z3298 112) 127),(R Z6371 u88 88)⟩,⟨⟨(R u18 Z973 18),Z7596,(R u18 Z973 18),(R u18 Z973 18)⟩,(R u112 Z2390 112),Z3647,Z6723⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6972,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1388,Z7773,Z1388,Z1388⟩,(R u127 Z2841 127),(R (R Z5088 u26 26) u90 90)⟩,⟨⟨(R u65 Z440 65),Z7118,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R Z1736 u33 33) u36 36) u42 42),(R u127 Z3153 127),Z5967⟩,⟨⟨(R u15 Z732 15),(R Z7505 u88 88),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u107 (R u106 Z2110 106) 107),Z3418,Z6483⟩,⟨⟨Z1005,Z7627,Z1005,Z1005⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3706,Z6772⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z6819,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z7663,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,(R u113 Z2575 113),Z3830⟩,⟨⟨(R u15 Z309 15),Z7018,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1452,Z7850,Z1452,Z1452⟩,(R (R Z2907 u88 88) u118 118),Z5265⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z7156 u118 118),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,(R u38 Z1927 38),(R Z3224 u118 118),Z6091⟩,⟨⟨(R u79 Z787 79),(R Z7539 u88 88),(R u79 Z787 79),(R u79 Z787 79)⟩,(R (R (R u107 Z2236 107) u108 108) u111 111),Z3517,Z6603⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6863,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1192,Z7690,Z1192,Z1192⟩,Z2647,Z3880⟩,⟨⟨Z365,(R Z7082 u88 88),Z365,Z365⟩,Z1510,(R u113 Z2952 113),(R (R (R (R Z5511 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R u79 Z659 79),(R Z7319 u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,(R u38 Z1943 38),(R u127 Z3257 127),(R Z6163 u118 118)⟩,⟨⟨Z950,(R Z7565 u88 88),Z950,Z950⟩,(R Z2345 u111 111),Z3613,Z6671⟩⟩,⟨⟨⟨Z173,Z6943,Z173,Z173⟩,⟨(R (R Z1286 u81 81) u90 90),Z7748,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R u113 Z2743 113),(R (R (R (R Z4816 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R Z402 u88 88),Z7103,(R Z402 u88 88),(R Z402 u88 88)⟩,(R u127 (R u79 Z1598 79) 127),(R u127 (R u107 Z3063 107) 127),(R (R Z5709 u36 36) u100 100)⟩,⟨⟨Z709,Z7446,Z709,Z709⟩,(R u38 Z2046 38),Z3318,(R Z6399 u88 88)⟩,⟨⟨Z977,Z7604,Z977,Z977⟩,(R u112 Z2494 112),Z3663,Z6733⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6978,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1394,Z7802,Z1394,Z1394⟩,(R u127 Z2850 127),(R (R Z5107 u26 26) u90 90)⟩,⟨⟨(R u65 Z449 65),Z7122,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1787 u33 33) u36 36) u43 43),(R u127 Z3164 127),Z5991⟩,⟨⟨(R u79 Z743 79),(R Z7511 u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u106 Z2167 106),Z3456,Z6531⟩,⟨⟨(R (R Z1018 u82 82) u88 88),Z7633,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,(R u113 Z2530 113),Z3741,(R Z6793 u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18859 ok18859)
