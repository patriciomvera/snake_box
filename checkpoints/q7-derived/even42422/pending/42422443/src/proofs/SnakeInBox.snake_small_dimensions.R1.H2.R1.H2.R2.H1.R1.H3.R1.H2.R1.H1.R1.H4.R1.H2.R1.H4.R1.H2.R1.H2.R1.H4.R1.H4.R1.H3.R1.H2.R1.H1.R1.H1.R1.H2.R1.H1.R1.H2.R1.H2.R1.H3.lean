import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s30270 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 8560136020396645777450) (lf 57349)) (node (lf 1867944) (lf 14227767320) (lf 1867944) (lf 1867944)) (node (lf 8781650092566125297806) (lf 8855392020763685584954) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943787) (lf 1098989367538212938) (lf 16040943787) (lf 16040943787))) (node (node (lf 92368641532036) (lf 3408255) (lf 7748515317645549535288) (lf 92368641532036)) (node (lf 91277957943849737030778894) (lf 8043735265026314502172) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134705007206611) (lf 9150666044325327929434) (lf 134705007206611) (lf 134705007206611)) (node (lf 16309182643) (lf 1044909887320358920) (lf 16309182643) (lf 16309182643))) (node (node (lf 936836693155233928) (lf 8264898028930557345808) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 66524279136309) (lf 426028) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057755) (lf 1062972117002059788) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599027) (lf 8707691942095406694412) (lf 16980599027) (lf 16980599027))) (node (node (lf 8043618171440365453450) (lf 8265123208911926280208) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125357547602052) (lf 117659421818926) (lf 125357547602052) (lf 125357547602052)) (node (lf 1990851) (lf 909824987639660594) (lf 1990851) (lf 1990851)) (node (lf 3227913) (lf 8560136008302017871892) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3178841) (lf 1098979471933243440) (lf 1089541)) (node (lf 1035923583082487942) (lf 1117009263874179096) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 123709085573265) (lf 117661971955796) (lf 123709085573265) (lf 123709085573265)) (node (lf 138554371817700) (lf 1062972121699680338) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1946263563) (lf 117660831105068) (lf 9002893916859104002108) (lf 1946263563)) (node (lf 26941055115281) (lf 11274649640) (lf 26941055115281) (lf 26941055115281)) (node (lf 5839151127) (lf 122604673695752) (lf 5839151127) (lf 5839151127)) (node (lf 139104933028069) (lf 8707745983091911983112) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1220629) (lf 6862972500923845558288) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665770) (lf 14227767340) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103322218715) (lf 945837291984273428) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672121417788) (lf 8560199054298754662412) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914654638221) (lf 1008892084880637976) (lf 103914654638221) (lf 103914654638221)) (node (lf 1663051) (lf 9298140893534214635566) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 882808887433527356) (lf 16443547845) (lf 16443547845)) (node (lf 3440925) (lf 8707809040083765051412) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1613957) (lf 3162467) (lf 1062960569982206000) (lf 1613957)) (node (lf 101716168335497) (lf 756690502795198492) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605092925651) (lf 138553498501216) (lf 133605092925651) (lf 133605092925651)) (node (lf 1974385) (lf 6124949611188743929864) (lf 1974385) (lf 1974385))) (node (node (lf 3154255887) (lf 783705503086870544) (lf 8117504248913009967172) (lf 3154255887)) (node (lf 133053390700723) (lf 102265856147496) (lf 133053390700723) (lf 133053390700723)) (node (lf 6510272537) (lf 1044957718224109576) (lf 6510272537) (lf 6510272537)) (node (lf 16712130791) (lf 8559955859918876213260) (lf 16712130791) (lf 16712130791))) (node (node (lf 116558232961156) (lf 100065222246416) (lf 116558232961156) (lf 116558232961156)) (node (lf 68723570860085) (lf 1135023662652096556) (lf 68723570860085) (lf 68723570860085)) (node (lf 794719) (lf 1004417077253636134) (lf 794719) (lf 794719)) (node (lf 1139548160517701820) (lf 9002758786880050085908) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 221199) (lf 102258474057752) (lf 221199) (lf 221199)) (node (lf 7315480645) (lf 16107044916) (lf 7315480645) (lf 7315480645)) (node (lf 15503777959) (lf 990899676537126980) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 8707664934791293583398) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3277173) (lf 7453367409167124955186) (lf 1122313)) (node (lf 128654538793098) (lf 9150368772665060474908) (lf 128654538793098) (lf 128654538793098)) (node (lf 64327672045651) (lf 8265105231896812109908) (lf 64327672045651) (lf 64327672045651)) (node (lf 132507124957392) (lf 9002677715489687502856) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 26939175837705) (lf 702640710196887568) (lf 8707908148962381332554) (lf 26939175837705)) (node (lf 93694038668630720082395158) (lf 9150548923247225389096) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608357357961242) (lf 882782499154460684) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445950943288) (lf 846753699786522636) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3825410057) (lf 131951059927056) (lf 3825410057) (lf 3825410057)) (node (lf 1540280) (lf 11677368366) (lf 1540280) (lf 1540280)) (node (lf 123709957996704) (lf 122607492284464) (lf 123709957996704) (lf 123709957996704)) (node (lf 8658067569) (lf 6936804515414115024916) (lf 8658067569) (lf 8658067569))) (node (node (lf 2214830097) (lf 426008) (lf 2214830097) (lf 2214830097)) (node (lf 61028331806791) (lf 131953610063926) (lf 61028331806791) (lf 61028331806791)) (node (lf 136905372803241) (lf 1044943972181205062) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359035) (lf 846770192460939306) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155659) (lf 3260747) (lf 8707800044979138199594) (lf 155659)) (node (lf 30239724216359) (lf 16107044888) (lf 30239724216359) (lf 30239724216359)) (node (lf 6510223439) (lf 8855446063959214129210) (lf 6510223439) (lf 6510223439)) (node (lf 1941613) (lf 990906273606893648) (lf 1941613) (lf 1941613))) (node (node (lf 5033517067) (lf 13087408144) (lf 9002893914660080746552) (lf 5033517067)) (node (lf 131403384938639) (lf 9298113862040845713436) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470319253) (lf 9298276029010826690656) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867061) (lf 7231925392399170682888) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570207763) (lf 783705503087034384) (lf 5570207763) (lf 5570207763)) (node (lf 66524279119897) (lf 138546787024940) (lf 66524279119897) (lf 66524279119897)) (node (lf 6241869853) (lf 1004396185324437524) (lf 6241869853) (lf 6241869853)) (node (lf 16846315739) (lf 7674692288364302270476) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237020685) (lf 9150593946049359642640) (lf 51129237020685) (lf 51129237020685)) (node (lf 47834057990151) (lf 136351119769646) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852597349) (lf 1062947375842844722) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 7674728321559367811092) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 1062952873400696880) (lf 1409392645)) (node (lf 31339370061863) (lf 1080981565829988376) (lf 31339370061863) (lf 31339370061863)) (node (lf 123159329751184) (lf 136353669906516) (lf 123159329751184) (lf 123159329751184)) (node (lf 7584210991) (lf 1044957723861254236) (lf 7584210991) (lf 7584210991))) (node (node (lf 1946263557) (lf 1008913530592428078) (lf 8560226102284798001212) (lf 1946263557)) (node (lf 11215841098488869093392) (lf 1008898681950535720) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 118211661586583) (lf 882780300131205128) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298276040563618513108) (lf 8707800026287440527368) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 46732801155093) (lf 8264925050528321617936) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916399648923) (lf 16107044908) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766813) (lf 1044916484390510612) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245789) (lf 8707800028486463782924) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121508719730837) (lf 92361929850904) (lf 121508719730837) (lf 121508719730837)) (node (lf 129207314800843) (lf 9150666020136072118318) (lf 129207314800843) (lf 129207314800843)) (node (lf 7047274567) (lf 990895278490615868) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 8707908119275567382548) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764917767) (lf 3342691) (lf 1044949469739221040) (lf 4764917767)) (node (lf 15637881001) (lf 8855193845887406506012) (lf 15637881001) (lf 15637881001)) (node (lf 133605092909203) (lf 8043735292514105196622) (lf 133605092909203) (lf 133605092909203)) (node (lf 62129722499121) (lf 6936606350433440595976) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5301985295) (lf 9663873040) (lf 8117513256112264724548) (lf 5301985295)) (node (lf 31339638579221) (lf 116559507521576) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120868889) (lf 666609717040283660) (lf 8120868889) (lf 8120868889)) (node (lf 16577880247) (lf 747674507178983436) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838675991) (lf 9150404794865009737744) (lf 5838675991) (lf 5838675991)) (node (lf 68723570810925) (lf 1135024762163740716) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843423) (lf 1044957720237375526) (lf 1843423) (lf 1843423)) (node (lf 1007735) (lf 8560054943508725055508) (lf 1007735) (lf 1007735))) (node (node (lf 1319067) (lf 123151745122328) (lf 1319067) (lf 1319067)) (node (lf 7315480589) (lf 1008922871206674484) (lf 7315480589) (lf 7315480589)) (node (lf 66528037642281) (lf 1062957271447494724) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244337) (lf 7453331373773036159014) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9739988966106397196292) (lf 3449251) (lf 8560172053591711318066) (lf 9739988966106397196292)) (node (lf 59926672416811) (lf 113260167282716) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327135158293) (lf 9150593983432754987092) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852679219) (lf 8707610875103090622472) (lf 7852679219) (lf 7852679219))) (node (node (lf 82209907429028706310520840) (lf 7822122127965194256400) (lf 9003074071839315427408) (lf 82209907429028706310520840)) (node (lf 101717107957911) (lf 9298239969427482083368) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 909804096918732812) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905641238713) (lf 990868890009862156) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3959660571) (lf 7896134284241535614992) (lf 3959660571) (lf 3959660571)) (node (lf 565315) (lf 1080959575597154350) (lf 565315) (lf 565315)) (node (lf 876647) (lf 122608834625584) (lf 876647) (lf 876647)) (node (lf 8657969249) (lf 7674674278363839266836) (lf 8657969249) (lf 8657969249))) (node (node (lf 6509830161) (lf 123151745187864) (lf 6509830161) (lf 6509830161)) (node (lf 100949364644900102929432590) (lf 9150539923744552026166) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1117020816129425576) (lf 1098987168514957382) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3350935) (lf 1062942977795948586) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 936846584397054000) (lf 1204357)) (node (lf 100617059377319) (lf 963883575726948376) (lf 100617059377319) (lf 100617059377319)) (node (lf 53331750412305) (lf 9298276008120105762874) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389500973) (lf 1062963868517261392) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624254603) (lf 286744) (lf 9002956965054864048184) (lf 13624254603)) (node (lf 130853629116558) (lf 8855419025868775440412) (lf 130853629116558) (lf 130853629116558)) (node (lf 134704470204565) (lf 122609640030271) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676557187077582389332) (lf 8560117987306438590472) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013707411) (lf 927820693310373904) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 1080963973643681836) (lf 16711622839) (lf 16711622839)) (node (lf 6510321693) (lf 1004403881905946644) (lf 6510321693) (lf 6510321693)) (node (lf 16846119099) (lf 7674728317161321299980) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280084) (lf 9298275985030361579536) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027736550504384708614) (lf 8265096203806836424750) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564549) (lf 1004411580903374904) (lf 7852564549) (lf 7852564549)) (node (lf 3440913) (lf 8707745989688981749780) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10000343173) (lf 3293533) (lf 1044942872669356080) (lf 10000343173)) (node (lf 57728185999399) (lf 1117012562409111576) (lf 57728185999399) (lf 57728185999399)) (node (lf 131956429430928) (lf 131955757547606) (lf 131956429430928) (lf 131956429430928)) (node (lf 16175194319) (lf 1099000919389798492) (lf 16175194319) (lf 16175194319))) (node (node (lf 86321394720901) (lf 1008923977362178134) (lf 9003056046445689634876) (lf 86321394720901)) (node (lf 1466419) (lf 95668786282536) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 909801897895477256) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1135041812513980628) (lf 6124985642184786214924) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 83418980840614172431630340) (lf 819734300642934800) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 846779546229620890) (lf 981897974504865836) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 139103053717661) (lf 1098959680724262932) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067049149) (lf 8707908114877520871436) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8117414157133615939732) (lf 11274616856) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1053955576127045770) (lf 1080963973643681844) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040927463) (lf 891820484734795844) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 8707628905994274553894) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208302727) (lf 3342697) (lf 1062970465587003440) (lf 11208302727)) (node (lf 1400875) (lf 954848888547016732) (lf 1400875) (lf 1400875)) (node (lf 8929206032956583854226) (lf 8043744299713359953998) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 111225898279995991998988336) (lf 8707493781512778776584) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 13892722831) (lf 981863889643962384) (lf 9003002007648207601732) (lf 13892722831)) (node (lf 33538930286613) (lf 136350717116456) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691900407449786155032) (lf 1004396184787566604) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 9150697582724241866934) (lf 9002758782482003574796) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282159239) (lf 8264979093723850162192) (lf 12282159239) (lf 12282159239)) (node (lf 16980091067) (lf 1135026961187029036) (lf 16980091067) (lf 16980091067)) (node (lf 1843297) (lf 882798991828877354) (lf 1843297) (lf 1843297)) (node (lf 2056439) (lf 882786895388868628) (lf 2056439) (lf 2056439))) (node (node (lf 1269911) (lf 95661001654296) (lf 1269911) (lf 1269911)) (node (lf 7315628113) (lf 1008926169741606964) (lf 7315628113) (lf 7315628113)) (node (lf 13282196226605860044840) (lf 909835982755938374) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3391797) (lf 8707745999584586399782) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740061028098951421956) (lf 3391869) (lf 9002920932959310135346) (lf 9740061028098951421956)) (node (lf 33538393350157) (lf 123155772080156) (lf 33538393350157) (lf 33538393350157)) (node (lf 7852433477) (lf 8265123247394833252438) (lf 7852433477) (lf 7852433477)) (node (lf 16577896691) (lf 8707628889501600137224) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697059469) (lf 9150287701274697891856) (lf 114908697059469) (lf 114908697059469)) (node (lf 135801968418983) (lf 11677319212) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 945832893937762316) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905708339384) (lf 8560090967907697573900) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10537361547) (lf 7896161305839299887120) (lf 10537361547) (lf 10537361547)) (node (lf 1614019) (lf 9150404811357684154414) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 127550328922160) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 8707691946493453205524) (lf 3219847) (lf 3219847))) (node (node (lf 1319057) (lf 1008906378532012056) (lf 1319057) (lf 1319057)) (node (lf 131405666967751) (lf 9150666024534118629430) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315742795) (lf 945866978798223434) (lf 7315742795) (lf 7315742795)) (node (lf 3227973) (lf 8707664936990316838954) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204363) (lf 3195219) (lf 882806686598234160) (lf 1204363)) (node (lf 127005875314855) (lf 1117005965339246616) (lf 127005875314855) (lf 127005875314855)) (node (lf 7583965201) (lf 123159127523406) (lf 7583965201) (lf 7583965201)) (node (lf 1135039063399416036) (lf 1004423677276291154) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624369291) (lf 136352529055768) (lf 7453367414664683094076) (lf 13624369291)) (node (lf 62125695688749) (lf 9150666010240467468316) (lf 62125695688749) (lf 62125695688749)) (node (lf 9003002017000365523092) (lf 1004384089891045384) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 112434676557187076642734132) (lf 8707709954294892953608) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12013756563) (lf 1116971880478507024) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 1008908577555300396) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 1004411578487455764) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366077) (lf 9002893890470824935436) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 86322065875085) (lf 85765396856856) (lf 86322065875085) (lf 86322065875085)) (node (lf 963883583311200390) (lf 8265105211006091182126) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1908965) (lf 1044957721445335096) (lf 1908965) (lf 1908965)) (node (lf 3326229) (lf 9002920916466635718676) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1155205) (lf 3440993) (lf 1062958370958917680) (lf 1155205)) (node (lf 57728185999369) (lf 1135030259721961496) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438002440724053245970) (lf 136354072559706) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040911055) (lf 1099005867393450088) (lf 16040911055) (lf 16040911055))) (node (node (lf 85771571798154) (lf 1117015865977405536) (lf 8117477227315245695044) (lf 85771571798154)) (node (lf 92487031319405306755432466) (lf 9150368779262130241576) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510272597) (lf 1004418174752014344) (lf 6510272597) (lf 6510272597)) (node (lf 8121147447) (lf 6936642381429482881036) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525670533) (lf 981863889644191760) (lf 117108525670533) (lf 117108525670533)) (node (lf 1126002723126591642) (lf 981901273039798316) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1135030266232520860) (lf 882796792805621798) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139104127525053) (lf 6789149498030877360148) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 270363) (lf 1080956277062172696) (lf 270363) (lf 270363)) (node (lf 6241787979) (lf 14227767348) (lf 6241787979) (lf 6241787979)) (node (lf 16040911047) (lf 936856481008582724) (lf 16040911047) (lf 16040911047)) (node (lf 3326247) (lf 936839987327270950) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3457393) (lf 1099008059235991600) (lf 11208417415)) (node (lf 102816082649227) (lf 95667980976156) (lf 102816082649227) (lf 102816082649227)) (node (lf 5704933445) (lf 9150593980134220103758) (lf 5704933445) (lf 5704933445)) (node (lf 132507057856721) (lf 6789068426640514777096) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7600842263877932630150) (lf 1134986279256260624) (lf 9003074066341757288518) (lf 7600842263877932630150)) (node (lf 11363716799950966136882) (lf 8265096200508301541416) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 51133398278219) (lf 828739303625916428) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077753) (lf 6936741460621285212172) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1677910025) (lf 116557896908816) (lf 1677910025) (lf 1677910025)) (node (lf 516151) (lf 1117024657037197356) (lf 516151) (lf 516151)) (node (lf 123709890896033) (lf 1044957720505810986) (lf 123709890896033) (lf 123709890896033)) (node (lf 2023647) (lf 1062930883168043028) (lf 2023647) (lf 2023647))) (node (node (lf 1826967) (lf 927837185984806936) (lf 1826967) (lf 1826967)) (node (lf 6241689613) (lf 102266795671606) (lf 6241689613) (lf 6241689613)) (node (lf 136904835915945) (lf 945864779774967878) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424567) (lf 8707854085975643488294) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79174032212100) (lf 3506557) (lf 9003056040948131495986) (lf 79174032212100)) (node (lf 1433647) (lf 7822347314543632957468) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 9150593984532266614870) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880275) (lf 882780298319101960) (lf 16577880275) (lf 16577880275))) (node (node (lf 114909770817673) (lf 756683905725431824) (lf 114909770817673) (lf 114909770817673)) (node (lf 1107986125593821334) (lf 1116988373152940076) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956933029609626) (lf 1044912086343999500) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615707) (lf 7231952416195958210572) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111123) (lf 9150539902853831098384) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 8855274920576303972398) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 134155384815664) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 7453331363877431509012) (lf 3326211) (lf 3326211))) (node (node (lf 352291) (lf 1008908577555300376) (lf 352291) (lf 352291)) (node (lf 113813078204559) (lf 123157785346106) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846266603) (lf 1044946171204460618) (lf 16846266603) (lf 16846266603)) (node (lf 3162439) (lf 9002839863767970807850) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 8707709972986590625834) (lf 155653)) (node (lf 15302197380) (lf 14362001432) (lf 15302197380) (lf 15302197380)) (node (lf 8781650092566125265038) (lf 9150539925943575281722) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846250187) (lf 1099000918181838922) (lf 16846250187) (lf 16846250187))) (node (node (lf 1138699) (lf 3506559) (lf 8117450199120411656248) (lf 1138699)) (node (lf 96218744414351) (lf 8265096193911231774748) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510330785941) (lf 9298239996915272777818) (lf 121510330785941) (lf 121510330785941)) (node (lf 9224480056519836713138) (lf 1062924286098276360) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 936836693155217544) (lf 8855193839290336739344) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 66524279136281) (lf 116553870114860) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555816989) (lf 1098955282677751820) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599019) (lf 9002839847275296391180) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286173) (lf 9150566924451595370512) (lf 1286173) (lf 1286173)) (node (lf 1026937276495052932) (lf 119858445107246) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1089999768121016514) (lf 936846585403932722) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3293449) (lf 8707709960891962720276) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3211609) (lf 882808885621522480) (lf 872488965)) (node (lf 1035927981128999046) (lf 1135023662652096536) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 132505178595473) (lf 119860995244116) (lf 132505178595473) (lf 132505178595473)) (node (lf 138554573168868) (lf 1098993765584724050) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 24740957921293) (lf 123158389325868) (lf 8707755018878469062716) (lf 24740957921293)) (node (lf 62125695672361) (lf 927833887449907240) (lf 62125695672361) (lf 62125695672361)) (node (lf 7986667591) (lf 1004400582565707784) (lf 7986667591) (lf 7986667591)) (node (lf 139104933028053) (lf 8560199052099731406856) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 29139004465171) (lf 95667175669776) (lf 29139004465171) (lf 29139004465171)) (node (lf 94905178124558541550665754) (lf 14362001452) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890977949) (lf 1004418175557320724) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852565098911132447113276) (lf 8707773006888699510796) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 121506840682637) (lf 1080949679992307736) (lf 121506840682637) (lf 121506840682637)) (node (lf 6107553867) (lf 8855446057362144362542) (lf 6107553867) (lf 6107553867)) (node (lf 2007269) (lf 1004411581171810364) (lf 2007269) (lf 2007269)) (node (lf 3473693) (lf 9002956945263654748180) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1105927) (lf 3195235) (lf 1098989367538040880) (lf 1105927)) (node (lf 128105521160359) (lf 92369446043676) (lf 128105521160359) (lf 128105521160359)) (node (lf 133605361361107) (lf 136355548954736) (lf 133605361361107) (lf 133605361361107)) (node (lf 62129856913457) (lf 6272523563778688778248) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5301739535) (lf 79168327057424) (lf 8560226106682844512324) (lf 5301739535)) (node (lf 133053122240658) (lf 7822257249148155150376) (lf 133053122240658) (lf 133053122240658)) (node (lf 8120885273) (lf 1062924286098661384) (lf 8120885273) (lf 8120885273)) (node (lf 16712130775) (lf 8707529812508821061644) (lf 16712130775) (lf 16712130775))) (node (node (lf 954848892909928580) (lf 7822239221555506102288) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 68723570860077) (lf 1008923970718318636) (lf 68723570860077) (lf 68723570860077)) (node (lf 778331) (lf 1004418176765280294) (lf 778331) (lf 778331)) (node (lf 1139544861982818492) (lf 765693303735009300) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 778267) (lf 360472) (lf 778267) (lf 778267)) (node (lf 5033730061) (lf 16643981364) (lf 5033730061) (lf 5033730061)) (node (lf 9076870068535266164902) (lf 1004423676336767044) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326251) (lf 9002812839971183280166) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13745036271623) (lf 3309941) (lf 7674728338052042227762) (lf 13745036271623)) (node (lf 128655344099466) (lf 10469408796) (lf 128655344099466) (lf 128655344099466)) (node (lf 51132995624981) (lf 9150548947436481200212) (lf 51132995624981) (lf 51132995624981)) (node (lf 132506990739664) (lf 6789149491433807593480) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 44533509398541) (lf 6715317483540607893520) (lf 9003074068540780544074) (lf 44533509398541)) (node (lf 93696104730989123407855638) (lf 8855446054063609479208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 1004410478438940684) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554793) (lf 882782497342357516) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 84626873552489231146975240) (lf 136349106503696) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12617973920) (lf 954858784151732270) (lf 12617973920) (lf 12617973920)) (node (lf 843877) (lf 122608163455024) (lf 843877) (lf 843877)) (node (lf 8658067553) (lf 7231952420594004721684) (lf 8658067553) (lf 8658067553))) (node (node (lf 6509830173) (lf 116553870114840) (lf 6509830173) (lf 6509830173)) (node (lf 61028197556295) (lf 136351656640566) (lf 61028197556295) (lf 61028197556295)) (node (lf 1117024664621465828) (lf 1044957722384859206) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3391803) (lf 882798990016774186) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 8707908131370195288106) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 16643981336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7583965263) (lf 9150593969139103825978) (lf 7583965263) (lf 7583965263)) (node (lf 8389533805) (lf 1004423677142073424) (lf 8389533805) (lf 8389533805))) (node (node (lf 9597722763) (lf 1008913528579162128) (lf 8707773031077955321912) (lf 9597722763)) (node (lf 96218677297294) (lf 8043744272225569259548) (lf 96218677297294) (lf 96218677297294)) (node (lf 134705007206597) (lf 9298276037806919712880) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528305913909) (lf 8560090965708674318344) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5570453523) (lf 79168327221264) (lf 5570453523) (lf 5570453523)) (node (lf 66524279021593) (lf 12214255660) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718605853) (lf 801722103908155412) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315707) (lf 8560136003903971360780) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569877) (lf 9298167898639304491024) (lf 51131384569877) (lf 51131384569877)) (node (lf 12027736550504854511682) (lf 138550143057966) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047258181) (lf 1062972119552196658) (lf 7047258181) (lf 7047258181)) (node (lf 3293453) (lf 7748515297854340235284) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 909834881834975280) (lf 4630618117)) (node (lf 26940786663433) (lf 1117010363385823256) (lf 26940786663433) (lf 26940786663433)) (node (lf 131955422773392) (lf 138552693194836) (lf 131955422773392) (lf 131955422773392)) (node (lf 7449731119) (lf 1062970465587028060) (lf 7449731119) (lf 7449731119))) (node (node (lf 3020136461) (lf 14362001443) (lf 8707800054874742849596) (lf 3020136461)) (node (lf 11216124826914795126824) (lf 1080956277062205480) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 135804116164759) (lf 1004410478170505224) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135043461982863588) (lf 8707908112678497615880) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 46732801187861) (lf 8855220860888101011472) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001394393267) (lf 16643981356) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103322218709) (lf 1044957719029415956) (lf 139103322218709) (lf 139103322218709)) (node (lf 139105067245757) (lf 9002947933666353479692) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121508719730829) (lf 783718697226534936) (lf 121508719730829) (lf 121508719730829)) (node (lf 120410416439435) (lf 9298239972726016966702) (lf 120410416439435) (lf 120410416439435)) (node (lf 7047274535) (lf 1044957721713770556) (lf 7047274535) (lf 7047274535)) (node (lf 3408159) (lf 9003056024455457079316) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 1062963868517138480) (lf 4765048839)) (node (lf 15637749897) (lf 9150341751067296202780) (lf 15637749897) (lf 15637749897)) (node (lf 8929206034056162730178) (lf 8265096221399022469198) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 70926084153393) (lf 7231754255613330292744) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 9731956875) (lf 927820693310210064) (lf 8707809066472044118084) (lf 9731956875)) (node (lf 64325255864371) (lf 117659019165736) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120967193) (lf 1004384090159480844) (lf 8120967193) (lf 8120967193)) (node (lf 16577781975) (lf 6936723446222775697420) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838921751) (lf 9297978747454954586128) (lf 5838921751) (lf 5838921751)) (node (lf 68723570810909) (lf 1008926169741606956) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827035) (lf 1098969576328912934) (lf 1827035) (lf 1827035)) (node (lf 1007727) (lf 8707628896098669903892) (lf 1007727) (lf 1007727))) (node (node (lf 1319063) (lf 131948911886360) (lf 1319063) (lf 1319063)) (node (lf 6241787973) (lf 1080980466318344244) (lf 6241787973) (lf 6241787973)) (node (lf 13282196226605860044900) (lf 1062972120760156228) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309873) (lf 7674692302657953431590) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740061023700435124228) (lf 3187075) (lf 8707746006181656166450) (lf 9740061023700435124228)) (node (lf 33538124898317) (lf 116558702215196) (lf 33538124898317) (lf 33538124898317)) (node (lf 6241820741) (lf 9298167936022699835476) (lf 6241820741) (lf 6241820741)) (node (lf 7986896979) (lf 765686706665242632) (lf 7986896979) (lf 7986896979))) (node (node (lf 82209907429036952849072140) (lf 8043483056850111528976) (lf 9003002015344788996178) (lf 82209907429036952849072140)) (node (lf 135802102669491) (lf 9298275998224501112872) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139083) (lf 1004413776973873164) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905708437736) (lf 1044912086343614476) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 6107144219) (lf 8265069165716397735952) (lf 6107144219) (lf 6107144219)) (node (lf 581699) (lf 100067235512366) (lf 581699) (lf 581699)) (node (lf 942183) (lf 122609103093808) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 7748461254658811691028) (lf 3162371) (lf 3162371))) (node (node (lf 10805813393) (lf 131948911951896) (lf 10805813393) (lf 10805813393)) (node (lf 114912858300615) (lf 8265105215404137693238) (lf 114912858300615) (lf 114912858300615)) (node (lf 1117024664621465768) (lf 1099000917913403462) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3547567) (lf 1098971775351783466) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 990889780730806320) (lf 1597573)) (node (lf 96218610196615) (lf 981897974504865816) (lf 96218610196615) (lf 96218610196615)) (node (lf 62127843434513) (lf 116562057658446) (lf 62127843434513) (lf 62127843434513)) (node (lf 110016824881924623630630956) (lf 1062972121565462608) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476787339) (lf 1597464) (lf 9003002001051137835064) (lf 11476787339)) (node (lf 1071952929991475342) (lf 9298140883638609985564) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098999269653364932) (lf 630578720997998600) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 112434676557187077582258228) (lf 8707691939896383438856) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14161191059) (lf 954842291477250064) (lf 14161191059) (lf 14161191059)) (node (lf 136901614297257) (lf 1116992771199516716) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057693) (lf 882786897200971796) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298289549712696230074) (lf 8117450174931155845132) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736280076) (lf 756690501989793816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821735768159698950) (lf 8855392014166615818286) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906709733) (lf 909828286174543928) (lf 15906709733) (lf 15906709733)) (node (lf 3457297) (lf 9002893894868871446548) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1122437) (lf 3318163) (lf 1062957271447273520) (lf 1122437)) (node (lf 57727112241161) (lf 1135026961187029016) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728595) (lf 136353804124246) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 1062977062656868447) (lf 16175194287) (lf 16175194287))) (node (node (lf 702640716170477700) (lf 1117010363385823267) (lf 9003074060844199149628) (lf 702640716170477700)) (node (lf 32439284441139) (lf 7822203205952626606120) (lf 32439284441139) (lf 32439284441139)) (node (lf 1108007568553951382) (lf 1004413776705437704) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1135043461982748884) (lf 6272559594774731063308) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 83418980840616371454885892) (lf 9664102416) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1126003273486450858) (lf 1008919572671741996) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1135030266232520916) (lf 1099000914557960212) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139104664527069) (lf 9003056020057410568204) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8117414157133615939724) (lf 954855485616750616) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1053962173196812426) (lf 12482723892) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577798375) (lf 1004411581708681284) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 828753594659766310) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355786375) (lf 3244397) (lf 1098999263142838320) (lf 13355786375)) (node (lf 32438747504683) (lf 1008892084880769052) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929206034056095482002) (lf 8265105228598277226574) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 132507192107241) (lf 9002641686692668473352) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745222795) (lf 1008885487810838544) (lf 8707908145663846449220) (lf 11745222795)) (node (lf 64325255864341) (lf 138549740404776) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549304248285167640) (lf 76972189679628) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2039929) (lf 765688905688498188) (lf 2039929) (lf 2039929))) (node (node (lf 14429642887) (lf 8855274904083629555728) (lf 14429642887) (lf 14429642887)) (node (lf 16980091037) (lf 1080987063388209196) (lf 16980091037) (lf 16980091037)) (node (lf 8657838173) (lf 1004410480452206634) (lf 8657838173) (lf 8657838173)) (node (lf 2056431) (lf 936830091722620948) (lf 2056431) (lf 2056431))) (node (node (lf 1269903) (lf 819750793317302296) (lf 1269903) (lf 1269903)) (node (lf 6241787917) (lf 1080983764853276724) (lf 6241787917) (lf 6241787917)) (node (lf 13282196226605860028456) (lf 1004413780866187334) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3424565) (lf 9002893904764476096550) (lf 3424565) (lf 3424565)))) (node (node (node (lf 92918464454791) (lf 3416479) (lf 8707800049377184710706) (lf 92918464454791)) (node (lf 59927477755949) (lf 131951865233436) (lf 59927477755949) (lf 59927477755949)) (node (lf 5704818709) (lf 9150566962934502342742) (lf 5704818709) (lf 5704818709)) (node (lf 16846332147) (lf 801715503818473480) (lf 16846332147) (lf 16846332147))) (node (node (lf 88520417976457) (lf 9297861653864642740240) (lf 88520417976457) (lf 88520417976457)) (node (lf 135801968320663) (lf 954858784151683116) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675210) (lf 1004418175020449804) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905574121656) (lf 8707664920497642422284) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 12550643867) (lf 8043735258429244735504) (lf 12550643867) (lf 12550643867)) (node (lf 1630403) (lf 102266258800686) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 127558314950704) (lf 1892581) (lf 1892581)) (node (lf 3260675) (lf 9002839851673342902292) (lf 3260675) (lf 3260675))) (node (node (lf 15100813457) (lf 1080963973643681816) (lf 15100813457) (lf 15100813457)) (node (lf 114912858267791) (lf 9298239977124063477814) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315742763) (lf 1004418179181199434) (lf 7315742763) (lf 7315742763)) (node (lf 3260741) (lf 9002812842170206535722) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597579) (lf 3227987) (lf 936849882931986480) (lf 1597579)) (node (lf 100617059360903) (lf 1135020364117164056) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192721) (lf 131955220676686) (lf 62128917192721) (lf 62128917192721)) (node (lf 1135039063399416036) (lf 1044950569250971730) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624500363) (lf 1116999921246863400) (lf 8117450201319434911804) (lf 13624500363)) (node (lf 26941189333009) (lf 9298239962830412316700) (lf 26941189333009) (lf 26941189333009)) (node (lf 1098999269653250196) (lf 747672311309844488) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104933028083) (lf 9002857859474782650376) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161240211) (lf 1134986279256424464) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487979) (lf 1080966172666970156) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369885) (lf 909808494965243924) (lf 8389369885) (lf 8389369885)) (node (lf 68727329235005) (lf 8707754992490189996044) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914386186381) (lf 10469212184) (lf 103914386186381) (lf 103914386186381)) (node (lf 1035941177349128326) (lf 9150548926545760272430) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16443613413) (lf 1062950674377728056) (lf 16443613413) (lf 16443613413)) (node (lf 3424537) (lf 8707800032884510294036) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 936859778536783920) (lf 13221601413)) (node (lf 12416524455) (lf 1117024657037197336) (lf 12416524455) (lf 12416524455)) (node (lf 102158438020455122562727954) (lf 138553095848026) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040911023) (lf 1099008059235991647) (lf 16040911023) (lf 16040911023))) (node (node (lf 85771370446980) (lf 702640708586242064) (lf 8560199085085080240196) (lf 85771370446980)) (node (lf 133603213631667) (lf 11274715176) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120885333) (lf 990866691188293640) (lf 8120885333) (lf 8120885333)) (node (lf 7986896951) (lf 7231790286609372577804) (lf 7986896951) (lf 7986896951))) (node (node (lf 85771907383428) (lf 1008885487811067920) (lf 85771907383428) (lf 85771907383428)) (node (lf 1548349) (lf 1008922871206674476) (lf 1548349) (lf 1548349)) (node (lf 1135028616763703452) (lf 1004410480183771174) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1139548161054703836) (lf 6936723450620822208532) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 270351) (lf 95660598984728) (lf 270351) (lf 270351)) (node (lf 7315529803) (lf 14362001460) (lf 7315529803) (lf 7315529803)) (node (lf 16040911015) (lf 1004417079266902084) (lf 16040911015) (lf 16040911015)) (node (lf 3162411) (lf 1062940778772693030) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 7231952437086679138354) (lf 13355901063)) (node (lf 129205167055019) (lf 7822203199355556839452) (lf 129205167055019) (lf 129205167055019)) (node (lf 7852433491) (lf 9150666037728258162766) (lf 7852433491) (lf 7852433491)) (node (lf 1085498367919587536) (lf 6936642379230459625480) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1187857) (lf 6198808649475800924176) (lf 8117504252211544850506) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 8855392010868080934952) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 67626206978123) (lf 1004403881369075724) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121131065) (lf 7231889365801174908940) (lf 8121131065) (lf 8121131065))) (node (node (lf 31337759285257) (lf 117657408552976) (lf 31337759285257) (lf 31337759285257)) (node (lf 516143) (lf 1135039055815114796) (lf 516143) (lf 516143)) (node (lf 123709958095056) (lf 1062942977796333610) (lf 123709958095056) (lf 123709958095056)) (node (lf 1958111) (lf 1098959680723877908) (lf 1958111) (lf 1958111))) (node (node (lf 1826959) (lf 981880382318559256) (lf 1826959) (lf 1826959)) (node (lf 7315431437) (lf 7822257256844736544822) (lf 7315431437) (lf 7315431437)) (node (lf 136905372803301) (lf 1004418178912763974) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506487) (lf 8707908129171172032550) (lf 3506487) (lf 3506487)))) (node (node (node (lf 756683911430455428) (lf 3539325) (lf 9003074055346641010738) (lf 756683911430455428)) (node (lf 26941189349415) (lf 7896134290838605381660) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327672045589) (lf 9298167937122211463254) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880243) (lf 909801896485978120) (lf 16577880243) (lf 16577880243))) (node (node (lf 720655664502898824) (lf 92368640737296) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1515577) (lf 1135002771930857516) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 1044957718492545036) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615675) (lf 7453313345080875483148) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627467) (lf 9298113855443775946768) (lf 12550627467) (lf 12550627467)) (node (lf 11953940565910645915652) (lf 9150422825756193669166) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925351) (lf 882803389875388466) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 7674692292762348781588) (lf 3350935) (lf 3350935))) (node (node (lf 417827) (lf 1080966172666970136) (lf 417827) (lf 417827)) (node (lf 131405532717199) (lf 131953878499386) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906726091) (lf 1044957722653294666) (lf 15906726091) (lf 15906726091)) (node (lf 3211591) (lf 7231970447087142141994) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90119) (lf 3195211) (lf 8707746001783609655338) (lf 90119)) (node (lf 1867908) (lf 14630469656) (lf 1867908) (lf 1867908)) (node (lf 8781650092016033906830) (lf 8265105217603160948794) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250155) (lf 945870277333106768) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 3539327) (lf 8560172056890246201400) (lf 2885787659)) (node (lf 131403384971431) (lf 8855392004271011168284) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470319301) (lf 9150666047623862812768) (lf 134704470319301) (lf 134704470319301)) (node (lf 2007157) (lf 1098953083654111240) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 9150341744470226436112) (lf 1204243) (lf 1204243)) (node (lf 31339638497305) (lf 123151745187884) (lf 31339638497305) (lf 31339638497305)) (node (lf 6241869909) (lf 1099000914021089292) (lf 6241869909) (lf 6241869909)) (node (lf 16980599003) (lf 7231970430594467725324) (lf 16980599003) (lf 16980599003))) (node (node (lf 18143888187405) (lf 9298140877041540218896) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276495052932) (lf 123156980039726) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876069) (lf 1004418177570586674) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 9002857866071852417044) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3277145) (lf 936852081955274800) (lf 1409359877)) (node (lf 1035927981531652230) (lf 981902372551442456) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 132506252353681) (lf 123159530176596) (lf 132506252353681) (lf 132506252353681)) (node (lf 1957999) (lf 1099000918718709842) (lf 1957999) (lf 1957999))) (node (node (lf 1946296333) (lf 107214061076526) (lf 8117477222917199183932) (lf 1946296333)) (node (lf 62125695672337) (lf 954855485616783400) (lf 62125695672337) (lf 62125695672337)) (node (lf 5839052823) (lf 828737104602660872) (lf 5839052823) (lf 5839052823)) (node (lf 136905641205973) (lf 8707773004689676255240) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 29139004497941) (lf 7600842263873569800208) (lf 29139004497941) (lf 29139004497941)) (node (lf 94905178124558541550600218) (lf 14630469676) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766869) (lf 990873288258060308) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792886373586534460) (lf 9002920912068589207564) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 103914386137229) (lf 1116978477548142616) (lf 103914386137229) (lf 103914386137229)) (node (lf 50033081278475) (lf 9150593962542034059310) (lf 50033081278475) (lf 50033081278475)) (node (lf 1876165) (lf 909830485197799484) (lf 1876165) (lf 1876165)) (node (lf 3490077) (lf 8707854076080038838292) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3260771) (lf 945870276460675120) (lf 2617319431)) (node (lf 128104447402121) (lf 7822176177757792567324) (lf 128104447402121) (lf 128104447402121)) (node (lf 133605361377491) (lf 138554572243056) (lf 133605361377491) (lf 133605361377491)) (node (lf 62129722695761) (lf 630578717843881992) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301723147) (lf 819734300642705424) (lf 8707800059272789360708) (lf 5301723147)) (node (lf 133053390676114) (lf 8264979106917989695528) (lf 133053390676114) (lf 133053390676114)) (node (lf 8120967253) (lf 1098953083654496264) (lf 8120967253) (lf 8120967253)) (node (lf 16712130743) (lf 9002677717688710758412) (lf 16712130743) (lf 16712130743))) (node (node (lf 116558702747780) (lf 8264961079325340647440) (lf 116558702747780) (lf 116558702747780)) (node (lf 68723570860061) (lf 1080981565829988396) (lf 68723570860061) (lf 68723570860061)) (node (lf 778327) (lf 990883183862710310) (lf 778327) (lf 778327)) (node (lf 1056891) (lf 6789167512429386874900) (lf 1056891) (lf 1056891))) (node (node (lf 188431) (lf 116553870049304) (lf 188431) (lf 188431)) (node (lf 7315628107) (lf 16912449588) (lf 7315628107) (lf 7315628107)) (node (lf 1908841) (lf 1044942872669577284) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 8560118003799113007142) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13745036271621) (lf 3252619) (lf 7748515314347014651954) (lf 13745036271621)) (node (lf 33538393350187) (lf 1080949679992504348) (lf 33538393350187) (lf 33538393350187)) (node (lf 64327135158341) (lf 8265123246295321624660) (lf 64327135158341) (lf 64327135158341)) (node (lf 1990771) (lf 6936723444023752441864) (lf 1990771) (lf 1990771))) (node (node (lf 44533509398537) (lf 85771570872336) (lf 8707854109065387671632) (lf 44533509398537)) (node (lf 93696104730989123407757334) (lf 9150593959243499175976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 891789698409218060) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775554745) (lf 909804095509233676) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269787) (lf 138548129792016) (lf 1269787) (lf 1269787)) (node (lf 1540256) (lf 963865983540690990) (lf 1540256) (lf 1540256)) (node (lf 942181) (lf 107758515421232) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 7305739396888977145876) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214797329) (lf 117653515960344) (lf 2214797329) (lf 2214797329)) (node (lf 43435743043599) (lf 138550679928886) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150666052579048063144) (lf 1062958370959122502) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440955) (lf 990885382684278826) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3359055) (lf 9003074050948594499626) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 16912449560) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465169) (lf 9298167921729048674362) (lf 5436465169) (lf 5436465169)) (node (lf 68727060930605) (lf 1044949469739343952) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403029131) (lf 1116971880478433296) (lf 8560226100085774745656) (lf 10403029131)) (node (lf 130853629149350) (lf 8265105201110486532124) (lf 130853629149350) (lf 130853629149350)) (node (lf 121510330671253) (lf 122604673818632) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329300533) (lf 8707664918298619166728) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10134659219) (lf 837748699420786704) (lf 10134659219) (lf 10134659219)) (node (lf 11511308765289750364184) (lf 954863182198259756) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 6510321749) (lf 1004400583371014164) (lf 6510321749) (lf 6510321749)) (node (lf 16846250203) (lf 8707709956493916209164) (lf 16846250203) (lf 16846250203))) (node (node (lf 85835946946058649289785356) (lf 9150666003643397701648) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12027664488512300269574) (lf 8265069182209072152622) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7852630117) (lf 1099000916571226162) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 8117450179329202356244) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 936856480001851440) (lf 4630683653)) (node (lf 57727649128487) (lf 1008926169741606936) (lf 57727649128487) (lf 57727649128487)) (node (lf 1080987069898670224) (lf 119861129461846) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175194347) (lf 1062972122370768988) (lf 16175194347) (lf 16175194347))) (node (node (lf 80999653353768227677749252) (lf 15033983072) (lf 8707854098070271393852) (lf 80999653353768227677749252)) (node (lf 91882494582086001678942224) (lf 1116985074618040360) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804116066455) (lf 891787499385962504) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135043461982863572) (lf 9003056017858387312648) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 83418980732527781374738436) (lf 9150368766067990708240) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916399583387) (lf 16912449580) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890928797) (lf 1062930883168428052) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067180253) (lf 9002956940865608237068) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6936696433977169445004) (lf 92362466721816) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1053962173398212802) (lf 9298276001523035996206) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7986798663) (lf 1062952873400721468) (lf 7986798663) (lf 7986798663)) (node (lf 3440927) (lf 9003074038853966594068) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 1098992666072973360) (lf 9597689991)) (node (lf 128105521160329) (lf 85765396987932) (lf 128105521160329) (lf 128105521160329)) (node (lf 8043744303020015894674) (lf 8855392031758801862734) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129454063665) (lf 7453115184498247565320) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731956871) (lf 954842291477086224) (lf 9002956971651933814852) (lf 9731956871)) (node (lf 64325524299827) (lf 123156577386536) (lf 64325524299827) (lf 64325524299827)) (node (lf 1549304248956272724) (lf 1004393985764278284) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16577781943) (lf 8560036924712169029644) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 102264245534736) (lf 12282159251) (lf 12282159251)) (node (lf 68723570745373) (lf 1080983764853276716) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827031) (lf 1099000915765919782) (lf 1827031) (lf 1827031)) (node (lf 1007711) (lf 828743699055116308) (lf 1007711) (lf 1007711))) (node (node (lf 1319055) (lf 136347495268376) (lf 1319055) (lf 1319055)) (node (lf 7315529797) (lf 981902372551442484) (lf 7315529797) (lf 7315529797)) (node (lf 13282160193960349040680) (lf 1098986069003329604) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162419) (lf 8707709970787567370278) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740061028098481635332) (lf 3219847) (lf 9002893911361545863218) (lf 9740061028098481635332)) (node (lf 59927477723179) (lf 117658213859356) (lf 59927477723179) (lf 59927477723179)) (node (lf 7852499029) (lf 9150666041026793046100) (lf 7852499029) (lf 7852499029)) (node (lf 8255332435) (lf 6789167505832317108232) (lf 8255332435) (lf 8255332435))) (node (node (lf 82209907429036952849055752) (lf 8264843985735028801552) (lf 9003074078436385194076) (lf 82209907429036952849055752)) (node (lf 101717107859607) (lf 95661001654316) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 936825694683004940) (lf 121510733373595) (lf 121510733373595)) (node (lf 1121531563521933496) (lf 1062926485121531916) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6107389979) (lf 9150512881256066826256) (lf 6107389979) (lf 6107389979)) (node (lf 614467) (lf 8264961095818015064110) (lf 614467) (lf 614467)) (node (lf 942187) (lf 122609505796144) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 8117396136133673811988) (lf 3187075) (lf 3187075))) (node (node (lf 1319069) (lf 138546787024920) (lf 1319069) (lf 1319069)) (node (lf 131405666967755) (lf 8855446061760190873654) (lf 131405666967755) (lf 131405666967755)) (node (lf 1117024664621449384) (lf 936859779543466058) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3178821) (lf 7231925411090868355114) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3211601) (lf 1062947375842476080) (lf 1138823)) (node (lf 127005338443943) (lf 1008919572671741976) (lf 127005338443943) (lf 127005338443943)) (node (lf 7584096337) (lf 117661569302606) (lf 7584096337) (lf 7584096337)) (node (lf 139104396091627) (lf 1098992666073096272) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624270987) (lf 123158389325848) (lf 8707908139066776682552) (lf 13624270987)) (node (lf 26941189365801) (lf 8855446047466539712540) (lf 26941189365801) (lf 26941189365801)) (node (lf 990909030104334484) (lf 1004379691844468744) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 112434528969722038816768052) (lf 7231970428395444469768) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12013723795) (lf 1008885487811002384) (lf 12013723795) (lf 12013723795)) (node (lf 16711622825) (lf 12482723884) (lf 16711622825) (lf 16711622825)) (node (lf 8389369941) (lf 1004410478975811604) (lf 8389369941) (lf 8389369941)) (node (lf 2072701) (lf 8560172032700990390284) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663780156267462668) (lf 85764859985944) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 127008023109831) (lf 9150539919346505515054) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443580645) (lf 1004418177973239864) (lf 16443580645) (lf 16443580645)) (node (lf 3178773) (lf 8560199058696801173524) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 1098986069003108400) (lf 13221568645)) (node (lf 31339370061833) (lf 1080987063388209176) (lf 31339370061833) (lf 31339370061833)) (node (lf 102158438020456222141603906) (lf 123159932829786) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040943823) (lf 1062977070374420584) (lf 16040943823) (lf 16040943823))) (node (node (lf 702640716170477700) (lf 1008926169741606947) (lf 8707755023276515573828) (lf 702640716170477700)) (node (lf 30240126951443) (lf 8264925063722461151272) (lf 30240126951443) (lf 30240126951443)) (node (lf 1108007568553853078) (lf 936823495659749384) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023543) (lf 666609713886167052) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840616371656237060) (lf 927820693310439440) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1126003273486450842) (lf 1080977167783411756) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1008927827197329564) (lf 1004400584578973734) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139104664527037) (lf 9003074034455920082956) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8117414155484147122316) (lf 963862685005709336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8634058124478159274122) (lf 954865381221548084) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15638257863) (lf 909834883244310596) (lf 15638257863) (lf 15638257863)) (node (lf 3227943) (lf 882796790993518630) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 1062977062656868400) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 1080949679992438812) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1744981) (lf 9150548944137946316878) (lf 1744981) (lf 1744981)) (node (lf 132507192107217) (lf 6124985639985762959368) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11745222791) (lf 1080943082922508304) (lf 9003056050843736145988) (lf 11745222791)) (node (lf 64325524299797) (lf 9150512894450206359592) (lf 64325524299797) (lf 64325524299797)) (node (lf 1549304248956256280) (lf 122604942131212) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 70926621122665) (lf 6567806579146423091212) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14429905047) (lf 9150422809263519252496) (lf 14429905047) (lf 14429905047)) (node (lf 138551150198940) (lf 1117015860944044076) (lf 138551150198940) (lf 138551150198940)) (node (lf 6510321697) (lf 909820589593149482) (lf 6510321697) (lf 6510321697)) (node (lf 2056415) (lf 990873288056373268) (lf 2056415) (lf 2056415))) (node (node (lf 1826971) (lf 837765192095219736) (lf 1826971) (lf 1826971)) (node (lf 7315529741) (lf 1080987063388209204) (lf 7315529741) (lf 7315529741)) (node (lf 136905372803303) (lf 936857580520210502) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359031) (lf 8707773021182350671910) (lf 3359031) (lf 3359031)))) (node (node (node (lf 92918464454789) (lf 3441021) (lf 9003001997752602951730) (lf 92918464454789)) (node (lf 59926672416781) (lf 136349911810076) (lf 59926672416781) (lf 59926672416781)) (node (lf 7852433429) (lf 9298140915524447191126) (lf 7852433429) (lf 7852433429)) (node (lf 16443662547) (lf 828737101985349640) (lf 16443662547) (lf 16443662547))) (node (node (lf 114908697043081) (lf 756683905188560912) (lf 114908697043081) (lf 114908697043081)) (node (lf 1107986675685277846) (lf 1008901980485435436) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 8191345281055680184474) (lf 990868890211549196) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615731) (lf 9002812825677532119052) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698127515) (lf 8265096187314162008080) (lf 14698127515) (lf 14698127515)) (node (lf 1663171) (lf 7822257252446690033710) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 129757338239024) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 7231970434992514236436) (lf 3285391) (lf 3285391))) (node (node (lf 1843361) (lf 1116992771199516696) (lf 1843361) (lf 1843361)) (node (lf 131405666967695) (lf 116560715481146) (lf 131405666967695) (lf 131405666967695)) (node (lf 7181262891) (lf 990902975072010314) (lf 7181262891) (lf 7181262891)) (node (lf 3293509) (lf 6936804527508742930474) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597587) (lf 3277139) (lf 1044936275599491120) (lf 1597587)) (node (lf 819750800968704134) (lf 1008922871206674456) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12396716473473078771728) (lf 136353267253326) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 131957302051044) (lf 1044957723190165586) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1155085) (lf 360483) (lf 8560172059089269456956) (lf 1155085)) (node (lf 62125695688745) (lf 783718697226567720) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761367) (lf 1004393985495842824) (lf 1761367) (lf 1761367)) (node (lf 136905641320661) (lf 7453367386077380771848) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14161436819) (lf 783705503489703952) (lf 14161436819) (lf 14161436819)) (node (lf 32439015923739) (lf 1116994970222805036) (lf 32439015923739) (lf 32439015923739)) (node (lf 105181121531399715726983196) (lf 1004413777510744084) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 114852675792889672658419772) (lf 7674755338759085572108) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506572230797) (lf 963856087935844376) (lf 121506572230797) (lf 121506572230797)) (node (lf 1035945575395639430) (lf 8265123225404600696878) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676933) (lf 1098979471933562936) (lf 15906676933) (lf 15906676933)) (node (lf 3375389) (lf 9002947938064399990804) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1220741) (lf 3490145) (lf 990902974870536240) (lf 1220741)) (node (lf 11342766217) (lf 1135039055815114776) (lf 11342766217) (lf 11342766217)) (node (lf 102158438020456222074355730) (lf 131956428636256) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040714415) (lf 1099008066416705644) (lf 16040714415) (lf 16040714415))) (node (node (lf 85771571798148) (lf 756683904919994384) (lf 8707773037675025088580) (lf 85771571798148)) (node (lf 133603213598867) (lf 954855485616848936) (lf 133603213598867) (lf 133603213598867)) (node (lf 5839167513) (lf 1004423672310235144) (lf 5839167513) (lf 5839167513)) (node (lf 7986667575) (lf 7453151215494289850380) (lf 7986667575) (lf 7986667575))) (node (node (lf 954848892909928580) (lf 1080943082922737680) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 33539064504365) (lf 1080980466318344236) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135030266232471708) (lf 1004411579695415334) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1139548161054703804) (lf 8560036929110215540756) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 778273) (lf 3490021400) (lf 778273) (lf 778273)) (node (lf 5436432397) (lf 14630469684) (lf 5436432397) (lf 5436432397)) (node (lf 16577781959) (lf 945863680263340100) (lf 16577781959) (lf 16577781959)) (node (lf 3195179) (lf 7231925408891845099558) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13356032135) (lf 3506545) (lf 8707709977384637136946) (lf 13356032135)) (node (lf 102266259726474) (lf 8264925057125391384604) (lf 102266259726474) (lf 102266259726474)) (node (lf 5704933397) (lf 9298239990318203011150) (lf 5704933397) (lf 5704933397)) (node (lf 132507124990184) (lf 8559955857719852957704) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 26939175854093) (lf 702640709660016656) (lf 8707800062571324244042) (lf 26939175854093)) (node (lf 11363716799950966136852) (lf 9150539916047970631720) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 51133398212635) (lf 846753702135431180) (lf 51133398212635) (lf 51133398212635)) (node (lf 8658034793) (lf 8560054939110678544396) (lf 8658034793) (lf 8658034793))) (node (node (lf 1677893641) (lf 119856431841296) (lf 1677893641) (lf 1677893641)) (node (lf 12685090977) (lf 1135043453861691436) (lf 12685090977) (lf 12685090977)) (node (lf 123709958095008) (lf 1098971775352168490) (lf 123709958095008) (lf 123709958095008)) (node (lf 137455464202462) (lf 7231925398996240449556) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 999887088542466190) (lf 1080959575597105176) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 7315628045) (lf 116560447045686) (lf 7315628045) (lf 7315628045)) (node (lf 132506789388457) (lf 990900776048754758) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522871) (lf 9003056034351061729318) (lf 3522871) (lf 3522871)))) (node (node (node (lf 92368171745412) (lf 3359103) (lf 8707709980683172020280) (lf 92368171745412)) (node (lf 26941189316623) (lf 8855364982673246896156) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327135043605) (lf 9150666042126304673878) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315731) (lf 936823494652854280) (lf 16846315731) (lf 16846315731))) (node (node (lf 936828446616682632) (lf 7822176171160722800656) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772813353) (lf 100059182432300) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810525) (lf 1062926485121654796) (lf 1810525) (lf 1810525)) (node (lf 8255332443) (lf 7674674273965792755724) (lf 8255332443) (lf 8255332443))) (node (node (lf 14698111115) (lf 8265105194513416765456) (lf 14698111115) (lf 14698111115)) (node (lf 125358554259650) (lf 113261375242286) (lf 125358554259650) (lf 125358554259650)) (node (lf 1990887) (lf 1004410480989077554) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 7748479269057321205780) (lf 3178761) (lf 3178761))) (node (node (lf 15369314437) (lf 1135009369000722456) (lf 15369314437) (lf 15369314437)) (node (lf 131405532684431) (lf 136351925076026) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906726059) (lf 1062960569982378058) (lf 15906726059) (lf 15906726059)) (node (lf 3260743) (lf 7453331375972059414570) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155655) (lf 3244363) (lf 8707773023381373927466) (lf 155655)) (node (lf 1368103) (lf 15033171992) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 9298122885732774887482) (lf 1712209) (lf 1712209)) (node (lf 15772246187) (lf 1004418179583852624) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033271307) (lf 878294295977984016) (lf 8707746009480191049784) (lf 5033271307)) (node (lf 131403384971407) (lf 9150539909450900865052) (lf 131403384971407) (lf 131403384971407)) (node (lf 117112149942421) (lf 9298240000213807661152) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727597867093) (lf 6936777487219280986120) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422724115) (lf 9297915697060171284496) (lf 3422724115) (lf 3422724115)) (node (lf 66524279119913) (lf 131948911951916) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389369947) (lf 1004393986301149204) (lf 8389369947) (lf 8389369947)) (node (lf 16980598971) (lf 7453331359479384997900) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537050976269) (lf 8855446040869469945872) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630279) (lf 131953073193006) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 1044957721042681906) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 7453367392674450538516) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630585349) (lf 3342681) (lf 990895278289027120) (lf 4630585349)) (node (lf 1384489) (lf 1008923970718318616) (lf 1384489) (lf 1384489)) (node (lf 131956429430990) (lf 131955623329876) (lf 131956429430990) (lf 131956429430990)) (node (lf 7584211023) (lf 1044956066809110620) (lf 7584211023) (lf 7584211023))) (node (node (lf 3020038157) (lf 13087653934) (lf 8707773033276978577468) (lf 3020038157)) (node (lf 62125695639569) (lf 981877083783659560) (lf 62125695639569) (lf 62125695639569)) (node (lf 135804116164807) (lf 1004403881100640264) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461525) (lf 8560226073697495678984) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46731190542357) (lf 7822203192758487072784) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916399648939) (lf 15033172012) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733455517) (lf 1004423673115541524) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067245805) (lf 8117504218126684389388) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121506572181645) (lf 1134992876326060056) (lf 121506572181645) (lf 121506572181645)) (node (lf 99740291233317385788735498) (lf 9298167915131978907694) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1892455) (lf 936852082962071612) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 9003001981259928535060) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 990906273405468720) (lf 4764803079)) (node (lf 12416524425) (lf 8264898035527627112476) (lf 12416524425) (lf 12416524425)) (node (lf 120410953375891) (lf 138555109113976) (lf 120410953375891) (lf 120410953375891)) (node (lf 62129722695729) (lf 6789032397843495747592) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5301723143) (lf 837748699420622864) (lf 9002947964452679057476) (lf 5301723143)) (node (lf 1089973376620322962) (lf 9150422822457658785832) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 6510256153) (lf 1099000913752653832) (lf 6510256153) (lf 6510256153)) (node (lf 16577880279) (lf 6272640659568023879692) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691192343) (lf 8855256889685120040976) (lf 3691192343) (lf 3691192343)) (node (lf 33538661785629) (lf 1117010363385823276) (lf 33538661785629) (lf 33538661785629)) (node (lf 778319) (lf 1004423674323501094) (lf 778319) (lf 778319)) (node (lf 1056863) (lf 6936741465019331723284) (lf 1056863) (lf 1056863))) (node (node (lf 86441664369572614215221262) (lf 117653515894808) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 6241738765) (lf 1080977167783411764) (lf 6241738765) (lf 6241738765)) (node (lf 66527500754985) (lf 1044957722250641476) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211569) (lf 7231970444888118886438) (lf 3211569) (lf 3211569)))) (node (node (node (lf 22541666230281) (lf 3424633) (lf 8117450195821876772914) (lf 22541666230281)) (node (lf 26941055131661) (lf 8855256896282189807644) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734814781461) (lf 8855446078252865290324) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679251) (lf 7231871349203642138632) (lf 7852679251) (lf 7852679251))) (node (node (lf 82209907356971112272592904) (lf 7600761199080276983824) (lf 9003056057440805912656) (lf 82209907356971112272592904)) (node (lf 101717107957927) (lf 9150666016837537234984) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139091) (lf 1004411577950584844) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775456441) (lf 936825693676109836) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1946378259) (lf 7822347307946563190800) (lf 1946378259) (lf 1946378259)) (node (lf 1507488) (lf 1008901980485484590) (lf 1507488) (lf 1507488)) (node (lf 827459) (lf 122608700391472) (lf 827459) (lf 827459)) (node (lf 8658034785) (lf 7453313349478921994260) (lf 8658034785) (lf 8658034785))) (node (node (lf 6509830169) (lf 119852807651352) (lf 6509830169) (lf 6509830169)) (node (lf 100949364644900102929465358) (lf 8855392018564662329398) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080992019110461608) (lf 1062972120894373958) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506491) (lf 1044928579018031146) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3408207) (lf 882803388063301680) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 954876376337989656) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192783) (lf 9150666026733141884986) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194605) (lf 1044957723055947856) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476770955) (lf 1116971880478695440) (lf 8707800052675719594040) (lf 11476770955)) (node (lf 130853629149326) (lf 8265123215508996046876) (lf 130853629149326) (lf 130853629149326)) (node (lf 134705007206549) (lf 122606687084582) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329169461) (lf 9002812823478508863496) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10403094675) (lf 9664036880) (lf 10403094675) (lf 10403094675)) (node (lf 12416639145) (lf 1008906378532012076) (lf 12416639145) (lf 12416639145)) (node (lf 8389402717) (lf 828743701672427540) (lf 8389402717) (lf 8389402717)) (node (lf 16846250171) (lf 7453367388276404027404) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127537679366701088780) (lf 9298239956233342550032) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12027736546106338197510) (lf 9150512897748741242926) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315693637) (lf 882806688410271800) (lf 7315693637) (lf 7315693637)) (node (lf 3408145) (lf 8560172037099036901396) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9463472261) (lf 3178845) (lf 990899676335603760) (lf 9463472261)) (node (lf 31338833174537) (lf 1080983764853276696) (lf 31338833174537) (lf 31338833174537)) (node (lf 1080987069898670224) (lf 123159664394326) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175194343) (lf 1098999263142862940) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321394720907) (lf 16644595832) (lf 8707908141265799938108) (lf 86321394720907)) (node (lf 11216124826914660876304) (lf 1134999473395957800) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1108007568553951430) (lf 1004411577682149384) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1117027414004498644) (lf 9003074032256896827400) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 83418980840616371656237074) (lf 9297942718657935556624) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 138001394393259) (lf 963883575726948396) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218653) (lf 1062972117538930708) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180221) (lf 8707854071681992327180) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8117288054694580748428) (lf 837761893560287256) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 981897982089117834) (lf 12214255668) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 6912794663) (lf 1062952873400983612) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 6936741474914936373286) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 1062964968028782640) (lf 10134560903)) (node (lf 1044936279962468488) (lf 10469343260) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8929188018558074372242) (lf 9298113889528636407886) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 111225898279995991999184976) (lf 8559919828922833928200) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11745239183) (lf 963849490866044944) (lf 8707854102468317904964) (lf 11745239183)) (node (lf 64324987412501) (lf 131952670539816) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549291054145634328) (lf 765688908842614796) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16577650871) (lf 8707610877302113878028) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642899) (lf 7822257235954015617040) (lf 14429642899) (lf 14429642899)) (node (lf 12685107357) (lf 1117012562409111596) (lf 12685107357) (lf 12685107357)) (node (lf 1827023) (lf 1004400584847409194) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 846758097833033748) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826977) (lf 138546786959384) (lf 1826977) (lf 1826977)) (node (lf 5436383245) (lf 1008923970718318644) (lf 5436383245) (lf 5436383245)) (node (lf 13282196222757368004648) (lf 1099000917779185732) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375413) (lf 8560172046994641551398) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740061028098951421958) (lf 3375485) (lf 8707773027779420438578) (lf 9740061028098951421958)) (node (lf 59926403964941) (lf 119857237147676) (lf 59926403964941) (lf 59926403964941)) (node (lf 6241820693) (lf 9298239993616737894484) (lf 6241820693) (lf 6241820693)) (node (lf 7718199347) (lf 6936741458422261956616) (lf 7718199347) (lf 7718199347))) (node (node (lf 79724190736521) (lf 8855139796094808195088) (lf 9003074085033454960744) (lf 79724190736521)) (node (lf 135802102669479) (lf 837765192095219756) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855819) (lf 1004417075508805644) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905708437688) (lf 1098955282677366796) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10537361555) (lf 9298086833846011674640) (lf 10537361555) (lf 10537361555)) (node (lf 680003) (lf 8855256906177794457646) (lf 680003) (lf 680003)) (node (lf 942115) (lf 122610311200816) (lf 942115) (lf 942115)) (node (lf 3195139) (lf 8560117993903508357140) (lf 3195139) (lf 3195139))) (node (node (lf 15100813469) (lf 12214255640) (lf 15100813469) (lf 15100813469)) (node (lf 114912858300559) (lf 9150593966940080570422) (lf 114912858300559) (lf 114912858300559)) (node (lf 1925227) (lf 1004417079669555274) (lf 1925227) (lf 1925227)) (node (lf 3195205) (lf 8117369126630537445418) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3162451) (lf 1098976173398310960) (lf 1204359)) (node (lf 100616656707719) (lf 1080977167783411736) (lf 100616656707719) (lf 100616656707719)) (node (lf 6510223377) (lf 119860592590926) (lf 6510223377) (lf 6510223377)) (node (lf 139104396091621) (lf 990907373118521426) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476885643) (lf 131954482479128) (lf 9003074058645175894072) (lf 11476885643)) (node (lf 26941189365777) (lf 9150593952646429409308) (lf 26941189365777) (lf 26941189365777)) (node (lf 1098995421161226388) (lf 666607518017028104) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 112434676543674628493180980) (lf 8560136001704948105224) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14161207443) (lf 1080943082922672144) (lf 14161207443) (lf 14161207443)) (node (lf 136351858475176) (lf 954865381221548076) (lf 136351858475176) (lf 136351858475176)) (node (lf 6241820701) (lf 891794096455729172) (lf 6241820701) (lf 6241820701)) (node (lf 68727329366109) (lf 8707745985290935238668) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736230924) (lf 783712100156669976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1035945575865442498) (lf 9298113871936450363438) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638241477) (lf 990893079467360312) (lf 15638241477) (lf 15638241477)) (node (lf 3293461) (lf 8707773011286746021908) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 936857579513495600) (lf 10000375941)) (node (lf 57727649128457) (lf 1117015860944044056) (lf 57727649128457) (lf 57727649128457)) (node (lf 102157552558725185994768402) (lf 131956025983066) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040943791) (lf 1099005860212703327) (lf 16040943791) (lf 16040943791))) (node (node (lf 79174300680324) (lf 1080987068958376032) (lf 7674755369545411149892) (lf 79174300680324)) (node (lf 92487031301390908245950482) (lf 8855220874082240544808) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798001593970114710) (lf 945830694914506760) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 6789068428839538032652) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670547) (lf 954842291477315600) (lf 117108525670547) (lf 117108525670547)) (node (lf 1126003273486385306) (lf 1117005965339246636) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 9298167940976811344028) (lf 1004403883113906214) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139104664395965) (lf 747678905225494548) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8117414157133615890572) (lf 1008898681950502936) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5436432453) (lf 13825065012) (lf 5436432453) (lf 5436432453)) (node (lf 15638257831) (lf 1004413780731969604) (lf 15638257831) (lf 15638257831)) (node (lf 3309863) (lf 891803990382477350) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 1099005860212703280) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 1116978477548273692) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6241820755) (lf 8855446074954330406990) (lf 6241820755) (lf 6241820755)) (node (lf 132507192074449) (lf 666607514862911496) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13892968591) (lf 1116971880478343184) (lf 9003074065242245660740) (lf 13892968591)) (node (lf 11363464596172608782356) (lf 7896161319033439420456) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1794139) (lf 1004400582834143244) (lf 1794139) (lf 1794139)) (node (lf 8121131113) (lf 6789167508031340363788) (lf 8121131113) (lf 8121131113))) (node (node (lf 963870385950048390) (lf 113259361976336) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516155) (lf 1135030259721961516) (lf 516155) (lf 516155)) (node (lf 106390194929471084095471648) (lf 936842187357421610) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023663) (lf 1044916484390125588) (lf 2023663) (lf 2023663))) (node (node (lf 1237135) (lf 11677319192) (lf 1237135) (lf 1237135)) (node (lf 7315628101) (lf 1135039055815114804) (lf 7315628101) (lf 7315628101)) (node (lf 132506789404841) (lf 1004417079401119814) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408183) (lf 8707800042780114944038) (lf 3408183) (lf 3408183)))) (node (node (node (lf 756683911430455428) (lf 3473789) (lf 8707908135768241799218) (lf 756683911430455428)) (node (lf 59927477723149) (lf 138548935098396) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327672045637) (lf 8855446079352376918102) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662515) (lf 846751500763267080) (lf 16443662515) (lf 16443662515))) (node (node (lf 114909770817677) (lf 6420223621556246741008) (lf 114909770817677) (lf 114909770817677)) (node (lf 1107986675685179542) (lf 1080959575597105196) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9224371956933029675162) (lf 1004423672578670604) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615723) (lf 6936804511016068513804) (lf 8389615723) (lf 8389615723))) (node (node (lf 12550627475) (lf 8855391997673941401616) (lf 12550627475) (lf 12550627475)) (node (lf 1728707) (lf 8264979110216524578862) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 134148203995184) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 7305757411287486660628) (lf 3293443) (lf 3293443))) (node (node (lf 319523) (lf 12482723864) (lf 319523) (lf 319523)) (node (lf 131405532717255) (lf 117660227125306) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040960235) (lf 1004423676739420234) (lf 16040960235) (lf 16040960235)) (node (lf 3342661) (lf 8707691958588081111082) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 873778601320824964) (lf 3342675) (lf 1062950674377408560) (lf 873778601320824964)) (node (lf 1035927981531660455) (lf 1080980466318344216) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 132506252353743) (lf 138552290541646) (lf 132506252353743) (lf 132506252353743)) (node (lf 138554573168874) (lf 1062964968028889170) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 15944059559947) (lf 1597484) (lf 8707746011679214305340) (lf 15944059559947)) (node (lf 62125695688721) (lf 92362466754600) (lf 62125695688721) (lf 62125695688721)) (node (lf 5839151175) (lf 1004396184519131144) (lf 5839151175) (lf 5839151175)) (node (lf 139104664576213) (lf 8560172030501967134728) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7748434236364146507923) (lf 6715398548333900709904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94902964506261946789871642) (lf 13825065004) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 123709890978005) (lf 936830092729516052) (lf 123709890978005) (lf 123709890978005)) (node (lf 114852675792889672658288700) (lf 8117477196528920117260) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88521223348365) (lf 981870486713761816) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466157489704943750) (lf 9150566940944269787182) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941733) (lf 1099000916973879352) (lf 1941733) (lf 1941733)) (node (lf 3391773) (lf 8117513229723985657876) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 1044946171204288560) (lf 13221666949)) (node (lf 15637749927) (lf 756690502258327580) (lf 15637749927) (lf 15637749927)) (node (lf 120410953392339) (lf 136354475212896) (lf 120410953392339) (lf 120410953392339)) (node (lf 8855513644349823500462) (lf 5460866824533992112136) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1171471) (lf 79167790186512) (lf 9002920942854914785348) (lf 1171471)) (node (lf 102266796662930) (lf 1080956277062271016) (lf 102266796662930) (lf 102266796662930)) (node (lf 8120967255) (lf 1044909887320743944) (lf 8120967255) (lf 8120967255)) (node (lf 16712130803) (lf 7674512144379207122956) (lf 16712130803) (lf 16712130803))) (node (node (lf 116558702747794) (lf 1134986279256490000) (lf 116558702747794) (lf 116558702747794)) (node (lf 33539064504349) (lf 1117009263874179116) (lf 33539064504349) (lf 33539064504349)) (node (lf 1826911) (lf 1004413778718703654) (lf 1826911) (lf 1826911)) (node (lf 1139548161054572732) (lf 8707610881700160389140) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 221207) (lf 100059182366744) (lf 221207) (lf 221207)) (node (lf 6241738821) (lf 15033172020) (lf 6241738821) (lf 6241738821)) (node (lf 16577781927) (lf 1004418178778546244) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 8560090982201348735014) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7305658333200028598407) (lf 3178869) (lf 7305793456577180106802) (lf 7305658333200028598407)) (node (lf 128655344124075) (lf 8855220867485170778140) (lf 128655344124075) (lf 128655344124075)) (node (lf 51132995625029) (lf 8043744303011894837332) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507124990160) (lf 8707529810309797806088) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 26939175854089) (lf 6420169578360718196752) (lf 8707854105766852788298) (lf 26939175854089)) (node (lf 1499191) (lf 8265105207707556298792) (lf 1499191) (lf 1499191)) (node (lf 104575551798932480008470554) (lf 1004406080392364044) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8121032761) (lf 8707628891700623392780) (lf 8121032761) (lf 8121032761))) (node (node (lf 3825410069) (lf 123154966773776) (lf 3825410069) (lf 3825410069)) (node (lf 12617973920) (lf 819750793317351470) (lf 12617973920) (lf 12617973920)) (node (lf 1013431976714698912) (lf 1099000916034355242) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 8658067577) (lf 8707664924895688933396) (lf 8658067577) (lf 8658067577))) (node (node (lf 2214830105) (lf 1116988373152940056) (lf 2214830105) (lf 2214830105)) (node (lf 1695823) (lf 123157516910646) (lf 1695823) (lf 1695823)) (node (lf 136904835899561) (lf 1004423676470984774) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326265) (lf 9003074048749571244070) (lf 3326265) (lf 3326265)))) (node (node (node (lf 92368641532038) (lf 3383707) (lf 7453367412465659838520) (lf 92368641532038)) (node (lf 91277957943850287122169870) (lf 7896161312436369653788) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510330785989) (lf 9150593986731289870426) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846315699) (lf 990866690986606600) (lf 16846315699) (lf 16846315699))) (node (node (lf 936836693155233932) (lf 7895963147455695224848) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 31339772813337) (lf 102258474123308) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321755) (lf 1062926485121916940) (lf 6510321755) (lf 6510321755)) (node (lf 8255135803) (lf 8560117989505461846028) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698373275) (lf 9150548910053085855760) (lf 14698373275) (lf 14698373275)) (node (lf 116561454579844) (lf 116559910174766) (lf 116561454579844) (lf 116561454579844)) (node (lf 1990891) (lf 1004411580500721714) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 8117414150532183326740) (lf 3211529) (lf 3211529))) (node (node (lf 1376388) (lf 13825064984) (lf 1376388) (lf 1376388)) (node (lf 8781650092566125297862) (lf 8265069188806141919290) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943819) (lf 1062972121162809418) (lf 16040943819) (lf 16040943819)) (node (lf 3293511) (lf 7674692304856976687146) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p30270 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13da27ac54b09e913e62a584f88ab715242ad455f8a92157a91ec373247949662cf91aaa42b0ddc90a52578b4646da8e5c1ed239545462a69150a23f00ec88f511d807e447292ac5950d55494e080805504411e6e434879aa4a3087411185bb051d050e08981428f571eac0e3524f805a0dea926d1d306f5492e2ca85e50afa1aaa3ecc8690fb14926319865ca467087410f800d2465491e34a837b0fea218a922c10724491e5e3cb8862a48716741c252418c2a185c2c1417d82fa450a91fc75d0512077291ec05d0b820e7a91dc0d501a6007a1bdc36906f548e6295855ca46f116c23a84711f1548d60679144a46715cc10150c988d243223d3c7eb0f4d48c626284bb15bd0e0e01a8382a45f16dc2f4522d8992131425d8a26a45718bc316858290cf21a44334f2587820f6c79251d18b4a4742914cf9308ba4332875cfa721a2119c87552278ea21cea912c369005a04c48e9837aa44734cc71284671b9d488656e8a2100ce25e290fc3750c0e160a90ec03300a201da90dc5f3010a15c412a88490f871fa43e152198226114290bc051044548562a5854d0895484e2df85bb0eb90ade0fd82b6889f0ddc089844ea4231c1c19a520f86ee113a906c5a9008e173c905c06d2413213c3c1c8330f05481e2db821ea40b181c04d8262a4071d7c344871ea40307b41af4ee18b46081276ccee11dbe3b641348f0c9dbf43c41328ede9dc33b4c770826d1dd944061389100a3ff162c2e751fd851a47ee31d86370b0547e624f84d2a3ef130c2608c3ea3e305840ae8eb6a3df47bc8f88f1307823cba8f8d1ef23e20efc78b51f58b160dea8f9c23b05ea08928f8c3c523df3c8c78f83d71e1d47b61e983cf077a42e28f5cf4d02ba39d2736ce6d02ba3d128f4c03d0275479e3a886f0a3cb08dc1158ecca3c739a4741822d1d5547867da82332061477e3398677067147761e383c3219d476e0fc808904ad1fd641987f4a3b3168c355479790661e5a8ebc03903fd475601c8204a3a71fdc3ccc7e90f3147460208202a2131704884436383ea0d8a8e7c1f506c94736314835b053e030413f51cb86a60d928e4c6290c1a19428e3c5410ed2106c2ab51c583e20d923cac7cd0f29470e8d1875ca3830dcc2a7854d073d02f60f980bca37f1b9c3ae51bd82ba11d409842938526025406b83b0a377022412a47cd90d61f32081c60f0c162d5a07ec103039a03f28dcc15d1ea146de01e82028ac315240fa8560a36b047422942e386b20b8a8d9c77f0fdd46c62cc8202a35f0b9c88451ad8b3246ae01c8202a35302441d7417182ea05c41d7416f8a9a187c00f816f03b91f1643f87c4a34f15042ab818f234b20dc3cfc8730f3d468e38187010b0546860f880bd819e040205cc0b9001e02f28cfc091076146661888366a1bb43748629199216d437686e83c307823ca286ed0dd07b63c728cec603075a1c242c1519b8b2a1ba42f2519987920f0478844018a9e035c200519781220eca8cac709088613da8c9d193218a0f64794519387ae0f7478850e59e4e43941ed90c0a323164c2fd861c907b20fc41e518f83e204028c6c6ff02da0c8a387c70f231718b43ae51898a9214b42ae51878a961c443ae4381807e0e028c2c1f506cd460e340811d05854606067917f83e203ea0dbc6710b061b0435741b5836a07240db517d859e11f40838132a2f716bc02583908eff21b43bf407b81ea01ea8bcc6330cbd45de01b813aa2eb03d405a5173806e069409d51718e0e1d728b7c1ab017545b606d80b6a2d71db43f651698e7205428b3c5790ae60e6a8b2c71708f61a5a8b1c1a90a75458619681dca2bf03d405b485390ca214a8aec0f30165456e38c8696a2b31b3c0aa82f4a2af00540078078a2ab006c0078380a2a7194c3ae51518d9e0554259514f838e20ac43987aaa29b1b8c3ae514b80760e028a4c6310cbd451e0e681cb05221d5c17b51458c660a428a1c70509ed05162cc8200827f0514008813e8103023c059407f8102003403f51418a92158289cc375227144fe2db824305da44f602c8222a27744cc09d51398c0e026c1d85137a0fa08ec7e651358e1e0cca899c10f021a0772898c23b03fd449e2cf82048f63449c3d844018c7a1002897c63d052144b62a7863d080944ae30f81dca1ab153c20047b98b32168c86a477b8ef61ee2401c7b70fff20cc3ff47f990d6200a3b6c76d0ff144a63fc912790d6212a88ec37122391eee43587ba903b1fec40247df8ef61f7a3bac775103921362e787718ee22132892c5cf0ad61a423fdc7710ff5448e36b8eee8f6721b43d951218b3216942cf90d2a23b168488e511f86e2165c1c0511d89220e0a88dc371070144663d9886d0f79445e43587b08f7f21943df51158b56173a889c5990b4a3c52888c0ed221f20ec3c9c85b0f25188e0f580b1035d187e0a78153003d054631185750c3d05360a8814d003d4436382817509ed442e32f85930cc1442602e8222a20f0d3c882c1ed06c9440e3f0887f10dd1ace08882c280e701cc03a801e8d5b1acc2bb86aca20309d41339002a1ff131c26284b9145543f632686492129422e08890878cee0b0a0d9c1cb03a206ca83fd08721160f6c83f508787920f0c84350fba1ee43e661e841712c143de20a840b183143d602a805903b943ce01d8384a1e309dc139826d1da5) (ReplayFast.packedGroup 6 0x4be697c8a97952e4b5452b52f98e2a182c05292dd017205449778eeca5ef143c28d8a9699fb1c545e1898d15320784052851b25ee32148c282fb017205445ac861119fe33f477682a115ce0c3c51d8bf1024a051c0cb8ec30f421e7409f879b02c6037c3bc8f2f0a3e05ac64052f7931a2a6428d80a503c2105c95388370f3e065c0928a3aa5eb19fc27b4811902220ea35ec2b32319052e0a586bca5e7044415f52f182aa12d2977c2a7054a2ab290dd21b0e3d1af62a283570d7a0acc976c2e30e9f1f743a7528b818603045c7421b8ec64a2a109c2910426086c18b52eba4760a42974c0d705211006200920524c14b9e41a8556a5cb005c09d52e38d1e04ac7d352e18f22058a96fc1d321a94b761878366a5b71e9c0c952d9854a2d5296bc7a50fcd4b5630682a5083645963b191c7245220ec3a59164a5a71be44c152d1808a16ac3d652cf8f4e1c7a966c7711085498606b926082cf048c0b352cb8ee21fba1b8c03b06e14b260e98100a58f00d41bf52c58b7a0e72961c11102814b062ba857f0d5d4afe2d18200a57b07fc100800f0aea098295dc033224d4ae60e69140a55f16642f4416f816205ba407c82b101d473631480c1106a20ec3e2879310b2473495780eaa56f3ba477183bf1dc94ad61e19032a5671b1c3ae52b1874618ae31583e68cf719ec3ae52af84de1942956c03d04094aae95583d9078e40aa955d02f078640f2954c6710d5d4a9e28987630aad4a962fe825ea547148c2ae52298ed248a48e352a180760dfa94fc28b052218dc13147918f361e4294ec5210ab94a6e37f83a309c51eae0b587aaa533144c94c416782ce064294cc1e308360a9405191c710ae20ec0e0879301d54a5e27d84f9087e14f294ac037016921c630587610a3605ac37c83a30e4221c4271529390521e723d5c79f0f551e9e3d3887aa5230144110528f84c20ce2946c7630a1e1844945d2290aad4a262db8220a50f16741be52858b3e080293ec17509f1499e2e0839c90e31fa443c485783c649f2413c799104d09fe37d88710c52094c42b87c50fc2499c13f5283824e0642940c0cf051d14be2979268a4ff00cc101527da38e46940c9527b819e498a93cd02f079e3ba293bc091017549d61e68ee2a4e7064c938d1a50aad49be0f9855ca4db00cc8d8526b83e64502934c1ef0ab9499e0e08324a4cb155c41e885ca4c718cc14752618c7a0a3a92fc59706f949763c987a2a48f1dd43f9523990c22122914c7212437218441b47af8f861eba8fac03d236147ce03380a301d947760f68366a22307a420b80a72222155a8e4c04d009e07723d6c7770f5946f62c985e4a377106c88891c6a34f071c4234077802a01da8cec591248d464e318865aa31700cc0ff4e6b9c8a3a0c1378e6a9fcf3bac82a826f1fcd45f6069828aa2cb216432851258c660a32872c11d0d020b1276fc1f9243522168f9822091071624892488183c6469a149c375052521fe91b922890fb09c476f4873804a46f2438c761239121b62c6916490d7464c87248698a9248e2432c3c923b9216e01391f4907f1c0c8c548338bea46ea416c37523391fae016917c80f700bc03d427f86b609fa12bc1f904ad09560fc8254874f0db41d345578a82155a1c5c36b07150e461b5839085cb0d64172420f83ee083a106c1f70419082e0fb820a85c30d64170432186ae0c82140c35b05010ae60fd82b888730dbc21c438d86d60e321c7c36b071d0e4e1b58392886b0dbc21a443d86de10f221bc36f086d137e2a184de89c7150c27143e78a8e0f9a3eec7eb0fb9071e41f81c68f4b20fc3d24813907e204a3f4c83f1059002e3f4800a8f0b1fa43c2477790661dda418c83310611e2e419878a90b3216c42c481190b620423e9c8690fa521864398870905721cc41547e390e61f8a3e8c8730fa1211643f88448ef321fc3bc482990fe20a2406c87f10191f8643f87e08fab21fc3ea485590aa2182412c8551049201e43288068f9321943e4478990ca1e22411c86d1045205643688148f8f21b43e3484190d621023b5c86b0ed5205e43588168e9f22143a7484991021d3a423c8830e9d211643e874e8ae321142b84843908615c2420c8410ae11ebe42485708f5b211c2b841c78f5e071a3d4c7ad038d1de63d481c680171de400547778eee002a3b9c77300151dbe3b7800a8ed71dac0055243807e12341c2431f86ae0c7a191c35706450c961ab832489c3150c27043e98a8e0fa221dc36f08750dc61b8924282fb152c0be438386e20e0a8a1c54b2285487611e921ca1e70dc4879521986ee48628d7c5c1235d471e0f491c6a3b717d48ed417186ea05c28d4c375235146d634091b4a32f0dd48cb518983de46228b3c05322cd46361ab918ca33f0dd48cf517b86d645ea1c0c3710701452e1b8914aa32b152c8ca510d8a5244323dcc5a50f7144c601e9130880b153c202525b86ea43ca279c54b09e50dfe1b8837e870b0dc41c2437d86e20df21dac37507690ebe1ba83ae875b0dd41d643ff8a9e0ffa201c54f0805112e1bb844a88a70ddc229444d86ee11321cec373073912de2a684b6896b153425a44b38a9a12ca1cfc373073d0e6e1b9839a872f0dcc1cb439986e60e621d8c37507610ece1ba83b288a30ddc22844af8a9a12ba258c54d096115762a4855c89f7152c27d44f78a96)) (q (ReplayFast.packedGroup 6 0xae2118c6df0462173aa09c237270950469b9897ea81f16249ac540d80960832a05c5e70bd218c48df54098b6e4fa2976c6b925d9501e3f18322a80b13045df54038b6a0e6aa00c439000e0e429ffd37708694ff639c93f8a7f71b5c26653f98bfa18829fbc5fd0c394fd62fd83b0a7e71a4430585caa7e3181c1d953ef8a6605d429e53ed82ea13ea9f5d15105850e3e2d48047071d4fa61738222a7cf16ac37b53e58b52173a9f1c42107354f863d9876ea7bf0b9c16153dd8c16309a9edc09901360cda97dc6cf25f54f662ba857307d60e6c9ebc01507614f5600c80baa7a7139490c53d18e664f3e2cd86b08013002415c53cd8bf618829e5c29f04194d0e2cd9342a7930fac04884e5075d4f1e2ba857f0d514f168d9806ca7871dec3fb53c1802a02da9b2c02f26c94efe00893bd803202d29ddc011003202da9dcc7390c414ede02293aaa753164c9d4515b88d2199c8ad42ab84f60aaa9dac06b241217329d9c84b0b994ec62d485cca75f11f41bd53ad8b26196430e53ab804e0dec8d9806aa75319642f147af8bea1ebc8ed53a78472009c3fb87ef0f0a1dc4036830323fd4e962b991d4a74708949d0c00d04094e7e2bd8620a73b003410147a98fb21ea29cdc57b0c3104f60d4813ca733166c354857f0c314e5e2fd919ea72b166c39986a8a7271394225524588fa49129c8c6d917854e3e30c938d8afe1aaa9c5c6750226122490753898ee217329c3c4c300d94e1632385cca70716949be52cda59a173a9c0c5f310814dfe2bd83b0a6fb010488d537b820e0b3c9b7879710e54de62658c70a6df1624167936ea6ef1dd43fe5375898231fa9b9c4c3099625f24bfc97f11ae13044c4537182ba01b29b7c66926b14db636b8a0a911b223460c840d12bd4dae2e0805d04494da62fd9196a6cf165c1c0536580f24d8e00a80b4a6c30584036535f87d644e29aec5a907154d6e2729196a6b31b5c23a8694a1e7168424590f2a6af047434082c6a6ab17ec30c53538b2e4cd29a8c42302014d3e3cb8130a69b167c8ea534b807a3b829a4c01902814d1e2ca86aea68b1ccc35653438cea1ccc35853418dd64cfe36b8bc2a67b023c12e533b8b52011c1c853398b5247fa99bc66f021610e24f6c489022605024f3c9e913ce14044f65335806a446a999c67524314cc601985a304054cbe20f9140a65b0d5c37d8844889315f41cd8449096d4cae2f0865c8cf719fc33d5329814a07840c9532783e610942af53258d3e1a9c8fd532383e610948a053218bfa186298fc1d109f518ae064862aa63b1d5c32e483d907a1fa42ab81b909c5486e28086f90ec6078c953834b24354c6e0bf871109ed4c6606580cd003d4c5e0f89315862a0d9a989d107253d4c461a6834516354c3e3ec87e4a61b1f8c424421b8df6086a985c61f09694c2604780baa6073a4c0ae8f7082074c0c0818b52a60f132c25f84af140517b60f185eca60b0c0c0a386b905c94c0e0818611190d4c0698090950db643ba980c6d70dbe425a97fca0725fb47dc61752d3a5a6282a565d0b915954bee0aa84b6934f14044d352f98df2086a86fd0b91866132c50150b9897e1304505411ba3de219485c83db21bd045e08d811703b94bde37d928ca5eb183c3058b5c9527143c28884ff15254ba621f84aea5af131c61452d3898a2802968c50f0a22143454452a3801a005405d5229861e46128c6d18d131210244b6518d882e103462c516582e60772887c173066d33f63b4860d0df214043904413882632144c6841118b5104e67e841b0826316267ec989081e25b254bc5fd04c1223e2048c1c911b102420b895690af215c87b8c8490af10542048c5a907720ec4c48415131920ee20b8419190917b60b486ff0a060c9496b81928bd717ac2b985ec81d7030c0f08411254e443c0754167887e12ca06fc16906ae078406f818d01ba03843d4879b02c5037e3d0879d0f361de406f81628153059c0bc82be814302840548c428e97166c35546f7808a083a37ac63d25d1059e8c192f5058102a6054834f06c902a60b380a909fa143c283855d0c16106438a815120962d54605842d18fe029c13f81751dda2e949309205011e13e4346c60504c502a630584190e2a2f0c8b28151205241440d58eed014e2d5429686ad01522cfa0b3c60b17860a940b3850f0a2a2d548c48b3e82cf0a943b08167230a2c7497786fb061e1c84589886f05661f848c692a3169d059e1528b1d16aa1bec91440a98d1e4162050c715178633f43b0885711e2182c28d80a1131202e40a8891901563cbc46b812503be065c76187a5027e21e428f92d30e410286478851b0c16223444787610e2a078c20a8a97043620e441b883b0e921d2c37a86f70f361f643cf886110b2194432787250d1a4bdc17d92f91292235c0b38125028e065c0b182e50152028496852f985f60c3c46b8905024a08dc0c881bf02c54bde47880b902a22464055819705a63c0254bc1e3082a4a9a42bccfd0ec21c545e188570172054454b82a514ae182c05281e1139a0494761813f0a363cbc0cb87a50a3e21e45a792d98df21c8254bca9714ae182c0538eec952f182c0528eec90af4bdc54b92f725f21c5430580a510ae02e40a88eec90af07843b082a525b2471c9148857107220dc3a481bf0fb21e7c43081970e4a2c4c16982cf05c5) (ReplayFast.packedGroup 6 0x15242a5848b1b0e28ca5e8cbd127063452683ccc1091634cc33386d725992f461e18d1c8aa7154c5e84cc18a9a153c2d585a91a0e48f468c455594ea140c61f45539b3233041e380c71c06155436b85528aab1d6437545538a92153461f90b9186513762a6854f0b5616a469f923d1ba5136e2b685692801128e2a6854f0b5616a41f2cd3b247a36ca1f1c5490a9a14fc2a5854f183a30fc61c8c3307ca0f8c2aa855309ba136c25284a3234d377e028807c9b8f15342a78d4d247a37aa639c54d0a96508262ac54d0a96153c63983a318a936666fb941f079238b2695c54d0a9e16ac2d48d47247a377a67dc0fb085933069a58bd19a4e0f1c68e4bcd8b424df21c1c67706e3044416240c786e2031c9a58d2a818f2f346fd8e0f018e15242a681cf03aa152c0908bd1018e0e0c2c28cc0870737ec6f18dc71c1e33ec015838308aa0dc406385490a96120470e810906f61fb440b8437098230d2660c15f02ba3664a1a8cc097a306bc54584c1151d2f361c18371179a34ac2478e351c512f366fd80c70a9215342a58125179a13045e85435848e49fa6fdc38306e237ec71480c7091e34ac0ae8cc10b4650b26fdcdfb06e215342a584d91c3a19d4229943380223b826fdce0f19f637ec6f18dc7283a50caa16c03304094dd62a5854f235130c62a4854d185e103c6184e0f9bc6371c1c18371018e15242a5854f1c6a38a42478d2b02ba33048d48dfb076e4dd47074e359bc6371c1df94409bc70e0c1b880c7092234ac0ae8cc10b424cd2519d0f30a92073c0ea854b223a50b21c1c3711466371c1c1911d1a550e0e1b88a331b8e1684063815d070633026c3c7370a6528ce1b892151c3a116406385490a9a1c6e61084c118490dc61b88dc7286e28cc6fd8d871c690dc62a4854b0a9e1c6c7078de319f646a46fd83711c6a0f147149449289e33049bac0f508510dc62a7854b1bc633ec8d48dfb0b3a0dc499a8cc12872513c7144de3818e378c6fd83c9078e38d471492430b3a34ac99a815d1981378e2a5854f1ab250741d68e350aea0f7499a8e29289e330238dcde319f60ef41ea871a9bc7031c2a687590a96153c8d48dfb07760ee471a8e2906e211fca2786eb26ea387466083a32832378c24f943509963152a1cc0c726ea057426c8d2b28723872a27c0c7091a0574695471b8e3637ea9bac0c70a9215343ac854b0dd64de49ba8c72a6f315242a6854b09864de2a25c053238151263aa85490a9614cc29a81ab0e79510e2429214a83315342a79418a73f15cc9cf52438b3a490aa1cc4870899221600a8884876b152c2a7809b0c0e0ed250dc7370a6d269e33b82c48e37507471a40c78a961c6c2a480c70e2a14cc50d941d1bf6269c2458dc71b0f0f0c6c34e398a92152c71c83a3289538e62a4854f1c71286e71a8a332706371a063c5490a9e286c71a80c71c1e28cc6e38427287210a26acc54b0a9e0ebc1d6800f0aea0e12519d437078237ea063c75b0a92101c32d80c70812102c51a40c78a92153c50a8415142d031606280c70ed5286e2a5854f283a37ec6ac8a330746286a6acd41d1bf61c6c39989a79ab215243ac854f0dd6269c1d18e39942a12fc50c49a78a92152c5168d590eb21baca24471b8e3638a42a4854b289e510c4d34daba83e4d340d74d87a69a33ea6b9c5a323a9288e2fe826313cf003c102471b9c5238e44f38d2b0e361c5ca0f8e348e371c6c4f38d2b283e38d471485490a96513c4d381a519f635cc13a89ce8e3738a4a278e390a92152c6d5871b146613fc51c49e7839e38a42a4854b289e269c0ea8121035e38e423d89e7059e361c9a691d528a238d42d287170932288a4f3c5490a96279aa27d4451c521d540ed81cf03aa513c69594530e764a149a6824719f606bc6b980fb1982062407088baa8a7511c71487350b4638d48ea83dd19f551462a6854b2855513e3aa941f289b4d2c39d544b945a512625f8a30a88f073c1b2499f934213fc4cf47978f2e1a5a4d3c9a7288e28b42898a32a88f140c2858a38a887168ca215445839e0d9aa21d34b039e07548ea81aea88350dc6fd54358a9a152c2a48c710a9e50d4629543fa3a604b2a1ec4cf10461fbaa1cd4392877076c0e7859d266a452c07d54398eb61972a1bc54b0a9e46a4a0e8cfb28670f6c71a530d8dfe4c3435e4d598a9a271c2a7854d1422152c512943728660e8c67d8e351bf609bc89c8d58a867153c2a68a110a962894a0e9432a86f153c2a68a110a962894a1ad1a928670e8c6fd53398da615242a684cb25f9336e66d93390b364ab2a12c27b04194ce667d8d0508e21b5c99c46658a9a152c332866719e650860898452a673162ca149339109e1fd4a10837a99b733ec665802d0b1611cc1bd87ef0ee2336ca14933899b7332c016858b08e60dec3f787710fee1e143f691170dbe336c9428227284950c62618bce889b15342a5844ca85f04448f452158cea4852a16c1ad0a691136089844ca8570ddc8da5429844e4a12a13c2df056d50962cf8201048e08ec66a8c95199a16ac02293cb8b9a4f2c035542399ce48f46665421805a332ca0fc59f255950762a5854f283717ec1d6541980a60e6299cc58b0a9a153c99c8ce7247a445466654178e2205fc19b52b78ac60dea955d2ab256d499e02e9266934f267c4d389a0a82b12141c147958f2a))) (q (q (ReplayFast.packedGroup 6 0x16ac2d48457199611342d38d3d047a49fc25185771b8e0b4c16a82cf18c6339c66044a3847a4cc222bc5a90ac6169c2e284571862089c11b85c708264744012815d09460dec3fb878519a247046b44cd18826048401291d10a9a1d642a5800d0086005c10180690aee168c06d84530dd6125c9104c318b5216ac2d38d070b5616a46188cc119a2318c2e28413047605744d84cd1889a17141648412986316a42d587590b8a30c463186f102c21b7c5054c318b5216ac3ac85c519b605746188dc70dd64db2618ccdb0b5616a40ae85a70cee33446b9833b0242073c0ea8c31035a061c684899299a316ac2d485a719a2339e3ad81db1a7a368c17382c30582005c193828f0449336e2e28412998315342a78cda995f08ec8e84c739b8e485466a489985be0b9c6bf8107056d1376016837b0fda1f3408382b7260a4892120cd3d048201449f4444d8b5616a42268c731b8d113622b84dd0b5216ac2b1856b0b4e15342a5889919aa0ddc8da844d242a121433a8cc10946114c0168105002e0dec91291c10fda057469e8caf1afe1f3467348999132168426e85a90b56169c02082031a1308ec683ccd11a79339ea138b509133115c2b1856b09462264673848f19820424016922506f61fb43fb88170f3210e409984c3030615242a58bc30d4614e2673c8990866171424a8cdf8242104a44cc4a308ae171420985630ad61524084802d244a0dec3f68817087213045e444578b5216ac22a88991b8e485422b8cd508b2128a44cc5c508ea104a22bc4550b5216ac2e2921519aa117422b80ff1a5643cc61844dd8b8a104c2d585a918c61b7c3ac85c50de215342a5854f02be226426e8109020e33548da8cdb9afe48f469a44dd8b5216ac631815f0eb2171437886df0a9228dc2a68a2b0972152c51885630ad6153c91284a31c7213fc26e8d2b235228cc6188dc700524d3c9ac4cd58a9a153c6a1923d1bb533462a6854f072d332e2a6854f195e48f464e4c738d0a1d642e2934098c715342a78d91247a34da618c54d0a9e508a5a8c241242d279688b877c90af15fc2bb86208eab07e4132827b1065199604782608be31e1440045378a6e50c44f44537897e132c4f2444d8912113226dc59d2295104e20984db0a6e4d346974537882617c429b8d148be3136c2a9c5a523a914de209854f09b6152c8d483c11a39104e26d934d0826136c0d385490a9614d42098d33018e1d6c2a487590a9e123c37585530cb614dc7128e070dae215a29bc41309b614dc3ac848f0dd6031c3ad854d0a9e154c32d85f1274a0e5a2f8cdd71bce37ac32286d7188514de3ac8413091e1bac26d81a709fa127c29b45538eb615242a7865d084d14de07f875b0a9215342a5854f186629b460a8c2d185e1d9c0b58881080e196c61844db882603fc063875919961d5468085870a6e339c9a58d050cca154c37586d709b6191c66a4553a6963414063853719ce34cc679854d0eb21bac36b849f08b6318a29bc7551a02031c0e785371ba6341229bc54f0a9a48f466685f10b0e34cc679836f0cca116c2a9885f0a6e1a4636b86908a6f15242a587150e3214dc0d48cde8be316ac2c38d3319e60dbc22a848f1a0a1b5c33285531096217c9f945538b5607dc2c388410aa617c466883b519d522ce0f491ba89b716a46998cf306de153422a849f0b9622cc425876d102e136c420475599b6490c671455383f2161c9c044138eaa104c2a9944d0aa6104c07f8b51288a31cca23875b0eaa076c0ea81a523aa475c898829106aa15d42bb830f23d21acc00c928e98e733dc6808717269634125d0c2c306712d462a984130eb619740639445007a3b843ad81db22624ab40ff82910b0a15d42bb85a5044e091c6398b511c5a35bc7188d471b8632f470c8647008a11945ad8bab052e4eaa5a8c1db0eb60a442a4854b0a9e0eb46838b51174213fc0814ba19bfe13647104b5196a2320c14c8ba09a0f35ac1e28d748aa7104c07f854b0a9e332c6978d2723520f1468e441381fe507c9a68cca81ff154ca0e80ff1c3a154c0638413076a34242f981f90b0e35646b6847f1a460dbc683822723a135666ac8d6d87b634526a9c4812429104e1ee8d2681ff031c70e85870aa60ed42a5854f01fe104c6998d6d1c16354c2518dbf03f209bc2f9836f10863b7c3fd8279075e0eb400a857b238236cc24f839122f6011c69d8cab047a0882705c3db1c3935b61da83db1a661d540ea8dbf0cce19bc6e78d7d14360cdc1c14cfba59647fa248c7170d21104e07f83dd07b6370a07fc4911ab2123407f83dd1c6103fe6ac809d018e1b5c3ac84910dd61d54246873b0b4a031c3ad865d03b615240e7854f01fe4cd467d40ff83b615240e7854f01fe104c7058d6d0e2e191c6454e298d1631ba248c4911ab138762a98d2f0a96153c1d685752559383e00c813a9bf7109c6dd4d63891a2f462d2837c8aa72f442a98d631bfe00f410285a50786372a6f1c4271bdd358ea0f8bd08aa72f442a98d630792073c7018dd394360d926b1c75b0c121974063855317a234cc6e98d63079237cc6b5803d0c8e0dfc6db84651679358e6e98bd10aa615242a5827504ee358c0d485349ba7154c5e8848d07920f6c6db4d998b560114119820c943706a42a4854b091e286a6c3c5fd04c534ce241844c9a3319dc24793d09467) (ReplayFast.packedGroup 6 0x4a6a691c34d253133461378cd09a3b12049a14d0984664f9a683c1e3254d216e1b4885a906707e44194cf389124cca673c54b221901260248d4899b7004c9154cd5807649da668c0850be60952666c47306f5332e2c8837a998313941d9413d807a04f265ec6cf25e132be2d885b30eb932762938c9c85c71ae41714ca78b32093a408c08f01160a3a1f4c55710220fa264ec43f191d324600c801101ee068c05a4c8f82ea13da63ac05b073131560e881cb035d112600b814f08912a2e2dc839a950f1d5c2a68153096a29de02b81dc9423310461584c71419267e0f580cd03b926762d5820c9157092c93648998a9e03440ee48918da64bfa423c84707ae0f048524847a1360f1484c46fd8a82151463c466d934a04a4543466ba1fe28dc87f84bd18f10b6e15982da8c6b4d3433145558c6a160a281c75321a9137e0fa855c89b3023c13144a58ea61cea208caa500ce244a0c9c1e30325075670183b51abd03fe11d9284818b0314a2180ff03aa28cc70c41d581fe090420880c5089a171424f85a10a9a073c0ea8a33223a104c0d784a5266a32f40ae899c894b33dc01480a5094a4cd465e44a5808e05741c885f100d103fe1208411018a15242a681cf03aa152c27e80ff093e44740d784a50a22142463844a58a9215342a58a8b09fe2a3207fc4fd08220314a2185a1039e07542e28cf301fe04840d781890a92152c99a85551971104606285a1266a17140628241288643cc20984a5197205742d0841109b24dd46f980490eb238e465786f089b3104c2a4854d0a964cd426c8cb8894b1684a2190f30822104c01d838526ea127c99a85490a9a152c2528cb309b3057451284ff144d12962a4854d0a9613646388a250a1e4de463a86a318a9104620993750a9a152c2a78e191bee127c99a8cbd02ba28941d18a10874b33ec1bd40c58b8a0314209438795ae12fc56c40c58092128c44c8121009215242a680c5070e13f41d284950e350e962a586750a9a114c008815f02ba0f846534387818a0e1c6a9815d19790e1e06282410dfa22642c5802d06f61fbc3b887ed102e1db42a4854d02ba32e424f8109185e079c1c3844d0a7e1d64983815d0982172c65c8c8d071610e4313840f0ed219ac3368389908a4b9a062c2410b8a1bf444c858b005a0dec3fb87990fda01242a4854d0eb2152c2a78a03140228144ff8a0711220e242818411018a041408481071b0a42e433b93df0de103161c4836b025a03143b581e302d60e9429f84a5093e32448a784de88231524503854f13fe152c5028a010a9a280c016837b0fee1e143cc86851aa619d42298cbd020a42e40349225025a1a8c208921b1419140e090854d0a9613f42818495025a19d408284528dfb09042a4854d0a96336c44c86fd195605745018a01140a281c24f90b91b7e1a8c6a98a0d0a02370a37ec4a300910f8e33b86aa87c3168c11d8202809309042a4854d0eb217140248d3b082622641f18c9d02ba281c5008a03093e42e46a184850dd501262e284130b8a33042c58241191e0dac22685490a9a14fc2a7889906f61fb43fb87f30fde1db440b879910aa20943b8899f1a8e333453b8d43093e10e421b88ab182a30bc1c8866b0dfa03140248ccb025a47e436e816b03c6071c3bc8847106a0f842ab4a778a9a152c1bb91b51aa629da666c54d0a9604240838d43285634d2665c241089a15242a6854f0b8a4ce42e5864119963054617840f084e3502665c5490eb2127c8fb8d431aa61baa4cfc5490a9a152c4cf8c2d09fe30ba4cfc4fd0b8a3304120858b11320dec3f988550fee1e6409083790a9a152c24f8d4306ee46d44cf8d350936041c6b984fd024215240e781d5199a06bc0c48a71098204b2660c02d0825318e000837a933f15342a585c506ee46d490a8d35133e104a53bcd35133f4dbc6a6455582ba267a1f1c035113204842a4854d039e07543ac854b0b8a318c6a383e31a7e4dd466681af031229ac5368a7114de12fc280855514ee31ce35186ea98c709042a687590b8a318c3758c73185230cc23f849f1a85318e2d0848b07090f8e1208c8f024215340e781d51a8e0f8c6a685a118c6505466681af1a86062424f8a6c87c71d642e286850dae1bac1f14c63a6ea34fc2a6854b21e616846a394151a86127c6314c738dae3532631c4d9185922661f2845788ae11cc23a8dce88af11741f28455242a11cc6df43e58b4a11541be42418482162c1f2858526f909069c183e506d2226422a82411996216c3f988550b8a104c09084571b8e125c2e284130a9a152c1bb91b526de330222bc68507ca0da444c84550482332c42d87ef0ee21fdc3cc85c50826115c012844d0a9215342a5854f02ba280c4ff8a07140a489409690b9097e1a8c2e58a0d081e486a44cc5c518c622642094c638b8a104c1208ccb1863057450043e58a9a153c1f244578212041c22b8cd50d02330244cc45508ea11746394241a832090222bc54d0a960414084845319a9090669e82410ae608f493f42418eb21714a258d3d08ae33041208c630826128c6e386ed0d2b0b4c9c845c788d21a5222bd44b1a7a01440ec87590562115c17a823d0445115ea258d3d16a2336c2518dc7059e34f42518dc70b1234f433488990f9a217c9ac444d8b8a169c2d585a908ae332ca25844d08250906a258240889b)) (q (ReplayFast.packedGroup 6 0x7f411d8365220a07c41a280811e62038448d88dd0696242a1a2c1cd03923f6c3a9828b20160cdc13d834515de0d0457d4d5982f61e2c6ac82710b32475c7984d5982f61e2c3a9873d0b32379c6f58fdb0456462c755478b8b3242ba15cc611188905ee0bd8360856f0a1431f417b85720adc1a6827304ea15d43a985a50476091c0fe878b02f635641748d499e0e0f04782417b84e609d40bd8d75079a3c120bdc17b011e02dc05d8261019e07ac080478b84d209cc13a85751a920f343c58e1d07823c1c26c8ffc9a933fec26c8f04869b191c59442b98b460ae415b87530e7a089c17d85750b4a08ec12381fd1a92368c6ac82e91bae09c41a68ecf1e2e394415282991add375e701909e9b47169411387531b460d3432682a5053243147548d6f1fad368e0fe85a5044e15d484f91371d3242ac1e78df31e193526123823b0b4a089c17d85751a921e2c6d1827104ca0d3415282991bae13647678f171ade39426ebcfb1200a35bc7384da38b4a089c2ba8585213e44dc74c8e070b56400c13d8da31bad352612385a5044e0bec2ba864d069a427c89b8e991c0e0394801827b1add1e2e6a484d91ae90ae615c82b68eab19345944335811e02da15cc2270aea1d4c2d285a30476091c0fe873d0572361432683350eaa382c6ac82e90f163a8475283c31ca11e2e0fe85a50b4608ec12382b91b0a193419a87550ea6089c39e8e0b05d215d46ac85771602389486b8f17217a0b3416a802301c2021c8358f910d66044416f8d0923d21edc0c1878b0159389602285771c320b3416a8e2507863bcc76186b302220b7c68481410f6e11543fa885a9c4b089c2bb85851e4641bc7cb80e10d664eac189868f0d162d72710c1c903a603ea70cd0d721c60f0c79a42e98aee15d43a9875b02f6023c13080bb016e0a1c0b980f705d1382e2ba858521d23aa486280451be63ca407e80e11236242c34793aa9be7382c0bd47558ea61cf42bb83451be6387470c8e210eaa38941e190d7059a0b5483583711f21389679a82cd05aa3bcc1b88ec29c433abc16682d51d1a0dc472f4e1d8aea15cc1f692050c7e45f41d847558aee15d426c8dad1c321d5480682cd05aa3fc41b88f4a8eab09ec3aa91191b31386687182cd05aa41bc1b88f969be743a416682d520e60dc47cd43358ea61cf42bb85750eb63f5c7ef8fd11be635647ea83c3077e3b3c7ec817b011e098405d828702e6068c174c33522ca0ba408a82c282f70cdc887817b017537ce1a282cd05aa3f041b88f3e868b2c2457f8345220a293215cc7530b461cf40fe82470b4a089c17d8585213e44dc8598e99008a37cc855864d01ca2d6c15c93aa9be715d46f990031c0e356485383c31e1a382e0478261016e09e406d8d6e9c0f13649028e039e1a0f0c8534df384f6375c6b787b501b603843df8f0d106602dc04890a69b4735bc88b82a5276535be01380451b3227964f2806a9ab31d4c1f693db0761236e29480b8858f07ac0d642b78ea616942d1873d058e193415b86d5045a08dc1e688db04e62d6c6ac87191ada3f4a46dc5750ae60f341ea83bb1d2a3f1c7828da321311b567018aaa856f0b1c32687530b461cf415b86d5045a0d343a985a30e7a371c6f946d591b62aaa15bc64d1b8e168c2d28585213e42cc7c1802d08fa0adc1bd8fcd0fde16ac1169388858f1d4c2d1873d0b4a1b5432382c704e6379c5ad8d59045a1c646b68fd307b6475c76842c78daa191c3a985a30e7a0b1c13a82691c0608b411b8d6f1f9639947658faf0066023c8af4d6f9ade475c76c4e038c222ba2163c6470b4a15d4555822d046e0b1c7e38fcb07820f6c7e48dad1d950b1e6e385a31ada0b1c0ff8b0700663a6c72d82cf1d0d36b61f6919e9b474a4431e919e8dab1d4c2d1873d0daa368c46d82a30699236e1a6910511b5368e6e385a30b4a1614855909f21663e0c016847d06f61fb43f791170ee2368c15b8fcd0b56375c14c85cc856f169484f8dc71f0600b42c285a3216611f41bd87f310aa1fb43e68daf1b5a18941038d6d058e417433482cf020e0ada6f9cd591ada3f7c79f82d5160d1b563a985a30e7a1b546f382370b8a37cc8c591e29be71d4c2d1873d1bd7379c6b6890c9bcf2abc54f834b220a28fa36acda315411376029839a85731a3c58342b7a33a0ae415b86970daa1ae426e86fb0e9d376e3348107057135b62bb85750ea635bc6b6833705ce04641614da3846e368a1a6cddb06920d348828a649bb72f5c1a39105153536163a985a30e7a35646c28b5a9baf36644ce8e990096428c6e9c3f122cd35be2ba85731add236e152836503e2241c1a688da9b8f00f40ff4db383d603ea6d1d18b1d313616583834b220e29526acd1051ab135fe02287ed0fee1fbc88b87850ee24f2a6bacd7504e609c47944d759e1209d48554d6f850a088400a82609adb1d4c1998335050a025c1304d69850a097a486c365220a356415381f111ba24341a2891a9abf0a745944d5994aa4c445ad42c78aee15cc17393e9002e0b1a6a4cd4904e609948044d49a15609a47ff47af86da1eba109c0d50425351e15291cc9a8707848f94d4184de3b7a248c58d092134fe16a915a9a7b161ca0945018a024be213fc34304fd34ee28c92e29a6b11c4665466ba45a19aa699c58b249d34be26592d69a5703249584d2782da) (ReplayFast.packedGroup 6 0xd747e98df31f961e2e7568e5d0d120b3c3c58e8b1faf0d441624fcb8aee168c2cc91d703fe00440198fc91faa37cc47a829d121218f432485a51fae1a2c34489130f160d4443482c5085a3f2c1ed90c29faf16642d187b907b63cca7eac2a701c23ccc7e58689058a0d445574fd39f9215dc1ae8df31f7e0c446bac2c31aea3a2c75682cf1cb93efe97789189aeb15dc2b9822305863f2c07088f5045635d479e82cf1f7d3f2e7998ec1059e3bc27e4ca9f053a0a9c576918112153f1e5a984cb13953a4e2d585cc9c171a2c3448b3d1c6a2d6a588cb1113962c1c2bb82e91d0e0d147308e8f024a0acc52a834f16350d4e1a980b8855f0d340c0c5990b4605ec3ab8181055e1bb484a8e0b16b22c1c18489ca9c170abc70e85990b4643bc3ab86ed1c1642542bb8fc71e620d9c0e58fc905ee08f474982111d563bcc0708309117d3f267e482cb05a641dc3598fa89f932f0c4de830315f93f1e1b38f2983da02e2705d09503fe00f40198fa91d560b4c11a8a9e85d31d4c3448e0b16b50abe2cc82af048e3aac0fe823b044e168c87791210aea15cc174835d1be638e406d8fdb008a16147944fc184f62bc2794c0f11e1a3ea423e93aa9e1b1d6c0d2913a85d3166415782471d5608ec7ed804503fa089c2d190ef224215dc2c282e91e620384485831512321a2c9d542e9a1de0c3c7438fa9068a41dc16782e8868b0b04161834f27790ba60ae89bc81433c245e1863d01410abe2cc85a321de15cc6e381ff23ae3ea400680331e623aac0708f0711ea242c11582cf1fb64fa483b418183020abc2d185990eae1bb49808b58855f06042d1817b0ae60ba41238345055e3c1e0f88df39be63aa60eb80fa855f05ec0c083450ae6168c17481fd048e08ec1138b070aea0d7418a8b5913960abc74dc4071c7346843e5c10101a218fa157c0db055e1f2c3fa85a30b4a15d42b98e391d3618fc2108e6989962d4a71cd0e9218a3aa4345885a87eb482403543458ae6168c1748247122e38c45ac83f5068a038c0728e50868b15cc2d182e9122e091c11d8b070b4a3c1c78685a30b4a15d42b987530c7e09e41a286890d162d6c59e873b0a5610b21fac5730b460ba44e58e3116b2245c0fe8247160e0fd474380e51d5e397c344812516b60d4c52a4e358a561cea1face3116b2168c5838a3f094a38d43448b5a85d32c1c6e38aab03fe08b411b800d00663abc73482e91cbd06060bd818107ea38760f8836687eb16642d187570dda0fd471c8367039607b470e823d05ee4c0448c8bc314ae273458982ff014a3c0270ec5a50b4616641fa8e39230a1d5c376864d194e3a4c70e842d07da386436c907f1e013a4e48c8bc31e1227341088b1305fe3a4c0708f009c731d5c3768e39155a4614732caa9099626a270ed08f0db243a21fac367034202e20c0c17b0aea15cc0c0824706ba399470e918101fa03ec1fa863e9c3b0604187831506ba091c11d82fb0c9a168c2d285750ae6387431f8f091e1b1b5c87483ed1c313c2648c829f15f138762d185a504f218f41a2933f0dae028619d8919139a2c4c59b80a1028e151c1a9835114ae387458e4f079e5203847544ef395da0a7c48540a196ba028448c4e6582f60604187831506ba07f4123823b0c9619342bb85750ae61d4c04e8e651de613f40d58f070c7e0344080842101762c0400c808f011a0b0c19c8a4f164e270c58a812502d22202783d30915dd3bce0c083150c9a168c2528e351dbf2c04596868916553a6e2ba8e9795de3a5626c808f069e02ea746cb0316821a2459f4e65830207f432685a306763a1c51f84a51c6a3a34732891a9d1b19342d185a5094a38d47468b0916ba1a2c24d8b409d1b0284344868709362c0a743c1a5277a04ea732c90b0d12246271ac5a30b4a15d486b90e921da0efc6d690e29c171cec51fc1ab01710a2608b8452830316642b991d703fe0034019835d030208847038e0a830338c42d18dc723ae07fc006803306ba0044007864d0aee15d43a98757230238e454f8e350f161cec1a9835104c60b140c0929f03ae0be418b4181947e18f43a9875b0eae0a2492882ed247e26a40c081250a4210b47cd4e39854e172448c4e35953e2ab447a86891e6a03847574e318b461664712c7570dd5387609280de9c1715d42b9863f153a0a7c47a80d101f5381e11b91e2868b435c7ef8f351d5e08b40708d6e85d30b3c9f48e8c82f705ec1a282e906c1380e10882f685d3168c1744a51825229426f9c5750ae6388407d8899019e18fa6f5c7890f69379e070890e9b471ae43a74d8580a6500a57dcb290c162cb2486c4cb12290ba63a9873d0b4a166448681fd15f609d413982691e16427480082e9079a42a257dc7530e7a2bec6c2890d0c160c548e78d6d96ba273c2658b5695f724340fe8247047616648588e97062a0d940e681f115f62d6c583868916b12bee32490a90c16246c14f80e115f63c2c14582e98aea0ba426c490d8b32243413a827323ae3c2a6acc60b155d24362cc836503e235646f3890d1ada07fc0198d750e321e2c5ad4d759fba08ac7564d59a20a371c2cc8f811ab229544e58125160d35661b281f10c161e2e55782a712350d162d1836102f61e2c1a28d5895df033c14543458ea61cf42cc81fd068a09c41328f3120160d9488281f101010d162cc82471d56)))) (q (q (q (ReplayFast.packedGroup 6 0x240e8c5817a910b3c0c98086d704ea3bfa0bdc08300c605ec84283671c3a072c4818599194e1d5c2d186ed110a3fdc7488bb1042227747e08309211b2ea414b898c9d230a9414c8d69042224b448e8309118135a66b48e9111860c044624e9186060c244984d6992922f0c17f88d6910b15d42b98757050a22146b449038b32240a55fc905054a2b9a481ce1d156e18f48c285a3085a1d5c70e86ed12063a447454903a11a240c15089b915ce0c2455f49039206263418588d4a11b0a941518905117a0c2447c4885864e22141304ff7a11a3c041338ff69e073c0c13a9096a11b09d41348ed6a10b020c794c3671c3a3ca283bc8df1182049448e4bb1a0ee2f0c5d8830313d541de83b8309060227ca83bcbf105fe28ea7e2c2a5054623f2748d0fd211e191c8464e639f8a3a441168e629f8b08dc1158fc481073c1c04150738c221402837c51f09bd41765d58297131d402604880b6a007439417c4ab7956e0a9414c82a311ed3c1e123918a9d9b3b3414c8f069ffb3f745678295170d3f7614c82a315613f560bf83389fa701741104fcb947e49a405c4ef185460a9447d4e9581a63ff256dcadb054225da743c5ab1b321ec63d885cc9c6b1d4c71a4c6798ce28d42628a1e98cf132c2648c669c531a247144df39f5a02f613a8ec48107020c0bd80630aea15cc778835d1f9602f47438df30c7e00e48eb80f104763a541454fcb8ac210ac31e8f0c8143074c050828a9f9305fc0ba8354956f2adc481829512552ade14b82a1156d277646a829713b93f0649e829716d13c364b08297170d0ca619482c49de3020c0318f0d1de13e562658c429f1f34bc9694f498fa61e8279ec4cb17453c3618a8f07988630f42658a089de3475c7838e8b92c20a845674985930a183c0558e3987463c8a4c1c871130524e643889389c63132c5e1478b8c8e43120fec60f01563b0a041c17b00c638e40fe823b0aea15cc718835d1d1637cc3c58e8701051e2e14c878b1d9b2e144eb8ead89962e223c5c78b1d4f18f42134c69912231a2751cbbf09962782745c299054a3a2c74b89229d370acc1714e978c7a10ac2b04e8b854a2324152895f0996258a1b4c63d06d13a1e21080bc9c730a8c1528e389cbb04a43458fab0c8e3eb216ec1290d160b7271cd1d706ba37cc47d4e0b83e6109a701c7570de135d6007801500f9350689f81dc968f00349b149c7953a2c444e484bf138d2c4626584c316852a764e68b5509822d1a486c90d117d295e1538912939f4f0c69942e985d20a741538908937f21a409f49bb806e3a1a46ec9bb053a26a23e5c29d15d91ee62658b268f1715d42b98e3886d32a2c1cb801501aa2a1c94f832d05150d4e3db87ff22f50d1613d8d4085d323d414f8a9c856b02340cd80ba855f2a84153890e817b07cc2ba8573017a1f2a050c32d012e4a7a031c17b0eae168c2cc82af00c602843768181a30a038e7e38b588143168c2cc8b070aea15cc1ae82b516b2038c113823b048e07f418781811d36272c2d18b07014237cc2cc85a321ce3ab47e980f102523c347d5418193962c1c48b82e9030102860508e6885d3272c58382e916223a1c0ae8faa81c7168c2cc8b0706ba0ad45ac8aab03fe475c0198df301c6245c14d8af70c7a0d1403389ca868b3ab475380a108590ad62cc85a30aee0c541888dc703fe475c0068011006637cc6ba40e3922e038c0728ead05d2393a0c0c4cb16a6028479980e11d5902863a98e0a80c70abc0c085990b4616940bd85770eae192403186ed230a0d9c70e81cb03da0ad40fe834506a6028445f829f137618f41b483011c0626fa1b4c42d211902861849085017202821a9c9bd09962c121a2cbc31e12273452b8125068a0bfc7018b12868b42147b78e8701410ad60ff91d71f7e004401e80331f921e2c7ea88f5117e237418381251edd082e45f82a7135102861ed8efe80c7060432482af0b32168c2d2817b0aee15d47e5824703fa0d7418a830f00c637cc0508e9f1d5a3a9c0788f0d1cba082c1a28e8b059e0ad44de43458eb60b0c1608329022a077215acea709962c14210919f07823a8a105cbc3139a04941678a571d160d3c16040a193860d747e582471be60c540fe85990b4a2cac26580a101a204042108b26814315d42b9863f1f1e033c78640839d2e18fa031cfcb061e0c541ae81fd048e0bec2cc85a30b4a15dc05080631d3e3ab4041820b1379020e74f85770106082e8018e87068a39741678e8a8107132c58284c909be2c0c295900880c70bec1ae8fcb062a0c3c05081fd0476089c2cc85a300c622fc07080831e66444c76680271a6a01149e24083937a3a1c041868906a6273a041c5990b4616143dc8fdd1f56009c02293c51999018e17d835d1f960c5418780a103fa08ec113905d1e7a018c032c90f053e2bc2031c2790c7a132c264806312262454434860b1235018e0ae85990b4615dc2ba80e100c6019479991131d9a3b041b48d3503ee1acc3f68ef1222e082c1e082b51e421dac04183b09e7b16642ba8e871f2a19940ae8f3d1f823d227cac5990b4a15d431e8f8f82ba3e3c1e0919f1f29417626584c9160a2c0c43490098c162c22801c3db1c9d3ffe0d4813e9ffb023c1454fd98356126a7e9c0db0b32168c2c287b9276e3f727e5c5990b4615dc6e381ff23ae003400880331f92) (ReplayFast.packedGroup 6 0x72c17a891f064e097a48fc59f1fed247605c86330aee15d426588ed128a02ac1a3812524a2262c30b926d06a2097c160895104a60acc76a49098182243a43dc6b926590b7635c88c482b3030403186330c6224942a388c112124854312891d05ba48a48c291cf123e0c5419d8359125a1ae40ac91072396248443d892e82b3018c90a85dd018218cc48488c105ba48a44d59185062a24b42a8891d017205624d5c0630c66247c48e89090aee15d413a82670156237c883825f12420b041598b0f0caa3fc216ec6331252132c1b8892c8183030414b806305ba101c31986310ac226aa88cc6b91d37150c8d34b5d824a49424d5c417081a2e3216ec0c1052e018c31982dd13ad21ee37d875f0d12184474d42dd81820a5c90a806316ba0b74319887b230a0c545c4487b8c660dc45d242dd81820a5c031863316c2030414b8063242a18c4319862505ba441488391cb03da0cec1b3830f16fa2e2c5b58b730a8e18443af868913551f761848b6d16ee49fc0a382e30fba2e9c30886fb10f61d7c88c42dd96ba030414b92150172029c0acc0630c66497452c80630c2e0c2431985770ea60d1c092815924da0d442d1873b09fa06543d087d305ba0b5c93f8e3516fd49fe5b682b316ed49b63a98eb90e821cf4247813ea4bb29640928b8b24a30d1c3af868922fb184428d81950f4e1c925aec1e501820a5c90a806309962d74928917d06e22f0a5aec633220a441c8e581ed06762d7498a92f716f545f60f282970bba18c43198347024a49b4051923f16ba45f4945851101ce49740ca526d83ca177431980e1247e2d748be8b88a4a318cc1b88a60a47f04942894b5d8c660dc45d64aff8ece0d2430886890a1e1c920cbc0a5149d030690a80c100c617742038b0e818303044e140d98032005c06c40c1a47e0d6c03192150c4a07940609105220e472c0f6833b06ce4c5417d830f032e2c0459581ed06ce0bec8e591070c62189459b8aff16ad2cde264918916412c3e2cf866295ff1d7c5998b19161e2bf62a386fb05660e260a392ec832f0d6c2a0819715fe2c245e18afd0df61d8c28786b90711065e2658b1d16ba2c4c37d82b30ec6143c0a38557107220d43ec87e105c209ec19040c1a42a079491f80630c622c7c5808a4f0a8e049406080a5164e48a48c291cf16160bec18a833b028e2cac06f8b1506a22cb428d84c9032e137c590879d0a3e20346958b2486e317740c7c75724a105663ab830f06c20d9c75b835103960dc417a40c180c61774092922d099649b48be81e50182018c3188753166e0294288815901ce1e343c7880d0f3e18ac695818f07422d3c0b290990a4a13e20acc15902c2018c30b85410ea64264353873d06760d4406f8b1ca4db1d5c5ae9251862a1bc291fc0630c662bc28bec6a122f948b60f28125014a144a910c923052a23ea90ad21500c618cc91082a1052a248a910d21500c6485c47d521b82aa0be290bc633052e2ac290ac0631542243c319829b15e1470635086ea8a270d2c2894ae795ce2b8a4d5c6b92381237646e82a3053226aa8f9ce95253d3a6e91c871c8417082c15182a51179292674d8a4895d32ba4150898e94a347cc5288a64a3e704940938bca94a304a45424a4da3e6294452651f3824a049c58151e389962d4a3a7c6b906b2189488391cb1812321c15986fb0ebe1d3c17151cd8c4a441c8e58951131620ee37d932d0d1220ea370c6b90eca0cec0b591a712a20d444c5850b0dc206428e0c6fb265a20ea8d3c35926192d4e8d38b529de73bcc8ddc299054a24728dac3110dd93a6e52a82a111dd2b9e4c382a116a52aa648082a515512afe7df82a3157d17c62f8806a931b2b9c14b8b6f131a2de2573c94712a626360a38e9a86d32b9c150898c8107020c1b451a7930e0a5c5d14ef191de0a5c52f432986520772157cef1055d469656882a316553f767ee8aa1053a2bc28bec757062a1bb2784cf0922cf0a64152892ca2cb0a64152891e80cb01948afc299054a248a8add15b054a0a7c57a515b92520a6448a514f82a244de39c84dea2331a2438e511392c60a94595466d824a19b2886c1c909ed43fe62190fd8992309a876cf951879439e0f58898a1c714bc0a8508fa11e2c9a3bfc14705c51dbe035877f0edd42ce27c84f302f2483a858c52109f1018e2cf8062a15704940ca50a98d123112050c0a103b9429602390a387ea4ec284ec8711779426e210926a8a2b14543925099898e132c59f507f89862c8a77dc42122813be683f8f011df20f0477d417f8b5e0e4a0bbc17f02ee114284acf29164d423e26589c2a10b2c9c98b8f2993863bfe2658b2a9dfb055417b4b118b5e503254ecb11153939967328aac9c1703ec70580fc90cf1a94375474982d64b6c96c41b98dc206560ca81b9032d1b8634487610f421e94433887924061c943a486e09ba721e496c4d07a312132459e4af789fa137a4bfd1890d59240e2658aa8910b0acc7f8483b90de1c72289c5131a0e46940cb46e18c8e1b82174cab705d22aac48b829b15ed05ee1cd80d50515020e7e9805d0c7a2a2a031c063010605ec4818367039638748c287570b46166411e86ed05ee3ca45d8883b1ba612d4442897f054a3a466428a3b098231f241dc7570dda3a44442883a976335a41528bb086a716bc025835304193a4677e8275211d)) (q (ReplayFast.packedGroup 6 0x160a48ecb27138624462608b2292130c3c96e8211228d228e0ce80ba913b109c8d04829965a21c4592408390523874319863b00c61d5c04185e7113e47ec45189c3062e2cac44e907e91471a7437548a186ee0dcc45184af0982228244eccbd22a20dcc22091fa810718cc594882903e20d9403186330c6e18ec3ab85e71386227c59080830b0613248d286eb097a19d42578b22911f29344de89c502562652433c84510ce27342638b5490cf132426289c8908b271484c8b3a907b19d435748378e6e1ab2414c633055e2ca23b3c441095d0a060948a9e832711048a840c99f7e2d62060c68b1d19018e06480c110520c941408a07019220a43a980c10d4e1cf41a8873b0a62149427e833b00c61d9c14086310c66064c2f6c99b13ee17b4502419393b2265c4ed89d5015605ac69392930325030603180c126460a04503806301821d9c140863313ae0a5450089b1262e131450540c985020324506482985020324031861714191d9e14089c28a03024c13042818182018c991828089c3311c615868b17890a06031875709c21404270883700c603048e281f10c6218cc2bb8573107a185c33185dd0ece0a0454e829515964bf2270c0630eae195c4228867108a03040318655080e20dc8e2833b03e218c42b987530eae20f48e583510d4e1cec27e8525111e227497e8209095e10cc61a8a71177e1aec3ce880d105205ac69584e10dfe2ffa44ec0630c6203048e28837080e211441e91cb06a219543a986a70e761494447833b09962ff453a8c390bdb094c05585ec911f13f477f8b3316322d2c407cd27101e34aa41ec0c91079221627d81d1096d211603186570eae21148e0886e90f704a4522486f9f1e30942648c3e908b0324508483d9882132c623428183e238743ab8351062e05541409003096d20de2cc883690732dfc2648b88906f018c587883700c6030406486330eae10945c586a70dd63ab45c24837818203240318633106e198c30b8b97264618cc3318617098e2e9a41bc0c100c618cc2128b85098e2dfa064c0c100c64c8c06448358d0e1a244f147dd8e3e1e9c0c8432986522e543e2c68f17851ebe3478fac8d6f21ec43743298d121a1c5b1431d881227fa064c0c900c60c742ee8b0e8193018c19480c90c660fa2194c31d00c61d5c19485018bb6198c2cd86ea86530ca45df80c900c6030418e83290a020a5470e91c5067618cc2bb8575159a177418786630b3630fc3af868905ba29c45ef910704be0b044428bf88a0318cc5b386330c622e342a38ba50ebe387417d91c5067607c42b986250eae1a2430882dd0aae297418791070ece2ddc37d871d10ea21bc3e9932d05b21adc158921b17310ca60608063019218c4265888f06510b9626581e715aa102494686fb158e441c1728a4a865307c48e286310ae6140218ec329140e0ca44f084070182018c18e93170652143c06486110ec6471419d81f10c6218cc2b9875713ae3e3c85c82090ef2286451584af087e28c41d186f925b220f443c477995fe4c1c4ff8a0310f210fc4098d2b14090ca60608e1d00c6471418e830f262e195420380c90c6218cc2bb85750ae60ca235dc0ab215516b61d190068aaf1c545d287dd0ebe1a2488382dd14b90ca619d81f10652140461f8bbf17be1d7c308868905ba29c4883825f058220dc5fc450186761d5c0f386110a023e3c26584c1041230e49748c3287d3155c4d8431d80c60c74064863307d2155e14a89d687d326c418ec0c10192018c2038633238a0cec18e829506532e145b081e7251a1bec5b9910705ca296218ed1c50676101c55d8acd03ce4a3437d8ac1220e290c172c0ab247d0a063ad87571fa60e6c17c801700ae0ca2064c06301824c8c060908500c618cc0608e1d108a18c42c2862512120322104c4dd072e0e6c0068057150e0ad407d40c985f6270c5938af1113a2c7c5958aa10a821d8c0f3850f06b60324188855707d22c2c41c8835028e08243ec87c5101a1de417282e105020f9c18e85ad0d761eba484cb2708122c7a471c6890d0e2c0a422c06301824c8c8474767a522494a28ac5a50b46435a1b8c75f0d0e1452192c6a71c690566294927c8183018c90a85dd0182056420386630c12185c1b885610c6246341928935081224ea192c631064a1d9c88281ed06760d9c18788450ebe238c4b584cb1195238e2a38409128a1ae48e6488584a60acc7f947678ece0d1c422875f0d120b74465840911a521164b7840913151d9e476840911cd0c96488840912290566060893300c648541b880c102b2258a0b2c7450649056606088c900c648540608165245224240ac85dd0ece441c8e58b0f12ca19542bb82c10c6615d412f86111282253441bc25311091d9e03180c102ca24243b386170b4638d426489588ecf25948e7833b0ebe1a2416e88e48743238c16ec0ab024a45f20b2c90902b20d6c060921500c618c43a98625123a232c46985470ece059445d9107239607b446388d906ce2bfc37d830f10de0b7442241658ece078c05583470a22155c41a8837101a1e7c430862b1a5606540c98aff07422344095816511b213e429288cc923b2424060921500c618c448e9105239607b419d8367061e132c4b589451316151c35c875f0c22473248ec30912120564060921500c618cc2ba875701722474187836106ce) (ReplayFast.packedGroup 6 0x4c4e6483b8c6629cc31980650f57049462287a781564942370c371017b18cc87f4083810607c41b283710ece18cc03187530eae22dc8fd80bd06a2130c63b86e1264a064c22087a68dc318cc1b88c66817b1d9c041863306e22f5454a81f106ca0cec03283a1190d020e1b887670c66020c05e8bd503ea21a437040bd81060dc43b38633017a1b8426f80b90a3e299431e8637075a18cc1b8806315fe019449e8bc717ae2f4c05188488dc313245e540bd8c662f52041c3710ece18cc31e8083121202f437091cf03ea21a41a88a510f56051c41d84c9150920ee18484c912ee300462685470fb91eae2648be68dc30c24319863d00ca018c3a988b7152a315c4c38bed23f604941a38547028e037c604835106ca07249088677150d02f6041890906e21d9c31986370c7a01940318aff0dc2473c19d80bd09be02e427e851f075a20ec1ac81470f561d7c47947ab931e2a6c62e8c83018607942a387ab0d7523ce34482dd11de29f454880a71093184471c483b94ce0e845f940bd80c62bfc0328a51027e38a43568fad23aa02f2370c63300ca2a546438987031f04941a3875f0d12028c8be408386e21d9c319806515ce07d40c788690992020a0c7c06514920d1c0c783a18ebe23fa1b8c76700ca0e840f8836506761b848e5910711c2242441d87650c7a18945df8baf178a2ecc5db83590d72183437d8547109221841b89189177120ee1d086e111c224243b38065220e472c70e82fb0eca18f4312883b231223ae5fc8c4117be30641ab8afc9077441c8e581f106ca0cec3b2863d0c4a183c2648bdd0d72304c6158bf50a8e20ea470c063040122be03280631f5209d48ea8ec08dc30e8470e86e1062e3874031824715b5096612c8aee8dc30e840f883650ece228445786e111c2239e29584de91c3228403282a309922b22457c06505462aec19d87650546290c47f8ad28dc301941518acc8d07049c55e43a1915e019434189090eca0a943b3863d0c4a0e8488386e12312132426f8943129e259c27e852306b21ae449a46e1a20a0cec8e5876512d6251449d898b0a8e1ae430691cc874318cc032868312122ec43b3863d0dc20e841ac86b9239e0cec31980650eca0a9431b863d0c4a132426f914f09fa02e449b893111c2239c47488f30a8e147c307868911d61c9437c9238926f13f40fa886906a214844b3894f126b1bfc4b94931854a24c449a893f126e147c49c4931854a0494498851f075a252c4c2896e92971d9447f493192f604fc356860d0d123eb21d0d1cf067607d403282a5074221a426489428743019415289310eca252c34483a08dc31d9403282a50c4a1d5c4b58945127623b42a381df024a0d1c264937312ea110425981d103960d943708981232a14944c588ff8d120b72457c063110f47ec009c01304091a0e03282a505461d9c3198063110e2aa48fd9185062e019415282a30992130c041819311fd110e292844301521a0a3b3c0630ece22ba56dd1d5230122be31d863d0eae224c8fd8f8f2172265c501489d8c6622723b3c6330aa21d9c876489d8c7a22723b3cae9099618f431d80630eae22bc8fd876715b646823b3c4dd1f1e42e43b38c3295d3132c8894adb8aa218cc753408180720202522c4bf145128ae8808ed89433079c28892710d75241e2938a2a8f4f1a0c259814f057d0da655f8368831f2ba415182a5120d020e7e28ada80cb1e9c032818f0105276626389c2831f17840c7401d8cee1ac42c1801d1fad020e4ec808300ca4c8c59349d993b2270c032862f0c6218b403187570982291459149d99386131c590408381062bc4487829b15411e9e3d389c2913f148c50c47a79656425459b87a6905715f42bf863e80cb019459446ff8a8e349c37f882a8f4f42540fa89d910d2276484a91cf067607d403287a70c5e18c403187570986227c5918b0f932e48aa52ac4250c4217a433147a794aa2d6c58381df024a157427e851f169a05ac37c819183221e9c9014b09839612ca54ec1d70201238e0aa844105f23f4c97d47dd867e037a0cdc4410965030628c87dc80cb01944e140b18eb603ec058819b015e44aa032c0830182019498b8fdc8f731a7c39d40c1965601940f88083018215f4320857f0c7e3bec3dc40c181822caa414c51f0ab903065878b37161e01940f880c110d2018c3208065161e030448881f106ca0d443b2833b153a18943578a4d027e129458f85211052132458148298d162c3458b911916710306587806503e20d9419d80630d5603042ae91410a3e108441440c180c6190457f8a4d027e2c7c47180c116112c7e3208fad0c8e16c47d54b0f8f722caa57fc5f70c352b2e3008664958343948a8482b9056212254ec065010622847ee45b18b62178a543c73d122317dc30e48a1861e3872032c08300c9155631c85548107020c3198b288107020c4508a31122129164cb892d0b0528c60fa93149457110c6474a19888a323a224c63d0eae47ec22480729223228448881f30c7a473c19d855d13b64624295851f10532c7c4148a4e93b72cac4e189d989922c824eac51f232927369928e3493933ffc26f49ab8d1604ac0528ec4922318cc74b88a1964e270c48886370c7618f403187571142131c2c18b21132f11044cac4b3095e054c1cd492d86ee0dcc2574925a3aa03f248fc3770d02))) (q (q (ReplayFast.packedGroup 6 0xaf6204928c85470d9c1b081ed06a9063e032829706b618947e088ef131e0ba418481ed220e0d9c4a9830f0df626346d1894682931d5c18782bb06ce072c17a40df831e472c041801d00ca018c2658ba3115229745b3862d0c6218bc2c18309068e04945c6854701be2db40a38149125247141a8927f05c61f5c3e882d68293472c52e8b67024a01941a3875301461f745bb835106ca07249088337057a0984047800f02763ae206fc01d0996020c5d18631031e2d9c03280630c5e18b43ab80df04b224a206fcb8d0a8e472c52e8125068e0c241508ab5061e0d9c1b081cb06a20bd45bb891f01be05248a88b9883270c0c5af418f803a020c0c781931e7a18c470e82fb0c4a132c5d38a5d171a2d9c3af91070a8e2ddc1ab86fb05462db493f83888547018c0c78259914208020c9c18f03e20d9419d801d00ca132c5d383a116cd063e041801d00c61d4c31282590326063c79e8631099622a45d38a5d171a2db4915875f220e44142a386b9120e2ddc5b3833b234e2e720c7c065099624a45d3818f16cd064e0318f3d099622a491584c303262e6212cc01d04b102c61348edc810700740328299171202c400e80650532020c26484df0a562dfa041c0b1003a020c8e283510676387417d91cb00ca0a6415188a109962d9c52e8b7716da49fc09281df02d2051c17187db0f4a02ac0c642a3803a0194151829909962ad212cc4c909962e42058c01d0106019414c82a30c82018c3a9862515fe02c455c8bad03e20d94306876106762f0c12c8ba505b64624530851b0d7620a43d28dd3173d0b6e5e1801d175a018c5ca83290d5a04a49568fac84b338745e188a116e207c41b2833b05f62eb43b084c7172a09645308415143109663b0910716f61bec0a58b9b193a2e7c67e91030d7902c6058801d0106019414c91cf0676132426f856117162dfc296851f08422964105cb8310e22df20fed00d04ce475479a40bd8c02097a058c01d0106019414c82a303e20d9419d84cb156a2e9c450855716cd020e03282a505323c24265915b0106132426f852b124d020e0328299054a132c8ad8ef3239e0cec49784c909be249c296894b11bd0076031808303da0d9c0588083003a1d9c032806303fa0a9405e918911a507f60f6836705f6441419d9107239618cc31e87530c4a225c51d8a17146a23544f58a3d13f647ec2a382a10ebe1bec4dc890913e61ae48d3814b145e227c51440bd8106441419d91072396007431e80650c4a0a9410588d71196236446389090eca151c30688350df6231435b871c810700743198a09010600743b3806500c60a8c05e81fd11ce07c41b28351067618f43a986250eae28dc44a8a1513d226dc4fc876523f64c942a3890913e21ae48d38443145907f600e8a0b00c618cc04180bd00ca00740f8836506a2244409f81fd1336278403186331212244400e8065112627bc50089f723f60acc345812b0c1e3d7c33b8b1e83fb04fc15189ad132626cc345812b0c1e145c58f88371f4902f604180bd00c601943b3801d054607f40f88365141a266c031833b0c7a27fc44991fb10e228147e489d483fb07c41b28355146e22544db8259112102f600e813f017a26945e18a2102561d3a05ec01d00c618cc57f89e1027e02f4500812b133502f63568063163e1a242704083803a1d9c3198065010628ec51a89a311aa473c0fa918503c20a84051833b05f626e448489f313d602f41a889fb03fa21a450f41fd82d21a2c09582db1e92063205ec6330106007403288d50ece28d431e89a30146018c31b8aff147a02f44d188d50146285c26f80b90a3e184451783ad1c7102f651d89eb147a1a2403189a3143e04fc356812b23aa3b12041c01d0ece18f403280630c4a0a9410588d711a6232c4848765239e151c462833b0d72230c0418351118e469c468852109bd020e31e88cb117618cc57f88d90c1a020c26f851f10e22342041c8d71186236434488bb119a04fc356812b1f590076041801d0c66310a058d1d51e0e460200ec0830ece019400e80bd016246243b38083003a02f403180650c66472c57f80b10b6244145e186ad03fa0dc40948c2886e3018c1be88af163e191c22441fd8352137a058c0cf220a2f0c0f6836705f6441c8e582a30c4a2b9445c8c89181624243b086fb17de052c63c8247016102f65e180630c66472c57f910700ca0a944c48abf13222554484860d12920acc8c489790d5a04a4347907b25e63eb200ec63300c607f400e8911109202f40fe801d010607c41b2833b0c7a137c28f8c1d14ea311c4388c38803b02f40f8836501062f0c03282a30c66018c336813f0e9e24442d8837d115e2b4432389091f22007439b8371163d00761a88bc30c6e18ec2528fa50d5e007433a8f5f1f42117c60182b317d11d3e319806315fe1ab458f85b1115e191c1be84499f220dc62388c2884b3242470e863b113a2d4412c844883fb1d9c0418c3e817b019415280830ece18cc031898911e2473c19d8bc3024a02f426f852b1ffe23c448880b903f902f64788bc3024a18f44b6863315fe264430680bd09be147c4c140bd93222f0c4bc813f0d5a1eba041c76706e2020c3a7918901791d3e319863d18ae151c3708bed12122382370cbd503da0d9c17d81470e9d020e1b886331782020c031863306e21b84488883b1093) (ReplayFast.packedGroup 6 0x12ee3999398892b166c30c44499d2211245228a348893132c2618c7688870f0c7c843e98b5234f21d0cbc50a1e2efa1b8c4c9098630821adca01140612ec50543379132109a194c4970a690b1600c82c4864316e41cb42db83963aa210bc57305b5017e00a800d042e053402f431f85c224b4985431d83962a72172c4b505c3437c97f42dd8cd63e3c63442af82220aba16dc5750c7d0aee400878500dd0abe98c85810585040e3a9875b02050a8e2ff83b0852b19dc8ec427d811a022c0ee4209a62602e2050c75b050a0a1c05041fd855e3a2a0c6d1cb017102f63ad80bd0a02458202bc057073505b619482972441059604688a2829718041304149812e0772081d213044902a60f18512803b066405d401b80ca006c00e80a901bf0a644eb40a980362824032801b003a0fa40818337003a06348e280df06a202f48e588a10676006c0328a0713ee275c4cd85ed13c227bc12982b30a2214940548fee82070cdc00d8f8f140d037e00d8a0b066e037c00e818d0036019450691c503e218bc3188757140e0c7425f820913ae1de44f040df80c60074316833701be441c05e862114221ab400d8065106a18440fe40df866e14f450886ad00363e3c09f8a1d134234ec4f4408383924b2200dc1030036020c06f82ba82070a8c08183890319040e0318201003605241ad8083031a01943a9862503e238741b288a105f60cec0b2910705460a540818c8519162fc46078bc30a82079c3b186fb028e0acc129814b064231f43f287e7193a1f6464082e102da09f40e34295831a018c296820523aa0a52151c01b010643fa14ad2ad1e0e38843114165831a07c41b2833b00c6006c57f8149010601940b28c8b15322f0c092829505460aee7ca8c848547146c35d88290f3a4504640880d080e10846958c5a852b2f0c645813f0d5a31b48ea868f1be5059600d808300ca2f043d58a72803701940a48295031a018c318831f0036059470e91c523960cec5758bc305b60b9457241658036472c1d08371080e018c0b2818f99b608120b2c18d238a18c400d862d00c618840328e1d003a441c05e82db06760c7c0a48753120e0eb40b281e7187241cc62341659912316460582a318fd010624a849b0cea1aaa00dc31f0c6201940a48295031a007403183a10036292c56a8e1d238a2f0c18b833b024a01040c7835115ca2b1c05585110d76102412981690f3a22043f081648083226c915862d0c5e1d5c52a835515ca0aec26088e315c1006e18f83a10c62063403187570036063c0f88e1d040a4754783800d01f62a2c0eb84b523ee30ca00dc3a10c5a18bc318818d003a018c3ad875703e238748e288a106aa0104130832d002a006400d809303ba48ac4cb8156808306341aa862d0c5e018c3a9820523aa4ab478380411c420b721b8c18d00c60dc216ec2dd0672247c24b44418c5a18821d0c31f066e34bc61f4371840a475403a80fc866f4c8c0c642dda3be1aaa16dc42505b90526041801d05b60cdc52f91cb003a0b6c041806312220cdc52f8ba900ca2eac3088149220e02f45b4868912fe07f219bc083003a0b6c5d4833717560dc44738148871307cc434437185b6020c00e8ba909922e4a19bc083003a0b6c5d4806501562d745b442db85b60c7e0c6932302910b767838924831f14ac993418d831e063403282971191063e00e89d7031b01940c6818f05ba0a5c4b142dd831a063c16dc01d1711063600e818d00ca09664b182971711063600e8065031a24cc14b8b60831b472c0a491cf003a0d440328083230a0cec0c6825900ca0a5c03182dc84b3063c8e58149239e00741a880bd00ca02e447382591246472c0539185061e473c1a882fb027e2dac0a382db0992296a16dc1251d66332413487dd1d862dd439a89aa831b0bec1748fc11de20c3c0ef8125131a1f6c3eb87a50fc6063414b8953128e094c0b482b3063d06365bc892b02d2028c0c6418f81060074032806305b60a5c0c782dd1f81063e03282db052e018c16e818e83fb019403181fc85bb18bc31887570992130c4448959161e256a0c7c08300ca0b6c14b898f0d121d7c0a491cf0676007416e8183220e46240c780bd12a61ab41298d5c85bb020c4c786890ebe007403282dd1de10b6e00e808305b62da4031862f0c621d5c452922b09922d8c4cb84c316c90ca649182a115610b6e0a48083003a019403182db0c5e18c43ab88390986229c5878b8085b7473c19d8bab09922e4c1d091891de1096600e806504b20a84491425980ca2adc90b88f68293132c06f80630c5e18c43ab84c9112226544568c25088248aa06fc1032396019406f8295010600748f18e1d238a0bec19d835109962b8c54a8bd518122284129816917da0acc3bf930f063d040e08180df099605248e28e1d05f6019412c82db220e2efc62086310c4a1d7c47542a384a60a8a16dcc41177e0cec1d08a7083231be4285816b032109660318258854718442d6414980ca0a5c14a89010c6225ac2a38063111648ac4c5875f00ca189449d830906921a240a489450d720a8c883895105664cb416bc7cf05b10a8e49d868906921d7c16e88ec82930c3c0a482a28207132c03280df052a020c00e806316a62bfc57181f111420d945f6833b17aa0b5c88386e1017a302412981031ab50b5e0418c870d121d7c03282dd1529)) (q (ReplayFast.packedGroup 6 0x150c2a08c3489eb075c25b44f389e613d43a992de930b050c6f849838a260ffa4c0c7090e1a160a4bfd377071925162c8894492f715142a08c2e92f31d5c1fb84b692ef16cc363858292eb0f441ea8385007633d24b9c47f06f925be01c80b292db11b46e0494f83a212ca49ec4751a4924ee2fd858290730f4c67f441d927e2064411841c8beb151c2a180890bea0e9a1a1c5450a8230145a1834318f520562a385450a82464c629459d9c3e050c696441d8a8a15049fd40358b4a15d401a85470a8224f44a7859f1b920f541dd8ce11b6a4d6c6de88391032205c40a885f1276167420e493b81b615d49ad8dbd127602e24a7c93d1b820f442cf8dc8927b24f42cf83cb12930f347154943830602e249ec3cf129200d42bc85750b0a14fc4b6894308ca251449f8021004e00b440c87fb12620f341db859f1a5a37946618dfd034e253c048919f003e043449e49438b3e13f42ba83cd076e250a4b6c59f079a33fa4b5c7f3104a24da4a4c3cd12912556241921892a3120c9e9494f8a8e15140218053071a37924a2c4651289252e923837a929316642cf8e32928b0dec923893e928738ac67f8dfd26b6387a49fc5430a8a199c21a493d805e465c1fc809109da45740ee493b834e06ac689888b1b4120e633385430a8a20e2492c091003d20e622d84348b3b19246b24035806a37341e783cd1a064d3471d4035924a34c401a859726a6331488f8d03107224ea01ac9251a6200d466288211c4616748a588391a0524ee71188218a8a15040ae845d099e24ac40b88208b3b15d42ce8e3b07aa0f441dd8d031c5e4d6c700483987aa0ef41e98e3b1c0238bc2fd847f1982003c1c24035a66a00d471b85410aea167471d83d507a20eec3228d031c5e38040489197258e149c28f80b5107230f249cc8250ff924de0ae84ce926b009402293709263151c2a2935c9257150c2a28109086d24a60e584b0924f011c1c649259252340c4928dcd124e24946b18dcc925324946e683d507a638ec9218e2e924f38bc1e884db1c7524961e78d03007a0f2c1db8e2f1c02069c93b4923804601aa37bc5ab008a1fb49d391170ded241e34d86a10aa91e8e362875c8f43026c9f8479b80ba241a3c9c5db0baa160a2afc6310abe0734201422580c6442a0e2d0f5044906560f28125014a06543d087a30f361e4c0b181c501cd247e0538196920f17041cd49018d9612d2346c32f0d19238e319914511c60a3247fc57b0aea17a23e2c67b0581138627087c517721a2461448f79a824512479c28d051e035411148f1802a034c11191448f8b1a1c3e248efa0a240f41e48ee88cf319f433c875c91d71b1c3ae867d096d23568e7918511aa23ac92448eda2524ec2475c63301fe167c8a2828d0bfa4fe41a888e381a6098a46fd4030b6a015c02e914491ab4614466c2490289232e2db88c50622088a463c6730ce21d72462c243245d22ee2d186b08e0f1c1c19c48b98b26178a45bc6c10d7e160a457c201028a168c45348ada4821afc34d86ec915314ac2ad48a78d861baa452c41f0c621982451c03100f9227e34d86ea895312a402d839c80e31b0c25a406f80e2000403747978b221fac3348796913b16f43ae463d995e178a190d267052218f4190489b8afa178a44bc57d00ad21762b9939a86ff242c58382a7153d00fe01f837e9027180c1d647e98a621d0a3b0c7530cb9193e56091588bb31d4437541358bbe17648d1412f8bb617548d140c5818a031a001c135000604ba271c0470c8e161c11b90a287cf0d9c0e6914483830e8c31387610c16141c37c864f10ba1fa440984e303820f9a44ac109020e4192449d0311dd60f0c81f4891804a3332445c58d1a7d09fe14c827e856f180415b4143834e050a0cdc6c703351dfe38290b086070c0c3bf45158b3e1452444c0271a6905663828158910b1b3c77e48818b823f4a43fc5ff1b5921c62a7940a90cb0fc45454829a1ba20a41e683d507763c3a424c1f30abd20ee36d86df20ad20e607a8662906f1d3c23884731eb520d62ff83ac905320a41de83cf217920a678b83b71e451f9e43f923708e611647d147e58b2618723f1c59d26691f762dc83f709b91f6e1df8f1c8fb314242888c648fa30f4c1ec902c8f9f195c07e47b98caa03f23d7c0cf01f516ee2dd821e8f5b1da49328650866f03f471082db066d12f625e8ade856f16ec15b47ab9cea40741198fb28c7f16e41f8863e82fb05f49fa47a580961eb23cec27b0ecd1de67b18f7308ca3daa3b3c2331add1d7e3af847d08ce42423afd08908d242023a7d03508ea3d420a1c0370906050a39dc01127a91c7661784bd140d10262048c1a8dc32b4456684cb13611af6016847d23391aee02380451f6d17b634085ec8d73310c87e8a088d6f3f84137902886e309ac8788fe886b70d6c1b88c29097a30ca347d0f718791a2e7cf84651f1919b67c7886f140d0c8e0b3853885c717fc1f683ac837f0b8c0df83228cd7149439d41e983d219aa08dd1ef023621941ee83d9217919ae052851124e5083e025820e8c5b14649414623824a051c18182b302d21f743bf874d280e1f5a2abc52324f906461a58190864b14ac192855724550d4e1a98fde8c1b4efc8bb45ed823a11422d8c5210e7505fe025817e8b5b00bc03c45818226124a2abc7530f71144e3a987571109) (q (ReplayFast.packedGroup 6 0x1d02005c15d02120dbc0148047093e26942b7856b072220043cc8785001604b404f8068934b05740848029008e127c21c89a5103d27561f5839a939b0dbc023849f0016207c21c497f808e127c4bf8436934b1e643c2812d014a01a23d4c6750e9313942284303828e1ea4181450b8a161d22097c657025d0d7e2ba835e932f09ec668499584f636624c8c4e519e5263e170898b8a9a4aca4c4c5770c3106ee2cd861c81db07ac0d840e981d206ec07641e9882e07a24c1d1d7230106fe1a081be82930974049814892f30c4436286f08ef30c1403381e5024a4b846a1475f8ebe1de24a4c9491e6a3c641e68f2a92eb0f4c1e88f16929325241e783db21d1252686b83d5218d24ee2fd83b28d3b0f3434e492d88b211c479649258b26179430c48b18c1e1844637483da5ea2d643088c8a8bcb15ec2ba85e4907315ec2ba85e2902b454488447e1997a220444247d58d8a0bd23d2d22b0cb91d069f0820c8d4b0fac6c2469d86f221ac1e783cb1e5d19169c18dc30c8a37dc34e8e2d269a0f0c67b469d8c8a37dc9c183c11b85196e2cc92ac8c8b4e0c6e19375283a33dc1ed8e2c8a7f19640a8450383ee1e9227bc0e109c50fe62a6854f07f113ce24f933a89170424234866708750b5e21488d50855047e0bc811e837f0c0415986fb0d120b5c3ea87e1037d0ffe1a8921087fb1b0c25743fb8d4a1a742c143f98b6a0e5a1fbc48b13e100d6203856100690dde290914286e700bc49240358a82151c01a8c1886bf15fc35841d183e20d7a01ac035080e26341ff81d10cea19c41b989870a0612ca1b9c03503a219d41ff853f080e231c1fb899483a300d41b9859b131e07444c683fd0a82309424785270cb629c45df8125140d0dce20383ff131e0dcc29f83f886e70ddc1ba837313050fe62aa89cd134a26042c183a921aa265c3ae41d1931a261c1ff898d07fa150420381d109e610fc61241d187fe00d429f81d107f60fe446389d50d9626420e8c3a907fe00d4203893b03a21d443a9867306ea00d42c189a10b4225220e8c53f006a0ffc0e8840712760ea41ba84f71312160a27bc53f006a0ffc0e88407127626820e8c67509ee07444bc88c689f326042c183a909f118b60e6836687ff26344bd43fd87fe101c1fe862d0c8a150c2a284c90ab6148451246fd8ce619d4647462d8c5a19161ff86d308aa1ab401a462d8a8a15041fe854318e2101c01a83ff0da6115431686450a522a343998bcf025604fc32dc0351a5a0f541e68cc921e6344a322c5430a82151463887051162115429f87410c8a166c1d4865b151a145c6d486fd2636301419f8bce8dfb115441e465b8e0a1d042cd817519ce19d49c585830aaa06c40e6889d080518b62a185410a8a31c43828035080e1cdc39a86450c5a168492d8975107238aa322d0b30cea13ca1ffc98d07fa15142a083ff144d146670f84671b910ffe1fe898d0dfa150c2a0854518e200d428c8a8d179e04a43228c7b19ce4e2c1ff46458a8a26342a083fd006a1bf428c8a8d0c8a0cec88246458e2a15144c6854107fa00d437e8bcf02521464546854318e2115432286b10ce619d432d8c8f0c622bfc63b860b1a5a06a46d74645806a15142a084070b42166c2ca881518ee19146e48d2d1b5e4e2c0d48e1f08be38aa322c6490c8a35c232dc53f118d14662a28541179e15142a0812703061154342874d038606f43a3813f07fe31ec1a5851887ff15142a088b10a8631c429f8705120e1e8c3ae8beb0dca0bfc68743fd87fa150c2a08c35131624b21fec92d0a7e00d41fe88c7080e27544cb83ff06ea196c4d2499186ea00d420389911349265e3a884a7132d27560eb853f080e1d744f98373072a0fe44ea898093e712dc27783fe87fb24b40eb875707fa12d24c8c9a113131684316c9890c59252629f89890eba13ac316c9491b81146628c92cf0c5926261e583d11b9124ee31c8395080524b601a85430a82101c4c8893b0eae24b433a84b30396450461a492d8eae24b401a85a30aa924ee4c880350a7e101c86a8403118e0e5401a845513e224ec3048543080e261c9359149131127c62d0837c92770dd401a893b08aa372423984591a5a486470f49a186ea24ee2cd893a932327c420390d50cb6101c201839521aa0dd429f89a08cb7115401a8541080e16842cd85950cb627cc4fc8dc50c8a30f42ad84e51412264487f49f9806a16842cd83cd13e7372422c846b1c3e139471549f193e600d420389f10cea1d5c496855493e7168c01a49d5806a166c2d089d51bfa0edc6e449f18eae265425983f70a0526864c0875d21aa1b1c4d04035931a00d24eac3bb079a36d24e6c57d072a26924dcd3dd185526ae23a8d28888b12bc3618445142924f6236893c9347003c70744458992316201ac5470a8230644c780350a7e101c4d1837712f611142aa89a5094e0e544c0875c934b15541ff84030752075c4808582934715142a089a3185d140e0e881d70a0613ea4d1c98f080e26544d187570ea60fdc98f84b29347101c4ca839506e6263c01a8981080e26544d184ad0a7e1d724d1c407132a0e541b9898f006a12cc3a886c7132e43544d0c3a90b05265e0e983f909f5265625884af03ae1d5c2014991a2821b0c584498f930e26362038560825f04bc3ae4989931230da4c5c4072571262620c895c930f) (ReplayFast.packedGroup 6 0x1ccc24a440ba09a11c48164391819e0a4203cc03300f10dd636184b286e3183c20a85110f59070620581c085e74cbc20f81cd21aa17ec8a442ada49a000a155c33b1db221f41b8423180ca19720e2d0591dde09bc7f5412f8b5608c204ac045012903e640a923c812b08bc9b04057923e243a005d38307b60f2483080f901363fb4005812f1d12015c7de8045012904d624087a8825f4e0c1ed83c920c203e404d8fed04de002c6ba9157044e036c8078647047a3ef44cb827b0f7a1f1c1564095812a403a096d2090b9d03e69c183db201e015c7de83c920c2002c1ea906301f23fb4303913907de0e4207cc22d0c8e09d44cb87bd0f8e0aaa04ac22d132e09ec3de87b31339015e00583c907b64e0c83083d520c6017c82f900f00623a24028c23d0066377a018c02309ed002e9c183db079241841ea906300ae3ef41ee906720d200c404a85b7201e09d411f800b002a026c1108065051d002e1ed938320d200c402b8fbd079241841ea906307ba419c04a809d01f201448bf800a81f30f6c9c190690062015c7de83c920c20f54831805f047e0f7483380950b6e35f404e82210446071427284eb09da04bc97d80f9227e07742ac81350b3246fc91740f986ea35f409680f903ba00cc0a6412d81f60b6c2ac87d505c1017e1f5879a80174e0c1ed80571f7a41a411f805f27060f6c02b8fbd00ba417c1e4906107ba419c1ea906320d200c404a85b71eba0dd46be821f038a139427584ed025a41941f683a9001610c43ae92af0547176c45b41c58f4249841d7405fa7060f6c02b8fbd00ba016402883c920c20f7483383d520c641a401880950b6e0dd402f812f075e0ecc2ba860311fe21c43ea412f87b64e0c1e4906107ba419c1ea906320d200c402b8fbd012a16dc6be84eb025a0fb43d192ae801716dc6be85590eba077422e82f3001644f41228e88825b13b427585b722720a8c214828f0ab207143ae82f303b902567ae81d700aa0fbc15d940309ca417c83280950852147c29184b1093e117453f80a512e1025602a85b7019e08fc1104057a7060f6c0188f5d00520f5483183dd20ce0f2483081f7025a02541f782bb076244e4272857b1fda22548328057010a0dbc82f804b0eee1f04384412d87b64e0c103812f025a3fb41e490610c0e026c1c8d12f04c104b604283db07aa4e0c83183c920c204bc1f683df025a417c02585af06d607dc0188f5d005235f41ee9067201e265c3e087ff0eee0e4c0828895093a139433c8452825f0f6c1ea938320c604b482f812f08560f2483091391fda0214025836b03ee00c47ae802920d235f41ee9067013a403c705899704f6092c3e087bd0bd61ddc3d988951622139411482e3102646fc82d412fa7060f6c1e4906122723fb4042804b06d607dc0188f5d005241a41ea90631afa0f748338657201e265c13d87c10f7a1ddc3d98895162213941138229075a204c82d91bf11fd04b60fb938307b600c47ae802920d20f548318d7d07ba419c1e4906126be4f641f585b5072e500c7f6882d093a010c00a805b010a0ebc15184d709ca13b444a906503ba0dbc2ac87770ee614cc3e08775229a265c3a7843680630f6c9c1906907aa418c1e49061025a04bc352803120be0faca018015075d0aee04a83ef075d00c69c183db025e3ef41ee83db2706419c1ea90631afa0f2483080310d4a0b8c1c89065093e1e847f6917b05762002384c997201d1a969c183db07ba419c018856f8a4604fa097d38307b63ef401883d520c635f41ee906707924184304812f09ae13942759065026a15bc8a691bf20da416c333845b0d4a44e421384291fda49ec995900f045209ec55946a587be0fac82f85af0096127c9ff83928adf00c4336453387b60f549c190630792418489c842708523fb432080db04de403c13d89970f7a1f1c1568227255d04d632b83ed084d04be097938307b60f2483087a11fda17cc1ee9067006214d40d4853307aa418c17181f71afa0e44832836f026a1d74394881320da0f7c1f5858d0cce417c2d7804b1086127c3fd8392826b00c430487510e7a1654954412f87ba0f6c9c19067006214d40d485330c1204bc3a886e30e7904be1ed9383079241841ee90671afa00c41ea906305c614cc1c8906506de1e847f685f3010a09bc29a818303ee0dd43ae86030e52204c1d9906d07d600542c6866720be04bc09a85af0862210406d88a30f0e3a2401180ac872319e49e9412d87b64e0c834803102590d162758812825b08fc2db83db07aa4e0c8318d7d07ba419c1e490610b3248bc2f38657025a180c30387a30446481c02a828e825b195c2db8375116e160c097875d0e1220b420f853280630f6c1ea938320c60f7483383c920c21154247848320da41942c68667025a3a24352905f093e403c1a280311f790d162d7836f07920f6c9c1906107220f7c89c83451fd900c60188051048a01f21c8c3c907b64e0c83085af00960e4c40087fd0f861dd44cb84351fda135c3d0412d87b64e0c1ee906709064194247906d0cce11541ea906307924184096905f26be0fac2da8fed28061e6c1cb80151f7a12741d784d7086a207c15dd00f0f86265a096c3dd07b64e0c83384830b32419424f8047236e089c124823f201e416c7de80e102c20aec8bd409fa7b20fac88d800d001e4dfc1cd406984f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x506c3be876b1b6d2146022844d0a9215345698ce301c2057436e88d3119e1e1425f88510b9d2b4e2268d7f11212b360638ca11ace01142c58891146746cc36e479d87a228cc32241d5919a031c16782b1198e2b34113823b1a9a35e456991d51a0a07549c18dce83ab03843ce83c303a92b4e2c2859f0b4a1a5c6e786471d0e09ec1e081d4959b0b3c15891d123ae4a146e78d0507b61a5a46bc8d3119e12fc46b47a595721e946888ac7919a104a560c00d25c92afe006822095730beca224ab59ae6335a559c2cf24892aa62cc823f236d2846508802d004e3262508cd15004a32aa44ec5b71421127e24f889d26ee4cda2f3c5b70bcd29de0b88cde855b00b4156489d893e45ea3cbc2cf0f2d1dae043876a870f15242a6838715b91e96956859919bd1a5e6c582cf1c79141e2bf85770c390f4634b85070a92153c44e83b9077e37ec1e88697113a141c2a4854f084e0f1c1dc87a487a31a5c28385490a9e109c1e846978a96153ca0e86970759227628385490a9e22746db83cb1bc5227628385490a9e109c1e88def09b60f4c67545078eb6227432e889d0eb61984559854f0a96141c1d6854914ee2aa46db4a779566153c2a58507075a35ac44e80c7089a19042a483d90b1633ac21480db01ea32cc01382370b9a213c3c1806b008a011c120489d9566153c2a58507075a227488f8a771b6e37fc1e586591bdd227644e8ceb0cb20f4c6f74ab38a9e152c28383ad07720f1c1e283bf156a2acc32c889d223e372a559c75b1566197a55ac3bf078e0ee43ad865d156a4d346714ab58a92153c26d8aa919dd2ace6dd87a589b633ba283c7a50af615fc54a85070a96143c27f8c3a956300349e045078f4a15ec2bf8a950a92152c61a850718812aa6a1d8428953b36fca288d7c8f4b1a5c44e87a514ee37fc1df8dca94ef0f5c1e28db687a329dc1e883c51bdd29de6ff83b91c251e962ba857f223e1e9244ec89d1a020f1c6ff489d87ba0f1467546978aea152c2a791a9075e455434b8dcb07ba338a34bc3d707b2340203bc00f00ed05c62cc8170801319a42c687190be61a5c42f87bb0f9a0022441c5a5255910e60848467087104c6098814f09610f8e2ca86e907c5204e3f987ef10aa1dc4441480387ba40ca386c43f09611b1e2ca86b08c0f016c53b409b8136181c1304487a54603ea21dc7370cea05dc9084171849246da098c4af197a1b1c16140eda33e15d492d91a90e1a024401d8cd5016e05c429380ed090e323a000c001000e04c2046c10908750076046801c86e3078c1b845d38eae1bb22e8c483089d059e28f855d0396059a2b1c5d30ac6174236ec02526e1192e32586dd0ba516e62dc889c809716bc025827b0726200c58840138026204a2eac0130ba92a6e00992ea8547004c15143fb80260fea1b9c01306e513e600984f89303004c4c04977802625da3d2c0130f4905be009816e915b004c45648b7802622da483c013120d1e4e0098792864b004c19245558026155254cc01326312a5600992409523004c8fe4a8b8026470a0dbc013036d2a1e00991a2829b004c0a6461f8026187a039c01300e5007e009801e8b07004c2c14a85828a4a1432e4a15a2ce423229bc5371785227e009914d0c0a0fea37bc02f14291a76203869c8cd708bc37b40bd8e0a19aa050c0a10179157e20f855e8d7f1afc44f4a81811e1a3201ac0351a3d29fe01a8db894fb00d465a4a67806a3832532c0351c11298601a8d8294bf00d46ab4a5d806a33b252dc0351c21295601a8dec94a300d47024a4b806a3852524c0351ba9188e009923a8c030cfc31140bd8c0202f2522c41724591f6628b87d8947b14244074a37806a369a51ac31506c11d16382873e82c7079403381628e4b1c9422c845d1ec51c967b5847321011c8e39287450e4528be18a807e945303449a84a25834e024494a4a218caa231a1c3d231070d287e620851b14e121e60168878943300b40848879a87e0dea281c5af0a0521de772902b07b6410242cc5930c31211e05182531da51c8636282f68dff48040e880b48c4f386479290bf07923c621abc3570eca189a328c847214e427c1df90ac8c4f189c37f430b83ae1012182c6310cb9071e00d865c82d70c141858bc281bb05ac37c85430a161c8443c8877038e216406e8650942f109432f4a15835645d221ec5450a8610f2508c23f044527ee8b5837a93f31d44377420f8b5e083a4f9c2ef044515e60f69314802715e400949a581ae44b24cec31106c1265e18886c505ea072c8cc45d58ae615f42ea87a492e3126c336491f8e5a1d72451cea317850c8e191853c912b0fac9fa487d8cf21142286c4ff0a221434540471389ce1c4a438c72f273d210e2fb85f90eb91c26384836486d3166c33a86b081930da406448418e4e1cb424d482d8aea4e3240ac68d0eb90dd60a7837490271a6c35085828f17073414746498c9219343c54649a186192486947ff85fe2dc23eac7d51eea11c47c247d588e611d485047c78dea44e23e0c6c30d9e0c5a3decd731fb11ece7c9846d1f191ea623984711f590016134800484ab3b84379400584f617cc4ce800504a91dde12393308ee7018c102474f80c62bfa3a0c48f1ffd1c260e682908d4b034406583b08a67204405d44f78cea268212bc7570cc1002618d800904ad13ae399935489af) (ReplayFast.packedGroup 6 0x99613284ad0e12167c102800f152e4e0c5088a030066233c1fa88d10e4308ec1b042658e12167c102800f152e00cca0f84ad270609941388e431d66247c11d883f05a2056c4f0470986c208ec38444ad895a1c840e884ada3aa15d425686650b324d349c1823b048e273c4f989b311d60fd44da44ada3aa018c01c8811016e475403183910476074202dc05b0959284678282671ff5280e78582672001267e013858b214924e631087010b051bb645b86ec91ef02ac05388e4897312fc25c862091b323dc4cf88d9127209d485783f5213d27ce8008269215d273e13282731f62402c4dbce7107ea40124dace9904d239ba4d9cffb04d2427a4cfce9904ea392249ccf0b07ea3c1248fc26504e23b1c76e8e4307ea3b6a47bc27304e21d9e7288f311d9e3c5c1fac76705320fd2475cfaf04d23f3246ccecb04ea3f32468cfaf04ce3b2a2fbc63b0bed233e73782671c91231e2e9932a913f09cc1388ec302b6394244dc59f264121f62b9822290eb16fc4f9485190a209cc1388f00907f20fc13282711dad214677b827520f9210e6eb82751a9120fe77b82671fe9205603191d483ab09140ea481392220a323f5c1a3033a07722fbc75700c6006c2fb8aff00261bb23e9c965054a31123e2c55109991d9e1fa82a50ecd1c7e30b854b0e4e1c7a33dc8890dae19ec3f7470986c20c5400d87088f4b1b5c238881311111e8e175868a8f3b10e42c1476b92c6132c46443f5808a16ac11b80270b163a1c2e6829707e91d7602285ab27691d6e2c993f68eb309f405b4721a40202e238fc3870b051c7637886f30b3622da0c9cbc303262742387c72f07f116ce39082f70b66178a37cc93909991abe41284cc8d2f006454d468b87a20b0a207cbc1176e103c5df467b8ee2158a256c4ad258919e624289f08ce7104c95143bd9dc640b41de902a84ff2dac5858be504fe2f62274c4a709ce13a4338c20f0062219232bc3eb2479193602c805503b9192e2c493ae8c8b047434093de8c0f011c11c86068c7b162488a460782b6009403645cf8b22493a230c47d0fd6474c665445f8b9e117c7d184771f15117e22f84611f25173e3458fa68b730bbc17684a10afb025c0ee45678d8a46d20d6c1ed02e60d3c0d642b995f6183c15c454f8d52153c33886730cae083a2a7c89b0d5100c601886068a9b00c42dc454b806228822a4c031113d130601887c4897f00c442144bd806221f225cc031123d12860188814829300c40a4449f806223aa234c0310c79115e01888f684fb00c413e444d806219e221cc031118d10ce01887a2882700c44cf43f9806232ba1f1c03122e10f46018867a822f00c408b43b5806247221d2c031107d0e1e018921286db00c48df432980622a2a16ec03122990b660189152856300c43874289806244ea120c0312265083e018875c83bb00c40ee41fb806219e414441f783ee07ec56c84c115ad07ee26384bc83ef26cc4da84b9136d066601881992275076e0188607073507560178dde81ff1dc49d840dd82ba0312063c71d0972131c50140318062278401885490a9a50145dd40c58b222aca044c591244901a61b681f7011201a2046c6650aea4752024c57d0d5d00c60ea9445119a511404680c50eb2031c3758049048208ec07f91d7062e0b9c018408da88a03740468f07194102362a5854d011a03746b0942b288a29dc56380c51af211d40ae9383092e280206ec1db2706511453b822b008a2b1c062808d0a9215343ac820f01ba031c37582dd0dba125c3c284330fee216c54e41dba706083c9c1944503b63c1ca228a77018a02341e886450a9215342a58ca328560ca20edc20703b61d6c1489383288e0f4432281ab288a29dc062808d0a9a1d642a581fb192a341466b8247115650ac06386eb092e1b5c1168adc83f751140fd82b1076a3c1c65983c319550ac6a228a77018a02342a687590a96353c64f942b048e22ac24b80c70dd608b41c341fba88a29dc56380c5011a099c13d8af3092e10cca288a9d03f60f6c12392850d2d083ea228a77018a02342a6854b041e3634a159222841f5114563808d08d211f454e4185845a06120fdc54d0a96328ca158cb88063511456380c5011a328c34b8cd7006235820e7c9cf041d0316a22944707a2191439b82b107c6031c22680c50cee1e740fd8a1b1aa61ddc6b98295117628443698455039e32ac650858b045a0e920e7c1cf03b603ec0fb80c704662b342a788510212162c6df42b18d0a023455c944706760b643e9887503f60f443228737288a076c2a481cf0a962ad43bb8d731946358407d815d01c2236446888d30df21d8c38f41fba88e0f44322873714365114046841307c634320ecc243281107567839444830b35fc42d40dd919a5112046c08d0676511a046d4470f4a0b3c1588ab907a219140ec8759011a0bd46cf8d530b46365406e80c708ba061469b823f273a22720c2cab907a219146a98d9507f2127c6c840dd8b8a15242a687590de20b82046cf070f4a23340ea85a30402073c0ed8d7301f61e9409080c507a2191439b8d53018e113408381fb0a92089c3ce8a11159a153c6558c8d1972325422b858b0cde0dec3f687ef102e1dc421c808d0b9e192c2e684a1098612fc32686470c86286451c88d3030a03722a7c54b0a9e011442885670b16161c6718dcb0dba)) (q (ReplayFast.packedGroup 6 0x7c416d889901f60cec157863b06721c443c588e10426082c85448c193ba0a9414c88c0908746ec7e044498892210a479c24f070e09fa468c3150dd90a1e01e92ad285e04ec2ba8019021a043c13082870671210e7e089dd024a3bc2254c947052e2dba224c2a5053241da13fc24f0b3e4e8a139c43923b102c613980b11e6109ce13382752015037e0c680d30f162344139812501be28220c6c0d3031a09fc55b830f230a00e46b98567017202dc0f6827d02aa1122178c36703960a1c10782f1067109fe0c688a123ad06362a9827f031a052c13f80d3156e02e41a78579108509fe6b9803901a607c413f91cb23ae47549a693170ae6018c951873b01761dcc54c809104fa0404254840511a2109c47386b901a60a645c489d71cba2dfa13fc0d30296475c98b88f3080e26d41a788d104fe31145fd8be1037e310a13fc29904fe2e2c5b981bf171126d60a58039056a475c06991d50ae623cc0fe80f10aea199403193171ae64a8c39d80bb06aa1dcc345809106721c4425484050f1623441058c4518861364504420b82960cec14c820b171512a61cd84a9084220fa479d1d7262e00e40f8831d04fa02ec0d581a50ab61ef433648d196c20a645e0487d81a63ff23e9c64d04391e2e52c829914e51dae0f581ae85d70bc4175824e855f00f4157463b807a4ab42ba8e0f04c116e6398820e83fb03dc07881dc81a7034c2dc81fd00fe4a0457781f11c3a006c31d919916a116e60fe92610b7218cc3b545b981a621f2250c6c9041d0a1e3a8832b05e908260a582090e5e0a3414780550941082642e874f11e507f6069918b041246043c580d3249207f2142c35d0b7108263e9878b04120a1c32e80d303f9082614287d3011e0822142c78b01a60a1432e887d83fa1f4e06989828f4f07fc100800d10f91e2e06982830d9a185c10047738e7645da250c3870445034e0698633094249843b5d27b11aa10a43304131a30604c2390c7390df511e623c845e8e17117c23e90ea8df707340e98daa8d2f17e431bc70b0b0514ce6208533188d17de4c586cb0b0514ce2658a0c89b304943d344a181a618cc0a5865d0b3e12841a88a2289430a0c924442f8ed6257a141c59f27f109c60df8c3e84b723445e140d38296034c138825b050624242bc87d286a73fe41349096850709c40679281102a36ca139ca2b04ea2882138c033047a1dcc146425b81a6052c4da824f042a09c498a81c9039a0a3c03185d3110e096c8ef835484e3006c3c5425b803618dc00985d281a7052c069834f04b600cc11e869684b7052c069834f09b246042bc91cb1212210a109c6fb042609d454e90ee84273c6479983f51ca5034e0698213049e1c8406780d500f1084e0699383121217dc0a5823d042a084c04082732696168c102800f0d1a0a141419185029609c45d8820f087222dc361921f04b6499c8968355085e43ec39b886a84e72424069823d042602042fb827304e21bcc5d8427184e2278a139c90901a608f410980810bee052c956857523d2006413183510de609ca07fcf171ca23cc407f8f1a84e72ec41398f0284270a14109406f82ba01ba109d181007214ca069d3830bee052c11d831500360e4404080d3087247641a88737240a046a069c14b062a006c11d829101a6128434683910102084c37a8f07270624242fb822704f22a6c13a88d704e2288401e92ad0d2e15cc2bb83510da209cc24e83529443288451c8e5f07ea3e4254ecfdf21ae0fd47574a9b82960c5400d823b0522034c25083910102084c7839383121217dc54d8271145728ac5104a9b8296006c14880d30d1a075c37a91e9255a044c2b985770da2235c258406f81c201ba545c16102be397a53bd1f102be38fa51ccec104ea3ea219ac03906691a5e102857500c61a5c1314a2b9c7e3aec1fa8ec089b313648ea4a219d6209d479f4721806608f439082049437045c9074a11940609d49814a03a3e2391a221c4431f2d27ce75d8ec307823af24f1ceb704ea3dc237dcfdf04ea3b4215ec6fb03ce0af24e7c9cf08f211ec84449cfa10611f4849489b88ee3db22fbc59f02960814007889b136a17dc3c5c78b06cd26d611d831500360a3244dc89b06a2361a4d9c9411cda05741338e46929b11cc23a846f21a1250675b82671e89235e2a6839a8d9b167c9fb46c98d9a1b242c1444988920a94a0888d684e309c448f812514e60a94472435386a6436248fc8c9054a28223e9c34f2396210a139c27304e21a243e9484384e6210c13887d3037e2fec152894c81ff011c42d93ab0fde0a9407f48eb8c06083a470ca63178a2f0484e8bb689b315d426c48d99786278c468c4cb1791233e372820e913f11f423d90ce90a317f42c1484397c20a944a0483f892e1f9c6148c25099628020abc01902ad1c268b4849a84e7258c1528c42812f0cb404b8d8684e32f04152893284cb1cbc107414b84ca09c438482730b3246c48d5800f1456052c130860511fe0db41b0427384ca09c4139881191c21972139c2730e1309940a287088e43018c14847098e1209c4924470984ca07f48eb918b230112b62cf862084e709947fe4271a50a09961328709095a28ac04d9383108612b413287210b32092442892ad115609cc138889f1d860b444f047218e42091c1b047218e420994256938311b10996132824906c1) (ReplayFast.packedGroup 6 0xbd203ac32106ce018c0a5801b039a45142db81cb0b2617f42c18075052e0a1a03ac063228a16dc46a801b0ca6178403a849f05c10c8600d814b00c6164c952829786a24fe206bca77140501d632986590b26237c06b840100ea0c82143c26311c616dc478401b80c6006c0a2427586a605b200dc01b062a0d4c031801b0bbe0a1c1fa92ad115609d448f401b80c6092400d829700c608fc316829087eb018c45583f4852f018c455806304920a1c1a988c10882018c2cc82968883018c124806307eb08fc15ecca723a90a1e143806306a645e415e82430dea0b5a15ec28700c608fc1f34297a55a09d2143c06311560af212cc353052e0a1c2658258850f0d4c1fa419383260a1c18487fe857b018c15e88cd0bba4ab413a8296850f0a1c4ef427584ea2842217c4a7041d0af61a9814b1f96018c2f0801b223e052c1ab81ab034a472c15e8970852f0d4c464829713ad0fd64af829717090d5e05c835380c60cbe4668e1c865b22ac07e4301924a1c3c8de42f387f2466a178c1a50ee509d653b827515150bae0f88336857b165421c86aa85631cd439c8970816302c4332832d0afe20b40ee8299095620fa152c94d1f4d040e18e81028533160c36883a501620d52112c593117221743978468803b00dc00e40d38b6a2402058c20f056218da03ac6971315018e058918b01a601d4112806284ab22dc375407581a602c403a8255265638943bb8e0284ab071c069407580ea034c0588247006609542cf801b06ce46143308079039a014c31084290bf6101203ac0d3044a071c058807504ab091c12a421b876e3c7a069c0d301620a64517821a85334c5c069427f897e186a0b7c0af02dd034e13f918501a50a1e18089d281a7034c766425f8c0a097a13fcf07016109f644282e084cf1c447ea4225a57602c210dd42d0b461bca0c6c59b0a961ac209dc59b271d040e13e80ba81bf10e43a540638cba006c031818c816302c406f80d3027619740318103062a0802081c18f0ba619dc1008205049e00344cb8102827702c40e380df8276037c069816c82af00540ab413b8162034c0a5821b0e6a1cbc30b861511a2006c10786c9270623cc0a5835d04361ce4a0f855d0436052c05886150e5e185c39a88d10036083c39c813b0036113424c82a4843702c4069814b044a195413383150296034c05882250caa099c10d854b0e95099e9cf827e84374e0c14382990b3e18842bf85fb04ce086c2ab9189283e08140088451054b037c06987e712b20a5c5bf421b82960d3c05882250caa101c30480df01a60cec21484050df613f4299821b052e10ba10dc9d704362e12133d39f0162089432a814b061e0a1c107859f0c4215fc36884a704ce0bcca0f883e8533052c069830f050e02c4112865501be0d542cf93f9040a004434583391f920a6414b89d717162d845c18a59171207940c8c12503210a664b2893311ca258c26c88c884cf4e84133427f86ce093c13f859f039207b49fc82f106a90a1e2fc84ac84bf0cbc12f425d889a483a06fc0b101be204406f825d0161037e05880df03d628a4069814b067618249a680fd1c421ee46d98407084a032c54b859f0e421bec10082050c4213f425c80110bf209a419c8e1d262e09c61878533050e2fe45ef8271177d0a1e143821b13ee27bc0df8a0a8437132c0f3821b17f90a1e5d98bb7057a2782134c2eb0d15037e05880df1022037c05882690f722a12134c0df23ad089633082250881099e46b88710735037e05880df04bb197498b801a831b1afc0c740df8162037c07e84251c42052c06987b90b3e08140078011152e387498b830f0d1603fc397820f131e04ee54a86cb05c103fe1aa939f0d2e0ce206fc0b1269a205432e40b181a6052c0c680df03da0d3c8e58151027646640588ab7108603fc50a830f0d12084c460830906a64d2c4d9413b81be472c0a5834f01a602c455b8843041603fc2bc8a15037e04ec4a9829716f104ee1528299124102c643e80df031a07b416d8e21113203f412e814b01be472c0a8818d03da034c1a782db02924e0c058823b027609d41348e431db60fd4763425da30a109a09dc14b01be06340f680d3069e0b6c0a4823b01be472c0a8818d270602c43b38267136e3ec206fc18d01a6052c06f825d156e210c187828706a2084c22488c102760c2450a89970ace0abe33b94331fad04ee9c18941283e00f4956934b027604fc77c8575003202f41d9428781be034c12e8ab7061e06340a5815106aa03fc30882af142a265c2248287064e3b0c1338f4a855f2adc18788430296112446082870612278a12ec0d31ffa228406f421384ba097c00785750409082e8b284a881bf034c06f915f1e1903fe82e82a5053224ba06fce1d01a63ff40c681f101a60b6c0a5820b06a2052498b9383042602c411d82271c42226407e840701fe1e2c06f82af269602f409f40ffa706191c07f4213831a03f471081f105b62264213801b01a6052c1a880fb0196101c39793f5041e1dfc35a878b055e0a641098b88855f2fec60d8b87147a30da109c29916e62df45c1850906ad082e0698ffd02a2089c98b93830476082c41e80ff81be4e0c0c68e2103e20b6c44c80d3255a04fc2b9858508aa076c07f80ab0f15082e11d938302a2037c98b801b0296034c0c6827304764e0c1aa81511c42))) (q (q (ReplayFast.packedGroup 6 0xc1c95f801b02d6282c0a2845682d7006c183816b03fe00f48f54307a57e13620b5c30902d6282c18389e08b7f454488484af096216fc89e430986122b4226cc1450de511ee161918306e90f4630786d485fb0b8437088a30fc205ac18382fc854b0a941e8425f90d61a744ba90cf07aa3c4a10dc21b04be11ec26c461b8fb22a0a302c47308b23df223dc3d90fb5062e0c588b288bf00840a843a584820502196c32d08be11ec1d2460380362a82155c01b055517fe5828e3113790c2655d8309136117de00d90948bcb2a8459585c91651118e73284630191110e4f9844307920f6c7c3437f80360dfa2efc54b07590466660857f0e91045608c811503b917762a583b285fb0bf44fa45db8bb63b8c401902e8bb7176c1eb83d91dd9176e82883db1dd111a623488768bab11ac2398f548ba7241c71245cb8bfe180c1b685e48b6f28045dc812514d516ce41584388a9717fc4754533824a3d62281c71b14011406016802b1d69136678883c7216d0d7e1af849489532c8c4e184c316551286038891c893f0fac9bf84dc89330734202446988d24ad47764469878211a223cd20f0fcd11a61e48ee2829f12d4257814f0269118e07182a71219118600d8af11abe2a8222bc83b203a1b5c81044498afe2622220d03520860f0c777443b80364aaa1fdc6e5097e0fea004c2cd001110962338a18884706943de44018036444210dc40704350fd6016846086e3120421d435980360dc2118c01b04610c9e23e87968553006c15442c589ca11fc2ba83b3003215dc2284263864e15dc2ba82c504c50c0e1ac830285430a843bc43d38042382a1dec2331d0d019600d806486a74b441a98a82838b07141de903b07863b9a152c46b05490f464a687b2854b11c415243b9892e126c29384528323077c0c8425f8436436c79383c32181086e12f821a874b118c23c90cc87370e6c77692751dcd0e6e1cd902d07b6412a1cdc3d5079e40ca1aec44d096502c633480b086af1b8473187aa86a7145c28d8c6a865f0cbc72683c11ca10cbe1ed83c31d490cb6875870b2192117a13ac1170979086e13a91ed04350c8630b8a95150e262a009c5e10642004c196831e86431984190866280274c742ea88c7074a004a196c6170c2a1c7c37643218c5e22b2010c0211c390c7e95d824e860317dc107407582b22d2a010c075062a0082172c6c31239008601082e515410bd604c83ae85cb01d40109323123a089c45742b182a605ba155cb2113b22c9a14cc439268d0a5e35f86a318e61d443608a950e790a1e382820e80eb008499190948043008403a928484eb43048f68f1284e3166c354425f87a60ee41e58f0e84b310e435440a18d96170a010c0210142198a121c5ab0f623422112c241022e125a111c2330eb9086610081ff0ae62afa050c075235a0282105c1ab24ed03fe22d89cc81630dac28140a1865a008605080ff00421b1403a82010b461baa050c0ff00ea176c100402180ea475c07f86d3084601d400d864101b647441058219040207fc2b985850b460034010803d04460e6c91a92bd0142052c7f386bb0162172c42787830fea01ac1198fb50c963cda10cc0ff00ea4cc4712865c81ff01d48eb80ff05b6108c105931d00ea109410081ff0ae600341cd82e4841701d40a242098556006c35b8ed8829312ac24b40ffa31601d603a91c481ab086430a8617150e128203ad31701fe082431a80ff269a01d407f820901ee10942118039056a4c7406a87611c3a47542b9857703b60c3c0a480af063d035607f807524f608242128423080e35cc32e84a509fa0d4406a80bd0cd9035610580d5099630645c28bf9101e30d2105ca0513ee275c40789fe841303fc01c85dd0409052639d8ba106a903fe104814901fa167c3dc8659084a507c9c182b10c4212fc2fc8423080e3884304807506763874102801104d203fc19c8db30df613f41384209a57605220e2c3bd079e0edc772416d8b16161c819414b803639aa0a4c32f263a052407e84251c420b6c0f8865d0ea619c417241499e0e3872058c5a70b5616a41cd8fb68143006c0e2407581424d3403a40a180ea006c05080fd0846167c9c1913927fa4aaa050d2bb00eb01d43199235047e197203ac1f11c3a0c3c03a8acb0cca4cf450b865f0af615d41a7835101e2452c3b980b080eb38740f880750cba028478382da80eb387418781f10136097c00d85dd0bae09343e782db1c4203ec50b81490a020d3c1a8857f05324a5c29c807481ab2ff45c48c39101e307203ac8ef1526287a031c15f02c2395a00dc14b00c60d4c00d859300ea05b455b830101aa082c18889110411082e06a816d06a601d40a5806300360c0455b8367039a0a3c3ab874f0e6a1bba0b6c0631156035400d8063047e01d42c9881301aa006c0a58063047e233403a859306a6230411293150af2072c2d9820b06ae018c466835300ea006ca0f89b305fe210a06ac01b00c601d43ad40978bf6435203ac09702da018c03a801b0b2609d4931912501aa232a0b6c09706a601d41b381cd24c605b204bc07500c6025c1219125003619640a5835d0bc2450412c409780ea018c1b381cd24c646142f0825880eb006c0318593029601d4190809706ba115c04982971b0d01d6190801b0bfa018c329859306ce072c0e691450b6e160c1e880750d92) (ReplayFast.packedGroup 6 0x137c360883714021834081835303060f5c1fa41038d92096a05dc08b029647542bb833b00720bec0d5835503e24c54187810309fa027401080f106ce02ec04782670a72108409c82b911c23d6482c82cf202904e600d802111c22cb44e18a4f16562ca409281b88117052c2a9808b0936022c913813910921bac33641398296475404584a5244e15dc2a980f101ee1bac8e5830f09be0d4414382c104ea1f9c09c85050d921312045c14b007206ac39882ab0a5602ec045918f029600e405d823b1d2a0ad422a91d50aea16142a982270042036c07b81fd262a0c3c0ab8149041e1894032863f212a086c16388a30c1a049435d8e56858f00845048359140d0aae0a581ab0e2a154c11382c724d60aac41b8a6b14022ee430681251cae3d5c3d28f5a858f052c0d58553004203dc98a819b106e280453586fb0a662ee210dc99b0a2e29c20a5c14b238905ae0c38f168297052c010816b27061c22109c21b02ba110a0d6c36b008e1dba0b5d38302960b6c71081f111320bac0f880fb0196126c28f83af08d2086c221801b02ba270a0a5ce2100420d6c163876b22d20d6c0f587af17a206b42bc821313b6006c0b5814b106e30c21add1c5262e00841ad916924de0baa1adc0fd17a20b6c33681f3084203ec06684df0dc20d5429d871111ae276c1ad801b0962139423446e183e603ec07e929d05761b944ed439d8476475a197c6c70e520b7212fc54d0739086e19786e080bb14d410d825e803f017400f470b8b3e187237dcb210c1e309a024c57300910ade15b820e86bb0d747c846eda0aa3aac1158fda86bb0b5486b42f589da0bd215ec6ed057a0d741e490ba8ddb44841ae8f30866f008419b46918b121a42284c50916951ba671091810fa50bae01082ea8163041c05843f5a066416480a83f51eb1018e0ef80628013409c8299051202600247f246e5803611a2278c4f1075d1b8e80280851e2d1b867508e9d0792392a36ac5ab23fd04c665e81308da302e40d187588423084437a46bb8d764eaa31cd3bb0c711b267aa9013059e414a360c01b10cd067e05c8037033d1aae2cd88570d551ade5868b3f16822c0c0df8b168d63295c59e42598b360962357ce4504663b22354d02d08e63d4a339c6e9249518e601b8140830b162c0c2457d948e131c4c9435f8e660d7a27dc4fb1ee9114e3398ab0830b009c0c24005845a0012136cb4708a500261368008814318e4050454f8bf215f207fc66701fd07262ca854e833307240cc41858b56061209cc01b108904de09c8137003d14262848a528d4f0294489469f8a421d1234ec7c70135131626288d8885f120c2174115822a0afa2f6d109134a17b2347d1231dd51606126918a8927014c4324453a77e0dca0bdc17b26d50a2e249858108a505ee930828b0f3615cc0bd460da37239e2069c0d300e222e22c0c5810935064e0c992888a2f132c53a450da1f2106420a895e877308941dc442f889a10ba224c49b0926044c8f444098d1e1054204410f889221742cd89a115fe1012086d1770c1a043408781fc8a0b14342828516851749843cd8a91112e0a2a33fc23b235d19f633e9279208d19f63e88ee307963b9a31bd3c31a110be6a1791e9021a0be230dce571cf239cc1fa8e84829b17340a0814d02220be22f6c881043a16ec02a84048bc31b5c184417d82fa506a050c395014112ce1f384b28baf41c41e18ef48b9b003c9a4457d8e5a19f4389442f92aa139c217857c8b074bcc359867f221d005e00b93e88afb113422745178a1a186a199ca011592019c4ac4177a82e17b419983310cfa05da282c5050a2e2a3a27dceb907863de21f3c7510eae0c021b3c1150585086e49d853504350d761e183db21c1067e0cf875886470c8c3314357930213ea191c30508510bf602285ab0b050af679083c11e29024e049857c84df0e5c1cc857b27ad015e47b80568337006c4ed4041a30a01020c9c00d236105ae00d8f591e8609bc75a40eb84f60ef2051c9cf1ec6226c7b9409788721c9c2a68a9480c7078446940418082018c127816a80c717840b54041808203ac17e824f0bae164c329865905c2008484a801b06ce477419092ad03960734031835d012e028a075c0eb049e0d5a075c0410cb2164c01090950036406c95680631192105c50340418d2e093c2f0909506461a5c12785e10cda0b841b381cb07ce47741b08885194e008400d92ad00c60af40c98d6900820d4410980ea8083066c92a804081d7006c4cd884713ed028e00d899b01d6028c46443238d2e329c12785e10cda115411385cd2129010602083230c6d173600d92ad203239d480f8fb31e9a163c26c837b008a28ca2c1d20b0b990bf61f382fc8a071a7c353858286bb034c2c1897706b9112e226844a818f031c28144c59786131426489e88d3321a45524697a30a05aa349cd591555018e03191ea8ce302ac05388e88ccb23ec0518a428c9712ac50d42f78f360bda02dc05b080918ee39b853c8a93008421443078a920c1a31bc70d0a7118d61fc858285ef22141cb8c750b7a0bda317c02101710c8e24b849b094e0c8a075c8c91336281c4ff80eb141909de00d9033204609dc77144d9804e00b472c44578fe60ca636b86ae86131a642b2869282c71e440b143078dc60ca421c86c682d705ac84a816b123a1b0c95f86ee82d7)) (q (ReplayFast.packedGroup 6 0x2261698088870f1cd43998f7e86931c142d843418cc2017432f42d98c620b02145c0211119099622a847880f301e41274059a7063e4c16c8fad0692099416c8fad1eb60d047d5864727063e4c02c823705160f341e083d71f3a3e647d38387030a3d0411d8ace86834e0c7c982d91f5a0d041a4c3db1d890d064558e6106824e0c7c982d91f5a163c1e683c107ae3e747cc8fa7070e0dec3fb8785235a08fc1248348832709240c9438788aa1f9c1aad35b09ca15fc15d84511922045a1a4cf41012a3dca1a0d3831f26009c132433d81fa258219cc599075d013607a804c866303d409b431f87d6137216cc59f27063e4c02c934d1d8a0f0c30e85fb1f3109961328e60852f08e436f816124190a2e7d580591ee61bcc36f81611475016602c8fad05163b149c183db1f250a2e2a980591f5a0a2c7cc83c11f250a2e02c821b0cc621fc32e421b8072166488f821b0405016602c934d1d8901661328e6100420162133c58b046e23b41c742659eb6019400d88ab04ca2ca495d865c84cb3d6c4558fab0c8e4aec7d6419f805e402209cc3eb272d02860b089c280b33d6c00d8de6809f144c9f684050ea213d2026c5ad26ca013402787ea80ab2d1c02a80590fd5025e9c180970a4a4d3405086550c62019441a81c48143025c295872d0e721ccc30b805d00420a5c3304097a39601749a6826504ce198401088e70852028402e934d04ce198401088e70c2e04e404b819f068104e602e934d04ca099c47386170c2a04e445b82e0833f1cd422441398c2e18541f1819f0b8604e2133c65500ca19f2132c23b0c2e0994956884084cb185402e83390a060e1c18f41a5a26a099c8b1419f84ca0d5209cc50305b1002619a8008816f040c5954009817218e48c481a7269618e401b80b70122067c9a681a50cb6475c00483150de500269c1934b08aa1d0c9568577051605543598331001204e432840098e8617fc1d0801b001104e619e834902710cf66b6833d181a27f42658c1085171d0c4e38537051619441a49417067a27f460884c3180d01d62978074866305cc2c18330829721d40a592a3230105ae0b58f90890f121c43d8a40890f049434144538fce125c614414b8ea20e1c0a54427887e147c98d44138cce171a138c3650826276c010801b10ae09c4943859f0c4217ec8e78a3f09c21102209d185062a4a121b2c5610ab21ce41b243f592b2105c612405d87a20172178c3e7095d0b66151873f0c410a8e2fc893880bb4e0c32c859305b2188415182f10e5e1c14396855b24b247d48d8849b036a003c02e42d9804212fc47f86e7050d0a8e2c982d907f20a8c2f443d1a706086a1dcc47d0b9d0ebe11f85e687131bcc34a42458bd648bc020413b8e6a04ea105c2452315002e005938320da0e2477a8039269a41ec1eb83c120ea082c8384389813a4e0c836800b07b60f642eb907b20ea167c2fd93b88017002c1b04367947e1ce422f400b8016405c7838e8f269a3bd4070801b250a0d4c487400b801600e41b5907906ce4e0c836436b849246c21b3c00b1e0e0d9c05791d686cf41ec2c7800b1e0e3a3c8eb823b1f86405c32383bd066a09ec7f9400ba0f6002c77a435b89ca1e82156c15d08e60ab21acc01b0ea90d4e12380ae84bf0c0412f429b95e20a6c48742b18bba006425e421b8492086a024c0490b461e720d9c2b103650d0621882970e061c041a087930bb10d0614b870506820b8214bc431085218c439e86590c2a0c0414b82e0868310c421486310ea22a1c38181bf072a075c20289e707650ce6a0f849a80b7075c02d432b80362c0200bc5770ae6005c9ef42598e660962178c5950e4e185432984390c690b6e20f9148858f4624160c549084d0af6195835480270c5400942b782921ba2086c1a702190666078819903f90ad626f8fff239d0aae29789be803b4c5c356801c85330b7414c428780fe1a5a130c5b513a9096e08b813482cf147c21f81670aba1d44886421b847e092c0204217859e376a0f9c521283506fe1ca84b481430284190414b85de087a09bc0b921c610c208dc3d10d25033617782b68197033424340bd9c0e1bb2057d3170039022e035920927c900760458171003a03f4045941f011602bc09f81eb003a0cdc00e808b015e04fc01f803d040a36cc2ba86a5239e3ffc08d40af83e2007419b91cf003a022c71082db015e022c01e82050aea00744d180bd2302098205ec08b285e00f41028575110608ec00e82db1c420cec203802115de07c418781dd11321a9410b80cb0e0e02f41c484490b721ad43728021160211a4313814b057a038c36b87690c862c4c5a78e9b1639032e710942f11060d5419c82670ea2032c29c8448819747a40898ac1007a08142b982db27c612dc37284a8815f104c6d980cb026d007604581bf0ee6007405781a710920c7422981370cd906fe0df808b006e03c407b810d03320774057861f239e0b820dfc2f1011506e629589da81170924045410183e60344210810082af04240d6414b95ea2ccc5a58509101e2c620a4c75315024a02045c14b269a022c8e241398682270458c84cb163902ee24d87eb0c3e0ee2045c14b0aa602ec24d808b017607c498a855b0cd9022e05d814b0aa6126c045410396022cb458581bf1629022e0a580f701e202ec04591d50aee154c98a830f06ce) (ReplayFast.packedGroup 6 0x14d43f5815302dd0286010809b05821c1405086fb1d0502866128a0103ce031c0108c2701364a8473c84070c1209a49308b7f0c521eb433683bf0d8639ec43f820e813739f49508e7907960f341db8e7f1d0639ec1b3873326d21a7c61283f5082a0084613408d87d609ba041c47108e6016202ac22723160154041808d044e4a141ed80bc811b0154113808d046e08ac8e88fce811b0154113808d045a4744733408d844e474474f408381060154113808d045a475c720408d8106089c8eb8e4e8107015411391d723c90156113808300aa475c77540558106015411391d123c24a141ed90548107015411382330106475c764408380aa089c8e891e104660f6c9428fba80ab089c74091d11cf2015401c86af28520f6c7414055844e07fa00bc23b002e080a017c59500ba135c3998aff10ba17e416e88b8800b00149c18f74800b020c02a8e5b243a3d3c0178f83011a3e043238f3b045a163c04d8f471d26212c3dd91170009026e041802f1f060f6c19a8eb880ab00bc7c1858f01063d3c0468f8107b6191c75c83d707820cd47bf8f791e8e02840758f3b00aa08ec04d40a1805e3e0c1ed8eb907823de404880390dfd026e8d585730aea11e4110408d805e3e0c1e083db1ef23ae4048803906d61bfa041cf4f01b600bc7c1808d1cb6020c9c18f7507ae0f041ed8f7f1ef23ae4048803902ca07f430f809b1f0223340e8409b804e00bc7c1858f0c8e138c1118f770cae3cea046c01b004200bc7c188ab069a3e02041c02f1f063dec07e831d01060eec1e68f791eea335487380ec811717ec08086a5272e0f4a02dc2e307da1484160402f805e022c72d87e31e9e023402d8f7b066213ec2fd870a80b70d647c0402f80ba3d3c04d80650c2a185c0458e5b0fc63dd401080a11efe1cb418084b90036198401784fb00b622940f9405b916e271a017c02f0da202e40cf805b0a5e0b02050c3d9077e3ae40cf8f7881374d342cf808b1cb61f8c9e684fa811b022c4558e5a81173d3c04584db1d72038400d91c5121d022e7a7801b1eea022c04d8f4f011a4a1204dc0a11ec10236124823b1f02061479d408b9eea11543ea860508d60e1c1b440898ce21a9c52740819c3a4d2c07780af1b8d01be16c843080d3121c5008993025626b2030c6d904724f92012c15b0111008e012802323163a82011c02523ae008c13b9033119a434c11b80250046427c6e392bf06ba2a7a012c8cd21a6089c11d82471fa23a8402285ab00c2009413c80690419009603790050102091c7508061004a048446690d304763f4402290330036089c011909f011a3c5c0b5806b0efa1e043b68789015a021c85e913907be0e3c85a808b0cc6192419e408b815a021c9af90bc80df091c7508061119a434c11d8fd1008a40cc113806e8103018446690d304763f442d582471d420114819822701b603840728f17218a022c046808081173f4413c820d0f6a1efc04583352009022e13c903300360944419828d10fe42f2040d00500df2654034c7b70f061b72030cf91007a40cc00d82471d4208ec011909f119a4ab49a585770a2a0d4c0048f1701c2242c166906b0d6604440f5831305f224640a686890fd2246a011c8cd21a601a478b8f071d42008c113823b20663f4407080450b5601847c892ad0b0a145436b812d12450186011903300ca01a478b809b0312433c0308737062a09ca030cf071d4201a478b80232066038400d809b06a6242c09288be8047008c7838ea1119a434c6e382011f221454131937b20d5008e0118f071d41008e0348f17004640140fc86e3119a434c0408fd1047640cc11b80e100c248cc44082e7216a41ac0d681071f2246dc2c285150dae022a030c8cd21a602047e89033046e08ec0348f1701c2008c03086e3013609e405980f91f2203fc037903281ff1e043e482a881f308ec03488cd21a646dc92b85151c4a1b5c8c08904816749848699033046e40140fc9281051e02cc7c8803d236e188c28a81050226432c07c80ff216902ce47c8125117902060348f17119a40cc8698233008a008c80280e113ca2652034c09b0306233486991d71ae600e4113823b048e0d4c05990331fa23a84004808101223a5400d80450b563e4480290bd004a09ec034812315d9026e46690d302ae089c11d824720663f44750801b01363c5c6b980af1376293c86b8f91084606ac36b889f062a2cfa04dc0450036038401184a512461df43c091170f1236640568279010e026c85e44a58046038404e801b200a1b8c4ca8deb0159055e0ab8dc71f21055e8c5815720d623348698ea104024dec28a4157a3ae3c5c4668f070402098c80286e32066006c0fc802921a63a8411b80e1015a1e1c88b89951fa219148d790cb02ae42d223fc2330c7911e6930919e88930fac8cf442984924aba1c2c0470b5e08aca1240bb83460244272935b06aa0aec2bf80ba8267061c01481070cd20c6c3ca81328117011c04542b189ca0b8c15842e585ca4252117c22f1e6d0b168c58e5682330b1423f8385001e004408c408f811e45ba1bac37527d510960ae842487c711fc95043af80ba1c7204ac02701290e860e583a083c71d5c3d1405b8eae016a0dfc6cb037d018e0f1806281330264278426980421b320f5c75704d105be0f5816e81a7017406943a183ae192a183c595060d)))) (q (q (q (ReplayFast.packedGroup 6 0x206c38a880710ae17d44288cce82af344c1e18cc882a7195448840ff808611c49a68667127e1dd440b87f310be22243488c93115633e2025c1230006507c68d4003a706048c9a680430006055c014804b1b6a11f403ec5450a8201f2025c043269a048c9c1847502ae0f0c04381730a8e150c0258809074e17bc0a9404b82e6055c00183c3010e151c2a18855078e3704025880b0bea0e9c6a8856d02b203fc6d0415985aa503a025c3c3009617f40a9c59f026705646b240ff8b3e4ff2025c7c307860f1c6e085c50a8e15046a8804b22d200846b2801b1066054c13d8d39243a32a407080ff1229012e6a883c71b82150c3ba848b1b7a36840c382d5026609ac5278d7b23b6167c025831902a218842a7935702a612fc2ab86cf0685055e001817319c233a40ab88090bea333c2fe816519a5055e23e802d017633942a185450a821dd42458cf103261954669801b02a60efc67a84e7041e15342538157072d064e42a847d02a21c541df8cf522d2337416a85e0800705cc2a2854108ea000c6748cf90b2619649d693f7122217e441c8ccf06da1b4c2fa8cd91012057c41284d0800711d40c98db51bf219642c993ad122217e441c83d906da1b4c6fa8d9322d20b4c0018da483270f0c0438dc50cb2164c2a385430a7e4eb448887150bde17e441c83a70da60db44048d8f10aa0b4c184417394ba29540b5c3c314fd048e9a68043024629740b5816fa70629fa0b5c5fb02d6299c0c283d914ca1cb40b7846502e6294428384e5089a18c41d6416f805617ec05d8a4902de1fcc42d8a7d0b3e1f74029825e830b17ec256417388fa119401a895114a105be2a28541065105ae2fd805d0fc9048e0b585fb275a010c2cf861d1ae21b5c12a812282d717ec0b2c59f02b3019400d85470a8a150430e862102a61c141808b2f02af107c5a141538a8e150c2a08b31083e2d2a0a6c591199646743f7856b109904b62a185450a8230d46128c2f07ce4ba2091c5470a82307420f8c3e820b297453283d914fd03fe01088a50a3e259a07cc45b1b7902ee665808da2d624c203ec4571995000e2a28541030e057c2688827000501ee2108c1280eb150c2a0852f02b23192025c5430a8201d2021c0431c7601ec03e8e01008638ec52593831b9a0f64717804b1bd222541f58015068a235a025c07d1c024e0c6e680431c76167c2fd804b198a292c2a393ad0c3a38dc32082671aed01f61e180f88097012c0298a4b0926010c71d85470b3e00cc05d88ab286a01f46bb8e011c6e367411e85fb011a4d7c1f58d4b05263574453827b0dbe2e3a025c0431c7637a42cf94351b3a02ec70080511aee151c2a28d4b0452012c34e8d5c8177010c71d87e31b9a0f0c03dd34d1a0501ae498881d0be9010e6bb8043149601ec70083eb0c12151c0358cc5092622ac71b86470cba306a035ca4b008601ec700809f1b9a03fc525804300f6380404f8dcd26be01aa03dc3c101f1010e6f480bb198a01ec9a9804280f702ec662807b0eda212c0828d4b0b5e38dc6bb858700aa4e12082c0bb00a23312021cdcd008603fe1ed8d0280f715148bd89311a96082c71b40438176331452585470a8a03d4004805901fe1fb43b6838d22f624c40218d4b1c6e08fc03d40ff805a163c525837b07820f5c22a84671c0238bc1aa8e22817703fc6818039020a163c1e08e0107ae38bc05d9276820b03fc68185470a8a011c1c6876d1096373488f8e370b5234f46bb40ff87b603e69c18dcc81db151c2a2892680d7292c6bb83d71c5e357401c858f012221fc05d80b501b64a0407b806b1bd20fac22482f50af607f4018861f073d01ae01385470a8a011c271838d1c6e20043bd8785070a01ac6a582350326367205dc3791496060c0d380590176109471140eb82e60d3c0d840e58a5a14bc356401d96fe00740f880cf262e462c8eb80fa803b03ac06781f101ca03ec70e801d23ad039678380e481d7387478391c506a2387406781f101f60e748f940bd804202f2072d1850cd902f645580af0bd502ce1c780470be102b611385eb00a9024e049868c8143006c578890f053e2ca204ec09d045e395a04ec2350452395204dc28b0811022e179872b0ce501be045806f1cfa026c0108959081a304c3188340813701bc73e8c27013603f420c8958813701bc04d815081173a0c0378e7d079a0f5473c92a11c8901be03780a1015a18244dc802112b2022c04e8e45014a0f6c1e48a6b1cf239ec291925f05c6197204ec0ad0c12028403789b905b6304c0108959080e027495080e91cf21e341e0880d0c560b5c5bf408b814239fc934808a815b02840378e83250e39e40568e7f07b20efc7228e7b012222549cb855f02a102b674180a100de029e1388150814301bc61580a11d06117c61287630a1e25642008b20814330ac3088b2080df02840378e4505d625640538b20814314bc535808b1cfe148405680a1020202e2050cc23182646a405040ad98463914052895902020f4c60982bb01430e8c73d408b94d6028472280a507ba0f1c4ac8e83011639ea050d2a11cf20efc1eb8e7b1d06022c05c406f81364a8473c8c25014210c403780ad0e0a02cc1df83d70a2239ec7418a6b0bf6185c673830127760972059c8db1cfd02b66128c2309fe39fc8e585348143309404d80f1018e028461184ff1cfe) (ReplayFast.packedGroup 6 0x10c2a285411112023c03e87f302c2209426686d307ae365c05e8e26810f009c00180431c5611dc047807d02c238cc4668d9a80ef03d403b40818052000c67f83d719e901ee090803f0076151c2a082a5093601ec612407799760f5c6614075807600a467080f5195100fe01d80430a8615142a0803f00ea01dc0438d1308ea020407a8ca902ba026450e8a2d087e289a04cc5470a861084509851f141d020604080b9007d021e03b8143007d01de01f807500ee344c086803a80ef010c03a80f91b7a24fc40b885f103e1e6433380031b92163401f803b0212222c6d080870826503c43986db1b8a32a46c7824d01ea01dc37b408780ea00fc02182d31b1e28fc1a991d68103010c00180751b9200fc0d58da10e32069c689847502660204296852f168102062a18541169614a45ab4075810200fc01d8087021a026402180b100ea32c40398d1a8163009c0168c9680eb008402184710a8a150403e894519961fcc41284cd0db602c403980751a42343c9ad80af0b95021e040803f0132021c6588a25016302c464b40b587d6098417a82c10ab200c2058c04308e200b403e8cbf007615142a083b9128a1fb43f98cb70eda2094272935b099a46a42ba86d30db60fac6528cad025a231464d40878076010c013888900e61fb44a2876d01da021c0588d1b27923482058ca251309026602180030132009c03983c1128a167204cc0030782330a047c4710a8a1504a1e8888810f37445128d16810300ec026803f8052010c670803f199200b423e807d19f2021c039c47d0a8a15044b58888807f00a4021803f19e2119449f87750fe601cc4448c9280e700a402188ab19f2119420e403f805201cc01f8ce880e700ec272895105c6113201fc02900060f0467f403b808600ec23a80350052297401d803f0086116c0a18a50807700fc0148a5d0006296c021807314fe00ec0408a51127e206c40b880710be4a842468035111628dc04781ab14be17d466a8a54810300fc0148a5d00e60f8c53f4073807e00a452e800314b6010c0398a7d004e02044a28a50810329f404080390782295404884e5016a46a4068918e810316340c181a7035600d451b82d5055901ce0148a5d007e010c0018a5b010200d404c8a5100e6060c0d1819d03560ed451b8719064e298408e837307822952039c3c114aa024413680ef01e6462c08b8072813300e449f88170782217c52a888b012245bc51b40818052297401c803f034e002404080f3051100fe0018a5b14ca00fc1eb8a7e807f00a42a98a5c805300a4001803f14b50216089813c807f0f6c0b7402981a60f6c9c180ff007e010c069858d0a8615142a08db5005236f41b78667127e207c40c87750f861fec04282c107d636c40968d3901321e8445a8c711aa24bec2f98cd10ae209e42d385a9043e08fc6e2409981fe36d4042804301a600a46de82c107d636c41f7803f127e0f746e088190ff615142a084ed0756026429280b118c102661ee8dc10a8a150404c8527026231ec546860b014a31dc010897c826336c46de893f10321fec058d2fb125204b469c85450c9a077444e861f1b8a00cc99d8ca881331504635861116750216069803f07ba370400180990692021204cc03f0a86308c069802901fe36d415d83dd1b82156424b852d044a47a2042c5470a3e148c0428c4f14f2182c0528c4d0042259a042c5230a3e1084044402981a600a41ee8dc0805303fc6da85430a82139461a80ff1b6a0d6c6a8808501a617cc27282e3057600fc021858d0ab211340fd89551a2600a404c83eb083e36c40a98dc502620ce46bd80b11a71026604c85df0956077207fc3c901a500fe021845501fe055c238893d007e37020abc45501a6010c0ab847102b2358c1e48db512a215fc2e68cc082b31154238847517a2344a0abc3e508e203e2099c01b1ac904b62a3854502fd048e1e483db1b6903fe236804281a7000c0698dc9008604b407f8de50266330c0a98e330b2e048a0a9c5450a821b5c37c89308267000c0698dc9025a03fc6f280430a8e15142a08047071a1ff441284cd099e1b5c0ae8e3326ce34b2096c003008611d42368d2d1ac638aa07fc00301a6372404f8dfd01fe330c2d281238006034c99a8dc881ff000c0698dc90b4a000c07f8e1f078e25cc71540ff800620841c08d2c81a7000c021802b08e2012c1e18e331bfa03fc6f280d3128a387a07fc0030086012c71984710a8a150466587ed0fe61db441280ed099a330c36d85811b35034e2a385430b6a0fac1cb8c17087e304a03ac5450a8234a44d5893680d711c4021404b88e201f2001c04b00064e0c9a6806b00ea0f0c1df8cf4810f22ac6494075a83e344a035c043269a4e0c02581330b3e000c091808702a612e407f812d19c2344c03a845508b636f422685d107421b2c06988511b8a01ac6a840758a8e15142a080751aa217d44048805104a1fec266893107161b4c6e285a7275101d613485fd00ae18842988074825b03fc2cf8591078611c40ab85f5199e17f431083650259055e2a38545100a1fe43fd87ed18c60e32099c16b14b903fe6d883c319c9021e2cf81530096000c9c1934d0086151c2a18157085e03fc6708dbd010e116c49f881b100e0e9c2f7813281ff167c0a98043269a4e0c001804b02ae10bc25c85bd078633c4496893f01fe)) (q (ReplayFast.packedGroup 6 0x123c244808680f7151c2a1854522a2314203bc077001e4b0a03bc6772116113c367815500ee0fac25a40778a960ec2038c3eb25f500d6363934700b60cba00cc015006e01ec0018077006a01c424793450a8a006452885430102000c03b803500e23464530810b086e206441185410da61332040c459006d01de00a803700ee01ee1ed8a5a80ef01dc5288019806e0de408280370006005400c83c314a900662fd8cc1003204d203bc015006e00ac001846712561dd43f983db14b6166c0388733078629549aa805d0086299a038c03706f20412035c59500d500ee53d80a512d100de0b78037002a151c2a185450a8200ec6168c2f182a10844ad80a514da148c0ba81ef035d00ee01b80771a2605bc00a80030a8e150c2a2854100f601c46e0818914d229c45378421083e0f1c1ee8db51b920ea42cd93550e0a00ea038c07b006e01dc689816f002a151c0408559011a01c484d8c1314d2049c4ff40718a8e150c04780a514d229bc0388a6a811f151c2a1895d12b2255c038c45d00e213a46de408d8a8e150c28f8a6f182e1084052895c810301ec01b80771a26150c2a2854114e230d40408455087e36f449588191046133c26681251d4502062a0800300ee00dc689801514e2061c31d8da080f700dc03b8d1302de00542a385430a8201ec040808d186a30642938c2500e3000c22e8dbd0cea13940918dc90b364e542aa830b00e102362a185230a5a28146118129177902062a3854301021564291852d182e308c1f883f308ba09d46de40818006151c2a18541186a306429383eb07e20e540918dc9140e19b42cd815f1302233c6c7407b80ee05bc00a85470a82370403d808d01023062046c0771b8205bc01b80150a8e150c0f781af02ea305c040c3eb078e36d203dc0771b8205bc01b80150006151c2a1807b0a5e07bc0d781d302ea305c20f810f07ba372203dc03718aa000c2a385430a8230d460c86fd02ea168c0df84f880ef05bc01b80030a8e150c2a285410b4201dc03d84fd0102023461a8c19185e1bf40ba84f90aaa06bc1ca8498811b01dc00185a123120df2040c07709fa315400185430a8a027c04081ef035e05d461686790961020604f807709fa315400185a10a8615142a0837d186a1c34617407b806e000c1fb807a80fb0bc41fe93c680f7349400185a1266a32ec33c807a80ef005400185a1266a150c2a283f706fa446c33c8455002201dc03e8c971a4a34840408d0b0cee269c1618087a636454461640818a8e150c085897f1a2e027c1e38d1a80fb062465d807b9042385a03bc5430a8a15045388a6d02ce29ba03ac03d091e15641d2407380061a143a685470a86070c0de87470a82305c60c8c130a4614845348c1f014a03044ab833b238901ae2fd935509ae1c9c1fc84f7134205f41f68438809717ec0dd8002807710c4215852f07da0c045364015802a332401bd34b000500be01e89ec805319bc085843c802b00dc670802f19ea021c01d8ce914ba17ec025803b19d217ec014845500d61fb440b892b19e200dc6708a5d008e33941f58895075a005421f839880d700ec674802f19ea00dc670802d0052115452e83d719fe17ec021804ba75a33e2017c03719c200b4014845500061204678892b0eea1fcc0218cf9005e33fc2c7837a8087162c1bd403b806e3384016802908aa000c1e08cff007633d4017848119f233c401fc58b129624aa01dc037077e338201bc029000612142d08cf1266a20846494029805233d452e854708de00dc670803b19f2011c6728c13077e0fac674403b915600a467a846f1862324a01bc9f1000500a6001802907ee3382014c47314ba000c0148ce1006e324c01f8ce5008633fc399803b008e33e201dc59b0cb22bfc01d4047811a34ca021c3c119d229742a385430a82304c6118c2509ca13b42ac932f06ee26e201fcce114ba124c01f8cff078233a418f83eb0b7a0d14107403f8006150439980a7184900ee32c81c910b217e416e40378052338400185450a8220840ae8cf1099e19d441287f31122163c9e88cfe80530fdc001d383008600fc001896d00d6000e03a803f000600a4040803b008e0f5c01b83bf1bf900de01b9008808f00fc014808100ea00ec01b80031c560f048048df4807700fc014804b008601cc0018d2507ae34b2014c075007e00a400180430a8615046708dc91b821c5c01d882f008d00ee0148ce10086000c6e4803f1b821c5c03a85430a8200ec023c9430a3900ee0148ce100ea20c4431800900861db401d80031b9200fc6e083c51b6a1c5c02585470a86150468980471b620fac24d8c4b18920d2462740478a8e1514023838f072637142d3856b10da124416986d30852363a025c075007e00a4001804b19c237246e08ca9078a067c6da404b808611c403b8075007e012c65d807b0012349203dc003007e38ac01d8043005a0f046fa8091093e377405d8e2703aa3514096876d0fda0ee2025c00300f60f5c661804b115638ca025c043005a012a03dc07500ee000c1eb80091a5901de01f808080eb00fc03d807500fa023c01d800300ed023e0148003010f0f5c67f407d807600a467a80f5197501ee03d803f007600a400180430a8a01f46708dc91b82344c07b80f10e2e00dc6b2824100360504144917303321fa40d98b4880fb021c0218471004e) (ReplayFast.packedGroup 6 0x473c00e803b003201d41c84019803a00c400c82a7003622fa03ad281019e0a1418b403b91ba00c200ec19b231200c4320801d003246148c580ad239e07d403280cb0296083c01d82ed01264a04230403ba39e07d415b821c803b066c00e803100320a9c320801b0192239c48d868906fd00760188019053a190403a803b003a021a01dc03b0062006432085eb231600c41539185003601546e38219073a01648c0890b024a4624527403b8032473c8c280310c82019400d808b062e0154177803b0d5a137c24085bf095101d600c91cf230a00c4320806508aa01d403d808b0d5a0c5c02a82ef007501ee15a805880eb462c00c91cf230a00c4320806502520c5c1bf807b02020e448c092810292033200cd1cf00362ab403a8aaf1352006455286870d5a02644e480588133006c14040198036462c03a8aaf0062190400c8101154617940e080988033006c4d48075155e00c45568765239e0cec32088f503ca462452784df0a3e046c00c850b154d02668378aa680eb006c55681f51352132434c403180362a8400d806500fa01d40188b5901320d441a78b0716b6293c04e89cb03222d3426191870f822d1204ec07d003600c40c0409980fa006c0188b59239e006c7e340758062006c03a8a4f00fa2d644e58e691a0e2d62047c01b138501d60478099013a235403a409d803601f484a40998036272c00d808f122e01f403380990ac2038a04cc01b122e0ba4032809d051e0a44902809f230a473c14285ed166a030c04c409f8036038a04ec01b017e038c04cc01b163605a48e7833b080e006c48b81e1014a039c3c7879f15ee4ca2047c01b00422ca203ec22700fa01543d3806500fa1b142b38311132e2674219803b23ba0af2046c09d1cb208ac79c408780361ac2040c669059e1af203ec227028901d600d829a80e701cc03a899a80f7006c3e58b0680f3089c0a282270f4e015203bc5eb20a901d6093812b13c101ce093812914c501c682482391cf901ae8eb83d100d635cc712406ba3ae4d3499540538baa11bc7a8403787a2008401b8078809f100c0eb84b4801713845ee8bb917ea0acc005404b83123d4a023c05503ed00fe18d8b168007000c181403b8e56083a01bc053049d00d69c185da80634a140a282308053128484a40198cca065a00ac615075d000e00a8d730005005600c8031007e005401b802b0a8e150c2a28459005210dc21a80070aca27ec1c64029806e00c401f801908b2005401585470a8a20643ba87fb0fe64adc1c54019806200fc00180190076012c01a855900e200a401b8d2108e6011c0278e1a8063006401d804b006a15641f582f5068a00c201fc003003200ec02580350ab201c40148015006e00ac68b806b1bb211cc01f8de080e3139415d825a80d700dc0148d1708e6000c027c595006a006402580150a86013c0398c22809f00d4025803b0006151428f852109ca01f4610404b802a00dc014804b07b23492025c04b007600d400c80370a8e013c043806b1c4e011c6ee83eb04de506c0b38c1280d700dc1ec8014809f00ec00c8003010e0174035404b805200dc239846b1a4900ee01d8037002a0f0c01b801500960f6c6fe404b806a013c025851f0a8e304c01a804b0a42006420f81508097006401b80150006150c2a2807107860f6c6fe859b0e6601d462f804b27321b0c13f4075802a006401a80738a5a0232038c015006e0f0c027c029006e11cc68d4035802a00d40558541164d00d601a854114e100d601a8087005200d40da80030b361cd431085fb007500d62a18541186a000c01a80190a4e0d7c025c733031900d64c38527005200dc1bc80150a820f0c1ed8dfd1a5a139428c8c248053006401a82c1009600d4014803b0006005401b83c307b637f439993ef0a7a01c44bd859b1a3a0d5c1ca804e809700a4025800280e3150c2a08c35006b00a400180350097123c01dc037002a0f0c1ec8df4806b00a401b801500060f0c1ed83d91bfa37d43a08da50032000c39980291a3236042cd8121002a1514039841f092a4c8425d827f034a3554361831b17ed00a6014808700520064001859b0bf600d4244804b007612cc17881cb07d61574160403b8a8a15046178021003200542a38545083e49a401d4035800617ec2cd80350cea113c67984ef0602063c48840358032000c014807507da00d44bd85fb0b3601c4393830080e3006400185fb0b3601c203ac5fb0b3605f4038c18d0c3100d62fd80190006166c20f84950e4e06dc10740298032000c03a8077083e00d401487330bf6125201ac01507b600da014c003003201d41f684391322123c0388035005101de2a28541185e006403a83eb07da000c4c8848f00e200dc00a814f07fa1d4412c83db00320fb401b80030a86150470f80290b2a116418083a918c901d60018991091e01dc03d80750a82151c2228c4a80eb000c4c8807b003201dc25881d700e901ee03d82c1003101ee00c82f5068a1564018c03111ad00a600a80370056387c6c48e3300521164923804280ef151c2a28c1480e30064001908b0706020403880031322151c2a2807722a2305203bc0031322150c2a2854107d64bec616856f185d01c600c800321160e0c2a1854500ee4c6c03d8071185901de001908b0706020403b4087806e00541ed83d91c55020600185430a8a))) (q (q (ReplayFast.packedGroup 6 0x25c00182c1231209c204cc74b07f64f3a006c2150de9000e0019383250a025418a800d012a008404b8655250a0f4418a80df017219041138057048e024a04bc0950ac200841a0863100ca2234000409582a2000e0019137239d000e94283150006021e04b866c8007000c2868431010d024e7718eeb1c8a19ec77740538baa014c817401d89820afc00e8114811b0d1c002408b9162182c5a040878bee0002019c6550cb2190476f941f224e4e0c942803304763d4400890311fc6089c73c8fb50b120ef4749824304a6212c16f87cd0d16085c80740858a1a0002040c081220a18ba040d34d0042086c3178a3f034200842ae832280f7006c52740718906021200ec021003901ae0018e1c80c302e4776404b88620002022c58b010d010e8c285f6807b1ea47c8847521ad00e610791e7060e1bba00ec6330c620362006c01b001a17dc8c489da801b006c5278b2b165a3b7c58080191386132c0928191164e130c592800d16461aac0b3801c804b0064011c01b062a425200bc003230900361e881c680073c1c00b8003001a4a1200bd1d71ae60d4a001c8cd1e0e4e0c0f8802101b603f47109181066e108400180170572008c82a8e8302da009418a83530b664762012c8cd1b8e4afc1008219106e15cc02a81db0d75000e78381f1066e473c07d80bf230223349c191cb06a2000c0128dc7257e086441b805510d22b22012c3530e6e176a001c01b00322c044e18a4f162a0c3c18a81df02d22c2c59582b30005005e00c8065062a09cc1a9400d815e0c54010813b23890006006904d179a005c00080251ea640b401686a9001a4134824858b0b4650d480d808709463ee2000c0250d52005c0009048802f00348268595002e00e41e8839b0cfa13ac0e24039801a4afc826401780720034770904c801b4e0c0128f5308ea40b4016800d006622ac82486d7008602043f790110ee2027400b8fb900aa18f2006d02d004a3d4c23a8e7d0002222482487f70f0a00347dc8095119a406a006ce7d11121fdc3ef80251ea605740629011047e46c400681d9113a406c16f86db05a60c32012d383269641340128e7d205a102c44480010fee41243c28171203602545548fb8804b009401e902d283e412c1ed8d731dcd00f688e80259e0e22ac824808b2099000673e902d00023d4c0229011007a406c012885b0cd63ee43f787710fe620942c580610db240dc0b09267093a134a01ec111007a40b42e28027002e3ee402a85ab011a0b7c8438093209901160008f53007a40b473e885b0fde1dc43fb8785004e012c80d8071209a495c1f0806b044e3ee4022807b00da1b4c2b0886e80e33d4c816885b0fde1dc436b847f22623ee2035d01b007a216c3f787710fee1e143f68817004e495c1f08489044e3ee4822804500f64e1c99b404b80023d4c8168e7d10b61fb440b858b0b8a009c038866b1f72012c5dc8099209a12248228297266e40dc24e926680970b2c012d34b20990006090809f024240b473e885b0fee1e143cc858b0b8a009c051901b00e2056c335860700da3ee481b80070002499c012887905a2413481286771ae60abc025806b1176411c2408374814740b442d87f70f0a171405190370cfe3ee402a89348147216c3f6876d014613cc82240a38b8a460c32282df1f7201540e7409f9ea639f40ae809f209a3d4c8088107205a162c43c81831ae63b9c07e8056813f3d4c808902d01ba39f2045c05120361b6434285c50de6022a04ed01b0d0a17141c440998db20532049c685205a102c02186d719f5023631b885a8117282c5e182ff230a09f45f14087825e4b2c021407380e616da03ac82d0759012e0258ee680d73d4c16982c9209a0a54808404d87f2013202fd1cb027d01362f483d10bc501061e8814480633afc7c483db1f35007e049808b1ed2007c7b880410cb200c475b83c323223d9a020cf6f1e9a010400f8f71257639640188eb7013208dc1e18f670bf6135c02c859f0c321c543d2404180623adc00f8f71257639640458f6906f219040208f4d01c208dc1e1899f1ece017c7b24031803e4d347b8401f803e00647a6401f87b63adc00f8091010d007e04383db1d6e00e4018804d044e136472c8f6f00ea1fc442987ef0ee2022c7b4858f1e9a093c00d864707d234f42b18f650ad21b4c1f58657003e184c8d4861f0e2a19ec223811f052a0162018c04d0b320f6c75b837900620ce411f806b048900c60268e5907823d9c1ed8eb71e9a00e40488f39011a45b4018404d87b63adc0458f69009a02669c180991d6e3db41ec8f628133154c7b18f6d01163da404c83bf1ece04e49cb85fb1eca0f7c04e93ad1edd027695d8e5901163da47a684d9046e099c059864101b604da04ccf6d0aa63d8c1eb8f708117022c049d3831ec5022e04583cd1ee1022e1e7934d1d6d00c6022858f00624eaa043c3c11ecd01ee11986d480eb163c018837a807707b407540318062115401d8f6307b60f041eb83cd1d6e3d9c7b68f6906aa1c9201dc9f100b100c622a86850062116c7b5846d1eda04647b383c925423ada018c4551ec61d7c05183db07820f3475b8f6706aa3da200ec13f00b1006600c807d0c050066018864100360064231918b130600c446e801900360074556801b1205007601888dd0032006c14e8af509962be200cc065230a) (ReplayFast.packedGroup 6 0x1e842928012802b002c00d40078016000c15c80068013002c01c4007800e3a0c0288fbb000e3a0c9c1801700123bb4819802b1e0e407c00c8045002900669c19033002e1164238904f005e416200bc0171d06001e9c18006802f4e0c7ac9033002e3c1c80f401788e600b48c5824b20aa01140288fba802b22ac82a4007a066001c004839b08d2176c00a934b20b222243f687f30fde1db44128771002e413c1ad8071090600747f49029041205dc01f9014802f005c82a88cd016a407c81c81610db647e200bc00b0dae018c2798fbb2072195c1f5849d0f8a008200ac47108b241644c8904e800f002c7ac815d206611cc0138015007215440128017000e0dec3fb87f30f0a209403684d5044e1b4c2e48076800f40cc239815d000e21e40c180a5006e3bb200bc00b02da415446691850071004e21c8029002e22ea005c01300164742009c0130016006401d808108d100ee02380430075011e0058013119a08040ff8575001e0c141d840438016462a01dc00b0d2d007e00287e704ca01849c9844b02f21dfc00d4017800a000c39e89f9119a1762002c01f000a005c35086a306fa0034029400580761cdc35191cb000900ee00b803b00ca010c2638bbe808700ec350869b00be15540c78065081e221c27e91cb1332010c4f589e913a2013c8e387691a8e26f201dc05f0eae1cdc00b91cb00761bc418a804700ca15f434d86a100be1cdc01d8979110e1d5c37883150b760152032c737239d011e39b91cf067e017c39b803b12f21a6c35088870eae1bc418a85bb002e011c23d806700aa0192033c371129e0ffa032c9af098e2b12023c05f0e6e00ec4bc869b0d42221c3ab86a30de20c542dd804680bf1cdc39488cf06c1007e351805e802f1a8c00b801e80c71b5c23f400380064614009804b0036000202ec52f006d00e60358038806701ac019401180d6004200fc06b003d015e0358088801301ac004404f80d6018a025c06b0a1901260358a3e808701ac461404180d62562012c06b1191008e035842a804301ac216401d8d02254200bc0410045002e0218049239e0f4401281f52452004c32e8631002e00349c184df0042441c16381a901ca007441b800a80430f440248021239e004c32e863109be28fc8c2823b048e07d41e89383002e089c00980210c82003402b8eed1dd6024c7718e451d92161c9a580690a02084c17e404980420f44009832280870f44011c0130042197419191cb002600840068325027e015c05c80731d69001609f80730009005e1e8801300424c540fa8322802b00548c2801706220c540114017802e1ae201cc50d0095005e0358017001a021400b8430803701ac2184017803630dc8c48a7309be14ac00b8c44803741bc00ac015187a105c06d801a806f01ac05c4029a5820122012c0130cc5006e006804a802f461417d8a090ac2101c28d801712c207d45e0834b032206546218067262a2b3a00ac06b12c1004e00a84070026000c02e82570de2009431888a500350096012809b002900964c680148037013c17040158036000401280210006005420f8087050d0096001801b0c62004c0c2862d0809006e0008003230a0b02000c00d0001004e0108003050e000c01282f70c62006c44286cf01aa004a00dd2670035009600d85c124ce1e6c0bd863106420a0a00dc003006d004e25f84ac801b01ac00c800d004a15e451880130036243c4e18b27149e2cb45228b00804b00341e88043038d0036047800d00360cac01c8029004a473c1a8834f1656293c59681910952276c2138b2480530cac01c8029011e006c58a806500f6006c4878b2b0c022c2a032c01b239602da01cc00d14620092014c00d12120c3c8c2806e804b006c593400d801a006c794400da62a07340e5800d0aa2006c03280a105221e6c014400d80360194050800d24c201d401285f705ca00e203ac01b138602841088b0b0dea081c51891cf16560cec98284c90fae2c8443088e705722cb476f81030e460d3c28d807a80df456c61e406980d24b04356929d075901a6434851f00e9010e001804280c3020c86384751f1100ee4668360806702444b7401f8022031c0088c25007629ac00f8959007604fc5008a35006604fc5528069011a2af2019d18b184e01f403380331cee061c0c5401f92b2309c20d803b0676007c1a8806100de2c0c4478b41011202a2037cc270076256419d801f06a201846918c2a80c32a2452792d125a9007e09f8a6b00c2309c500841b00f22ed45ed812505fe051c58b801f054201ba03ccc270ed20cec0b481e880df0c5456140618622193a01dc1ed007601840f6931515910186500822700fa019c03f806e8023309c008815101162c840fa801b262a01fc1998e82807715e48cc807911f900ce03e803280232804613852f230a0bec18a8311007600640448913002229345528b0d083203a40a3816280774614001852f184e006c338860f00c100ce03382c4804701e4567401188222712001c00323960a0c00191cb10ae4e7c04a92850b3e4e0ca0f8081040a18841518099002217ec011927d0936114418a830f00760cb421d86b680474a1418a8095250a091c9c1800323964e7c2cf8857031e020404b84b9040a00440f183d1013a229401186210bf60264a0f81830c82089c30d8441112619ec019409d812a)) (q (ReplayFast.packedGroup 3 0x14bc03980150026000c02e80170a421564473852f00160064221800100b60fbc02c8275246e003422980570d1d002e00986bf000a229c00b85d311ce004400a801311ce101c9c1800a802b000c2978037002900664738bd0802b003401a4013a70622a42978003002a00dc09f8013129200f4030847108ea0f5475d40158ab6000c000805d1051004e00d813f00e600540204007801a001a007c59500990006007801300320002007c0050a56148496083b3001e3b82005c00b003d004600580108037002c61340198016012a00bc00b0045005620c80308027472c01987370e660014009820903720052009c05b0e6e) (q (ReplayFast.packedGroup 2 0x542ac82ab002a000400180050e52003a001c0170016004400a80132706000c47387e70562017422140178022002c00a800100264e0c00185210ab2239c29787510eae0a643f38275097a0aec39d84428023004446680008023005400088ab11ce14bc1b18a010092015c06b400b91ce14bc039400191ce) (ReplayFast.packedGroup 0 0x3400480070026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30270 : (runProg 6 (evenMask 217) (s30270,get4 s30270 0) p30270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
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
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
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
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h44 h76 h82 h86 h88 h90 h96 h100 h102 h108 h128
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s30270 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,Z7441,(R u1 Z3 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R Z5014 u36 36) u76 76) u100 100),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨Z2027,Z5690,Z2027,Z2027⟩,⟨(R u113 Z2739 113),Z6627,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3882,Z7646,(R (R Z193 u76 76) u100 100)⟩,⟨Z1155,Z5173,Z1155,Z1155⟩,⟨Z2168,Z5866,Z2168,Z2168⟩,⟨(R u113 Z2958 113),(R Z6803 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z404 u88 88),Z4780,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1398,(R (R (R (R Z5330 u36 36) u86 86) u90 90) u100 100),Z1398,Z1398⟩,⟨Z2351,Z6096,Z2351,Z2351⟩,⟨(R u127 Z3151 127),Z6980,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z669,Z4894,Z669,Z669⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5467 u36 36) u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2537 113),Z6419,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3353,Z7125,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3725,(R Z7511 u88 88),Z35⟩,⟨(R Z966 u81 81),(R Z5040 u76 76),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2065,(R (R Z5768 u36 36) u100 100),Z2065,Z2065⟩,⟨(R (R Z2804 u86 86) u102 102),Z6668,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4292 u86 86),Z7696,(R u38 Z256 38)⟩,⟨Z1194,(R (R (R Z5198 u36 36) u86 86) u100 100),Z1194,Z1194⟩,⟨(R u44 Z2193 44),(R Z5976 u88 88),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3002,Z6846,Z3002,Z3002⟩⟩,⟨⟨Z459,Z4801,Z459,Z459⟩,⟨Z1469,(R (R (R Z5375 u36 36) u86 86) u100 100),Z1469,Z1469⟩,⟨Z2377,Z6147,Z2377,Z2377⟩,⟨Z3201,Z7013,Z3201,Z3201⟩⟩,⟨⟨Z711,(R Z4917 u76 76),Z711,Z711⟩,⟨Z1871,Z5502,Z1871,Z1871⟩,⟨(R u113 Z2575 113),Z6495,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3454,Z7161,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3765,(R Z7544 u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1004,(R Z5059 u90 90),Z1004,Z1004⟩,⟨Z2112,(R (R Z5785 u36 36) u100 100),Z2112,Z2112⟩,⟨Z2859,Z6715,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z308 15),(R Z4736 u76 76),Z7750,(R u15 Z308 15)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5248 u36 36) u100 100),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u44 Z2249 44),Z6020,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3049 127),Z6898,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4828 u36 36) u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1507,(R Z5402 u86 86),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6268,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3227 u128 128),Z7067,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4940 u76 76) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1930 38),(R (R (R Z5548 u36 36) u90 90) u100 100),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2636 113),Z6555,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3524,Z7330,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3847,Z7589,Z141⟩,⟨(R (R Z1072 u81 81) u86 86),Z5100,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2142,Z5839,Z2142,Z2142⟩,⟨(R (R Z2910 u88 88) u128 128),Z6747,(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨Z365,(R Z4754 u90 90),Z7815,Z365⟩,⟨Z1362,Z5301,Z1362,Z1362⟩,⟨Z2318,Z6063,Z2318,Z2318⟩,⟨Z3093,(R Z6948 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4865 u36 36) u100 100),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R (R Z5421 u36 36) u90 90) u100 100),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z6352 u88 88),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨(R u63 Z3266 63),Z7107,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1983,(R (R Z5614 u36 36) u100 100),Z1983,Z1983⟩,⟨Z2691,Z6591,Z2691,Z2691⟩,⟨Z3589,(R Z7400 u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3666,Z7472,(R u1 Z12 1)⟩,⟨Z922,(R (R (R Z5018 u36 36) u76 76) u100 100),Z922,Z922⟩,⟨(R u38 Z2032 38),Z5702,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2753,Z6639,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4012 u36 36) u100 100),Z7651,(R u1 Z213 1)⟩,⟨Z1174,Z5177,Z1174,Z1174⟩,⟨Z2172,Z5871,Z2172,Z2172⟩,⟨Z2978,Z6808,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z415 1),(R Z4784 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1410,(R (R Z5339 u86 86) u90 90),Z1410,Z1410⟩,⟨(R u38 Z2357 38),Z6112,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3162 127),Z6985,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z689,Z4899,Z689,Z689⟩,⟨Z1783,(R (R Z5471 u36 36) u100 100),Z1783,Z1783⟩,⟨(R u49 Z2543 49),Z6443,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3375,Z7130,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R Z7520 u88 88),(R u1 Z40 1)⟩,⟨Z975,(R Z5044 u76 76),Z975,Z975⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5772 u36 36) u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u63 Z2815 63),Z6692,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u38 Z265 38),Z4356,Z7715,(R u38 Z265 38)⟩,⟨(R Z1203 u32 32),(R Z5204 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2230,Z5991,Z2230,Z2230⟩,⟨Z3012,Z6867,Z3012,Z3012⟩⟩,⟨⟨Z475,Z4809,Z475,Z475⟩,⟨Z1479,(R (R (R Z5379 u36 36) u86 86) u100 100),Z1479,Z1479⟩,⟨Z2384,Z6159,Z2384,Z2384⟩,⟨Z3209,Z7020,Z3209,Z3209⟩⟩,⟨⟨Z716,(R (R Z4921 u76 76) u86 86),Z716,Z716⟩,⟨Z1911,Z5506,Z1911,Z1911⟩,⟨(R u49 Z2597 49),Z6519,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3460,Z7170,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,(R Z7549 u88 88),(R u1 Z103 1)⟩,⟨(R u82 Z1011 82),Z5070,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2125,Z5818,Z2125,Z2125⟩,⟨Z2875,Z6720,Z2875,Z2875⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4741 u36 36) u76 76) u100 100),Z7755,(R u15 Z320 15)⟩,⟨Z1291,(R (R Z5270 u36 36) u100 100),Z1291,Z1291⟩,⟨(R u44 Z2258 44),Z6031,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3057 127),(R Z6918 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4836,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1518,(R Z5407 u86 86),Z1518,Z1518⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6284,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3237 63),Z7079,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4948 u76 76) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1934 38),(R Z5568 u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2665,Z6563,Z2665,Z2665⟩,⟨Z3547,Z7345,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3861,Z7594,(R Z163 u36 36)⟩,⟨Z1080,(R (R Z5149 u36 36) u100 100),Z1080,Z1080⟩,⟨Z2146,Z5848,Z2146,Z2146⟩,⟨(R u49 Z2921 49),Z6777,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z376,Z4761,Z7832,Z376⟩,⟨Z1370,Z5311,Z1370,Z1370⟩,⟨Z2328,Z6071,Z2328,Z2328⟩,⟨Z3112,(R Z6955 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z621 15),Z4877,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5428 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2514 49),(R Z6368 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3272 63),Z7111,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4975 u76 76) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2002,Z5636,Z2002,Z2002⟩,⟨(R Z2697 u100 100),Z6599,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3613,(R Z7409 u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R Z7494 u88 88),(R u65 Z21 65)⟩,⟨Z948,(R Z5030 u76 76),Z948,Z948⟩,⟨Z2039,Z5707,Z2039,Z2039⟩,⟨(R u38 Z2773 38),Z6647,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4081 u36 36) u76 76) u100 100),Z7677,(R u65 Z227 65)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5184,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2182,Z5930,Z2182,Z2182⟩,⟨Z2986,Z6826,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z440 65),(R Z4791 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1427 96),(R Z5349 u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u38 Z2363 38),Z6124,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3166 127),Z6994,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z694,Z4903,Z694,Z694⟩,⟨(R Z1789 u36 36),Z5490,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2549 49),Z6460,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3394,Z7135,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3747,(R Z7528 u88 88),(R u65 Z63 65)⟩,⟨Z979,(R Z5049 u76 76),Z979,Z979⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z5776 u36 36) u100 100),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u127 Z2840 127),Z6700,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z284,Z4680,Z7731,Z284⟩,⟨Z1235,(R (R Z5212 u36 36) u100 100),Z1235,Z1235⟩,⟨(R Z2237 u108 108),Z5999,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3016 u90 90),Z6885,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z483,(R Z4813 u90 90),Z483,Z483⟩,⟨(R Z1494 u95 95),(R Z5392 u86 86),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2393,Z6167,Z2393,Z2393⟩,⟨Z3213,Z7034,Z3213,Z3213⟩⟩,⟨⟨Z720,(R (R (R Z4927 u36 36) u76 76) u100 100),Z720,Z720⟩,⟨(R Z1920 u102 102),(R Z5518 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2621 113),Z6535,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3498,Z7305,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R Z7562 u88 88),(R u65 Z117 65)⟩,⟨Z1023,(R Z5081 u86 86),Z1023,Z1023⟩,⟨Z2134,Z5823,Z2134,Z2134⟩,⟨Z2883,Z6729,Z2883,Z2883⟩⟩,⟨⟨(R u79 Z335 79),(R Z4746 u76 76),Z7765,(R u79 Z335 79)⟩,⟨Z1300,(R (R Z5275 u36 36) u100 100),Z1300,Z1300⟩,⟨(R u44 Z2265 44),Z6044,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3068,Z6931,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z555 79),Z4845,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 Z1530 96),(R Z5411 u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2454,Z6311,Z2454,Z2454⟩,⟨(R u127 Z3253 127),(R Z7085 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4952 u76 76) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1938 38),(R Z5577 u90 90),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R Z2672 u36 36),Z6571,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3564,Z7360,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3874,Z7611,(R Z167 u36 36)⟩,⟨Z1090,(R (R Z5153 u36 36) u100 100),Z1090,Z1090⟩,⟨(R u44 Z2150 44),Z5853,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2940 113),Z6791,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z383,Z4766,Z383,Z383⟩,⟨Z1382,(R (R (R Z5317 u36 36) u86 86) u100 100),Z1382,Z1382⟩,⟨Z2339,Z6079,Z2339,Z2339⟩,⟨(R (R Z3122 u108 108) u128 128),Z6968,(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z646 79),Z4883,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5441,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6391 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,Z7116,Z3320,Z3320⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4987 u76 76),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2009,Z5650,Z2009,Z2009⟩,⟨(R u49 Z2706 49),Z6607,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3635,Z7421,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3699,(R Z7502 u88 88),(R u65 Z28 65)⟩,⟨Z952,(R Z5034 u76 76),Z952,Z952⟩,⟨(R u38 Z2046 38),(R (R Z5764 u36 36) u100 100),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z2800 u102 102),Z6660,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4116 u76 76),Z7689,(R u65 Z238 65)⟩,⟨Z1186,Z5190,Z1186,Z1186⟩,⟨Z2187,Z5960,Z2187,Z2187⟩,⟨Z2991,Z6837,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z449 65),(R Z4797 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,(R Z5359 u86 86),Z1447,Z1447⟩,⟨Z2367,Z6136,Z2367,Z2367⟩,⟨Z3195,Z7000,Z3195,Z3195⟩⟩,⟨⟨Z702,(R (R Z4907 u76 76) u90 90),Z702,Z702⟩,⟨(R Z1813 u100 100),Z5495,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6484,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3420,Z7151,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3760,(R Z7537 u88 88),(R u82 (R u65 Z67 65) 82)⟩,⟨Z990,(R Z5053 u76 76),Z990,Z990⟩,⟨Z2107,(R (R Z5781 u36 36) u100 100),Z2107,Z2107⟩,⟨(R u127 Z2849 127),Z6708,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4716,Z7744,(R (R Z297 u86 86) u102 102)⟩,⟨Z1260,Z5220,Z1260,Z1260⟩,⟨(R u44 Z2243 44),Z6008,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3025 63),Z6890,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z503,(R Z4821 u90 90),Z503,Z503⟩,⟨(R Z1499 u95 95),(R Z5398 u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2398 u102 102),Z6255,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3223,Z7056,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z726 15),(R Z4934 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1926 38),(R (R (R Z5544 u36 36) u90 90) u100 100),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2632 113),Z6543,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3506,(R Z7313 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R Z7566 u88 88),(R u65 Z128 65)⟩,⟨Z1063,(R (R Z5092 u36 36) u100 100),Z1063,Z1063⟩,⟨(R u44 Z2138 44),Z5833,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2897,Z6736,Z2897,Z2897⟩⟩,⟨⟨Z349,(R Z4750 u76 76),Z7796,Z349⟩,⟨(R Z1310 u18 18),Z5294,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2300,Z6055,Z2300,Z2300⟩,⟨Z3086,Z6935,Z3086,Z3086⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4861 u36 36) u100 100),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5415 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2495,Z6340,Z2495,Z2495⟩,⟨(R u127 Z3258 127),(R Z7093 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4958 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1942 38),(R (R Z5588 u36 36) u100 100),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2682,Z6579,Z2682,Z2682⟩,⟨Z3575,Z7393,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3878,Z7631,(R (R Z189 u76 76) u100 100)⟩,⟨Z1129,Z5165,Z1129,Z1129⟩,⟨Z2154,Z5858,Z2154,Z2154⟩,⟨(R u113 Z2952 113),(R Z6796 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z397,(R Z4770 u90 90),Z397,Z397⟩,⟨(R Z1393 u95 95),(R Z5325 u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2345,Z6091,Z2345,Z2345⟩,⟨(R u63 Z3127 63),Z6972,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4887,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1712,Z5451,Z1712,Z1712⟩,⟨(R u113 Z2528 113),(R Z6400 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,Z7120,Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4998 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2016,(R (R Z5668 u36 36) u100 100),Z2016,Z2016⟩,⟨(R u113 Z2731 113),Z6619,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3642,Z7433,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,Z7442,(R u1 Z5 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R (R Z5015 u36 36) u76 76) u100 100),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2028,Z5691,Z2028,Z2028⟩,⟨(R u113 Z2743 113),Z6628,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z194,Z3885,Z7648,Z194⟩,⟨Z1167,Z5174,Z1167,Z1167⟩,⟨Z2169,Z5867,Z2169,Z2169⟩,⟨Z2961,(R Z6804 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R Z405 u88 88),Z4781,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1404,(R (R Z5333 u86 86) u90 90),Z1404,Z1404⟩,⟨Z2352,Z6099,Z2352,Z2352⟩,⟨(R u127 Z3152 127),Z6981,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z671,Z4896,Z671,Z671⟩,⟨(R Z1762 u100 100),(R (R Z5468 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6423,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3357,Z7126,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3726,(R Z7512 u88 88),(R u1 Z36 1)⟩,⟨(R Z967 u81 81),(R Z5041 u76 76),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2066,(R (R Z5769 u36 36) u100 100),Z2066,Z2066⟩,⟨(R (R Z2805 u86 86) u102 102),Z6671,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z261,(R Z4300 u86 86),Z7703,Z261⟩,⟨Z1195,(R Z5200 u86 86),Z1195,Z1195⟩,⟨(R u44 Z2197 44),Z5980,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3003,Z6860,Z3003,Z3003⟩⟩,⟨⟨Z465,(R (R Z4803 u36 36) u100 100),Z465,Z465⟩,⟨Z1470,(R (R (R Z5376 u36 36) u86 86) u100 100),Z1470,Z1470⟩,⟨Z2378,Z6148,Z2378,Z2378⟩,⟨Z3202,Z7014,Z3202,Z3202⟩⟩,⟨⟨Z712,(R Z4918 u76 76),Z712,Z712⟩,⟨(R u38 Z1873 38),Z5503,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6500,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3455,Z7162,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z88,Z3767,(R Z7545 u88 88),Z88⟩,⟨Z1005,(R (R Z5063 u36 36) u100 100),Z1005,Z1005⟩,⟨Z2115,(R (R Z5786 u36 36) u100 100),Z2115,Z2115⟩,⟨Z2866,Z6716,Z2866,Z2866⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4737 u76 76) u90 90),Z7751,(R u15 Z309 15)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5251,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u44 Z2252 44),Z6023,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3050 127),Z6899,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4831,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1509,(R Z5404 u86 86),Z1509,Z1509⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6272,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3229 u128 128),(R Z7068 u88 88),(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1931 38),(R (R (R Z5549 u36 36) u90 90) u100 100),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2645,Z6556,Z2645,Z2645⟩,⟨Z3525,Z7331,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z146,Z3848,Z7590,Z146⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R (R Z5105 u36 36) u90 90) u100 100),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2143,Z5841,Z2143,Z2143⟩,⟨(R (R Z2911 u88 88) u128 128),Z6767,(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨Z369,Z4755,Z7817,Z369⟩,⟨Z1364,Z5307,Z1364,Z1364⟩,⟨Z2319,Z6064,Z2319,Z2319⟩,⟨Z3099,(R Z6949 u88 88),Z3099,Z3099⟩⟩,⟨⟨Z586,(R (R Z4866 u36 36) u100 100),Z586,Z586⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5424 u90 90),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u49 Z2509 49),(R Z6360 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3267 63),Z7108,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4972 u76 76) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1989,(R (R Z5615 u36 36) u100 100),Z1989,Z1989⟩,⟨(R Z2694 u100 100),Z6592,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3591,(R Z7401 u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,Z7486,(R u1 Z18 1)⟩,⟨Z938,(R (R (R Z5019 u36 36) u76 76) u100 100),Z938,Z938⟩,⟨(R u38 Z2033 38),Z5703,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u38 Z2767 38),Z6640,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z221 65),Z4036,Z7665,(R u65 Z221 65)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5178,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2179,Z5872,Z2179,Z2179⟩,⟨Z2981,Z6815,Z2981,Z2981⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4785 u86 86) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1414,(R (R (R Z5342 u36 36) u86 86) u100 100),Z1414,Z1414⟩,⟨Z2358,Z6119,Z2358,Z2358⟩,⟨(R u127 Z3163 127),Z6989,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z690,Z4900,Z690,Z690⟩,⟨(R Z1786 u36 36),(R (R Z5472 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2544 49),Z6444,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3378,Z7131,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R Z7523 u88 88),(R u1 Z42 1)⟩,⟨Z976,(R Z5045 u76 76),Z976,Z976⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5773 u36 36) u100 100),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u63 Z2826 63),Z6695,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4565 u36 36) u100 100),Z7716,(R u38 Z267 38)⟩,⟨(R Z1204 u32 32),(R Z5205 u86 86),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2231,Z5992,Z2231,Z2231⟩,⟨(R Z3013 u90 90),Z6881,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z478,Z4810,Z478,Z478⟩,⟨Z1480,(R (R (R Z5380 u36 36) u86 86) u100 100),Z1480,Z1480⟩,⟨Z2386,Z6160,Z2386,Z2386⟩,⟨Z3210,Z7021,Z3210,Z3210⟩⟩,⟨⟨Z717,(R Z4922 u76 76),Z717,Z717⟩,⟨Z1912,Z5507,Z1912,Z1912⟩,⟨(R u49 Z2598 49),Z6524,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3462,Z7171,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R Z7550 u88 88),(R u1 Z104 1)⟩,⟨(R u82 Z1012 82),Z5071,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2130,Z5819,Z2130,Z2130⟩,⟨Z2877,Z6721,Z2877,Z2877⟩⟩,⟨⟨(R u79 Z328 79),(R Z4743 u76 76),Z7757,(R u79 Z328 79)⟩,⟨Z1292,(R (R Z5271 u36 36) u100 100),Z1292,Z1292⟩,⟨(R u44 Z2261 44),Z6032,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3061 127),Z6921,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4837,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1519,(R Z5408 u86 86),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6291,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3238 63),Z7080,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4949 u76 76) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1935 38),(R Z5569 u90 90),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R Z2668 u36 36),Z6564,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3550,Z7346,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3866,Z7595,(R Z164 u36 36)⟩,⟨Z1084,(R (R Z5150 u36 36) u100 100),Z1084,Z1084⟩,⟨(R u44 Z2147 44),Z5849,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u49 Z2926 49),(R Z6779 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z377,Z4763,Z7839,Z377⟩,⟨Z1371,Z5312,Z1371,Z1371⟩,⟨Z2329,Z6072,Z2329,Z2329⟩,⟨(R (R Z3118 u108 108) u128 128),(R Z6956 u88 88),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z622 15),Z4879,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5433 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2515 49),(R Z6372 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,Z7112,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4976 u76 76) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2004,Z5639,Z2004,Z2004⟩,⟨(R Z2698 u100 100),Z6600,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3620,(R Z7410 u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,(R Z7497 u88 88),(R u65 Z23 65)⟩,⟨Z949,(R Z5031 u76 76),Z949,Z949⟩,⟨Z2040,(R (R Z5761 u36 36) u100 100),Z2040,Z2040⟩,⟨Z2775,Z6648,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4084 u36 36) u76 76) u100 100),Z7684,(R u65 Z232 65)⟩,⟨(R Z1181 u95 95),Z5186,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2183 u108 108),Z5955,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2988,Z6827,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z441 65),(R Z4792 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1429,(R Z5350 u86 86),Z1429,Z1429⟩,⟨Z2364,Z6131,Z2364,Z2364⟩,⟨Z3175,Z6997,Z3175,Z3175⟩⟩,⟨⟨Z695,(R Z4904 u76 76),Z695,Z695⟩,⟨Z1791,Z5491,Z1791,Z1791⟩,⟨(R u113 Z2568 113),Z6463,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3395,Z7136,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3756,(R Z7529 u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨Z980,(R Z5050 u76 76),Z980,Z980⟩,⟨Z2083,(R (R Z5777 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u127 Z2841 127),Z6703,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4685,Z7732,(R Z294 u86 86)⟩,⟨Z1236,Z5215,Z1236,Z1236⟩,⟨(R Z2238 u108 108),Z6000,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3017 u90 90),Z6886,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z484,(R (R (R Z4816 u36 36) u90 90) u100 100),Z484,Z484⟩,⟨(R Z1495 u95 95),(R Z5393 u86 86),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2395 u102 102),Z6168,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3220,Z7035,Z3220,Z3220⟩⟩,⟨⟨Z721,(R Z4930 u76 76),Z721,Z721⟩,⟨(R Z1922 u102 102),(R (R (R Z5522 u36 36) u90 90) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2622 113),Z6536,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3500,(R Z7308 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R Z7563 u88 88),(R u65 Z118 65)⟩,⟨Z1025,(R Z5084 u86 86),Z1025,Z1025⟩,⟨Z2135,Z5824,Z2135,Z2135⟩,⟨Z2886,Z6730,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z340 79),(R Z4747 u76 76),Z7766,(R u79 Z340 79)⟩,⟨Z1304,(R (R Z5276 u36 36) u100 100),Z1304,Z1304⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6047 u88 88),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3071,(R Z6932 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z556 79),Z4846,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 Z1542 96),(R Z5412 u86 86),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u44 Z2466 44),Z6312,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u127 Z3254 127),(R Z7088 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4953 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1939 38),(R Z5578 u90 90),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2673 u36 36),Z6572,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3566,Z7361,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z173,Z3875,Z7616,Z173⟩,⟨Z1091,(R (R Z5154 u36 36) u100 100),Z1091,Z1091⟩,⟨(R u44 Z2151 44),Z5855,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2943 113),(R Z6793 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z390,Z4767,Z390,Z390⟩,⟨Z1387,(R Z5320 u86 86),Z1387,Z1387⟩,⟨Z2342,Z6080,Z2342,Z2342⟩,⟨(R (R Z3123 u108 108) u128 128),Z6969,(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z647 79),Z4884,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5444 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2525 113),(R Z6392 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3323,Z7117,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z793 79),(R Z4988 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2010,Z5651,Z2010,Z2010⟩,⟨(R u49 Z2707 49),Z6608,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3637,Z7422,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3701,(R Z7505 u88 88),(R u65 Z30 65)⟩,⟨Z960,(R Z5035 u76 76),Z960,Z960⟩,⟨Z2050,(R (R Z5765 u36 36) u100 100),Z2050,Z2050⟩,⟨(R Z2801 u86 86),Z6663,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z239 65),Z4248,Z7693,(R u65 Z239 65)⟩,⟨Z1188,Z5191,Z1188,Z1188⟩,⟨(R Z2188 u108 108),Z5967,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2992,Z6838,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z450 65),(R Z4798 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1452,(R Z5360 u86 86),Z1452,Z1452⟩,⟨(R u38 Z2368 38),Z6139,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3196,Z7007,Z3196,Z3196⟩⟩,⟨⟨Z705,(R (R (R Z4911 u36 36) u76 76) u100 100),Z705,Z705⟩,⟨(R Z1814 u100 100),Z5497,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2572 113),Z6487,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3434,Z7156,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,(R Z7539 u88 88),(R u65 Z68 65)⟩,⟨(R u82 Z998 82),(R Z5054 u76 76),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2108,(R (R Z5782 u36 36) u100 100),Z2108,Z2108⟩,⟨(R u127 Z2850 127),Z6711,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4733 u76 76),Z7745,(R (R Z298 u86 86) u102 102)⟩,⟨Z1274,(R (R (R Z5225 u36 36) u90 90) u100 100),Z1274,Z1274⟩,⟨(R u44 Z2245 44),Z6015,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3031 63),Z6891,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4822 u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1500,(R Z5399 u86 86),Z1500,Z1500⟩,⟨(R Z2399 u102 102),Z6256,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R Z3224 u128 128),Z7057,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4937 u76 76) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1927 38),(R (R (R Z5545 u36 36) u90 90) u100 100),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2633 113),Z6544,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3517,(R Z7318 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,Z7568,(R u65 Z129 65)⟩,⟨Z1064,Z5095,Z1064,Z1064⟩,⟨(R u44 Z2139 44),Z5835,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z2906 u128 128),Z6737,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z353,Z4751,Z7799,Z353⟩,⟨Z1311,Z5295,Z1311,Z1311⟩,⟨Z2303,Z6056,Z2303,Z2303⟩,⟨(R u44 Z3087 44),Z6936,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z579,(R (R Z4862 u36 36) u100 100),Z579,Z579⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5416 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6343,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨(R u127 Z3260 127),(R Z7094 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4961 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1943 38),Z5591,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2684,Z6580,Z2684,Z2684⟩,⟨Z3578,Z7395,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3879,Z7632,(R Z190 u100 100)⟩,⟨Z1130,Z5166,Z1130,Z1130⟩,⟨Z2155,Z5859,Z2155,Z2155⟩,⟨(R u113 Z2953 113),(R Z6798 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4774 u36 36) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1394,(R Z5326 u86 86),Z1394,Z1394⟩,⟨Z2347,Z6092,Z2347,Z2347⟩,⟨(R u63 Z3128 63),Z6974,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4888,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1736 u36 36),Z5452,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2530 113),Z6411,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3328,Z7121,Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4999 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2019,(R (R Z5669 u36 36) u100 100),Z2019,Z2019⟩,⟨(R u113 Z2732 113),Z6620,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3644,Z7434,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3663,Z7451,(R u1 Z8 1)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R Z5016 u36 36) u76 76) u100 100),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨Z2029,Z5694,Z2029,Z2029⟩,⟨(R u113 Z2744 113),Z6631,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3886,Z7649,(R u1 Z200 1)⟩,⟨Z1168,Z5175,Z1168,Z1168⟩,⟨Z2170,Z5869,Z2170,Z2170⟩,⟨Z2965,(R Z6805 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z406,Z4782,Z406,Z406⟩,⟨Z1408,(R (R Z5336 u86 86) u90 90),Z1408,Z1408⟩,⟨(R u38 Z2353 38),Z6100,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3153 127),Z6982,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z682,Z4897,Z682,Z682⟩,⟨(R Z1763 u102 102),(R (R Z5469 u36 36) u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2541,Z6428,Z2541,Z2541⟩,⟨Z3359,Z7127,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3729,(R Z7515 u88 88),(R u1 Z37 1)⟩,⟨(R Z969 u81 81),(R Z5042 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2076,(R (R Z5770 u36 36) u100 100),Z2076,Z2076⟩,⟨Z2806,Z6672,Z2806,Z2806⟩⟩,⟨⟨(R u38 Z262 38),(R Z4316 u90 90),Z7708,(R u38 Z262 38)⟩,⟨Z1198,(R Z5201 u86 86),Z1198,Z1198⟩,⟨(R u44 Z2198 44),Z5983,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3005,Z6861,Z3005,Z3005⟩⟩,⟨⟨Z471,Z4805,Z471,Z471⟩,⟨Z1471,(R (R (R Z5377 u36 36) u86 86) u100 100),Z1471,Z1471⟩,⟨Z2380,Z6155,Z2380,Z2380⟩,⟨Z3203,Z7015,Z3203,Z3203⟩⟩,⟨⟨Z714,(R Z4919 u76 76),Z714,Z714⟩,⟨Z1886,Z5504,Z1886,Z1886⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6503,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3456,Z7168,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,(R Z7546 u88 88),(R u1 Z91 1)⟩,⟨Z1006,Z5066,Z1006,Z1006⟩,⟨Z2121,(R (R Z5787 u36 36) u100 100),Z2121,Z2121⟩,⟨Z2871,(R Z6717 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z315 15),(R Z4738 u76 76),Z7752,(R u15 Z315 15)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5254,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u44 Z2254 44),Z6027,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3051 127),Z6900,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4834,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1510,(R Z5405 u86 86),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6279,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3232 63),Z7070,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4945 u76 76) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1932 38),(R (R (R Z5550 u36 36) u90 90) u100 100),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2647,Z6559,Z2647,Z2647⟩,⟨Z3536,Z7340,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z152,Z3854,Z7591,Z152⟩,⟨Z1078,(R Z5112 u90 90),Z1078,Z1078⟩,⟨Z2144,Z5843,Z2144,Z2144⟩,⟨Z2912,Z6768,Z2912,Z2912⟩⟩,⟨⟨Z372,(R (R Z4758 u36 36) u100 100),Z7828,Z372⟩,⟨Z1366,Z5308,Z1366,Z1366⟩,⟨Z2326,Z6067,Z2326,Z2326⟩,⟨Z3101,(R Z6951 u88 88),Z3101,Z3101⟩⟩,⟨⟨Z618,(R (R Z4867 u36 36) u100 100),Z618,Z618⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R Z5425 u90 90),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨(R u49 Z2511 49),(R Z6363 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),Z7109,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4973 u76 76) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1990,(R (R Z5616 u36 36) u100 100),Z1990,Z1990⟩,⟨Z2695,Z6595,Z2695,Z2695⟩,⟨Z3593,(R Z7407 u88 88),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3680,Z7488,(R u65 Z19 65)⟩,⟨Z940,(R (R (R Z5020 u36 36) u76 76) u100 100),Z940,Z940⟩,⟨(R u38 Z2034 38),Z5704,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2768,Z6643,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z225 65),Z4041,Z7670,(R u65 Z225 65)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5179,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2180,Z5874,Z2180,Z2180⟩,⟨Z2983,Z6816,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z434 65),(R Z4787 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1417 u32 32),(R Z5345 u86 86),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u38 Z2359 38),Z6120,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3164 127),Z6990,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z692,Z4901,Z692,Z692⟩,⟨(R Z1787 u36 36),Z5484,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2546 49),Z6448,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3392,Z7133,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R Z7524 u88 88),(R u1 Z44 1)⟩,⟨Z977,(R Z5047 u76 76),Z977,Z977⟩,⟨(R Z2080 u102 102),(R (R Z5774 u36 36) u100 100),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z2834 127),Z6696,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z268,(R (R Z4576 u36 36) u100 100),Z7728,Z268⟩,⟨Z1205,(R Z5206 u86 86),Z1205,Z1205⟩,⟨Z2235,Z5995,Z2235,Z2235⟩,⟨(R Z3014 u90 90),Z6882,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z481,Z4811,Z481,Z481⟩,⟨Z1481,(R (R (R Z5381 u36 36) u86 86) u100 100),Z1481,Z1481⟩,⟨Z2387,Z6163,Z2387,Z2387⟩,⟨Z3211,Z7026,Z3211,Z3211⟩⟩,⟨⟨Z718,(R (R Z4923 u76 76) u90 90),Z718,Z718⟩,⟨(R Z1918 u102 102),Z5508,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2608 49),Z6525,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3463,Z7172,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R Z7551 u88 88),(R u65 Z115 65)⟩,⟨Z1016,(R (R Z5074 u86 86) u90 90),Z1016,Z1016⟩,⟨Z2131,Z5820,Z2131,Z2131⟩,⟨Z2878,Z6723,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z331 79),(R Z4744 u76 76),Z7758,(R u79 Z331 79)⟩,⟨Z1295,(R (R Z5273 u36 36) u100 100),Z1295,Z1295⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6040,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3062 127),Z6929,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4839 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1520,(R Z5409 u86 86),Z1520,Z1520⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6292,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3239 63),(R Z7083 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4950 u76 76) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1936 38),(R Z5572 u90 90),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2670 u36 36),Z6567,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3553,Z7351,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3868,Z7596,(R Z165 u36 36)⟩,⟨Z1085,(R (R Z5151 u36 36) u100 100),Z1085,Z1085⟩,⟨(R u44 Z2148 44),Z5850,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u49 Z2929 49),Z6781,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z379,Z4764,Z7851,Z379⟩,⟨Z1375,(R (R Z5313 u86 86) u90 90),Z1375,Z1375⟩,⟨Z2330,Z6075,Z2330,Z2330⟩,⟨(R Z3119 u128 128),(R Z6957 u88 88),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u15 Z634 15),Z4881,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5439,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2518 49),(R Z6376 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3318,Z7114,Z3318,Z3318⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R Z4978 u76 76) u90 90),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2006,Z5647,Z2006,Z2006⟩,⟨(R Z2699 u100 100),Z6603,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3632,Z7413,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3690,(R Z7499 u88 88),(R u65 Z24 65)⟩,⟨Z950,(R Z5032 u76 76),Z950,Z950⟩,⟨(R u38 Z2044 38),(R (R Z5762 u36 36) u100 100),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2781,Z6651,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z233 65),(R Z4108 u76 76),Z7685,(R u65 Z233 65)⟩,⟨Z1183,Z5187,Z1183,Z1183⟩,⟨(R Z2184 u108 108),Z5956,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2989,Z6829,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z446 65),(R Z4795 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1438 96),(R (R (R Z5353 u36 36) u86 86) u100 100),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u38 Z2365 38),Z6132,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3177,Z6998,Z3177,Z3177⟩⟩,⟨⟨Z696,(R (R Z4905 u76 76) u86 86),Z696,Z696⟩,⟨Z1808,Z5492,Z1808,Z1808⟩,⟨(R u113 Z2569 113),Z6472,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3412,Z7149,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R Z7530 u88 88),(R u65 Z65 65)⟩,⟨Z987,(R Z5051 u76 76),Z987,Z987⟩,⟨Z2104,(R (R Z5779 u36 36) u100 100),Z2104,Z2104⟩,⟨(R u127 Z2846 127),Z6704,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4693,Z7739,(R Z295 u102 102)⟩,⟨Z1238,Z5218,Z1238,Z1238⟩,⟨(R Z2240 u108 108),Z6003,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3018,(R Z6887 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z485,(R Z4818 u90 90),Z485,Z485⟩,⟨(R Z1496 u95 95),(R Z5394 u86 86),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2396 u102 102),Z6244,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3221,Z7036,Z3221,Z3221⟩⟩,⟨⟨Z722,(R Z4931 u76 76),Z722,Z722⟩,⟨Z1923,(R Z5525 u90 90),Z1923,Z1923⟩,⟨(R u113 Z2623 113),Z6539,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3501,(R Z7310 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R Z7564 u88 88),(R u65 Z126 65)⟩,⟨Z1046,(R Z5085 u86 86),Z1046,Z1046⟩,⟨Z2136,Z5826,Z2136,Z2136⟩,⟨Z2888,Z6732,Z2888,Z2888⟩⟩,⟨⟨(R u79 Z343 79),(R Z4748 u76 76),Z7767,(R u79 Z343 79)⟩,⟨Z1307,Z5290,Z1307,Z1307⟩,⟨(R u44 (R Z2268 u36 36) 44),(R Z6048 u88 88),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3082,Z6933,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z557 79),Z4847,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5413 u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u44 Z2467 44),Z6319,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u127 Z3255 127),(R Z7091 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4954 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1940 38),(R Z5581 u90 90),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2678,Z6575,Z2678,Z2678⟩,⟨Z3572,Z7375,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z179,Z3876,Z7629,Z179⟩,⟨Z1092,(R (R Z5155 u36 36) u100 100),Z1092,Z1092⟩,⟨(R u44 Z2152 44),Z5856,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2946 113),(R Z6794 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z392,(R Z4768 u86 86),Z392,Z392⟩,⟨(R Z1390 u95 95),(R Z5323 u86 86),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2343,Z6087,Z2343,Z2343⟩,⟨(R u63 Z3125 63),Z6970,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4885,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5447,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2526 113),(R Z6396 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,Z7118,Z3324,Z3324⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4989 u76 76),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2013,(R (R Z5665 u36 36) u100 100),Z2013,Z2013⟩,⟨(R u49 Z2719 49),Z6615,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3639,Z7423,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3703,(R Z7509 u88 88),(R u65 Z32 65)⟩,⟨(R Z964 u81 81),(R Z5038 u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z2055 u36 36),(R (R Z5766 u36 36) u100 100),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6664,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z247,(R (R (R Z4273 u36 36) u86 86) u100 100),Z7694,Z247⟩,⟨Z1189,(R Z5193 u86 86),Z1189,Z1189⟩,⟨Z2189,Z5968,Z2189,Z2189⟩,⟨Z2994,Z6840,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z452 65),(R Z4799 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1464,(R Z5361 u86 86),Z1464,Z1464⟩,⟨Z2371,Z6140,Z2371,Z2371⟩,⟨Z3199,Z7009,Z3199,Z3199⟩⟩,⟨⟨Z706,(R Z4915 u76 76),Z706,Z706⟩,⟨(R Z1815 u100 100),Z5499,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2573 113),Z6491,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3451,Z7157,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3762,(R Z7542 u88 88),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z999 82),(R Z5055 u76 76),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2109,(R (R Z5783 u36 36) u100 100),Z2109,Z2109⟩,⟨(R u127 Z2852 127),Z6712,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4734 u76 76),Z7746,(R (R Z299 u86 86) u102 102)⟩,⟨Z1280,(R Z5228 u90 90),Z1280,Z1280⟩,⟨(R u44 Z2246 44),Z6016,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3037 63),Z6893,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4823 u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1505,(R Z5400 u86 86),Z1505,Z1505⟩,⟨(R Z2400 u102 102),Z6260,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R Z3225 u128 128),Z7065,(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4938 u76 76) u86 86) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1928 38),(R (R (R Z5546 u36 36) u90 90) u100 100),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2634 113),Z6547,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3519,Z7322,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3831,Z7586,(R u65 Z130 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5098,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u44 Z2140 44),Z5836,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R (R Z2907 u88 88) u128 128),Z6745,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨Z356,(R Z4752 u86 86),Z7801,Z356⟩,⟨(R Z1314 u18 18),Z5296,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2304,Z6059,Z2304,Z2304⟩,⟨(R u44 Z3088 44),Z6943,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4863 u36 36) u100 100),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u96 Z1644 96),(R Z5417 u86 86),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6347,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),Z7097,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4963 u76 76),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u38 Z1944 38),(R (R Z5610 u36 36) u100 100),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2686,Z6587,Z2686,Z2686⟩,⟨Z3579,Z7396,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3880,Z7641,(R (R Z191 u76 76) u100 100)⟩,⟨Z1135,Z5169,Z1135,Z1135⟩,⟨Z2156,Z5860,Z2156,Z2156⟩,⟨(R u113 Z2955 113),(R Z6799 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z402 u88 88),Z4777,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1396,(R (R Z5327 u86 86) u90 90),Z1396,Z1396⟩,⟨Z2348,Z6093,Z2348,Z2348⟩,⟨(R u63 Z3136 63),Z6975,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4890,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5465 u36 36) u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2531 113),Z6412,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3351,Z7122,Z3351,Z3351⟩⟩,⟨⟨(R u82 Z906 82),(R Z5001 u76 76),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z2022,(R (R Z5670 u36 36) u100 100),Z2022,Z2022⟩,⟨(R u113 Z2733 113),Z6623,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3647,Z7436,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3665,Z7466,(R u1 Z9 1)⟩,⟨Z917,(R (R (R Z5017 u36 36) u76 76) u100 100),Z917,Z917⟩,⟨Z2030,Z5697,Z2030,Z2030⟩,⟨(R u113 Z2745 113),Z6632,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3984,Z7650,(R u1 Z201 1)⟩,⟨Z1171,Z5176,Z1171,Z1171⟩,⟨Z2171,Z5870,Z2171,Z2171⟩,⟨Z2977,Z6807,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z414 1),Z4783,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1409,(R (R Z5337 u86 86) u90 90),Z1409,Z1409⟩,⟨(R u38 Z2356 38),Z6108,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3154 127),Z6984,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z688,Z4898,Z688,Z688⟩,⟨Z1765,(R (R Z5470 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u49 Z2542 49),Z6440,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3372,Z7129,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3732,(R Z7518 u88 88),(R u1 Z39 1)⟩,⟨Z970,(R Z5043 u76 76),Z970,Z970⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z5771 u36 36) u100 100),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u63 Z2814 63),Z6691,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z4332 u36 36) u100 100),Z7710,(R u38 Z263 38)⟩,⟨Z1201,(R Z5203 u86 86),Z1201,Z1201⟩,⟨Z2229,Z5984,Z2229,Z2229⟩,⟨Z3008,Z6866,Z3008,Z3008⟩⟩,⟨⟨Z472,Z4806,Z472,Z472⟩,⟨Z1478,(R (R (R Z5378 u36 36) u86 86) u100 100),Z1478,Z1478⟩,⟨Z2381,Z6156,Z2381,Z2381⟩,⟨Z3208,Z7018,Z3208,Z3208⟩⟩,⟨⟨Z715,(R Z4920 u76 76),Z715,Z715⟩,⟨Z1897,Z5505,Z1897,Z1897⟩,⟨Z2594,Z6507,Z2594,Z2594⟩,⟨Z3458,Z7169,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R Z7548 u88 88),(R u1 Z92 1)⟩,⟨(R u82 Z1010 82),Z5069,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2122,(R (R Z5788 u36 36) u100 100),Z2122,Z2122⟩,⟨Z2872,Z6719,Z2872,Z2872⟩⟩,⟨⟨(R u15 Z318 15),(R Z4739 u76 76),Z7753,(R u15 Z318 15)⟩,⟨(R Z1287 u81 81),Z5256,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u44 Z2255 44),Z6028,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3056 127),Z6917,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4835,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1517,(R Z5406 u86 86),Z1517,Z1517⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6280,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3235 63),Z7071,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4946 u76 76) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1933 38),(R Z5563 u90 90),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2656,Z6560,Z2656,Z2656⟩,⟨Z3546,Z7343,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z158,Z3860,Z7593,Z158⟩,⟨Z1079,Z5124,Z1079,Z1079⟩,⟨Z2145,Z5847,Z2145,Z2145⟩,⟨(R u49 Z2920 49),Z6769,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z375,Z4760,Z7831,Z375⟩,⟨Z1369,Z5310,Z1369,Z1369⟩,⟨Z2327,Z6068,Z2327,Z2327⟩,⟨Z3106,(R Z6952 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z619 15),Z4876,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R Z5427 u90 90),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨(R u49 Z2512 49),(R Z6364 u88 88),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3270 63),Z7110,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4974 u76 76) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2001,Z5635,Z2001,Z2001⟩,⟨(R Z2696 u100 100),Z6596,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3595,(R Z7408 u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3682,(R Z7491 u88 88),(R u65 Z20 65)⟩,⟨Z941,(R Z5029 u76 76),Z941,Z941⟩,⟨Z2038,Z5705,Z2038,Z2038⟩,⟨(R u38 Z2769 38),Z6644,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z226 65),Z4043,Z7671,(R u65 Z226 65)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5183,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2181,Z5890,Z2181,Z2181⟩,⟨Z2984,Z6817,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1425 96),(R Z5348 u86 86),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u38 Z2362 38),Z6123,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3165 127),Z6993,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z693,Z4902,Z693,Z693⟩,⟨(R Z1788 u36 36),Z5486,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2547 49),Z6455,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3393,Z7134,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3742,(R Z7527 u88 88),(R u65 Z62 65)⟩,⟨Z978,(R Z5048 u76 76),Z978,Z978⟩,⟨(R Z2081 u100 100),(R (R Z5775 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z2837 127),Z6699,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z275,(R (R Z4584 u36 36) u100 100),Z7730,Z275⟩,⟨(R Z1208 u32 32),(R Z5207 u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2236 u108 108),Z5996,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3015 u90 90),Z6883,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z482,Z4812,Z482,Z482⟩,⟨Z1482,(R Z5391 u86 86),Z1482,Z1482⟩,⟨Z2390,Z6164,Z2390,Z2390⟩,⟨Z3212,Z7032,Z3212,Z3212⟩⟩,⟨⟨Z719,(R Z4925 u76 76),Z719,Z719⟩,⟨(R Z1919 u102 102),(R (R (R Z5511 u36 36) u90 90) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2610 49),Z6527,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3465,Z7296,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R Z7555 u88 88),(R u65 Z116 65)⟩,⟨(R Z1021 u88 88),(R (R (R Z5078 u36 36) u86 86) u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2133,Z5822,Z2133,Z2133⟩,⟨Z2880,Z6728,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z334 79),(R Z4745 u76 76),Z7764,(R u79 Z334 79)⟩,⟨Z1298,(R (R Z5274 u36 36) u100 100),Z1298,Z1298⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6043,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3063 127),Z6930,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4842,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 Z1529 96),(R Z5410 u86 86),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6300,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),(R Z7084 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4951 u76 76) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1937 38),(R Z5573 u90 90),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2671 u36 36),Z6568,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3563,Z7359,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3873,Z7610,(R Z166 u36 36)⟩,⟨Z1086,(R (R Z5152 u36 36) u100 100),Z1086,Z1086⟩,⟨(R u44 Z2149 44),Z5851,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u49 Z2932 49),Z6782,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z380,Z4765,Z7852,Z380⟩,⟨Z1376,(R Z5315 u86 86),Z1376,Z1376⟩,⟨Z2338,Z6076,Z2338,Z2338⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z6958 u88 88),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z645 79),Z4882,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5440,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2522 49),(R Z6388 u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3319,Z7115,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2007,Z5648,Z2007,Z2007⟩,⟨Z2700,Z6604,Z2700,Z2700⟩,⟨Z3633,Z7419,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3697,(R Z7500 u88 88),(R u65 Z25 65)⟩,⟨Z951,(R Z5033 u76 76),Z951,Z951⟩,⟨(R u38 Z2045 38),(R (R Z5763 u36 36) u100 100),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2790,Z6659,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z237 65),(R Z4112 u76 76),Z7687,(R u65 Z237 65)⟩,⟨Z1185,Z5188,Z1185,Z1185⟩,⟨(R Z2186 u108 108),Z5959,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2990,Z6836,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z447 65),(R Z4796 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5356 u86 86),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u38 Z2366 38),Z6135,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3194,Z6999,Z3194,Z3194⟩⟩,⟨⟨Z697,(R Z4906 u76 76),Z697,Z697⟩,⟨(R Z1812 u100 100),Z5493,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2570 113),Z6479,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3418,Z7150,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R Z7532 u88 88),(R u65 Z66 65)⟩,⟨Z989,(R Z5052 u76 76),Z989,Z989⟩,⟨Z2105,(R (R Z5780 u36 36) u100 100),Z2105,Z2105⟩,⟨(R u127 Z2847 127),Z6707,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4712,Z7741,(R (R Z296 u86 86) u102 102)⟩,⟨Z1259,Z5219,Z1259,Z1259⟩,⟨Z2241,Z6007,Z2241,Z2241⟩,⟨(R u63 Z3024 63),Z6889,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z492,(R Z4819 u90 90),Z492,Z492⟩,⟨(R Z1497 u95 95),(R Z5395 u86 86),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2397,Z6248,Z2397,Z2397⟩,⟨Z3222,(R Z7054 u88 88),Z3222,Z3222⟩⟩,⟨⟨Z723,(R Z4933 u76 76),Z723,Z723⟩,⟨(R u38 Z1925 38),(R (R (R Z5543 u36 36) u90 90) u100 100),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2624 113),Z6540,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3505,(R Z7311 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R Z7565 u88 88),(R u65 Z127 65)⟩,⟨Z1048,(R Z5086 u86 86),Z1048,Z1048⟩,⟨(R u44 Z2137 44),Z5832,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2891,(R Z6734 u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u79 Z346 79),(R Z4749 u76 76),Z7768,(R u79 Z346 79)⟩,⟨(R Z1309 u18 18),Z5292,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2295,Z6052,Z2295,Z2295⟩,⟨(R u44 Z3085 44),Z6934,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4860 u36 36) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5414 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2478,Z6323,Z2478,Z2478⟩,⟨(R u127 Z3257 127),(R Z7092 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1941 38),(R Z5585 u90 90),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2680,Z6576,Z2680,Z2680⟩,⟨Z3574,Z7381,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3877,Z7630,(R Z188 u76 76)⟩,⟨Z1096,(R (R Z5156 u36 36) u100 100),Z1096,Z1096⟩,⟨Z2153,Z5857,Z2153,Z2153⟩,⟨(R u113 Z2947 113),(R Z6795 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z394,Z4769,Z394,Z394⟩,⟨(R Z1392 u95 95),(R Z5324 u86 86),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2344,Z6088,Z2344,Z2344⟩,⟨(R u63 Z3126 63),Z6971,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4886,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5450,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2527 113),(R Z6399 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,Z7119,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2015,(R (R Z5666 u36 36) u100 100),Z2015,Z2015⟩,⟨(R u113 Z2727 113),Z6616,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3641,Z7432,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3706,(R Z7510 u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z965 u81 81),(R Z5039 u76 76),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2064,(R (R Z5767 u36 36) u100 100),Z2064,Z2064⟩,⟨(R (R Z2803 u86 86) u102 102),Z6667,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z249,(R (R (R Z4276 u36 36) u86 86) u100 100),Z7695,Z249⟩,⟨Z1192,(R (R Z5194 u86 86) u90 90),Z1192,Z1192⟩,⟨(R u44 Z2191 44),Z5972,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2997,Z6845,Z2997,Z2997⟩⟩,⟨⟨Z455,Z4800,Z455,Z455⟩,⟨Z1468,(R (R (R Z5374 u36 36) u86 86) u100 100),Z1468,Z1468⟩,⟨Z2375,Z6143,Z2375,Z2375⟩,⟨Z3200,Z7012,Z3200,Z3200⟩⟩,⟨⟨Z708,(R Z4916 u76 76),Z708,Z708⟩,⟨Z1817,Z5501,Z1817,Z1817⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6492,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3452,Z7159,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R Z7543 u88 88),(R u65 Z70 65)⟩,⟨(R u82 Z1000 82),(R Z5057 u86 86),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2110,(R (R Z5784 u36 36) u100 100),Z2110,Z2110⟩,⟨Z2855,Z6713,Z2855,Z2855⟩⟩,⟨⟨Z300,(R (R Z4735 u76 76) u86 86),Z7747,Z300⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5232 u90 90),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u44 Z2248 44),Z6019,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3045 127),Z6894,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4825 u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1506,(R Z5401 u86 86),Z1506,Z1506⟩,⟨Z2401,Z6264,Z2401,Z2401⟩,⟨(R Z3226 u128 128),Z7066,(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4939 u76 76) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1929 38),(R (R (R Z5547 u36 36) u90 90) u100 100),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2635 113),Z6548,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3521,Z7329,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z139,Z3842,Z7588,Z139⟩,⟨(R (R Z1071 u81 81) u86 86),Z5099,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2141,Z5838,Z2141,Z2141⟩,⟨(R (R Z2909 u88 88) u128 128),Z6746,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨Z359,Z4753,Z7813,Z359⟩,⟨Z1341,Z5299,Z1341,Z1341⟩,⟨Z2317,Z6060,Z2317,Z2317⟩,⟨(R u44 Z3091 44),Z6944,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4864 u36 36) u100 100),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R Z5418 u90 90),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R Z2504 u128 128),Z6348,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R u63 Z3265 63),Z7105,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4964 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1977,(R (R Z5613 u36 36) u100 100),Z1977,Z1977⟩,⟨Z2688,Z6588,Z2688,Z2688⟩,⟨Z3587,Z7397,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3881,Z7644,(R (R Z192 u76 76) u100 100)⟩,⟨Z1153,Z5172,Z1153,Z1153⟩,⟨Z2167,Z5864,Z2167,Z2167⟩,⟨(R u113 Z2956 113),(R Z6802 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z403 u88 88),Z4778,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1397,(R (R Z5328 u86 86) u90 90),Z1397,Z1397⟩,⟨(R u38 Z2350 38),Z6095,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3140 63),Z6979,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4892,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5466 u36 36) u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2534 113),Z6416,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3352,Z7124,Z3352,Z3352⟩⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R Z5013 u36 36) u76 76) u100 100),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨Z2024,Z5683,Z2024,Z2024⟩,⟨(R u113 Z2738 113),Z6624,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3649,Z7437,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30270 ok30270)
