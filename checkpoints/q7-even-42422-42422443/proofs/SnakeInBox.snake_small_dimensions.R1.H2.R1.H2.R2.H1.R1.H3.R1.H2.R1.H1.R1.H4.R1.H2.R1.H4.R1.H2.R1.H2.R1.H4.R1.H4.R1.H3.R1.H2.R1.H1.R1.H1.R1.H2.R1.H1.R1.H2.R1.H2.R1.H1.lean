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
private def s33447 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 8707854069482969071624) (lf 57349)) (node (lf 57728185999369) (lf 100059853537304) (lf 9003056044246666379320) (lf 57728185999369)) (node (lf 100949364644900102929465358) (lf 8855446057362144362542) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1925227) (lf 828743701672427540) (lf 1925227) (lf 1925227))) (node (node (lf 909820593553129611) (lf 3285391) (lf 1044946171204288524) (lf 909820593553129611)) (node (lf 62125695639569) (lf 783712101364776988) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327135158293) (lf 954865381221597242) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852679219) (lf 107764957872176) (lf 7852679219) (lf 7852679219))) (node (node (lf 117108525670547) (lf 981863889643962384) (lf 936839987327270950) (lf 117108525670547)) (node (lf 66524816023577) (lf 8855220874082240544808) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003407855819) (lf 131956428636256) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905708437736) (lf 1062972120223285308) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1319067) (lf 8043708236831480463376) (lf 1062957271447273520) (lf 1319067)) (node (lf 96718788228421268019740704) (lf 13825065004) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 942187) (lf 1004410478170505224) (lf 942187) (lf 942187)) (node (lf 8658067521) (lf 1044957723861254236) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 872488965) (lf 3293509) (lf 91262686642188) (lf 872488965)) (node (lf 90068884532266470469812234) (lf 131948912050200) (lf 8117477227315245695044) (lf 90068884532266470469812234)) (node (lf 1712209) (lf 1080966172666970164) (lf 1712209) (lf 1712209)) (node (lf 68727060930605) (lf 1044940126843371540) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745239183) (lf 3416479) (lf 846758097833033748) (lf 11745239183)) (node (lf 1089973376620322962) (lf 837755296893321244) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 134705007206597) (lf 954876376337989696) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727597867093) (lf 129757338239024) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429905047) (lf 8855193839290336739344) (lf 8707908129171172032550) (lf 14429905047)) (node (lf 103916399583387) (lf 131952670539816) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605853) (lf 8043744303011894837332) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 1044957722250641476) (lf 16846250203) (lf 16846250203))) (node (node (lf 2214830105) (lf 85765396856856) (lf 1062977062656868400) (lf 2214830105)) (node (lf 1630279) (lf 1135023662652096556) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 122605478772748) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 765686706262343688) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4765048839) (lf 3457359) (lf 114354578391052) (lf 4765048839)) (node (lf 59926672416781) (lf 1117005965339246616) (lf 8707908148962381332554) (lf 59926672416781)) (node (lf 123159329751184) (lf 16107044916) (lf 123159329751184) (lf 123159329751184)) (node (lf 16175194343) (lf 882796792805621798) (lf 16175194343) (lf 16175194343))) (node (node (lf 114908697059465) (lf 4496818200) (lf 7748461254658811691028) (lf 114908697059465)) (node (lf 93696104730989123407855638) (lf 131951865233436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 1008926169741606976) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298276040563618513108) (lf 882810542673657912) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12550627467) (lf 7895990169053459496976) (lf 8707709972986590625834) (lf 12550627467)) (node (lf 68723570860085) (lf 1116988373152940076) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218709) (lf 9298239996915272777818) (lf 139103322218709) (lf 139103322218709)) (node (lf 139105067180221) (lf 1062958370959122502) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15369314437) (lf 1134999473395925016) (lf 9002893911361545863218) (lf 15369314437)) (node (lf 99740291233317385788735498) (lf 1080959575597154350) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 6912794663) (lf 107764957872140) (lf 6912794663) (lf 6912794663)) (node (lf 3375389) (lf 7231871349203642138632) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740061028098951421956) (lf 3375457) (lf 891816085010481164) (lf 9740061028098951421956)) (node (lf 26941189365777) (lf 1135030259721961496) (lf 26941189365777) (lf 26941189365777)) (node (lf 133604958691475) (lf 954863182198341686) (lf 133604958691475) (lf 133604958691475)) (node (lf 62129454063665) (lf 860288695306485802) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013723795) (lf 136352529055808) (lf 7748542319452104507412) (lf 12013723795)) (node (lf 35737953558581) (lf 8855446047466539712540) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549304248956272724) (lf 138552290541646) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16577781975) (lf 1098983324787834936) (lf 16577781975) (lf 16577781975))) (node (node (lf 103914654638229) (lf 954842291477413904) (lf 990893079265738800) (lf 103914654638229)) (node (lf 16912982202) (lf 1116992771199516716) (lf 16912982202) (lf 16912982202)) (node (lf 1827035) (lf 860268901815189512) (lf 1827035) (lf 1827035)) (node (lf 1007727) (lf 945870277333106768) (lf 1007727) (lf 1007727))) (node (node (lf 127005875298439) (lf 963865983540641816) (lf 7748515317645549535288) (lf 127005875298439)) (node (lf 6241738765) (lf 119858445107246) (lf 6241738765) (lf 6241738765)) (node (lf 13282160193960349040680) (lf 127550328922124) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195179) (lf 7231952413996934955016) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 747678904554258444) (lf 77978150488493595035746308)) (node (lf 101716168335497) (lf 1116992771199516696) (lf 8560172059089269456956) (lf 101716168335497)) (node (lf 114912858300559) (lf 9298239972726016966702) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040960235) (lf 882786897200971796) (lf 16040960235) (lf 16040960235))) (node (node (lf 3020038157) (lf 3506545) (lf 1062963868517138444) (lf 3020038157)) (node (lf 1466419) (lf 819740897712701468) (lf 1466419) (lf 1466419)) (node (lf 7852433477) (lf 1116994970222854202) (lf 7852433477) (lf 7852433477)) (node (lf 16577896691) (lf 122608834625584) (lf 16577896691) (lf 16577896691))) (node (node (lf 116558702747794) (lf 1134986279256260624) (lf 7305739406784581795878) (lf 116558702747794)) (node (lf 12416630952) (lf 11274715176) (lf 12416630952) (lf 12416630952)) (node (lf 9224371956933029675162) (lf 138554572243056) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905574121656) (lf 1004411581708681284) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1826977) (lf 8043735258429244735504) (lf 936859778536783920) (lf 1826977)) (node (lf 680003) (lf 15033172012) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 936823495659749384) (lf 1925349) (lf 1925349)) (node (lf 8657969249) (lf 1099000919389798492) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630618117) (lf 3260743) (lf 1098969576328445964) (lf 4630618117)) (node (lf 128655344124075) (lf 14227767320) (lf 8117504248913009967172) (lf 128655344124075)) (node (lf 62128917192783) (lf 116553870213172) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091621) (lf 1098959680724262932) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11745222791) (lf 3539325) (lf 990873288056373268) (lf 11745222791)) (node (lf 33538661834773) (lf 8855274910680699322396) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098999269653364932) (lf 1117005965339246656) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 112434676557187077582389332) (lf 1004406082942500914) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3825410069) (lf 79169132527632) (lf 936842186350526506) (lf 3825410069)) (node (lf 7010609527555859234970) (lf 9150539916047970631720) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510321693) (lf 9150593983432754987092) (lf 6510321693) (lf 6510321693)) (node (lf 2072701) (lf 1098986074036666436) (lf 2072701) (lf 2072701))) (node (node (lf 2214797329) (lf 10469212184) (lf 7231952437086679138354) (lf 2214797329)) (node (lf 12027736546106338197510) (lf 1135026961187029036) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16443580645) (lf 93464864047116) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 882780298318807048) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3195219) (lf 134148203610124) (lf 13355786375)) (node (lf 91277957943850287122169870) (lf 1080980466318344216) (lf 9003074085033454960744) (lf 91277957943850287122169870)) (node (lf 131956429430928) (lf 1008922871206674484) (lf 131956429430928) (lf 131956429430928)) (node (lf 16040943791) (lf 1004418176765280294) (lf 16040943791) (lf 16040943791))) (node (node (lf 114358941237384) (lf 1080949679992365084) (lf 9002839851673342902292) (lf 114358941237384)) (node (lf 135802102669491) (lf 7896134290838605381660) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553853078) (lf 1080987063388209216) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1135041812513980628) (lf 1004411580903374904) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 18143888187405) (lf 9664102416) (lf 828760191729549360) (lf 18143888187405)) (node (lf 35738221977645) (lf 4295393324) (lf 35738221977645) (lf 35738221977645)) (node (lf 1135030266232520916) (lf 9298276029010826690656) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139104664395965) (lf 936859779543466058) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1867908) (lf 102258474057752) (lf 9003001997752602951730) (lf 1867908)) (node (lf 981897982089117834) (lf 8264979110216524578862) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15638257831) (lf 108858027065356) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 6936741458422261956616) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79174032212100) (lf 3514795) (lf 1044938474622779404) (lf 79174032212100)) (node (lf 62125695688745) (lf 756690502258327580) (lf 62125695688745) (lf 62125695688745)) (node (lf 8043744303020015894674) (lf 1135007169977516086) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111225898279994892218925104) (lf 1004410480452206634) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14161436819) (lf 1008923977362178134) (lf 8707800032884510294036) (lf 14161436819)) (node (lf 35737953558553) (lf 819747494782402600) (lf 35737953558553) (lf 35737953558553)) (node (lf 1549304248956256280) (lf 131955623329876) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2039929) (lf 882808887433527356) (lf 2039929) (lf 2039929))) (node (node (lf 846764701413228692) (lf 1080943082922835984) (lf 882808885621522480) (lf 846764701413228692)) (node (lf 532543) (lf 1008908577555300396) (lf 532543) (lf 532543)) (node (lf 6510321745) (lf 1004393985495842824) (lf 6510321745) (lf 6510321745)) (node (lf 2056431) (lf 1044957723055947856) (lf 2056431) (lf 2056431))) (node (node (lf 1035927981128999046) (lf 100059182432280) (lf 9002893914660080746552) (lf 1035927981128999046)) (node (lf 5436383245) (lf 138550143057966) (lf 5436383245) (lf 5436383245)) (node (lf 136905372803303) (lf 129757338238988) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359023) (lf 8707691939896383438856) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 846758097832804364) (lf 1597573)) (node (lf 15637881001) (lf 954865381221548056) (lf 8117477222917199183932) (lf 15637881001)) (node (lf 113813078204559) (lf 963870381587218484) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943819) (lf 1004411578487455764) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 3277173) (lf 1062977062656868364) (lf 1171471)) (node (lf 102816619585683) (lf 927827290380206108) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995510293) (lf 13825065024) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880275) (lf 122609505796144) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 85771570872336) (lf 7305757421183091310630) (lf 1237015)) (node (lf 16644513960) (lf 11274813480) (lf 16644513960) (lf 16644513960)) (node (lf 53332555817045) (lf 9298113889528636407886) (lf 53332555817045) (lf 53332555817045)) (node (lf 8255332443) (lf 936856481008582724) (lf 8255332443) (lf 8255332443))) (node (node (lf 1826971) (lf 8265105194513416765456) (lf 990906273405468720) (lf 1826971)) (node (lf 1728707) (lf 954876376337989676) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 1044940126038065160) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 1099005865245966440) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3195211) (lf 882798990016725004) (lf 13221568645)) (node (lf 33538393350187) (lf 16107044888) (lf 8117513256112264724548) (lf 33538393350187)) (node (lf 6510223377) (lf 131948912050228) (lf 6510223377) (lf 6510223377)) (node (lf 138554573168874) (lf 122606686961702) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1187857) (lf 3539327) (lf 6936777493816350752788) (lf 1187857)) (node (lf 64325524332597) (lf 1080949679992602652) (lf 64325524332597) (lf 64325524332597)) (node (lf 9003002017000365523092) (lf 1080980466318344256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 112434676557187076642734132) (lf 1004411580500721714) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 6107144219) (lf 981863889644126224) (lf 7231925411090868355114) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 95661001654316) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556701) (lf 9150566962934502342742) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658288700) (lf 945864779774967878) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6509830161) (lf 1008892084880637976) (lf 9002857882564526833714) (lf 6509830161)) (node (lf 1035945575865442498) (lf 1117024657037197356) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906676933) (lf 14965669900) (lf 15906676933) (lf 15906676933)) (node (lf 3408145) (lf 1062924286097981448) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355901063) (lf 3178841) (lf 882806686598234124) (lf 13355901063)) (node (lf 131403384971407) (lf 1080981565829988376) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438020456222141603906) (lf 1008923970718318644) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8855513644349823500462) (lf 1062954526560845862) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1204243) (lf 117660831105068) (lf 8707709960891962720276) (lf 1204243)) (node (lf 135801968418967) (lf 7896161312436369653788) (lf 135801968418967) (lf 135801968418967)) (node (lf 5839167513) (lf 1135039055815114816) (lf 5839167513) (lf 5839167513)) (node (lf 7986896951) (lf 1004418177973239864) (lf 7986896951) (lf 7986896951))) (node (node (lf 85837127537679366701088780) (lf 819734301314039824) (lf 1062947375842476080) (lf 85837127537679366701088780)) (node (lf 68723839311917) (lf 119852807651372) (lf 68723839311917) (lf 68723839311917)) (node (lf 1135028616763703452) (lf 122606687084582) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1139548161054572732) (lf 1004423676739420234) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88859811084653856798556166) (lf 117653515894808) (lf 7231970454783723536440) (lf 88859811084653856798556166)) (node (lf 5436432453) (lf 981880382318706734) (lf 5436432453) (lf 5436432453)) (node (lf 16577781927) (lf 114355585286156) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 936823494652854280) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2885787659) (lf 3228003) (lf 936856480001851404) (lf 2885787659)) (node (lf 35737416605737) (lf 85765396987932) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 131953610063926) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 1098971775352168490) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46731190542357) (lf 702640708586242064) (lf 8707908119275567382548) (lf 46731190542357)) (node (lf 35737953542185) (lf 954855485616783400) (lf 35737953542185) (lf 35737953542185)) (node (lf 104576584825608357357961242) (lf 123159664394326) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121131065) (lf 1004413780195098684) (lf 8121131065) (lf 8121131065))) (node (node (lf 990895282651873428) (lf 116557896908816) (lf 1044938474622779440) (lf 990895282651873428)) (node (lf 1564859) (lf 113254932676652) (lf 1564859) (lf 1564859)) (node (lf 123709958095008) (lf 122604673695752) (lf 123709958095008) (lf 123709958095008)) (node (lf 2023647) (lf 1004423677276291154) (lf 2023647) (lf 2023647))) (node (node (lf 26940786663433) (lf 113254932578328) (lf 8707773031077955321912) (lf 26940786663433)) (node (lf 7315628101) (lf 8855392014166615818286) (lf 7315628101) (lf 7315628101)) (node (lf 132506789388457) (lf 860278798225293332) (lf 132506789388457) (lf 132506789388457)) (node (lf 3211569) (lf 9002857859474782650376) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597579) (lf 3547567) (lf 1044916484389896204) (lf 1597579)) (node (lf 1400875) (lf 116553870213144) (lf 8707854098070271393852) (lf 1400875)) (node (lf 8191291231262545068174) (lf 1116992771199516724) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15772246187) (lf 945837291984273428) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301723143) (lf 3449251) (lf 8707610881700160389140) (lf 5301723143)) (node (lf 102266796662930) (lf 1134992876326256668) (lf 102266796662930) (lf 102266796662930)) (node (lf 134705007206611) (lf 15033172032) (lf 134705007206611) (lf 134705007206611)) (node (lf 16309182643) (lf 127556167467056) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159251) (lf 756683905188560912) (lf 8707745999584586399782) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 1134999473396121640) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605909) (lf 9298140911126400680014) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599003) (lf 990899676537126980) (lf 16980599003) (lf 16980599003))) (node (node (lf 1564815) (lf 9150666003643397701648) (lf 1062964968028782640) (lf 1564815)) (node (lf 116561454579844) (lf 981901273039798316) (lf 116561454579844) (lf 116561454579844)) (node (lf 1876069) (lf 1098953083654496264) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 1099008059235991647) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3391821) (lf 101158828245004) (lf 1105927)) (node (lf 59927477723179) (lf 963883575726948376) (lf 9003074065242245660740) (lf 59927477723179)) (node (lf 123709085573265) (lf 14227767348) (lf 123709085573265) (lf 123709085573265)) (node (lf 7584211023) (lf 1004403883113906214) (lf 7584211023) (lf 7584211023))) (node (node (lf 44533509398541) (lf 1080971122617221136) (lf 7231952420594004721684) (lf 44533509398541)) (node (lf 11363716799950966136882) (lf 116558702215196) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5839151127) (lf 1008923970718318656) (lf 5839151127) (lf 5839151127)) (node (lf 139104933028069) (lf 1062972119552196658) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12550643867) (lf 1134986279256424464) (lf 8707691958588081111082) (lf 12550643867)) (node (lf 35738222026781) (lf 11677319212) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890977949) (lf 9150666042126304673878) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067245805) (lf 1044943978019749958) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 15100813457) (lf 92361929850904) (lf 7748515314347014651954) (lf 15100813457)) (node (lf 8486466157489704943750) (lf 95661807009838) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876165) (lf 122607894986764) (lf 1876165) (lf 1876165)) (node (lf 3178773) (lf 8707529810309797806088) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9739988966106397196292) (lf 3359067) (lf 1044936275599491084) (lf 9739988966106397196292)) (node (lf 1071961176664227982) (lf 1117012562409111576) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410953392339) (lf 1080987063388209204) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129722695729) (lf 105014769352746) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10134659219) (lf 116553870213155) (lf 7748515297854340235284) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 8043744272225569259548) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967253) (lf 119860592590926) (lf 8120967253) (lf 8120967253)) (node (lf 16712130775) (lf 1044957721445335096) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663781805736230924) (lf 837748699823554576) (lf 891813885987192880) (lf 85837127663781805736230924)) (node (lf 68723570810909) (lf 837769590141796396) (lf 68723570810909) (lf 68723570810909)) (node (lf 778331) (lf 129755190755423) (lf 778331) (lf 778331)) (node (lf 1056887) (lf 1062972121162809418) (lf 1056887) (lf 1056887))) (node (node (lf 127005338443943) (lf 138546786959384) (lf 8707709980683172020280) (lf 127005338443943)) (node (lf 6241738821) (lf 1135002771931004974) (lf 6241738821) (lf 6241738821)) (node (lf 66527500754985) (lf 122609640030220) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227943) (lf 7231925392399170682888) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13624270987) (lf 3178857) (lf 1062957271447273484) (lf 13624270987)) (node (lf 62126769446957) (lf 1008892084880769052) (lf 62126769446957) (lf 62126769446957)) (node (lf 5704933397) (lf 9150539923744552026166) (lf 5704933397) (lf 5704933397)) (node (lf 132507124957392) (lf 105015708942384) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 83418980840616371656237074) (lf 79169132363792) (lf 828753594659766310) (lf 83418980840616371656237074)) (node (lf 66524279119913) (lf 1134999473395957800) (lf 66524279119913) (lf 66524279119913)) (node (lf 138003542139091) (lf 123159932829786) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775554793) (lf 1044957721713770556) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 778273) (lf 131951059927056) (lf 909834881834975280) (lf 778273)) (node (lf 96716463925156082222497824) (lf 123151745286188) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 942181) (lf 1004403881100640264) (lf 942181) (lf 942181)) (node (lf 1126035162746568894) (lf 1062972121699680338) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 57727112241161) (lf 123151745187864) (lf 9002956965054864048184) (lf 57727112241161)) (node (lf 12249124504285802479628) (lf 9150548926545760272430) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1080992019110461608) (lf 105013292957716) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3375413) (lf 8560172030501967134728) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155653) (lf 3326265) (lf 8707908112678497615880) (lf 155653)) (node (lf 12416524455) (lf 12214255640) (lf 9003074058645175894072) (lf 12416524455)) (node (lf 100949364644900102929432590) (lf 9150593962542034059310) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315742795) (lf 1004403881905946644) (lf 7315742795) (lf 7315742795))) (node (node (lf 15944059559947) (lf 3408241) (lf 1062960569982205964) (lf 15944059559947)) (node (lf 62126769446929) (lf 7822203199355556839452) (lf 62126769446929) (lf 62126769446929)) (node (lf 6241820741) (lf 981886979388473402) (lf 6241820741) (lf 6241820741)) (node (lf 7986896979) (lf 107758515421232) (lf 7986896979) (lf 7986896979))) (node (node (lf 117108525670533) (lf 1008885487810838544) (lf 1062940778772693030) (lf 117108525670533)) (node (lf 66524279021593) (lf 819747494782468136) (lf 66524279021593) (lf 66524279021593)) (node (lf 120410684874907) (lf 136354475212896) (lf 120410684874907) (lf 120410684874907)) (node (lf 1121531563521933496) (lf 1099000917242314812) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1319063) (lf 9150512881256066826256) (lf 1098986069003108400) (lf 1319063)) (node (lf 565315) (lf 14227767340) (lf 565315) (lf 565315)) (node (lf 942115) (lf 891817738707189768) (lf 942115) (lf 942115)) (node (lf 8658034801) (lf 1062970465587028060) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 846767993437601804) (lf 1409359877)) (node (lf 102816082649227) (lf 136347495432216) (lf 8560199085085080240196) (lf 102816082649227)) (node (lf 6510223439) (lf 1135009369000722484) (lf 6510223439) (lf 6510223439)) (node (lf 7584194605) (lf 1044957719029415956) (lf 7584194605) (lf 7584194605))) (node (node (lf 13892722831) (lf 3441021) (lf 882786895388868628) (lf 13892722831)) (node (lf 33538930286643) (lf 102265050841116) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510330671253) (lf 963883575726948416) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727597867061) (lf 134148203995184) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 963870385950048390) (lf 783705503087034384) (lf 9003074048749571244070) (lf 963870385950048390)) (node (lf 138001394393259) (lf 136350717116456) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510321749) (lf 8265105231896812109908) (lf 6510321749) (lf 6510321749)) (node (lf 16846250171) (lf 1062957277017636932) (lf 16846250171) (lf 16846250171))) (node (node (lf 2214830097) (lf 819740897712504856) (lf 1099005860212703280) (lf 2214830097)) (node (lf 47834057990151) (lf 1008923970718318636) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693637) (lf 105014500835340) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 74770012012552) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597689991) (lf 3490127) (lf 120952453464076) (lf 9597689991)) (node (lf 59927477723149) (lf 1135020364117164056) (lf 9003074068540780544074) (lf 59927477723149)) (node (lf 131955422773392) (lf 16643981364) (lf 131955422773392) (lf 131955422773392)) (node (lf 16175194319) (lf 1004410480183771174) (lf 16175194319) (lf 16175194319))) (node (node (lf 114909770817673) (lf 286744) (lf 8117396136133673811988) (lf 114909770817673)) (node (lf 93696104730989123407757334) (lf 136349911810076) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951430) (lf 1080983764853276736) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1135043461982863588) (lf 882806688410271800) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14698111115) (lf 8855220860888101011472) (lf 7674728333653995716650) (lf 14698111115)) (node (lf 33539064438813) (lf 1135002771930857516) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890928797) (lf 9298276025712291807322) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067049149) (lf 1098987173548294214) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1376388) (lf 95660598984728) (lf 8707773027779420438578) (lf 1376388)) (node (lf 129207314800843) (lf 1135002771930906670) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040927463) (lf 107758515421196) (lf 16040927463) (lf 16040927463)) (node (lf 3391773) (lf 8707610875103090622472) (lf 3391773) (lf 3391773)))) (node (node (node (lf 92918464454791) (lf 3408225) (lf 909830483788398604) (lf 92918464454791)) (node (lf 62125695688749) (lf 1117024657037197336) (lf 62125695688749) (lf 62125695688749)) (node (lf 133605361377491) (lf 1008906378532094006) (lf 133605361377491) (lf 133605361377491)) (node (lf 111225344864161882050265136) (lf 1004406082405629994) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14161207443) (lf 14362001443) (lf 8117477200926966628372) (lf 14161207443)) (node (lf 31339772813337) (lf 9298239962830412316700) (lf 31339772813337) (lf 31339772813337)) (node (lf 1549291054145634328) (lf 117661971955796) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16577781943) (lf 1098979471933562936) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506840682645) (lf 963849490866372624) (lf 1044936275599491120) (lf 121506840682645)) (node (lf 138551150198940) (lf 102258876825644) (lf 138551150198940) (lf 138551150198940)) (node (lf 1827031) (lf 666607518017028104) (lf 1827031) (lf 1827031)) (node (lf 1007711) (lf 990906273606893648) (lf 1007711) (lf 1007711))) (node (node (lf 819750800968704134) (lf 1008901980485435416) (lf 8117450199120411656248) (lf 819750800968704134)) (node (lf 7315480589) (lf 123156980039726) (lf 7315480589) (lf 7315480589)) (node (lf 13282196222757368004648) (lf 127558314950668) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3244331) (lf 7453313342881852227592) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 765693303332175884) (lf 1106053)) (node (lf 128105521160359) (lf 1135007169977434136) (lf 8707746011679214305340) (lf 128105521160359)) (node (lf 131405666967751) (lf 100059853537332) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846266603) (lf 1004410478975811604) (lf 16846266603) (lf 16846266603))) (node (node (lf 3020005381) (lf 3539313) (lf 1098992666072973324) (lf 3020005381)) (node (lf 32439284441139) (lf 837755296490618908) (lf 32439284441139) (lf 32439284441139)) (node (lf 5704818709) (lf 116560715481146) (lf 5704818709) (lf 5704818709)) (node (lf 16846332147) (lf 111063492804656) (lf 16846332147) (lf 16846332147))) (node (node (lf 116558232961156) (lf 702640709660016656) (lf 8560118003799113007142) (lf 116558232961156)) (node (lf 136351858475176) (lf 1008898681950601256) (lf 136351858475176) (lf 136351858475176)) (node (lf 9224371956933029609626) (lf 138555109113976) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056315) (lf 909834889686761540) (lf 2056315) (lf 2056315))) (node (node (lf 1269911) (lf 8265096187314162008080) (lf 990902974870536240) (lf 1269911)) (node (lf 1614019) (lf 16107044908) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1004418174752014344) (lf 1990885) (lf 1990885)) (node (lf 8657969217) (lf 1062977068226936936) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 93461709930508) (lf 4630683653)) (node (lf 128654538793098) (lf 14362001432) (lf 8560226106682844512324) (lf 128654538793098)) (node (lf 53331750412305) (lf 117653516058676) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135039063399416036) (lf 1099000914557960212) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13892706439) (lf 3359103) (lf 1062930883168043028) (lf 13892706439)) (node (lf 64325524299827) (lf 10469507100) (lf 64325524299827) (lf 64325524299827)) (node (lf 990909030104334484) (lf 963886874261880896) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 112434676557187077582258228) (lf 882810542271004722) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 3825410057) (lf 9664036880) (lf 1044928579018031146) (lf 3825410057)) (node (lf 9224227824150620029098) (lf 8265105207707556298792) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057693) (lf 9298167936022699835476) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 1098986069003329604) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 4362346521) (lf 954848888546885656) (lf 8560118010396182773810) (lf 4362346521)) (node (lf 12027736550504384708614) (lf 1080987063388209196) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241477) (lf 122606955347980) (lf 15638241477) (lf 15638241477)) (node (lf 3178765) (lf 909801896485683208) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3227987) (lf 1062947375842476044) (lf 11208351879)) (node (lf 91277957943850287122137102) (lf 1117009263874179096) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1728595) (lf 1080980466318344244) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 1004423674323501094) (lf 16040911055) (lf 16040911055))) (node (node (lf 114359947894926) (lf 1080949679992627228) (lf 7231970434992514236436) (lf 114359947894926)) (node (lf 101717107859607) (lf 8043708243428550230044) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 1117015860944044096) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135043461982748884) (lf 909832140437930040) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 33537050976269) (lf 954842291477315600) (lf 846774590507466800) (lf 33537050976269)) (node (lf 35738221977629) (lf 426028) (lf 35738221977629) (lf 35738221977629)) (node (lf 1008927827197329564) (lf 9298276037806919712880) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139104127525053) (lf 1004417079669555274) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1368103) (lf 4295327768) (lf 8707908135768241799218) (lf 1368103)) (node (lf 1053955576127045770) (lf 11677466670) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911047) (lf 122608834625548) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 828737101985349640) (lf 3359007) (lf 3359007)))) (node (node (node (lf 92368171745412) (lf 3539297) (lf 1062952873400696844) (lf 92368171745412)) (node (lf 35737416622097) (lf 756690502795198492) (lf 35737416622097) (lf 35737416622097)) (node (lf 8929188018558074372242) (lf 116560447045686) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192107241) (lf 891817740988891178) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7748434236364146507923) (lf 1117010363385823267) (lf 8117513229723985657876) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 837761893560320040) (lf 66524816023607) (lf 66524816023607)) (node (lf 1794139) (lf 136353669906516) (lf 1794139) (lf 1794139)) (node (lf 70926621122665) (lf 1004410481660166204) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 990879889489084564) (lf 1116971880478670864) (lf 891816085010481200) (lf 990879889489084564)) (node (lf 516155) (lf 1080966172666970156) (lf 516155) (lf 516155)) (node (lf 106390194929471084095471648) (lf 860280996443275272) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056415) (lf 1062963868517261392) (lf 2056415) (lf 2056415))) (node (node (lf 1035927981531652230) (lf 102258474123288) (lf 8707755016679445807160) (lf 1035927981531652230)) (node (lf 7315628113) (lf 8265069182209072152622) (lf 7315628113) (lf 7315628113)) (node (lf 132506789404841) (lf 134153237331980) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408175) (lf 7231970428395444469768) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 882786895388639244) (lf 1138823)) (node (lf 15637749897) (lf 1135009369000722456) (lf 8707773033276978577468) (lf 15637749897)) (node (lf 131405532717199) (lf 981884780365135924) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943787) (lf 909808494965243924) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154255887) (lf 3309941) (lf 1099005860212703244) (lf 3154255887)) (node (lf 133603213631667) (lf 954848888547082268) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045589) (lf 14227767360) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880243) (lf 122609640030256) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691192343) (lf 7600761199080276983824) (lf 8707709970787567370278) (lf 3691192343)) (node (lf 1531963) (lf 1008898681950699560) (lf 1531963) (lf 1531963)) (node (lf 6510321755) (lf 8265105228598277226574) (lf 6510321755) (lf 6510321755)) (node (lf 8255135803) (lf 945863686705791044) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237135) (lf 8855401004873196158992) (lf 1044949469739221040) (lf 1237135)) (node (lf 1613893) (lf 963883575726948396) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 1044957718224109576) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 1099005860212703327) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1220741) (lf 3244363) (lf 1044928579017981964) (lf 1220741)) (node (lf 26941055131661) (lf 16643981336) (lf 9002956971651933814852) (lf 26941055131661)) (node (lf 7583965201) (lf 136347495432244) (lf 7583965201) (lf 7583965201)) (node (lf 138554371817700) (lf 860285396503117862) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 26939175854093) (lf 107212047908880) (lf 7231925398996240449556) (lf 26939175854093)) (node (lf 64325255864341) (lf 1116978477548437532) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653250196) (lf 1117009263874179136) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104933028083) (lf 936846585403932722) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 6107389979) (lf 1008885487811002384) (lf 6936804527508742930474) (lf 6107389979)) (node (lf 1548349) (lf 819750793317302316) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 8855446079352376918102) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672121417788) (lf 1004418178912763974) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6510092321) (lf 1080949679992307736) (lf 7305793456577180106802) (lf 6510092321)) (node (lf 963883583311200390) (lf 1135039055815114796) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1941733) (lf 122607492284428) (lf 1941733) (lf 1941733)) (node (lf 3457297) (lf 666607514862911496) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13356032135) (lf 3211609) (lf 909828284765110284) (lf 13356032135)) (node (lf 855780147877691534) (lf 1117010363385823256) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102157552558725185994768402) (lf 1135024762163740724) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1974385) (lf 1098983323579875366) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 123158389325868) (lf 9002857866071852417044) (lf 3422724115)) (node (lf 135801968320663) (lf 8043735265026314502172) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120967255) (lf 1135043453861691456) (lf 8120967255) (lf 8120967255)) (node (lf 7986667575) (lf 990896933730746424) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663781805736280084) (lf 7822239221555506102288) (lf 1098976173398310960) (lf 85837127663781805736280084)) (node (lf 68723839311901) (lf 123151745187884) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135030266232471708) (lf 105015977697340) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1139548160517701820) (lf 1044946171204460618) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 88859811120682653817520134) (lf 123151745122328) (lf 7305757431078695960632) (lf 88859811120682653817520134)) (node (lf 6241787979) (lf 1008901980485582894) (lf 6241787979) (lf 6241787979)) (node (lf 15503777959) (lf 122609505796108) (lf 15503777959) (lf 15503777959)) (node (lf 3522847) (lf 1044909887320358920) (lf 3522847) (lf 3522847)))) (node (node (node (lf 5033271307) (lf 3260771) (lf 945863679390810124) (lf 5033271307)) (node (lf 26941055115281) (lf 85766202294300) (lf 26941055115281) (lf 26941055115281)) (node (lf 6241820755) (lf 136351656640566) (lf 6241820755) (lf 6241820755)) (node (lf 1085498367919587536) (lf 1099000916034355242) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 46732801155093) (lf 79167790186512) (lf 9003056024455457079316) (lf 46732801155093)) (node (lf 35737953542169) (lf 1008898681950535720) (lf 35737953542169) (lf 35737953542169)) (node (lf 104576584825608357357895706) (lf 131955757547606) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658034793) (lf 1004418178241675324) (lf 8658034793) (lf 8658034793))) (node (node (lf 990895282853224596) (lf 117657408552976) (lf 1062952873400696880) (lf 990895282853224596)) (node (lf 1564855) (lf 116553870213164) (lf 1564855) (lf 1564855)) (node (lf 1013431976714698912) (lf 860285394489851912) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2023615) (lf 1044950569250971730) (lf 2023615) (lf 2023615))) (node (node (lf 57727649128487) (lf 116553870114840) (lf 8117504242315940200504) (lf 57727649128487)) (node (lf 6241689613) (lf 9298113871936450363438) (lf 6241689613) (lf 6241689613)) (node (lf 136904835899561) (lf 1004393986301149204) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244337) (lf 7453367386077380771848) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597587) (lf 3178821) (lf 1062930883167813644) (lf 1597587)) (node (lf 32438747504683) (lf 117653516058648) (lf 8707908141265799938108) (lf 32438747504683)) (node (lf 8781650092566125297806) (lf 1135007169977434164) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941613) (lf 1004418175557320724) (lf 1941613) (lf 1941613))) (node (node (lf 5301985295) (lf 3187075) (lf 765693303735009300) (lf 5301985295)) (node (lf 133053390700723) (lf 819740898383806492) (lf 133053390700723) (lf 133053390700723)) (node (lf 121510330785941) (lf 16107044928) (lf 121510330785941) (lf 121510330785941)) (node (lf 9224480056519836713138) (lf 127550328922160) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429642899) (lf 6420223621556246741008) (lf 9002893904764476096550) (lf 14429642899)) (node (lf 103916399648939) (lf 116559507521576) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398294557) (lf 9150593980134220103758) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980598971) (lf 1004423676336767044) (lf 16980598971) (lf 16980598971))) (node (node (lf 1826959) (lf 756690501989793816) (lf 1098993765584617520) (lf 1826959)) (node (lf 125357547602052) (lf 1008922871206674476) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315726437) (lf 1099000913752653832) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 1099008066416705644) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3457357) (lf 103358119936012) (lf 2617319431)) (node (lf 59926403964941) (lf 981897974504865816) (lf 8117504252211544850506) (lf 59926403964941)) (node (lf 132505178595473) (lf 14362001460) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584210991) (lf 860290894061338662) (lf 7584210991) (lf 7584210991))) (node (node (lf 44533509398537) (lf 85764256006168) (lf 7305739396888977145876) (lf 44533509398537)) (node (lf 11363716799950966136852) (lf 117658213859356) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 5839052823) (lf 1080981565829988416) (lf 5839052823) (lf 5839052823)) (node (lf 139104933028053) (lf 1098983324385181746) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14698127515) (lf 6715398548333900709904) (lf 7231970447087142141994) (lf 14698127515)) (node (lf 68723839311931) (lf 954858784151683116) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053766869) (lf 9298239994716249522262) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067245789) (lf 1044943972181205062) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 319523) (lf 92362466721816) (lf 8117450195821876772914) (lf 319523)) (node (lf 1663051) (lf 11677368366) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 105015977410572) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 9002677715489687502856) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740061023700435124228) (lf 3391835) (lf 1062950674377408524) (lf 9740061023700435124228)) (node (lf 8781505959233624260750) (lf 1135026961187029016) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605092925651) (lf 1135030259721961524) (lf 133605092925651) (lf 133605092925651)) (node (lf 70926084186161) (lf 122606955397162) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10403094675) (lf 116553870237760) (lf 8117450179329202356244) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 8265105201110486532124) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510256153) (lf 123159127523406) (lf 6510256153) (lf 6510256153)) (node (lf 16712130743) (lf 1062954527768805432) (lf 16712130743) (lf 16712130743))) (node (node (lf 103914386186389) (lf 7822257235954015617040) (lf 909828284765110320) (lf 103914386186389)) (node (lf 68723570745373) (lf 100059853537324) (lf 68723570745373) (lf 68723570745373)) (node (lf 778327) (lf 105012487356424) (lf 778327) (lf 778327)) (node (lf 1056879) (lf 1098989372571549770) (lf 1056879) (lf 1056879))) (node (node (lf 100616656707719) (lf 95661001654296) (lf 9002857885863061717048) (lf 100616656707719)) (node (lf 7315480645) (lf 113261375242286) (lf 7315480645) (lf 7315480645)) (node (lf 66528037642281) (lf 120952655151116) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309863) (lf 8707664918298619166728) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11476885643) (lf 3211625) (lf 1098986069003108364) (lf 11476885643)) (node (lf 62125695672337) (lf 1080949679992438812) (lf 62125695672337) (lf 62125695672337)) (node (lf 51132995625029) (lf 8265105215404137693238) (lf 51132995625029) (lf 51132995625029)) (node (lf 132506990739664) (lf 122607894986800) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 83418980840614172431630340) (lf 9663873040) (lf 846767993437683750) (lf 83418980840614172431630340)) (node (lf 66524279119897) (lf 783718698434543656) (lf 66524279119897) (lf 66524279119897)) (node (lf 121510733439131) (lf 131956025983066) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775554745) (lf 1062952873400721468) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 221199) (lf 136349106503696) (lf 936856480001851440) (lf 221199)) (node (lf 96718788228421268288241712) (lf 131948912050220) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 827459) (lf 1004406080123928584) (lf 827459) (lf 827459)) (node (lf 8658067577) (lf 1098993765584724050) (lf 8658067577) (lf 8658067577))) (node (node (lf 31339370061833) (lf 131948911951896) (lf 8707854095871248138296) (lf 31339370061833)) (node (lf 12249124504285802430476) (lf 8265123225404600696878) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1117020816129425576) (lf 122605479002132) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3424565) (lf 8707745983091911983112) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155655) (lf 3359035) (lf 9003056017858387312648) (lf 155655)) (node (lf 11342766217) (lf 954863182198259736) (lf 7453367414664683094076) (lf 11342766217)) (node (lf 114912858300615) (lf 9298167915131978907694) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315742763) (lf 1004406080929234964) (lf 7315742763) (lf 7315742763))) (node (node (lf 24740957921293) (lf 3457393) (lf 1098989367538040844) (lf 24740957921293)) (node (lf 91882494649641645491191848) (lf 8264925057125391384604) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 7852499029) (lf 1008908577555349562) (lf 7852499029) (lf 7852499029)) (node (lf 8255332435) (lf 122608700391472) (lf 8255332435) (lf 8255332435))) (node (node (lf 85771907383428) (lf 1080943082922508304) (lf 7231925408891845099558) (lf 85771907383428)) (node (lf 94300641436780481776877592) (lf 837761893560385576) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 9224371956933029675210) (lf 138553498501216) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905708437688) (lf 891820491177246788) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1319055) (lf 9298086833846011674640) (lf 936857579513495600) (lf 1319055)) (node (lf 581699) (lf 14362001452) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 1004411577682149384) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034785) (lf 1062972122370768988) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 1044926379994693644) (lf 4630585349)) (node (lf 129205167055019) (lf 138546787123224) (lf 8707773037675025088580) (lf 129205167055019)) (node (lf 7583965263) (lf 524340) (lf 7583965263) (lf 7583965263)) (node (lf 8389500973) (lf 1062930883168428052) (lf 8389500973) (lf 8389500973))) (node (node (lf 11745222795) (lf 3473789) (lf 909808493555744788) (lf 11745222795)) (node (lf 31339638579221) (lf 7822257242551085383708) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206549) (lf 981897974504865856) (lf 134705007206549) (lf 134705007206549)) (node (lf 66528305913909) (lf 134155384815664) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 31337759285257) (lf 79168327221264) (lf 828755793683021866) (lf 31337759285257)) (node (lf 102816351084699) (lf 7896161319033439420456) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555767837) (lf 9150548947436481200212) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846119099) (lf 1062957271447494724) (lf 16846119099) (lf 16846119099))) (node (node (lf 4362346525) (lf 837755296490422296) (lf 1099008059235991600) (lf 4362346525)) (node (lf 12027736550504854511682) (lf 1117010363385823276) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7852564549) (lf 122606686879756) (lf 7852564549) (lf 7852564549)) (node (lf 3260681) (lf 828737101985054728) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134560903) (lf 3539279) (lf 127550328537100) (lf 10134560903)) (node (lf 1433647) (lf 981901273039798296) (lf 8707854109065387671632) (lf 1433647)) (node (lf 1080987069898670224) (lf 16912449588) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175194287) (lf 1004411579695415334) (lf 16175194287) (lf 16175194287))) (node (node (lf 87970662170760) (lf 1597464) (lf 8560117993903508357140) (lf 87970662170760)) (node (lf 101717107957927) (lf 138548935098396) (lf 101717107957927) (lf 101717107957927)) (node (lf 999917328870719638) (lf 1117012562409111616) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1135043461982863572) (lf 1004410481391730744) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14698373275) (lf 9150368766067990708240) (lf 8707773023381373927466) (lf 14698373275)) (node (lf 68723570860077) (lf 100059182432300) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218653) (lf 9150666047623862812768) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664527069) (lf 1098987168514957382) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1867944) (lf 3490021400) (lf 9002920932959310135346) (lf 1867944)) (node (lf 120410416439435) (lf 819750793988456494) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577798375) (lf 122608700391436) (lf 16577798375) (lf 16577798375)) (node (lf 3473693) (lf 765686706665242632) (lf 3473693) (lf 3473693)))) (node (node (node (lf 92918464454789) (lf 3473761) (lf 936852081955274764) (lf 92918464454789)) (node (lf 35737416622121) (lf 1135039055815114776) (lf 35737416622121) (lf 35737416622121)) (node (lf 120410953375891) (lf 1080963973643763766) (lf 120410953375891) (lf 120410953375891)) (node (lf 111225898279995991998988336) (lf 882810541734133802) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12013756563) (lf 15033983072) (lf 8707773011286746021908) (lf 12013756563)) (node (lf 66524279136309) (lf 783718697226567720) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900407449786155032) (lf 119860995244116) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16577650871) (lf 1099000916973879352) (lf 16577650871) (lf 16577650871))) (node (node (lf 121508719763613) (lf 981863889644290064) (lf 1062950674377408560) (lf 121508719763613)) (node (lf 138551150198940) (lf 12482723884) (lf 138551150198940) (lf 138551150198940)) (node (lf 1827023) (lf 1004384089891045384) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 1004423677142073424) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1035927981531660455) (lf 1116988373152940056) (lf 8560172056890246201400) (lf 1035927981531660455)) (node (lf 6241787973) (lf 131953073193006) (lf 6241787973) (lf 6241787973)) (node (lf 13282196226605860044840) (lf 129755190755340) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3309867) (lf 7674674271766769500168) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 81367081844748) (lf 1138821)) (node (lf 128104447402121) (lf 102258876825624) (lf 9002893916859104002108) (lf 128104447402121)) (node (lf 114912858267791) (lf 12214255668) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906726091) (lf 891817739512496148) (lf 15906726091) (lf 15906726091))) (node (node (lf 3020136461) (lf 3178869) (lf 1098993765584617484) (lf 3020136461)) (node (lf 92487031301390908245950482) (lf 85766202359836) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7852433429) (lf 138550948364346) (lf 7852433429) (lf 7852433429)) (node (lf 16443662547) (lf 122609103093808) (lf 16443662547) (lf 16443662547))) (node (node (lf 954848892909928580) (lf 702640710196887568) (lf 8707691956389057855526) (lf 954848892909928580)) (node (lf 16644513974) (lf 1134999473396023336) (lf 16644513974) (lf 16644513974)) (node (lf 9224371956382669815962) (lf 7896161339924160348238) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615707) (lf 909834883244310596) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269903) (lf 8855391997673941401616) (lf 1062960569982206000) (lf 1269903)) (node (lf 1630403) (lf 16643981356) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 990866691188293640) (lf 1876163) (lf 1876163)) (node (lf 8657838145) (lf 1062977062656868447) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 10000343173) (lf 3342663) (lf 828755793682972684) (lf 10000343173)) (node (lf 128655344099466) (lf 14630469656) (lf 8707800059272789360708) (lf 128655344099466)) (node (lf 62127843434513) (lf 119852807749684) (lf 62127843434513) (lf 62127843434513)) (node (lf 1135039063399416036) (lf 860280998456541222) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13892968591) (lf 3383707) (lf 1098959680723877908) (lf 13892968591)) (node (lf 64324987412501) (lf 954848888547180572) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653364884) (lf 981901273039798336) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 112434528969722038816768052) (lf 882803389875388466) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1269787) (lf 954842291477250064) (lf 1062942977795948586) (lf 1269787)) (node (lf 9224227824150620029082) (lf 9150666016837537234984) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369941) (lf 9298239993616737894484) (lf 8389369941) (lf 8389369941)) (node (lf 68727329366077) (lf 1099000917779185732) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6509830169) (lf 963856087935844376) (lf 9002839868166017318962) (lf 6509830169)) (node (lf 98531217821735768159698950) (lf 1117015860944044076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908965) (lf 12818186252) (lf 1908965) (lf 1908965)) (node (lf 3293453) (lf 990866690986311688) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3277139) (lf 1098976173398310924) (lf 13355835527)) (node (lf 96218744414351) (lf 981902372551442456) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033618231379) (lf 1135023662652096564) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911023) (lf 1044940128051331110) (lf 16040911023) (lf 16040911023))) (node (node (lf 936836693155233928) (lf 13086752812) (lf 7453331363877431509012) (lf 936836693155233928)) (node (lf 135802102669479) (lf 8855364982673246896156) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510272597) (lf 1135030259721961536) (lf 6510272597) (lf 6510272597)) (node (lf 2023543) (lf 909828286174543928) (lf 2023543) (lf 2023543))) (node (node (lf 51129237020685) (lf 1008885487811067920) (lf 882803388063301680) (lf 51129237020685)) (node (lf 68723839311925) (lf 113254932578348) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298167940976811344028) (lf 122604673818632) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1139548161054703836) (lf 1004418179181199434) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 30239724216359) (lf 360472) (lf 9003056040948131495986) (lf 30239724216359)) (node (lf 1053962173196812426) (lf 927837185984954414) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911015) (lf 111057050353676) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 846751500763267080) (lf 3408159) (lf 3408159)))) (node (node (node (lf 92368641532038) (lf 3162467) (lf 1098981670956531724) (lf 92368641532038)) (node (lf 62126769446959) (lf 6862945485923151052828) (lf 62126769446959) (lf 62126769446959)) (node (lf 8929206032956583854226) (lf 117659958689846) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 132507192107217) (lf 1044940128319766570) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1220629) (lf 1008926169741606947) (lf 9002956945263654748180) (lf 1220629)) (node (lf 31339772715033) (lf 92363272060968) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398278219) (lf 138552693194836) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121131113) (lf 1004411581171810364) (lf 8121131113) (lf 8121131113))) (node (node (lf 8117414157133615939732) (lf 1134986279256588304) (lf 909830483788398640) (lf 8117414157133615939732)) (node (lf 516151) (lf 1135009369000722476) (lf 516151) (lf 516151)) (node (lf 123709890896033) (lf 1004396184519131144) (lf 123709890896033) (lf 123709890896033)) (node (lf 2056383) (lf 1098992666073096272) (lf 2056383) (lf 2056383))) (node (node (lf 1384489) (lf 4295393304) (lf 7674755362948341383224) (lf 1384489)) (node (lf 6241787917) (lf 9150512897748741242926) (lf 6241787917) (lf 6241787917)) (node (lf 136904835915945) (lf 134148203995148) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457327) (lf 8560136001704948105224) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 909808493555515404) (lf 1204359)) (node (lf 128105521160329) (lf 524312) (lf 8560226102284798001212) (lf 128105521160329)) (node (lf 131405532684431) (lf 1008906378532012084) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846250187) (lf 1004413777510744084) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301739535) (lf 3252619) (lf 1099008059235991564) (lf 5301739535)) (node (lf 133602945163411) (lf 1008892084880834588) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135043605) (lf 14362001472) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315731) (lf 120959097602096) (lf 16846315731) (lf 16846315731))) (node (node (lf 3691175955) (lf 7822122127965194256400) (lf 7674728331454972461094) (lf 3691175955)) (node (lf 33539064487979) (lf 1080956277062369320) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057755) (lf 9298122896727891165262) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599027) (lf 945863680263340100) (lf 16980599027) (lf 16980599027))) (node (node (lf 1564823) (lf 8855419019271705673744) (lf 1062963868517138480) (lf 1564823)) (node (lf 11953940565910645915652) (lf 981897974504865836) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990851) (lf 1062924286098661384) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 1099005867393450088) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 3260747) (lf 1062942977795899404) (lf 13221666949)) (node (lf 59926672416811) (lf 16912449560) (lf 8707854102468317904964) (lf 59926672416811)) (node (lf 62128917192721) (lf 138546787123252) (lf 62128917192721) (lf 62128917192721)) (node (lf 138554573168868) (lf 1004400584578973734) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 26939175837705) (lf 13087408144) (lf 9002812830075578630164) (lf 26939175837705)) (node (lf 64325524299797) (lf 1134992876326354972) (lf 64325524299797) (lf 64325524299797)) (node (lf 1761367) (lf 1135023662652096576) (lf 1761367) (lf 1761367)) (node (lf 136905641320661) (lf 1004418177570586674) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10537361555) (lf 1080943082922672144) (lf 7231952432688632627242) (lf 10537361555)) (node (lf 35738222026805) (lf 837765192095219756) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890978005) (lf 9150593984532266614870) (lf 123709890978005) (lf 123709890978005)) (node (lf 114852565098911132447113276) (lf 990900776048754758) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10805813393) (lf 1116978477548142616) (lf 7453367409167124955186) (lf 10805813393)) (node (lf 1035941177349128326) (lf 1135043453861691436) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16443547845) (lf 105015708942348) (lf 16443547845) (lf 16443547845)) (node (lf 3490065) (lf 6789068426640514777096) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7305658333200028598407) (lf 3277145) (lf 936849882931986444) (lf 7305658333200028598407)) (node (lf 1071961176664260774) (lf 1135024762163740696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438002440724053245970) (lf 1080983764853276724) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856913457) (lf 1098969576328912934) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5570207763) (lf 1008913530592428078) (lf 7453367392674450538516) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 8265096193911231774748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510272537) (lf 116562057658446) (lf 6510272537) (lf 6510272537)) (node (lf 16712130803) (lf 1004423675531460664) (lf 16712130803) (lf 16712130803))) (node (node (lf 85837127663781805736280076) (lf 8855256889685120040976) (lf 846777889042399280) (lf 85837127663781805736280076)) (node (lf 33538661785629) (lf 131948911951916) (lf 33538661785629) (lf 33538661785629)) (node (lf 1826911) (lf 107764958093380) (lf 1826911) (lf 1826911)) (node (lf 1139544861982818492) (lf 1044957722653294666) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 100617059377319) (lf 131948911886360) (lf 7674692312553558081592) (lf 100617059377319)) (node (lf 7315529803) (lf 1080959575597252654) (lf 7315529803) (lf 7315529803)) (node (lf 9076870068535266164902) (lf 115461539381260) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162407) (lf 1062924286098276360) (lf 3162407) (lf 3162407)))) (node (node (node (lf 5033517067) (lf 3309923) (lf 990899676335603724) (lf 5033517067)) (node (lf 62125695672361) (lf 10469343260) (lf 62125695672361) (lf 62125695672361)) (node (lf 5704933445) (lf 7822347328837284118582) (lf 5704933445) (lf 5704933445)) (node (lf 132507124990184) (lf 105015306240048) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 46732801187861) (lf 79168327057424) (lf 9003074038853966594068) (lf 46732801187861)) (node (lf 66524816023605) (lf 1080956277062205480) (lf 66524816023605) (lf 66524816023605)) (node (lf 104576584825607806998102042) (lf 136353804124246) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121032761) (lf 990895278490615868) (lf 8121032761) (lf 8121032761))) (node (node (lf 270363) (lf 119856431841296) (lf 1098981670956531760) (lf 270363)) (node (lf 1564847) (lf 117653516058668) (lf 1564847) (lf 1564847)) (node (lf 123709957996704) (lf 1004400582565707784) (lf 123709957996704) (lf 123709957996704)) (node (lf 1958111) (lf 1044957723190165586) (lf 1958111) (lf 1958111))) (node (node (lf 31338833174537) (lf 117653515960344) (lf 8707800052675719594040) (lf 31338833174537)) (node (lf 7315431437) (lf 8265105211006091182126) (lf 7315431437) (lf 7315431437)) (node (lf 136905372803241) (lf 860280997248581652) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162419) (lf 7674728314962298044424) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 873778601320824964) (lf 3195205) (lf 1098959680723648524) (lf 873778601320824964)) (node (lf 58827831894059) (lf 119852807749656) (lf 9003074060844199149628) (lf 58827831894059)) (node (lf 8781650092566125265038) (lf 12482723892) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315742765) (lf 990873288258060308) (lf 7315742765) (lf 7315742765))) (node (node (lf 9731956875) (lf 3219847) (lf 6789167512429386874900) (lf 9731956875)) (node (lf 133053122240658) (lf 7822239228152575868956) (lf 133053122240658) (lf 133053122240658)) (node (lf 134704470319301) (lf 16643981376) (lf 134704470319301) (lf 134704470319301)) (node (lf 2007157) (lf 127558314950704) (lf 2007157) (lf 2007157))) (node (node (lf 12282159239) (lf 756683906530738192) (lf 8707773021182350671910) (lf 12282159239)) (node (lf 103916399648923) (lf 117659019165736) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389369947) (lf 9150666037728258162766) (lf 8389369947) (lf 8389369947)) (node (lf 16846315739) (lf 1044942878508122180) (lf 16846315739) (lf 16846315739))) (node (node (lf 8191210140627507527822) (lf 85764859985944) (lf 1062970465587003440) (lf 8191210140627507527822)) (node (lf 1026937276495052932) (lf 1080980466318344236) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852597349) (lf 105013292728332) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 666607512983797768) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764803079) (lf 3359055) (lf 107756703318028) (lf 4764803079)) (node (lf 33538393350157) (lf 1008919572671741976) (lf 8707800062571324244042) (lf 33538393350157)) (node (lf 132506252353681) (lf 14630469684) (lf 132506252353681) (lf 132506252353681)) (node (lf 7449731119) (lf 1004406082137194534) (lf 7449731119) (lf 7449731119))) (node (node (lf 82209907429036952849072140) (lf 85766403489816) (lf 7453313349478921994260) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 119857237147676) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 1117010363385823296) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641205973) (lf 1099000916571226162) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12550627475) (lf 783705504295010320) (lf 7305757423382114566186) (lf 12550627475)) (node (lf 33539064504365) (lf 1008901980485435436) (lf 33539064504365) (lf 33539064504365)) (node (lf 121510733455517) (lf 9298276023513268551766) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067245757) (lf 1044957722384859206) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 352291) (lf 11274616856) (lf 8560172053591711318066) (lf 352291)) (node (lf 6107553867) (lf 954858784151732270) (lf 6107553867) (lf 6107553867)) (node (lf 7047274567) (lf 103360468844556) (lf 7047274567) (lf 7047274567)) (node (lf 3293461) (lf 6789149491433807593480) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740061028098481635332) (lf 3490139) (lf 1098979471933243404) (lf 9740061028098481635332)) (node (lf 26941189365801) (lf 1080987063388209176) (lf 26941189365801) (lf 26941189365801)) (node (lf 118211795902611) (lf 1135039055815114804) (lf 118211795902611) (lf 118211795902611)) (node (lf 62129722499121) (lf 860285396771553322) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013707411) (lf 123158389325888) (lf 8707745989688981749780) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 8855401011470265925660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120868889) (lf 131955220676686) (lf 8120868889) (lf 8120868889)) (node (lf 16577880279) (lf 1062950674377728056) (lf 16577880279) (lf 16577880279))) (node (node (lf 121506572230805) (lf 9664200720) (lf 936849882931986480) (lf 121506572230805)) (node (lf 139100906021021) (lf 954863182198259756) (lf 139100906021021) (lf 139100906021021)) (node (lf 778319) (lf 74773166129160) (lf 778319) (lf 778319)) (node (lf 1056863) (lf 1098989367538212938) (lf 1056863) (lf 1056863))) (node (node (lf 127005875314855) (lf 95661806960664) (lf 7453367412465659838520) (lf 127005875314855)) (node (lf 5033730061) (lf 116559910174766) (lf 5033730061) (lf 5033730061)) (node (lf 13282196226605860044900) (lf 122610311200780) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326247) (lf 9002812823478508863496) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13624369291) (lf 3309929) (lf 936859778536783884) (lf 13624369291)) (node (lf 35737416572945) (lf 1134992876326191132) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327135158341) (lf 12482773050) (lf 64327135158341) (lf 64327135158341)) (node (lf 1990771) (lf 105015977410608) (lf 1990771) (lf 1990771))) (node (node (lf 83418980840616371454885892) (lf 954842291477086224) (lf 882796790993518630) (lf 83418980840616371454885892)) (node (lf 35737953443865) (lf 95668786282536) (lf 35737953443865) (lf 35737953443865)) (node (lf 138003542139083) (lf 136354072559706) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775456441) (lf 1062954528037240892) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 778267) (lf 138548129792016) (lf 990899676335603760) (lf 778267)) (node (lf 96718788228421268288241696) (lf 136347495432236) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 876647) (lf 882810539452432392) (lf 876647) (lf 876647)) (node (lf 8658067569) (lf 1099000918718709842) (lf 8658067569) (lf 8658067569))) (node (node (lf 57728186064937) (lf 136347495333912) (lf 9003002001051137835064) (lf 57728186064937)) (node (lf 1695823) (lf 8855419035764380090414) (lf 1695823) (lf 1695823)) (node (lf 1117024664621465768) (lf 801722103908155412) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3359031) (lf 8707773004689676255240) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155659) (lf 3391803) (lf 9003074032256896827400) (lf 155659)) (node (lf 15637749927) (lf 1008906378532012056) (lf 8117450201319434911804) (lf 15637749927)) (node (lf 131405666967755) (lf 9150666020136072118318) (lf 131405666967755) (lf 131405666967755)) (node (lf 7181262891) (lf 882810540257738772) (lf 7181262891) (lf 7181262891))) (node (node (lf 1946296333) (lf 3482023) (lf 990906273405468684) (lf 1946296333)) (node (lf 91882494582086001678942224) (lf 8855220867485170778140) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6241820693) (lf 1080966172667019322) (lf 6241820693) (lf 6241820693)) (node (lf 7718199347) (lf 108864469516336) (lf 7718199347) (lf 7718199347))) (node (node (lf 954848892909928580) (lf 1116971880478343184) (lf 8707664934791293583398) (lf 954848892909928580)) (node (lf 136901614297257) (lf 92363272126504) (lf 136901614297257) (lf 136901614297257)) (node (lf 8191345281055680184474) (lf 136355548954736) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905708339384) (lf 891820484734795844) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1564833) (lf 7896161305839299887120) (lf 1062958370958917680) (lf 1564833)) (node (lf 614467) (lf 14630469676) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 1004413776705437704) (lf 1892581) (lf 1892581)) (node (lf 8658034753) (lf 1098999263142862940) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 1062940778772611084) (lf 1409392645)) (node (lf 102266259726474) (lf 13825064984) (lf 9002920942854914785348) (lf 102266259726474)) (node (lf 5436465169) (lf 113254932676660) (lf 5436465169) (lf 5436465169)) (node (lf 139104396091627) (lf 1062972117538930708) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892706443) (lf 3506557) (lf 936830091722620948) (lf 13892706443)) (node (lf 64325255864371) (lf 8264979100320919928860) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470204565) (lf 1008919572671742016) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329169461) (lf 860288695843356722) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1677893641) (lf 837748699420786704) (lf 846770192460939306) (lf 1677893641)) (node (lf 138001260109979) (lf 8265096200508301541416) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389402717) (lf 8265123246295321624660) (lf 8389402717) (lf 8389402717)) (node (lf 9298289549712696230074) (lf 1062972120760156228) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6509830173) (lf 85766202163224) (lf 6936804531906789441586) (lf 6509830173)) (node (lf 12027664488512300269574) (lf 1008926169741606956) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906709733) (lf 105014769303564) (lf 15906709733) (lf 15906709733)) (node (lf 3293449) (lf 846751500762972168) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3162451) (lf 129749620228108) (lf 11208302727)) (node (lf 26941189349415) (lf 1008922871206674456) (lf 9003074071839315427408) (lf 26941189349415)) (node (lf 1080987069898670224) (lf 981901273039798324) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040943823) (lf 1004417077253636134) (lf 16040943823) (lf 16040943823))) (node (node (lf 936836693155233928) (lf 136352529055768) (lf 8707691946493453205524) (lf 936836693155233928)) (node (lf 101717107957911) (lf 7822347314543632957468) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951382) (lf 1135026961187029056) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1117027414004498644) (lf 891817741928415288) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1286173) (lf 79169132593168) (lf 8707908131370195288106) (lf 1286173)) (node (lf 68723570860061) (lf 102258474123308) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053717661) (lf 9298240000213807661152) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104664527037) (lf 1099000917913403462) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15302197380) (lf 100059182366744) (lf 8707800049377184710706) (lf 15302197380)) (node (lf 1053962173398212802) (lf 8855256906177794457646) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15638257863) (lf 108864469516300) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 6789167505832317108232) (lf 3490077) (lf 3490077)))) (node (node (node (lf 756683911430455428) (lf 3490145) (lf 945859281344233484) (lf 756683911430455428)) (node (lf 26941189333009) (lf 1135043453861691416) (lf 26941189333009) (lf 26941189333009)) (node (lf 8929206034056162730178) (lf 1116992771199598646) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 111225898279995991730552880) (lf 882798991828877354) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14161240211) (lf 16107724912) (lf 9002920916466635718676) (lf 14161240211)) (node (lf 35737953558569) (lf 92362466754600) (lf 35737953558569) (lf 35737953558569)) (node (lf 1549304248285167640) (lf 123159530176596) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 9150697582724241866934) (lf 882810542942093372) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 121508719730837) (lf 1008885487811166224) (lf 1098979471933243440) (lf 121508719730837)) (node (lf 16912982172) (lf 954865381221548076) (lf 16912982172) (lf 16912982172)) (node (lf 1843297) (lf 860278797419986952) (lf 1843297) (lf 1843297)) (node (lf 2056439) (lf 1044949469739343952) (lf 2056439) (lf 2056439))) (node (node (lf 1035923583082487942) (lf 1135002771930857496) (lf 8707746009480191049784) (lf 1035923583082487942)) (node (lf 7315529797) (lf 136351119769646) (lf 7315529797) (lf 7315529797)) (node (lf 13282196226605860028456) (lf 129749620613132) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326251) (lf 8560117987306438590472) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 828743699054886924) (lf 1204357)) (node (lf 12416524425) (lf 12482723864) (lf 8707755018878469062716) (lf 12416524425)) (node (lf 131405532717255) (lf 954863182198259764) (lf 131405532717255) (lf 131405532717255)) (node (lf 15906726059) (lf 891794096455729172) (lf 15906726059) (lf 15906726059))) (node (node (lf 80999653353768227677749252) (lf 3195253) (lf 1062970465587003404) (lf 80999653353768227677749252)) (node (lf 92487031319405306755432466) (lf 10469408796) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045637) (lf 8265105217603160948794) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662515) (lf 114362027737136) (lf 16443662515) (lf 16443662515))) (node (node (lf 116558702747780) (lf 702640711002193936) (lf 7231970444888118886438) (lf 116558702747780)) (node (lf 136351858475176) (lf 100066832859176) (lf 136351858475176) (lf 136351858475176)) (node (lf 1810525) (lf 8855392031758801862734) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 1004413780731969604) (lf 8389615675) (lf 8389615675))) (node (node (lf 1564827) (lf 9150539902853831098384) (lf 945870276460675120) (lf 1564827)) (node (lf 1663171) (lf 16912449580) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1004423672310235144) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 1062977070374420584) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122437) (lf 3162443) (lf 846770192460890124) (lf 1122437)) (node (lf 1053944579064422538) (lf 15033171992) (lf 9002947964452679057476) (lf 1053944579064422538)) (node (lf 7584096337) (lf 123151745286196) (lf 7584096337) (lf 7584096337)) (node (lf 131957302051044) (lf 105014500917286) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 6789203541226405904404) (lf 7600842263877932630150)) (node (lf 33538930286613) (lf 1008892084880932892) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098995421161226388) (lf 1008922871206674496) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 112434676543674628493180980) (lf 1004410480989077554) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3959660571) (lf 963849490866208784) (lf 1098971775351783466) (lf 3959660571)) (node (lf 9224227824150619963546) (lf 9298239969427482083368) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241820701) (lf 8265123247394833252438) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672658419772) (lf 936857580520210502) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 4362346513) (lf 981870486713761816) (lf 8707709977384637136946) (lf 4362346513)) (node (lf 127008023109831) (lf 1135030259721961516) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443613413) (lf 6375735308) (lf 16443613413) (lf 16443613413)) (node (lf 3375377) (lf 1044909887320064008) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208417415) (lf 3342675) (lf 846777889042399244) (lf 11208417415)) (node (lf 131403384971431) (lf 1008923970718318616) (lf 131403384971431) (lf 131403384971431)) (node (lf 63228026200147) (lf 981902372551442484) (lf 63228026200147) (lf 63228026200147)) (node (lf 16040714415) (lf 1044957720237375526) (lf 16040714415) (lf 16040714415))) (node (node (lf 114359947894920) (lf 1597484) (lf 8117414150532183326740) (lf 114359947894920)) (node (lf 135801968418983) (lf 9298086840443081441308) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120885333) (lf 1117024657037197376) (lf 8120885333) (lf 8120885333)) (node (lf 8121147447) (lf 1004413779926663224) (lf 8121147447) (lf 8121147447))) (node (node (lf 51131384569877) (lf 1080943082922737680) (lf 936846584397054000) (lf 51131384569877)) (node (lf 35738221912093) (lf 116553870114860) (lf 35738221912093) (lf 35738221912093)) (node (lf 1135030266232520860) (lf 105013293342740) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1139548161054703804) (lf 990902975072010314) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88859811120685952419553314) (lf 116553870049304) (lf 9003074055346641010738) (lf 88859811120685952419553314)) (node (lf 8634058124478159274122) (lf 963865983540789294) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781959) (lf 122609103093772) (lf 16577781959) (lf 16577781959)) (node (lf 3473695) (lf 882780298319101960) (lf 3473695) (lf 3473695)))) (node (node (node (lf 92368641532036) (lf 3195235) (lf 909834881834975244) (lf 92368641532036)) (node (lf 62125695688721) (lf 783712100156801052) (lf 62125695688721) (lf 62125695688721)) (node (lf 8929206034056095482002) (lf 123157516910646) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 132507192074449) (lf 1044957720505810986) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 29139004497941) (lf 1117024662070427760) (lf 8707854076080038838292) (lf 29139004497941)) (node (lf 66524279136281) (lf 11274649640) (lf 66524279136281) (lf 66524279136281)) (node (lf 104575551798932480008470554) (lf 119861129461846) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 66528306077753) (lf 909830485197799484) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 990895282853224602) (lf 113259361976336) (lf 936852081955274800) (lf 990895282853224602)) (node (lf 516143) (lf 524332) (lf 516143) (lf 516143)) (node (lf 123709958095056) (lf 105012487651336) (lf 123709958095056) (lf 123709958095056)) (node (lf 2023663) (lf 990907373118521426) (lf 2023663) (lf 2023663))) (node (node (lf 31339370061863) (lf 426008) (lf 8117477220718175928376) (lf 31339370061863)) (node (lf 7315529741) (lf 8265096203806836424750) (lf 7315529741) (lf 7315529741)) (node (lf 136905372803301) (lf 134155384815628) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506479) (lf 8707709954294892953608) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204363) (lf 3522881) (lf 936830091722391564) (lf 1204363)) (node (lf 1044936279962468488) (lf 113254932676632) (lf 8707800054874742849596) (lf 1044936279962468488)) (node (lf 8781650092566125297862) (lf 1080963973643681844) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846250155) (lf 936830092729516052) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301723147) (lf 3424633) (lf 747678905225494548) (lf 5301723147)) (node (lf 133603213598867) (lf 1080949679992504348) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510330785989) (lf 14630469696) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846315699) (lf 122610311200816) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838921751) (lf 8855139796094808195088) (lf 8560172046994641551398) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 1116985074618204200) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555816989) (lf 9150566958536455831630) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599019) (lf 1004418178778546244) (lf 16980599019) (lf 16980599019))) (node (node (lf 1826967) (lf 9150593946049359642640) (lf 1098992666072973360) (lf 1826967)) (node (lf 125358554259650) (lf 963886874261880876) (lf 125358554259650) (lf 125358554259650)) (node (lf 1089999768121016514) (lf 1098983321566609416) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3260675) (lf 1099008064269221996) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1613957) (lf 3342667) (lf 97859890708492) (lf 1613957)) (node (lf 33538124898317) (lf 954876376337989656) (lf 8707908145663846449220) (lf 33538124898317)) (node (lf 132506252353743) (lf 13825065012) (lf 132506252353743) (lf 132506252353743)) (node (lf 1957999) (lf 860288695038050342) (lf 1957999) (lf 1957999))) (node (node (lf 44531361882121) (lf 954870333050617872) (lf 6936804515414115024916) (lf 44531361882121)) (node (lf 11363464596172608782356) (lf 113260167282716) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 5839151175) (lf 981902372551442496) (lf 5839151175) (lf 5839151175)) (node (lf 139104664576213) (lf 1044940128856637490) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10537361547) (lf 1116971880478507024) (lf 8117396148228301717546) (lf 10537361547)) (node (lf 35738222026797) (lf 95661806960684) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218715) (lf 9298167937122211463254) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792886373586534460) (lf 1004423676470984774) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 15100813469) (lf 1134992876326060056) (lf 7674728338052042227762) (lf 15100813469)) (node (lf 1035945575395639430) (lf 819750793317351470) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2007269) (lf 101161445556236) (lf 2007269) (lf 2007269)) (node (lf 3522833) (lf 6936642379230459625480) (lf 3522833) (lf 3522833)))) (node (node (node (lf 22541666230281) (lf 3342681) (lf 990893079265738764) (lf 22541666230281)) (node (lf 1071961176664260750) (lf 1008926169741606936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438020455122562727954) (lf 1135026961187029044) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129722695761) (lf 1099000915765919782) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570453523) (lf 1080971124630487086) (lf 7674728321559367811092) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 8855392004271011168284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120885273) (lf 117661569302606) (lf 8120885273) (lf 8120885273)) (node (lf 16712130791) (lf 1044940129259290680) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663780156267462668) (lf 9150404794865009737744) (lf 882806686598234160) (lf 85837127663780156267462668)) (node (lf 68723570810925) (lf 138546787024940) (lf 68723570810925) (lf 68723570810925)) (node (lf 794719) (lf 122609640030271) (lf 794719) (lf 794719)) (node (lf 1056891) (lf 1062960569982378058) (lf 1056891) (lf 1056891))) (node (node (lf 96218610196615) (lf 136347495268376) (lf 8560136028093227171896) (lf 96218610196615)) (node (lf 5436432397) (lf 1116988373153087534) (lf 5436432397) (lf 5436432397)) (node (lf 1908841) (lf 115455096930316) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 6936777487219280986120) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11476787339) (lf 3342691) (lf 1044942872669356044) (lf 11476787339)) (node (lf 35737416605713) (lf 954848888547016732) (lf 35737416605713) (lf 35737416605713)) (node (lf 7852433491) (lf 8855392018564662329398) (lf 7852433491) (lf 7852433491)) (node (lf 132507124990160) (lf 122607492284464) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 83418980732527781374738436) (lf 819734300642705424) (lf 6936741474914936373286) (lf 83418980732527781374738436)) (node (lf 31339638497305) (lf 1116985074618040360) (lf 31339638497305) (lf 31339638497305)) (node (lf 121510733439179) (lf 138552827412566) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445950943288) (lf 1044940129527726140) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 270351) (lf 123154966773776) (lf 891820483057057840) (lf 270351)) (node (lf 35738222010417) (lf 119852807749676) (lf 35738222010417) (lf 35738222010417)) (node (lf 843877) (lf 860288693024784392) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 1062964968028889170) (lf 1958079) (lf 1958079))) (node (node (lf 57728185999399) (lf 119852807651352) (lf 9002947957855609290808) (lf 57728185999399)) (node (lf 7315628045) (lf 8855401021365870575662) (lf 7315628045) (lf 7315628045)) (node (lf 1117024664621465828) (lf 1004396185324437524) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309875) (lf 8117450172732132589576) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1089541) (lf 3260741) (lf 765703198936973324) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 123151745286168) (lf 7674755369545411149892) (lf 90068884478223274941366282)) (node (lf 8781650092016033906830) (lf 954865381221548084) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389533805) (lf 1004423673115541524) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731956871) (lf 3391869) (lf 828743699055116308) (lf 9731956871)) (node (lf 133053390676114) (lf 9150404801462079504412) (lf 133053390676114) (lf 133053390676114)) (node (lf 134704470319253) (lf 16912449600) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528306159701) (lf 129755190755376) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14429642887) (lf 92368640737296) (lf 8707800042780114944038) (lf 14429642887)) (node (lf 138001394393267) (lf 123156577386536) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241869853) (lf 9298239990318203011150) (lf 6241869853) (lf 6241869853)) (node (lf 16846315707) (lf 1044942872669577284) (lf 16846315707) (lf 16846315707))) (node (node (lf 1318945) (lf 783712100156669976) (lf 1098999263142838320) (lf 1318945)) (node (lf 1026937276495052932) (lf 1117009263874179116) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258181) (lf 81370235961356) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 747672307484426248) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 3408207) (lf 111055640854540) (lf 4764917767)) (node (lf 59927477755949) (lf 1080977167783411736) (lf 8707854105766852788298) (lf 59927477755949)) (node (lf 131956429430990) (lf 15033172020) (lf 131956429430990) (lf 131956429430990)) (node (lf 16175194347) (lf 882810541465698342) (lf 16175194347) (lf 16175194347))) (node (node (lf 82209907429036952849072136) (lf 4295254040) (lf 7674674278363839266836) (lf 82209907429036952849072136)) (node (lf 31339772796967) (lf 123155772080156) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164759) (lf 1135024762163740736) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664461525) (lf 1004406083345154104) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14698111123) (lf 95667175669776) (lf 8560136020396645777450) (lf 14698111123)) (node (lf 33539064504349) (lf 1080959575597105196) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053766813) (lf 8855446081551400173658) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067180253) (lf 1062958376529264710) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 417827) (lf 1008898681950502936) (lf 8707746006181656166450) (lf 417827)) (node (lf 50033081278475) (lf 1008901980485484590) (lf 50033081278475) (lf 50033081278475)) (node (lf 7047274535) (lf 122608163454988) (lf 7047274535) (lf 7047274535)) (node (lf 3326229) (lf 6936723444023752441864) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740061028098951421958) (lf 3318163) (lf 882808885621522444) (lf 9740061028098951421958)) (node (lf 35737416622125) (lf 1117015860944044056) (lf 35737416622125) (lf 35737416622125)) (node (lf 133605361361107) (lf 12214337590) (lf 133605361361107) (lf 133605361361107)) (node (lf 70926084153393) (lf 1004400584847409194) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 14161191059) (lf 131954482479168) (lf 9002893894868871446548) (lf 14161191059)) (node (lf 1515577) (lf 8855419025868775440412) (lf 1515577) (lf 1515577)) (node (lf 8120967193) (lf 136353267253326) (lf 8120967193) (lf 8120967193)) (node (lf 16577880247) (lf 1062972119954849848) (lf 16577880247) (lf 16577880247))) (node (node (lf 121508719730843) (lf 927820693310537744) (lf 945857082320945200) (lf 121508719730843)) (node (lf 12685099164) (lf 1080963973643681836) (lf 12685099164) (lf 12685099164)) (node (lf 1843423) (lf 122604673400840) (lf 1843423) (lf 1843423)) (node (lf 1007735) (lf 1099000918181838922) (lf 1007735) (lf 1007735))) (node (node (lf 127004935774343) (lf 11677319192) (lf 7674728341350577111096) (lf 127004935774343)) (node (lf 7315628107) (lf 117659421818926) (lf 7315628107) (lf 7315628107)) (node (lf 108807751488355205487820840) (lf 127556167467020) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162411) (lf 6936804508817045258248) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13624500363) (lf 3342697) (lf 990902974870536204) (lf 13624500363)) (node (lf 62126769446953) (lf 783712100559470620) (lf 62126769446953) (lf 62126769446953)) (node (lf 46734814781461) (lf 927843783054721082) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679251) (lf 122608163455024) (lf 7852679251) (lf 7852679251))) (node (node (lf 83418980840616371656237060) (lf 963849490866044944) (lf 891803990382477350) (lf 83418980840616371656237060)) (node (lf 66524816023593) (lf 7822203205952626606120) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733373595) (lf 138553095848026) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905641238713) (lf 1062952873400983612) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 86441664369572614215221262) (lf 7822347307946563190800) (lf 1044942872669356080) (lf 86441664369572614215221262)) (node (lf 96718788228421268288176160) (lf 138546787123244) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 942183) (lf 882780300131205128) (lf 942183) (lf 942183)) (node (lf 8658067553) (lf 1044956066809110620) (lf 8658067553) (lf 8658067553))) (node (node (lf 57727649128457) (lf 138546787024920) (lf 8707908139066776682552) (lf 57727649128457)) (node (lf 61028331806791) (lf 9298140893534214635566) (lf 61028331806791) (lf 61028331806791)) (node (lf 1117024664621449384) (lf 1004400583371014164) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3424567) (lf 8707800026287440527368) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p33447 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe44235536b86ea02849505369805e4d1c9b3c587038d4d960d28339025e054a9b1c143013a06729b0c5a70bf54d7e0d3886b02a61f2640c87c8a6bb1c6c1954b2b89b2133c595535b8b9217ea9acc4dd09b2133c52753578c8218fc2cb48979132225a9aaccb119761134661508587b60fd484247e38b721f8a919d0df08f248ca9a9c7670e994d461c1802b01f61fa41ca446b8d3211aa9a7ce2b1efa11fc796519ba30642b423f919a88d703a4235498f9652292c02b898e92f728cc02b897aa69b0e3c30c8596865b0dc41964067805e011c033534b8c0a01c42c2821f10ee1f9e40587e6a693037c2365347808e07a29a2c5610ac6119a2e6c5d10b9a1de2146c1bf05194d0e1c880df08d54d0638d832ca67f0e44235533d94060b9c50a533b8b7a00f42f1805d267321f43d3c85f0f4d4cde2e481e4a66b024c125432f86e20cba999c3710e360cba998c61900fe08b2997c54508914cb63bd86a30e6109661ba8258a65716dc0e4502fa65640d4817823520d540d6926823120694cae815903b0472411a935c23d24d54ca62cf85e2a64f0954992c64d0c92165a991c4b709cd4c86990932312e602245c2532389ae2b0c0468b8ca64323ec04489cca63f135c26a8d02a63304ac093900ea62f4c5c98c907507b6423a98cd31726320f6483c531d8b3e0e5298dc20305b207aa98cc3df262f420c83f83f120dd3f1e1f683e907ae4882619cc331f9602dc81c4c33817202ec7d24c19a13e049c7e549fd9f8e049c84e49e9940227a44fe8c0b060230624fec2e905de30ca4f4ca0113fa27a417589eca62b00cc08253138ece1c1a812c1ff03e24092988cfc31faa07cc801530fa1fa07e48bf530d86e21a2c3478330a6170f841ee9234a61306f403a82209043217c41053078b6e1b0a3dec85f0f7921c62d787470d851fa641187bf90161efa3f1c037038d1ece1f883f31f611b4607a81528837157c21c80a30835045621a81b10f12155c31d836f01260c4c4308865115a221c3e587e911561ecc4429305049602f405f86650cce08642df803b00e20084302859b04421f943f1885f112a1e6c43887d9001216140e981150da205fc3b2812d0e160cba982c63b06de09bc0498248a6071df4386861f0a3a1ccc3329301913e228444152ff8f020df297ec5570f1210d42b547b98fea1ee297dd2e70ef14be61c685650ac60ee2972c1b925c94bde37e8778a5eb096c03c80ad07954bce03a821e8feb226c3fa40cf8c46187c5d740c9819e061406452f18066071a063c0a3018d4bbe074846e85830db416047a38f462072976c5ad038d49b6162926c852b0074938829505b14bae2b18635003a04d40ce52e9915a1fa23e1c8a10f854b9e38b87150b2d4b9605080cca5bf4b9491692df243d4b9697283dd07b64222972d23d07ea41f2971c615078e1c742cb417b82f602f2970c13109e54b7e1f183db20e14b7631d82690ccd4a3e2b280ad251d4b6e38e845f0a114b6696c922d07e6422296cc3f107ee41c2922d087248a0fd491452d78b4e4b56306862ea5a3155c0d992d10ad64b4e40a886790d2219a968c1b307014b3e3898133062d4b361b88723259718fc3bc52c98abe150c2b8439b806a0e6a963c6bb0ea14b1634c80e9053905ce34485970dae1b1a0b8c171030205ca961c2ad092a034c07e52c18b8201041d547a3913a1e8a95fc6450ced4af638d8778a5771e4440d52b98e9618c295bc58d0b0e0ed295ac32103394ace372812105b14ac62c5831b053d4abe009800d00d1006600c800d07354ab63358778a5571b9409084c68f7722043dd52a982fe216c45087cca54f1be43bc52a58c8619da951c185030609643b782daa543191412c410f8e321422084c5ad038901be087800f021101b6037800b00d915d62af8574a5370e3c94d42cb8b92082c165929f809e07a294ec0db02094a6e30c807f07954a668ec820322254a5e391832aa52b165c328868b0ef1036e06d80d903394a4e10181c2a50b16cc0e447d5a50a1f52948c38b0b620e6a947c64f08354a361ba864f04b1095e1ba8256a5171594327841ea51345f41ef91788fbb159420d479f8f3e1f72417c7db1057217c4154825913620ba3c8c79110494a1e4129285913621e241dc7c5110e20ea1cec38b07391f7e44d87dea507209c418484d87be45f2401c79f10051e663cc884c90f7178c3cac79510f54a062f1857f0d51209e3ca8826a4ff1bb4824527d8b7207223ebc89d0fad48de2d685b90b6648da1cec5b5094e0e72129c37504a549ee1c5839aa4f3226c3ea52778b7e178a93ac86524e7221c3d946358236047c00e46318c6a16243185271823a046400e526f8e3204ec284526d80a607a21bfc36906fd319e06e829c8d97018c032801c8d8b1b2c2c586c49403282463382fb05ca2802633ca0918ce0b8c5114a0985ea0b841798a08a4d709041199140a4d3136c26c84cd14a5499e19e8c80a4cb0374931c68f053949860c1818b02dd47be93091e307ba47ba930c3e107e647728f8d26123e20fd48ee526187c60f748f3525f87ea481292ec185031a05ba92dc48f08f647e292cc591052607aa92bd2570cba195c8b85257a2e6198490d5255a4a2494e680843112f14946217842519b5493e025804f033943ae23a848321d54936121823f047240aa925c1b306f9) (ReplayFast.packedGroup 6 0x1d4a9f2c78106a24f92a04d043207a0f6481f5407840e4e2aa02c3dd2301500e36e8778a8030ef49ffc63d08014ff638f832d0d271a4c3bc53fb8c7a09229fcc23b0cc94fde01981c8a7eb4fd41f983e122f14fd68be83dd23154fce30b822ea7e31c6429b8752a7df1a2436352dd86a61e041bf48998a561dfc2b540bf90ca2214939886125d20a04049863b25ba22640fc80be822b09bc08a53ed8ed20cba9f5c60f04514fa61bf873327cf220440753e5835e09dc04493aca79f1e2c9e753e384a60964324822ca7c314dc2b853df8e260ef427953dda4e20b6a9edc4210add4f66392850ca7af10d414193a0a73f18e49cf53d5801e0a729e9c26b01264eb61bf93ad01790a5e38f813d052e0cc29e8c63b04da4f3e9d893cd911619929dbc61f0efa14cc098870d077a1ccc9db84f291531ccc3e4c7c911511f160aa87c501794f2e14882d4a7931dfc2938625264f4c9c2b5417b82f605529e3c5b1072d4f160db85450ae54f0e0db8574a78316cc0e253bf8276142a9dec63908014eee2e983b6a77304c4290870d09e54ede40588a690af1efc42b53b5828a1c94285475b81e2054a334c76f0991198e334875b0cc54ece0d3856aa76306949d7c78b06fd4eb63da8814a757028412b53a98a8a4e3a9d3c78d06fd4e9601781c6a74702849bb53a18f1a0dfc969d2d30ad54e7e04a84008ccf2214333539da2fa0fa4821539b87ce40f29ccc7190a15222e40b888aa72f1e3c40d5395837215c29c9c02f25d94e460dc8574a71f06dc2b8538d8ad6219c44453778c8a095a9b8c64f04ad4db631e824aa3374cf48cd53638b560e5a3e2d2730f894d2e3cc881ea66b4c0439953278e664c764408862a63720843e8530b80664bb297fc043008a067297ac79b0fa11ede05e86650f6e222a449c5a511254bce3218672a5c700bc0e152e19f463f5411d8fc4a25741148d0823b22554b660528252a5a3191412a52cb81d21a6414f411586e20452961c1bd26954a8e98d81e6852b0dcc14a52818b3a4a02925c375264d49161c792f4a4674cf49195035847a40d2458c36925a122be96c9244915b157c9b848ab84e24db2450c56126c5227e1f1930a913b009498e489b8e2e4b2a44cc36f266922561b492fe9123181c97948878ab24b82434c1872545217e1c792e290bb00ac961438186d20e02124c36f049108860de8220843f06f410f43c1870e0f022b5c5570ad50e961c283a487570e141d542c386da0b0a0e9c1bb03a5073e0dd81ce83a306ec0e8424b86de092a147c1bf051d20661b4924a86fb0da41be437b86d20dea1bcc36906f111561c48454874f0e141d343a9870a0ea21d6c385075911461c4845088a70e2422944ef8ab213ba279c55909e510062ae84008f9720643e548179032205a400c81910011ede40c87b682ff21a40bf47c790d21f1a421c8691085202e434885c8f6b21a43da4009901600223d4c80b0f511e6e42f879a8f5b217c3d64885910e2212420c88710811fb644387ec8ff722643fd48819142227a42dc8a110b520e64508838900f22844034873915a21ca3cec8ad0f3921664568858907b22b441e4805915a20123fec8ad0ff921de440889090ab220442a4833912a20ca3f9c8950fe5214e44e88528fe322743f8486d913621b23c7c89b0f1d211e44d88468ecb22c43b24875915e1d92439c8ab0ec91616439858490df21bc2c2486d90da16123e9c8770b091f4643a858482ff1f440bf47cf8f9e05fa3e5c7d302fd1e763e5817e80131e74004479b8f3600223cbc79700111e4e3c980088f1f1e3c004436b806a128c1cf431786d60c5a18cc36b063113d62ac84f489e3156427844038aba100a22bc38908ad43ae24590ea87170e2c9bb41438ac2050a9b4c20526d14d761b8935c821f15840874067840a019a9a0c37126814d261c89348a4db174c93652fd83624bf2984c60726114bbe34c92eea59306dc96452b780924ada967c36b259d4b061c292c087370e2c1cd52db8ac24b6a950c37525414a5e1b89296a4df14fc937529380664a4a12ac37504a9096e1ba825a883f159420f45058ac214121ccc38b07310e7e1c5839e872f0e2c1cb43cf871e0f3a1e4c38f07910f1e1c783c68833159420c44178aca105a20ec56508390b5e1b982d685b70dcc16d42dd86e60b72233c39108cd0cc61b8833086570dc4195432986e20ca2237c39108dd11a61c88468876f0e341db44cb8ac6132a264c5630991131e2b184c685ab0dcc16a42d986e60b621dac38d07690ec61c683b087670e341d943cb871e0f2a1e6c38f079911b61c8846c8987158c26144c58ac613122b8c55f0ae114362b0850c8a13158428445078ac2141a285c5610a1515be2af856e8ae7157c2b943b9871a0ee29a2c39126894e2e2db92f0a557158c95552b386e64aca1cec03507394e2632286788f9b1f340bf538780560e529c2c7e907294e0e2c886c28fff22643ff53818c8a19d29bfc0571f954df60f181e500164d9a449c6ad072a2084449537b81a64d429bcc7bd112517462e885c90e054dde2d8839ea6eb189c31485968287050c08743b980a6174c1dc53738152029400e439587060e529b8c5410ae14db6139827512d14cf623b848d09124362587d36d267a26f41748b0ea67b0bf499e536f8e3214fc3a8536d942a317c1768b1088d7)) (q (ReplayFast.packedGroup 6 0x52daa65c59d055a532aa6dc7991051536652c851314bd535e19c93a0a9ab52a42f154d38e0e27a2a68c2031dad533e47b82eb11f15336093805ca9971a0471d54c98dda28caa2dd45b19b6109c4bb54c786e60dd4a62c5d300a607aaa59c58f002607aa9f5c5ab0735394e095805c9ca3101494d4e4d8b7a0e9271dc6ed091a1ab271bc37106e638ce0748699054138be306862a9be316aca5c4da3887603326b3cb7d05d22d8260bc37106ea4faa545c2eb05d22a2a54cd37901f52a2e07d93790d591ef654c8e2f151639446f887bd0eee06640c38da30482305c7198e37041e08446b380c51c9a19d405a86591269305e6d18e2f151639443de877706ea305c05a8d670426393433a8659186209ac5e04c17951638ec71b8e2f1ca21ef43bb83731ca6084c72686750cb2305c61882e913f5394e5458e3b1c6e37c40cc81871ace031409288f49c77368c7178e510f7a1ddc0cc8187041e08446b380c51c9a19d405a8659129d38ce1b88373054a0acc7194a8b86e22a2c1b08a8b1b4637c41b88187031e38ec0b4814b29660dc41b98e52951737c41b883731c5a38ec5458e53856a0aa4719ce531c6652de347829a9517368c6f88e2d1c76052c0c3818f02d22a2c5464e2d86e2061c0c78c238e9652da545c371030e063c71d8c2302d22a2c19b8a7098470dc419c834f168d2a660198a99250a394254cce2d2986394c1b98371289238cc3b6861b298a38ec3a782ab0e5a30d454c833918455316716837106bd38b6a61837306e2512471980330eda0dd40e485890b6608a47288e2d298a059c3a68360a98b186c729876d06e238ec3a782ab0e5a0c5461154c380664caaa60c017021552fe2d486c6a97b1d1436254bb8d1a1d1436454b782d60d7aa59ca8d15160cec54c54af8e021bb462154a98dd20c32a53c5bd007a0eaaa52c5bd265138fe34380d708a930365dd826d1881302e24f8b0381be042a4ddcc0d13de0ba461247f78ee61c123dec9bb06e60dd458194a11c661f8c71f94a513760dcc72994a91be252cc0158495295e302c340828d0fee1fd43de888d01f61ab418094a6a95f52841568e32a953394c1b88373289200cca578e33038e0a9c2d68e37061752b418554a5a94a394c2d294b6a94b26ec1b98375160752a46058b03294a2edaa5cc03124f552de3f18e3e93770dcc18489baa96b1d1c1b054b386e20dcc06880d3053238caa55c68d269126eea558e3713760b9c17689ec937726ec1748b06a9630dcc18454af9ca60dcc01981c70b5a3934a568c4306161bbc71b54ad8ee61c02a55c3730ee6528471994a91ca60ab41538df11c6e4bc418585ad0e0152a6a508e3306e64e2c6f882a5294f0c2471b54a584ca38baa51c02f0b6e071aa50c37106e60a6c14c858b001e071aa4fc37306ea011c0f1549d886e15d2a4dd49b184a0cec60e549b86820d3463e53ad8f1606bc14193ac8d2f17d433a46938d2e1a4aa4cc08703460552a4bc1b9087a15caa4ac6b70d7e4c92a49c1b9087a15d2a48c18b0a194ffe04d93fe91331dbc33a48018a2a1c343bf81a711320d64400548f828a1c94284548d8d761c12a45c09d013e0072454c7ff10110d1e1a388a89a7b137c26a8d3c8def1b3c17786f6a9073fa409390c6819f520c0678baaa91310a4560548789be134c2618a2aa90b0bbc08986cf0585520e06786251a8d5206a4091ff0de24922a40c6ed0dea480aa3fc08d208d51f6517947ba63e33c2a33d467146551e63108736a8ef048426549b78a2a26da993c70d264d51d6a398cf509be28aaa39c4d309aa28ca910d317113e48841fa923e81c7039c071819ca8e3188c30f8bb4a8df276430f89d4a8db18943118a64a8d71164261546989b633aaa33c4d9145151960d5834d0f020bcc1be54638f021c3428e93e8a74f0dc409c819c9a3704e41974997932e35144cc842b1a39265e4cb8435085a346a4cbc9970852260a369c1170da50c6610d83370e2604cc9d38319100f201c40754618c1e08aaa2fc22b00ee032a9fcc35d27f151760d993a6a8b7108c218896e8fd704e49a046d18262146c36845ff8e261faa2fec5fd0b0e17fa0bdc1a30f6a1f1c0bd5275a4ea02f2a2cc459098d515e2d786c2a8ab00ec0e953058c9e4c12a29c617045951463868732a89f094c111927090cb0a449b9484190822192a26c28b259d512e1458316a893037414c531d82421322400d31d0e611d964008764a64f1dfc9935447a6e60962698c4d51a614c1605682588fd7086c98287eb06311b4e36982c0a51f4a3c9989370a88b21842b54845802a04123e5c7cb1089510e0c687dca8831f240aa47eb900e1faa454c12f0e1e22a40aa543f8f921cc2a1ec13109e150ee3ca886ea86f075412a82530ede50daa1cc1d504b250de0c982daa86b11649555371815a4dc2a19c795103950c60e585d7042d50be0db8572a7fb0dc49fe542d80620e62a15c5cf076d50a63e18154a84f04ec29c816ea74306cc9d0542581ba042aa11c5890b261b1aa10c5b70389507e0e181c5001a1624115541d805e4a12279c80b09e5506e1bf815528331f1c40a5417812a02f2a0ac1850ae9504e023801ca823219c2b541378b5a17ea09ac135026e1b2aa07c135026e0072a06c85b107d4fe609c9332a4e718ec049886110ca4ba49398885260a4fe405e540b8ece) (ReplayFast.packedGroup 6 0x547e15e828caa3b16cc0e2820f040636c46af8da50b7e00ec6dac5e11b6a016aa8dcdcb07723692a8cc02b2a2f3684a89c5b327ed541e2b085652a0718341e3550180920ecaa79c59f0ac61594a528dcb077249dc6d254f18e4a051419754098aee0e529f4c7810e1a4fa29fad3f52811429680690a507ba428a9ddc05327755226a448ab6936f26bc4db89b08f731ee414754ed8dea07dc2f154e983fe53a2a75c59d1c75534602081d0a98f17e42fd864325ed52ee2e48f5aa96f135461f54b58b8e0ed2a50c455000a0eaaa4fd4db08a151de3a5937ca8371bb4270537d8c1e18ca9b3c60f0c5d4c6e30683caa5ab1aa430f85dc9f2f18641e64f91a5560a727c5c5bd007a0ea27adc2c503d13d0e2df94549e7f16f42f14f398fae1e4a78ec2c505393c1630f8ce89dc301f403f832e9db71b94a3b4ed38b12161c20283b50fe7004c1e547d983a20a1c3f987d89d9713dc9a44ec78f1a15aa71bc1a5283537ae1b894b49bcb1d146efc5af0d91001e003828e9bab18343194db584de07426d3c33b169136762d794ba9ab716242c986c0976f015400e4a8b872a1e7e3cf8822845f53746f5837106e60a6414d859306ea005c117867d01a23a1c76380611ab636746e08da71b5a091c24a802b05660dcc1ba8bb715162ee26adce871b3a0dc41b982990536164c1ba8017045e19f4a508dd51d8e370424a838300c206ec6da8da7041e08443028d5b1bbe22742df931a9bab53746f58dc11bca0e0c7438e3700c2305c6ea8da708fa3b2c6da94a103da083c1088d5b1bbe36b401d889d0b7e091c40d927903a13b2e1b88ecb1c5b38b41b04ecb9b3a0acc60b8da700c20dd46dd8dad048e0ddc5dc4e2180c20dd47104ec79d8e16946e04ec786e20dcca5b8dea9c4308c47104ec18e9618ca6b0c5a71ac13a1e1b88373289138861238377166d0a1612382848d5b1bbc3564e0d80b64ce42f0431984be0c626fac8790bc1371e130827717a9365e2de85e08f7b0ba459940618f7a0dcc1ba8061040e4cda6c8cc5f05de32726bec495072935de3068d738b4e19c43174d6b804a0e543d1805a9ac319c42fb4061a9ce01843de421d84020094411881d0f521e5402e82ef265101866c88f8b293e531c9be8d6b03da080c0308ec11e0a35f401e821d10fa1e9c6b0801f006601740928e069ac339947408ec10eee1dcc9958f290e061bbc0e485b31e4619d432c823517610876a638f050b7a3a041018ec103da3e2c2f185e10dde19647948f230b6e53c2030cd6b040607b4a63821d1ac200946b9821d1ad6080c6b080611aed360e177830116b535de1b987732656365a030c025298e35ac10181ed26fa0dcc1ba800b006607ac2dd8d731cd61ba4994887d0f5a01846bb8087011202d46fa94f51d0d35de6ce94f51b8d018602d8061007a04947064d739d8e39e46da803d2a0535ae1b9837503c6002c6c14d61a93e35dc71085b70392527c6b7937d1ad606640c38375006635846ad80c529e608cc6b982a5124a2cc41358b489c43527c6bb83730ee6365e38189e89b070dcc1ba936703c908763d4887f293e087400f8025005653ac6b092931aee4cac6cb932903fa35ba10ec7a910fe4df4a4f94c71e7254040f68203043a360c7638e210b7a178432986310c5e1d143068ed307b23b2a6c1c7a910fe360a735c37313d1360e1b98d830dd227a26c1d50103da0dcc1ba93290b761f4e0f5869f8016072210ec7a910460e543b9870310fe0e0c1b88199030e0dd40628d831dc235dc7638e611cf236d42de94a5037a08cc05a869f124e248c10e87d29b0706640c380c51e3a0fd41ee8edb1e7e3d0c6c18e6b1d0e1bbc11980b5126d3cfe2de94a50bc21bbc32992d51eb53ce6a6383730ee60dd42c385b70b6607940f682030e0627a47104edb9f2e3b6c79f4f1d9b8e37ac76dc6ef2949388676d8ec70b7a53b26c8cf8b293e3c746c880251c421ea4a8988230b6e0e542448f909c430dcc3b983751c42161c2db81e504061c0ca834e21a98e3ce4a4f8d91007a0094a8081ed29a2017409293f71c4154562c78632aa27527c9be8e6d2a0253440e48e991b2206640c380331c42377c0628125046602d4479550186e60dd40f194b38016071a9bec37106e60dd411494b3044d3e2ea898f1d0b463e2c9be9501182e39b29bec37306ea080c9be5501aa263c742d18f8b0b4a3e441b88ed729e63adca8094b51ded544e2cc837306ea166c2cf859d1e464df4a78d49f04063b04a898c171cca3a040cc8187039253c46e080c5006608cc49282a51c0d54061519500a93f0814a4f55139d020dcc9b48d7d016a3702a88cae504d62bb2a87c58f0c55041e0b38106aa1b16bc36085930c55542e2d787450d81542627b8466aa0f0dcc4f4830d1dad4dee24a937a9b2f365c3778d76981b303461255058dde310aa81c0b500b554061b88315183953fe2c986c2a9fb02d43c787ab011d53ee34680df093e4cfaa7cc4b7075537d66ce8df51bf202d4038808ea9ef002c00a810a86170dcc18554f5807a049402e54f386e20dcc1ba829b0532164400a81eaa9e30dc41b98f29296e3aaaa77c7950bc153b6a748e78a9d7531c1b983750b7616f40f580471b0553a632c85e0a9cf16e4a6f543ba876178aa72c60510d9538e007839ea9c3163c1e554df806e49eaa6ec37106e6))) (q (q (ReplayFast.packedGroup 6 0x7b4107954309da3e1474b8f891c963c6c6c78f710cb200ec23e8bb3181209846b544ed83361dd412c855f0ac215941e38e15175213b428980ce89db3d642768f7897532ea46a0826317fd385674683df1d4137de4cb8da09a87265ca8b4a3f8a26350a4cbce152a0e265c7138e150036387c1e78df70c0a06f42cd8a3f1d22125c70d83892a5207b43f14a3f947e3a461fa8e0a9cd312649a24e1f87ee387a4cbc01b1c4e166c70a83cf0ac215944cb8e912a7e554caaa8e692a923c5c0de823b0c0a0e2443792c3104e09141e483c70026163c97c8f09096e0eac960803d1c86360410281e6aaab0fd47135553879e0fd4a9f876b03223c5c33f86871e5a3abc0a7832f2a0154e6a1993289ecb1e549944e91932e0fdc1fa8f1a932f554c51f84a3132e0fdc7c44997947e006c37687712aa61c043b584a30e9a16e400d87750cea066c2af81890aca265ca5c9538932f066c2af81890aca032c4cb8f651d221cac32c8d4aaaa7129c51f4e279c2a389c2b08565078e16249fb47d9848e1f62aa8c0170209553e2518f4d8b720e5a4cac5630ac2265270ace151e9a553c7ac8033039216e41ee8f26aa9f544c70a54a1aa2619d27a6ce152942006c3ba861b0cea553c7a684a507c63d7a7a6c3e32a7e066c2b181890ac23d347468f5f0cb2053c9c58ef126aa0ddc767820f018a361c05a8994aa9f1dd430d86750036528470a953f2a9e55441f18f4d1d1a00cc32c83991e1e11f45ce5551aa9e3854a50855f0ac209041218e7f02ce152aaa7d4a11c2a128c1f183f51e1d55362df803b03f207424cac98d132a11344c9414f82ce157c2b084a5029d552e307822caa7f126ca964de38d1e12946f24d938abe15842508d931bc5385670a94e71c1554a670884a11c5619fc376943a9c2b0f7470a54a1a94254a2708c5630aca16fc2de8df307723842a9bcac30a2e340aa50d53f2a6e0f8400d8f5f2a961bb4a50554b8ee21c02a50c55f0ac6340ca398cf48f971f2c200457d8b0215f4a5055498ac615942df85bd2a8f390c1dc8f08aa8b011c0354f478ac6159472b83b91e8d550e2b185612a5d54fe7a895132a7d550601a838aaa7f0f8c7c24f378ac615942df85bd1c960ee479b5539818a1112a9bd4c32a53387c1f08e14aa2b16d4a6f55018d1e3e3e06e829e9f03083c9d24f558b6e388a790c00f2655388e01781c89bc7157c0c481910ac20e74a944d938e9215221d4c0410b820ea24dbcce309aa339a00dc01b1e4254dc4db8f548037378c00d95011eaa0f8c1f08f8f1f0229042d88e232972049c6c955018ac2159451f9507078e3e3c2c483f729723e046c9801b0946049c71154e380924be27cac58b29c53da624e93449cdf158c2b295009487161ca8a4a418b620daa4d7c01325450f3e2b0856500fe18641e7414f8e92153204cc68f053d006e2b0801b0abe02643948549135e541c7aa814f09423c844dbc3dd1bc526be7c789b729ce3c8204cc55f0aca26bc7c780991ed226dc790843f2a72110251fc5610aca0f241e3800d0b120e7a4dbd53707b63d5204cc7750abe108433980990846109452e40998abe159451e842f147d025e04b80990f1d26be2b085652a0e3d544d78a5b077a290a4d7d5071eaa006c3a2814f9cde157c3b885650e02053c1de8a3d09a629020a7c55f0ac2295c73787710e0226ba00dc14f1f02157c2b0801b2a8226da79ed51302d53a7600681c8829f3e047ca814f1c463a7439595131f1d3a760a78e232a263e3c00d8de31d3a09044ec414f83123e042af8561003626dc0c880ed02d5006e00d8f810ed6066c0c481911e7a388c0a7874d2782083c6f1816b1d3a03146c9814d016a23c20a7c14f1f021d1c7c783f71bc54de62b185612a493dd618d835e9e7b1daca898ef9a9861d320a7c189032205bc0a749af89a629620a7c14f0ed61d4400d8e6f032e158c3b8856500de1aec24f8f75096e3cf41dc89af01ba3b6616e830c935f15942b1810500160eca0a7cef91f02157c0c481910ac2388c0b6814f0a2326c428989ae852b4de4357401b803614447ca8ed91f02157c14a82b32a7e388a288cf810abe1444289851d14c114467c0855f0ac2295c2938a5a8037006c28849b7936e550c52b852b14b5550e28b852114c114467c0855f052b15844fc851313ed006e7c085112a823b642af87710ac226dc6f1814d1c464c540198707002e006c00a9307052a2802288cf812a823b642af85611bc6530c711814d136226bc28889ab0d7626d417a89a6aa83530c0c4819102d54fee04d93faaa7f1dac34e95130e9954f63f480f6aa7354e4a9dc19b031216c4a5c80c4aa731dd433a5537aa0e378c1fa8f8eaa6b199c1c055338f160dea737c56313a215942b18a390ac22934a9983bd1bc63e3c7aa823b253639ba333c667102554ce2b28563147215845269507077a3d52a8ed3e70e6151ee374855f0ac6137ca3d5519aa3a54642d793f6aa33378c6f784890dda5462a98c5630ac219f433f8dd92a5f037c23755198b3e5484a79887d104254641ca551d9bc63684015859f09160e5440e87952a3a5484a79551d9b4200ac2cf848b072a20743ca88230f52206c93c86f51b724f040f6951caa5b158c2b09526aa57037498a53458d1a4d12a94c1690a95549e06f8468aa4b0e4497755238b664e92a90c1ed2781) (ReplayFast.packedGroup 6 0x157c2b185650bae51ec2ee86531b96335c6788429087e391a6e5c55f0ee212dc98f8e491cd21c026d2c55f0ac615846d28cef0a2633c26d2c5d71b0a17642cf8a59072a208c3df85630ac212dc724839125de38d4069850f01da157c0c481911b4a05ac0a68abf09aa03da6c2c02b03ed34960008394982738d4a658e568a23049c2884bfd80622964076855f0ac606240c887710ac2175c5fe8e4b1b4a05ac0a68ab915762afc55e84d30a2a54dc5628bff8d761c025fec5d90ac61dc42eb8bff0e022ff46758cf5092e12dc7244bff8b6a12841cf4bfd8dda395a52cc8c71337266c245848d1e59266e23c88c708e24d142458f16918f16e44634995804653d2463c471072d17662ec859f13361664a6f45d9a9ce266c1c1899508e217645ff889d103e21dc2eb81f701da231c7a384af0bae07dc2b1856107224bbca658a58918f1a744cd8383132a11c42ec8bff113a20743ca88230f7e175c0fb88c7004615342af85630ac215940938a2b144e28bc516935101ee51cc26986bb0bba28d42148800932b175c5fe899503ed2ff62eb81f70bb22ffc5d4c1271451294e1ae87509337158c2b29546918f035406988c71a4a1a6452c499588e2123423c8d848bb339bc2ec48c78ac6158406880d508de34922ecce450bb2161c10293a48bb31dc42eb94e31c8a176452c88c7175207dc4c78f470e0623ae15995048bb3538c7228047032e1dc414485d905b208140f445d9a9c639144758dab131e3d1c1568e45131e3d1c2ce8e450d022ff43fa888d1c7515362eb85bb0b7e16f42ec8bff29c615340fb48c7a9c6231a2a6c5bf0b7a17645ff854d0b76391410293a5131e162c7a382b3056a0ab45d48e1114b1263e10294a28bb316f42bb85bb0bae294c4ca81ed03fe17640fb87e30046049caa4839510461ea44c792f91d11263e0fb80ed00461f8c2b187710ac2002c01c8015038e01642c585b7016211bc38084af131d26562de85bf0b76372c2df85bd132a29644cd8ba90bae07dc10181271379266e2a685d7054a07da4cac5bd0b7e1dc42eb899517521c1c09586f5146526562de85bf0ee2175c6d58127132a3d1c38094c8932b36ac2df85bd024e16ec3478c13066603b40c48191132a05a40a58df71335304e2df85bd0b76304c708c7750336391477682c5053a0a6c00a831b04ae07aa6d5c5d703ed29662b1856514b136167a393451a492ff615e82c51d62034c1464a9980560e5440d87f501a60a34a429350918f391410480471eb515362df85bd0a9a2ff47a3454d94a6231c2de85bf0aee15fc2dd85630ac22a64692839125de15349a2849d0d1a3844aa4846f0056034400a839526a24be440d81271c8a361475887f51b55385635d836695332a642da88c70b7a16fc2dd8037038e37de1018dcb982639126d5d51f11d52a6652985770afe552454c8dab094a384406a802b26a20e5440d8823108e1efc22a80fd09ae051c2af856118861aec2a74dab9532112c2eb84ab1a8703b40fb4a99aa92294c2eb81f70aee15fc2af80d500564d441ca881b108e115426a8c4894a716f42df8a9914a63d1a54cc5d7091a07da529c4710b7a16fc2eb93451a4a11e44cb8994918f175c0fb85bf0b7a2ea437a87710bae1c1c2b185610aca04a44638a5301aa034c69292ef14b33ac41dc8e3494a716f42df8ba902521dc42eb87070dea157c52f856314a613342b08a590aee15fc9a895490a263cdc6c989951e8e009c54c8e3a9a4b158c2b28e4907723cca609c5630aca0ec25ffc5630aca36141dc8d6897fb1a743b885d7295d2ea62b185651d920ee471c49958ac61594a8d48eb84124d1a395d2790f41180e2c9858b0c6515f63d4882c8a9b127ca9644ed858a0a6a0fbc4ed132e006c3b88da1175237a42cd81f71b96530c6f795310a9a1c04376857d0cb236c22a6d4c31bde006c0fb8dcb2a7e37642b187710e021bb425b84771a4907de0fb8ba91bd254fc6ec801b0eea066c2b181890ac215941dc8da50e5615346f7938b041e36c433a8259018a19649aa899504d62fdc5f8844d17f915362b2856307723694395859b2a7e37641c4953108ee180c446854d0d531bb4354454d8abe1584394872d0a9a059c6df472b8b7e166ca9f8dd9071211c42528def0dda54c43018879111a4b52301c5bf0376166c30141f780362ea46f4859b2a7e37641c481970ee236e45ff82db1b4a06ec2df81f711d61c0c6f786ef2a62304c2518dc529e621e4301c86d0e56180c6d583cf1b9d304e4758def2a7e3764019847718f20afc6d980dd021a310c0b382b11b7d23aea9f8dd90ac61584252814f24ca36fc6d982a3057e304c608844d181d15f62de953f1bb20e242b18471096e177447588790f22211c2be886c97ff15942b183b91b9636e45d48de900361dd43b88db103fa19d432c8bff040a4e2c3818def0dde2cb25ffcdb10b7a166ca9f8dd91abe00f4a7488790f2253e25d4d51914823712395c1bd0b365392276c76b1a8637dc77c8df71a86265c2768ddd1bd21caca618dee89db37dc6a187750cea00cc00d855f0ee2158499584ed0e062ea45ff8ea51cf61bbc51f8d4897ff2ffc32c8f9b1dbe1bbc5da827919a52ffe5d4855f0ac235042898d4697533e1474b8f891daa19643778d4a89db00cc995877503364a4c9fb81c304b216642c4858b0b72)) (q (ReplayFast.packedGroup 6 0x19841468a9903e60f9c583823f17662dac3968f8922352c1e1f383ef20bd2a665978af4851b1bac33087690b6e1d3c1468a9903e64af43b485b70e9e49cc9614a99960e2bd2146c66124e616dc2dc859924164874868802b092a0a341ca9113103a16fc0f994ee8dd71da42db874f0b721bac32c8a99047e1d945d98b6b03e61cb47c4911b07ea40a254cc6eb0cb21da42db874f1532090459781f3204648148174b2f8c4a2cba54cc6590b722bd40f981ff1532443c1fa9022953349cc2db8f890542070c5aa802f1fe23edc1568fd68dd71da42db874f0dd62a64583827525792c1e95e827916320d5c5834a99a4e616dc2dc8599242e482c90e90d1005612541ca881b103a49e43ca9269051a444c2df92a904c61782146c5b9241649cc868802b0b3216dc90e8495072a207c43b881b0fea3bfc77d863703963e2415091af0d020ab4069828c8dd71da42db874f24e61bac3b281f315324b0e5b58f892246426415a8b5495332a6437552658d02224a54cc7690b6e1d3c3b2827f0bb6175c3b7870116f91d9657c8ae7069a2bb2387caf90e1e2bac09c92648e1f0cec57646eba4d22bba367c04907690a3e3538b54851b224c147828d0d5e1bac3678a990e1e1d927c4c58b0b121da49028f89065e0b14072829ca4d307fc93452bda57a0d5c1a88c30a57b31741a48cd0a4231da42db874f24222eca954d54d17fa3fbc020920f24eb102c95b52058b12161c90252738066070a937c1b5018949a69718feea4cb2be4534835315d9491613e8b7aa4232d541a68b7a96d72ecc5b5833b16f536d601d881b1046207493c87a90f2a36d2903d207047e08f48445207a0ca090490b5205849e079c009822a9f131da4195832d049e3de603d822a8543162c2c382c51eb6005415044f38f0213ca7b8c27b24e53da611d92c28d5b167435645158a2a4c9a7afc77d28f13d1e3c593d09e8706bc9e94f3786ea4912799c4891c85363e2e18d8e91634d64458480183622002784c59f270d3be61b892bc9ddb137ca344ed581365002758c13327bd3a860d893d6843f08ec10f4d9d893236726abc11d1aad3a5e0fc8f429d23069496e4e89836e509a44ec383113922460de889090331e3440c4e7b893e52aa727c56124dd00fe01f8e4e9cdf06040c680ca9c970d84724c36702720cc2723c01126ad087e0388605043d391624583949c8716941ca4e3b89ee0f32083c033020d043606d810c9c6b1b9498e4e278b8617143bc4e118a7a384270fc5ad042d386e29c942e9c2311646fbc13b0a11372e3b787690d364d5a6d5c051076536960c5818302d5363e30485a70b2d36162e583b49af31ddc3b78563023e13246b4c04d0339355e0ed82da9aa306d404f819c9a6b09ec1418b6e9827083c0364bfd8b7e0742593c21327252c96349829e95b31594051819c943306940d781ab11e126b6374947c932f265c1f883db2421265e90383df2409238e2ab855b1a69230e46188e3185203bc50c48e381ea03c44f648c3934e2a340798aac916349a452f926909a234d243ac61900fe14fc1e648738c8e165a430c7690fb920061378093086a49d497e479d8f1a22c2342c6210efa1992201c095085a18e4201468380fa13fc1e6457d8ed21d32288c51325f913ce28e870d28a2518c453817509e513be0d3815289773d7c1e78e728857080c9e04097812e3da421584bb1b263dc225dc42b0bb2025c2a685d7096e16d42b181890322364c1ce81f702d612eca5c8d8f024e26b225dcddd004e021c25d94b91b1d12ee01e8127075615f402c442b8bb2025c2af8563031206442b0850f085612dc1ce816b097614a428f8d2e8977157c2b1856115b2144c56d442b8a1e025c7b485b5031206442eb8dd9132e03b40b5814d0abe1584a5c85111b150efea9c8394812f175c04b81f687472c942698b26812f00fc4c78a5901da00fc2af8563012e0e8c28783bf095626da1dfc5610d1a158c237800f0252049c1ff8d788747025c1d18e69024e363a1d1c0970bb21e7452c859f00560e5440e87951036211c3c8855f0ac6049c6c584b701aa33c40d683a10a9a15543b89487024e13542ee8d8b1a9a0e9422a863908521e24341868510e6511204bc5d90bae1e7452c859f00560e5441187bf103600fc2af85630ee215842b28a2b145228b45138a2f11860e8c430842b012e034406a80d31d6a51cc3478f1d0e0d025e1d1838501ee025c3c781a702620efc2aa84bb096e355c95484ee8857157c5178565144e15845168a290ac628ac015839510461ea43df869d1cd21a342378d8f01a251cc02c935101ee1aec21588011469218607685630ac2143c28b84ab01ee1a34068846e8f3b17642af85630ac236ac52c879d1b02049c5158a29145a28bc25b94731e2e1aec7348a350a2a3c6a3cec98f007d1c4634786c287ff16dc10181c6807f17642af85630ee2175c01f8e4303ee29645fe8d69024e28bc5148a2b096e51cc724849d0e0100fe2eb81f70bae36142cf85d91aa20e142a6855f0ac615542b28a59072a206c411881f103a1e4442387bf10ee21543ca8da51c9637dc6098e49096e115422988e319ae33c41d586830e22025c01f8dcb01ee4c8c3798131034e05fc3ce887510c20ffc2b54c138ac615841c892ef1cd2304a6fbc5630ac203540698e492a4a38d26e5c5d90a9a) (q (ReplayFast.packedGroup 6 0x446449c91231eeb3e2405080c5061a060c0da8f7505b924e63308769223e0914327870f228e0a0c49289370d461a9449c91411259451e88f864f0ed22d245be86a30d4a24e45b991418e9a150429d83c7088a4b7a891cb3904da2dba88fd11f04de09b4494511f966e0a0c491493996fe0a0c49c511d81c611ba88dc3bd247d0a862d685b7054144662db85ad1fb71dbc3804bb583fe4c42387d2392246425480381f3016a1caa150c76f0e020c42147c2ad1eb63f6a146c28d051e0a8411f82410b5a41a2150c28d051e0a84387476583aa0b6a387c7690ede16dc2d6874f0e061d945bd8bb317621c3c1bb872d24011c3e2db870e8ecb16dc3b785ad0e0616343b48bb50c3e1d945bf837704da0a0c5ab8b2f24022d0c49c834b056a0aac53e90c52356346c06e824f04461b2c70f4bb58b5a475c30f8b7f176a0bd45ab42a18b6e0a8253bc0f314ed41ae203929aa09716242c38777220e031456c80a10ca13ffe05a892a9df70124a5a4b6384ee09cc58a4b179716187c5c7476595f209fc5bf4281850224a413f891885030a041418aec854316b43b287690e9e2c5c9088b170542083c30f8b62975f2ed44ec84df175d2d8e5ab8b7f04da0a0c1a58b63127229f4770c0a124dd2d1e3808bb0962f16e42d68b16854316b41508765848208fc83442a18b5a16e41508b170eca09fc5a34b17a4120fd483442a196f6187c5bf428f851a0a3c2db82a10b5a3b848ff83770ede1c0c77d42a1851a0a3c58b82a09f1302841294b178ed21d3c2d69249162e3b8611e9090962f16b410782030b161ddc3b4877524222cbc58b826d05062d8c77082511f122d5c49c834b056a0aac53e90f1239604e40da8c67058e06727c4c34d22322492770c32f031a094a5b1cb31069a2d0a58bcb7f16920ad415586a321e2472c5be830718cd0a86146828f054208f42d6909085430a3414787690e9e16b4939924921e20ad45aa85ad0eca09fc150912103e24b8c80142a18b5a48147c4914705422d8c18a91ca851f16b490d428d8b6e0a3c1468b170ed21d3c7704ff19fe23ffc17a82f314c53ffe621830113f53fc66678c3105f62882770c65916db18946844b6b99a2333c3518c30962f16dc58b4b4796aa0d345d94b2d84d62cfa58bc65916f6175c3b4876f0e9e1c0c5d98bb124221964387cb550d460bd48ed428f8b6e0a3c14687690e9e1c3c95e8279184a2c1e1ab8c9e8e1f175c3b787030b1a162c3b4921d23b21bbc0fe870f0382310c15382b3235e434406e8f8f053a355c00e8141065e088c54c8ccf04be301a54cc27904c62f5a387cb2d04f22c5a147c28d0bae16243b4876f0b7216dc3a78703051e07b45b59211165e19845b68a990e1e387c93a8ff104da0ddc88691e723d601045fe927910f25204a52470f8ed21d3c597870f04da2c1c1a68ee0960f1da45ab8b3106a6093c68d8a708e1f1da43a78b4916fe2df43519028851f175c3b785b70e061da43a7828f160e1c3c5a3948115ed3fc62eb8efba9022df2770c34b168629f41278d1a96db47d4923837705622d22597cb2f1dc20d3419a8b6c9dc32d8c1a08b7e96d748748ec86ef16fa310c17989d6968f07cc0fe910c8e1f16dc2eb876f0e060a3c3b4874f0b1a48141978141027a1c3c0fe81ff1fd200bca094b0796d62c1c2ed827f16f92c1e5768af906762baa147d21d23b21bbc0fe8af6851b0a3c14687ad047e09042c485b904062c1c5a38a991beb418c1ed905e968f08fc120920707ce417a583c23f0482417c1f392071fe20f6c83147ad8cb22e2a147c5b7051e0a343b4874f03da16242dc8203041e1eb45838a99168e369e6fa920a960f16e40f68b07257a198413d8263245a3ffc395911e960f16e4905921707d241aa3d6c20f040616e40f682df0f5a481c5838b47847a4af413d8263204e41e43958fb0960f16e40f6859924164a647f78ee10b7e45041238b0725511eb610785b903da0b7c33092bd24164a647f78ee101764504123872a851f0a340f685890ed216e42db8203041e1d3c14792110cc22d1c6d38efb15321eb47fd8ffd07ba3ec23d6c1c10b7216dc101820f051e48443308b471b4e1da40f6874f1df6162454c858b1696412c91c9079244a0aac15a8021016a01cc8df90dd18ce037415e8e97262a1f6c0a387ad011d412e01d858b20520aac15a911b07ba412c80d8c6701ba0af474b810b0fb611c4410889ca23707b42c585992106470c87280b518ce35ac18386a70d4a2ed288cc0a1169203141a981b514e1441e0c0818d018940a691c924307ba425277dc599248e3ffc916803b2112032405a8939124a1a9c6b54da78ed21d3c2c58b2f1b4e3fc477d902907ba48e415582b5237e3e3c86e5029a12a0aac15a904b1f1e406a7f8c5890b0e101c9988fd78ca24b641e54efba4860aac15a91c31f1e43926d3d24705560ad48e38f8f21d12d1e3b4874f0b16162488f912322322d1c54c911d07ba409a5a3cb2f05560ad48838f8f21312cbe5ab8da7168d0a3e3b485b70e9e083c2dc81ed05be16649059299243a3fbc01d8b2f242e198405d8bb3051e35aa597c589165e45047708a991be93b869988df5a0d60f749094b2f848e1cac05a906a960f1cac93c827b1be91cae012803b2a9a1cac02d4a998ed2101c77083ca8dd706d40b4428d8ed216e42db874f0dd6) (ReplayFast.packedGroup 6 0x60c0da835f22162a644b6831b135e08aa885c1d5049e27a44b646a59286075412786a523fe25b4885827705c22552885cccf05ca31924b6d10b20b608cc89c46a59286193c13c827b12a2251c4b582e524061a8c352896d12c22a2c2225203a0ba090490151479fce22ac82581b9228e2c02885c241046a40b27f3c0c9238d250e4a1827904f6098c49e4a9995323f9c6e34a9984f2098c54c4fe79fce097c17a8c069fcf288417d8cce95332a644ee82fb17713ef68858fe703e63ef2885c1ff03e2442a7bad23f1ee9471e90291c69243135c67948ab924222ac903524396c607ea91fc20f25c52f965f2921d84f2098c5e552119a96137c5324b019602098c13a8afc96c7484490e4b15828a0cc2580cb63162a097c580523780a6079a90ecb2104e2326a908c27504f22c42903c27b123d481613d827912b948062df954d0faa17828f2ccc91442135465d4a8b8ed22a2a18ec18d063a094a7bad1e51eea07ec8e381b9209521964328193289d21963bb87750ede067443282dca3ff30c44a7c277129d47ae26f8d069ddb3bb4a3351e58b6e16b47ba81fb23ca451c60085890b0e19447ed840b061a51cc64d8e3504be2fda8f2c1fb1eea03248e34be59936097c5f24c019992097c6004dc79862097c5e049439b8e25a412f8942a397341c68084df1461471e4bc827719352d8e138825d17a924865b188ab124146fe26f8c42a35f137c5f351478c9e10fa694c9ad1a51446661f84df13dd3dd688c828d03f6451c131827b04f225745e582030ede3dd28a3c27504c609ec13c9146a35703cc35282baa28f247457d904b0192193c849c1b9087d401e3b7870696c30034009806a8233046414f470f8e1e2d841708b7ca00b0bcc5764fd796962dbc17989cc974b2e947eb89d309a627427ebc4df09ae2e8a5d2c9d7175a13545d24f698f3e3c2269ac8ad00dd2ede1238f6897670f8c2004b718ede1c041864b479a6a24aa59ecb8d06022dba49cc2eb138d24be1368b408f5b2bbc13f8b6e863b0c8403d93e2856f0c84116428f8f5a2ec20fdc2b7051e07ec2d685b70b720a3419987690ede2dec5aa892f0e062ec417a878724024794351831d17662eac3a681b31032143c40a83e7282124be15b828f0b5a16dc88c8311041e27545d8892f209606e4803492f926a2d5426f8bab063a424c05a9004863b1da418e42b7856e07ec14785ad0b6e16e449c8b3d138a24bc17a89ca967b2cf417d892e967b1dbc3818b71125d24e62d685b70ede1c0c2dc89d70ede1c0c6218b7d05e624be8f283f520b11c3e17282f516b50ade14681fb051e1c3c10785ad0b720adc7fc83f51f5d0ade146870f041e080c3b78b470dd20adc49789cb04da3dd44e1492f856e0a343878203041e2d1c37485890b0e1dbc497826d1eea0324328843909be2cf2497c6e90b12161c3b78f750192194421c865b89be2de215bc28d0b6e07ec147870f0406083c5a386e91272196c32e85ad0b72162457286e905be0ccc3b7830d176e0a0c0d5837d10221fec09382b705120b7409084d7125d2ede3748929016a451c84949398ede24e45a4826d1eea2cc25a3c70f041e080c2d685b70ede2d1c380876f16fa09b47ba8b40968f1dbc38091ae95cb272c14188f28e1f070c017800f00161dbc1408309220e412c0c181b506be1c3c16e92b11f1209a6134826d04fe2b92134caed04d22cda3d6cbab09be275218ec6a50d462e745458bb28543101c94d8fd6851f1eb40fdc5ad0b6e0a343b7828f05421c0c8ff81fb17622d5417d89d483f716b415091ff0b6e1dbc38192490b1a162c2c4858703f607045a38b71054e0acc8e590f101ba3e3ca45829d25620c746ab9437020a007432881b50102101c0654b7198862d2418089c4968f16b42db92490ede1c0c8ff85b90b12447c49c91af0c9e0bd45b88929085a451a0fdd1ff038600cc01790f120060acc0fd8ae6854316b42db876f054207b4101820f2242400c01d8bb716aa46fc0588b470b5a16dc92492370b3246aa8dfc5ad0542083c8018935016a42425dbd1bf0542070410782030b1a16242c3876f220e03248258183030a06d41af91191eea0c3432882dd0522101c205831b01022eda8dfc5ad0542083c8018203224200ec2db92370b32424405a892503da49247ed91af23571a946b54939924a0a0c5a4470f8b0e1da49028f5b06610a3e49c828f0b6e16b43b7870329022ec2147c9390b6e0a3419985870ed20b7c147820f0e1e0324210904b033e06d40dc8b7b06ce2eac3a6878d1032143c969504ba09644360c980c4a00f137c5d54fc3a672016a387cb7b22322ec449a85870b6e0a3c10782030b7209ac3874a8b8a821d32147cb5524e62bd40e181f303fe002c01790071f860a3c7dc49398b5a16dc2dc828d0b321dbc33089390e0646fc01781c303da08145a58b8d23562dbc93a826d05ea47ac82d91e72406443402080290d4a2a2c5fe51bf8ede16b42db8703237e471c8918e1f220e16b42db876f0e0616e42c585890ed2193c050824f03aa03144f481b520b60d7c198829d23e2005c1e551c7a38e176c57751f584da2ce28e3cb7d04fe2bda8e1c64f088946fe2db85ad0ede1c0ca4091af96fa24de1418936a35747d437792468e1f1bb4387514196962e3c3518b8c92730a34150820f040616dc2dc85890ede))))) (q (q (q (ReplayFast.packedGroup 6 0x2d1c4e68b8309a22e140dc80a10c9a193c3b78d83264a500434687050e020854062544586b229ca5cfc8d102322d1c0dc857128524b24467c5410c8a1924317864f119e2e7c9925441970a2e342678b82a85f117c6fb4b9f971e187c5b78a7506a614cc5cf853525b648640a28364973f2e045cf8a74a8532e344e6942789ba2e0a545d49515154b760ea812125561a6416e48d19712273496e86490c9a193c08c876f11a2136c2cb8b83281b116ca00c4c70986047c1da53df968a2dba6c1c391071a130a6b3cd831acd4f5e1c886990b2d4f465c489cd25bb13545c2486983aa21a2969c69f0769234e46985968f5b19143d64b9f971e4edc5c34a778d6a1c02468c391071a234c26184d511a1267653b89c5139e03d44ce44d9973e13644eb84db1759136626e84d913a52e7e4e78b9f17352fce34686c6967f19143248a99823218ba49fcbcb04c22572420cb3904d624aa41fc00b03d509965e58277127d09760d9834b167d0466132825d15320464322825d13bd09964e6825da7ae0464321876904ba18a45f985f10cf6108421e884104ca097c96986bf0e9e1d34199850f0a76151c96e8ca719822abc76a81a1011a04c4a14883ea5bb1afc3b7870124914b4e420826504be04649eb825d0c522fcc2f8867b087a324c958c4db1931210608c93d704ba18a45f985f10cf610f421086430c8a2ce44208b6ea35f132496e84c2908306ac3b48b8917021e3426d8b830d7e1d34287853b0ad621045c34eb180ee08aa5f9c1190c8a2bf49ef484190823b5212ec25d17e604643228be904be327a5f9c25d171d2bee758940d1da9246e286818b0995218e7768ce709ba340a132c5ad0232246c132811927ae0974322876f087a2fa435f8701235e2f8a132d3d704ba046432282650cf618a45f994930c8a19ec31484db180909969eb81190c8a10f4132481781e603c453f426597c6136c5ee425da7ae0464a49825d0232205c2f8891a84bb046443182650c8a0972431c81702321dbc4318265023219149588afb17c54ac61328119256219148d7489586a20c0444a48638bde19ec2d78700902f205c13288631533097c50a4863902e046432289de902f0464337842104ca191440b886315f61dbc5e98bbf0f020d443129465101e22044358a9917dd21ae29686a70e6d218e08c886b04be30943bf81ad0a4e15ac43188810c4a1dbc1ab93d10e6d21ae3228bcb25a62eea40bc81704ca21ac57dc25f193121ae40b81190c8a2f8a40bc265102e097c64e8265102e097c210877f035a149c2b5886311022bec612481788421dfc0d685270ad621ac40b81190c8a137c5eb946518854ac612f9248a4070234958425d937a09744ef4b018ffe0b0257ecafd04e209745e54afd95fa097c588426582324f5ca49920302321dbca1382650be219ec2d78b010232509c13285f10cf616bc3b787010232480c3219401285d0996a1392030232191413285ef1235509e4e684211712509c5b7542f96fa2eb49698c4296834b4c573426595ee2df41328b40a7bf046432293df15dd509e9698b4aa8032e242118b80a7bf2dbc1328b38a40704649eb94932405196e32d89caa7af4f7c08c864527ae5004a09c25f127d50069eb895ca4871dec3509242a7c713744b05359811a0d6c0789358a7bf24ac9ebc11927ae09dc130864517954f5e5b781190c8a09ac59c53d38d7e2a2a9e8c69d0e014b4e3c681ab0a4e4b4ca3253a581e2055a9c9c53f277d4e1e04680ef26b14d7e07783550ef61a8c9acc6250a66055c3e4873695f71e141ab86250d46149c39b491d810e29d248dc5b30cf5246657d8919123609c412e893c923724a4132892292332bec48c891b04be247257dcafb04e609f41338b3695f7544413b826115f54d5609082dca68f4d549a38a96a6ab03bc0788c4aa68f03cc56b4a77a68e29dc538534781de03c45a75345a6be15aa993ca8901e2303a98fc1810a114c7626f8cc8920b288413b8904a623341c97cc4dd19d147ae8f58d00a5df150425952dd823611b2901d20317114b660c582dca5ab142c282813f267d2cfe2948b3ea23f1e3459fd2d310312cb629b850a823316cc08c4b018e02275a49ac89527ce5142432c943223e24d45968b7a84d32194580826916f6099459f52c386aa2ac295ecbe522462e2a958c0ef02ad270e4e589c304da2752954c27914290c7618e819ca53300f493acfc31b2d49a606d8122a493137c64e524588724e42921c52d0e6d2e7e26d84df173d2d1617982e9168947c68f8905b20a20f6c82952078b820eb2902c145027a11b28ffd1ff1711480e26f89cca3ff273426f8b8ca28f048416d5139802a01a2885c76906ba1d4a7bad1c71ee9424e2e094d09eeb2d1c5c54d3996c61eb63d68b8a95eb031484980c895331af438048ab90b6203a432cb0104d22bd20bac131288251420abc15702ea0562140c8ab05022bd492289348d4b0ed40548252851b351453181fb89aa34e208cd2430d4a3dd40fd828d0ede16dc2d6802f040a1c0c43289e915320c7408c48658ede1c0c4b68c9d04f2341a08cc58d0b161dbc43482db10ca046416b4c71993631c41748a30a09709e413d89609fcf09e413d896a935f04f4365496da4065204376824120b11a967ba81fb051a3f9c8a385ad1c3e16242c387770ede16dc38186a52096) (ReplayFast.packedGroup 6 0x22ce051843e912b3514665826d180520ee1368be2901734cc1368cb88f5b1a3c983431d8eee1dd4127825106391e0e3bb877506b63ac495a404d809a0ed23bdc613045513d603d819c84cb17340f5415582aa09941338347942a097c4ef4275936203d44fc4265868e099c27a825f0f5a1dec3c18275118a09923bdd31d199d09d61a3826709ea097c3d68155199e371c3bd827525924c7213ac275199d1dee6688357199e1dec5b5938715611e0e1a387ad2621117e72381c8868f0d1c13384f504be327222dd3d7095d0d1e08c8265068e117c45a845a868f099c27a825f068e2aac132845f1016046422d445f84ca524c13384f504be137c3c1434784ca524c0d081470c7e190c13384f504be04643b486331076137c66688dd0ef614cc9ab808d0c4a0d1c642889508be0514286929b06ce0cba44acca70a9e33041e3911a9077099c27a825f09be333441d8cae89eb1eb4132815504ce04643bb87750ede13d460388d711662a1c467889509be30049e28545087215f496486c70b22164c94a489582aa13d43d688b3150e301c1338c090c4a2f540d58351112a203c440924317e2137c9648c0091671eb40aa84f5180e099413388b3181222e426f8c01118b06e445648b989ea1eb40aa8c0709ba2fc2459c7ad02aa13d46038267011a4d7c5e0483b8ef623ba405c543292d13d60aa8be7118a190c132815504ce04643b488b311ce1e1c0d5830109be23941be883b102a203445a880b100a2fac46a8a8526ae151c45c86b717f61d4427a835d179123961a48a7f11ca2efa41dc30103561e1c1be88110ff62484472883a92432a0c8d58a7e91cf22cc54084df17a623962a294969167099c08c81a111ca1e1c180834f06fa20543e384df11ce22d446a88b326ad22d62a0949691670d3c31f86430ed222d4287851f17f6117c0a188b291cf524c41d48e589be524c5e948c582aa23145f348d183065322462c15517d218fc08c8633118a190c132815504ce1dec26f88d103560d4444a880f11022394a498769150a2354312935711722fec28e945091cb099c1a8826502aa524c5f78625248523465e68bd3150206e421e86251c36517c1e38bd1077a45141199082918b09940aa84df292606841338bd3180a0d3c44a88150f8e14cc45ad203177d099645a826504ce098447d48b582aa277c132c15504ce04644a188c504ca098445a426584ca099a462c8c5128a09dc5eb48c584c2097c4b548b58c82190c3b784dd09ae22d44b88dcb12e5116e26f86410c861dbc26e89ad28022394673845b26ad1f26386852102621f22459c3cb0a0920ee26e8bee8f5b099c0aa921c86b7184c114415582aa0d6c3228a3086b70554954826682ab05543228d07023205541ad86450c9a193c3b788e7264a5034490435b8c8a055497c427589ba32c20aac27506b605540dc88ad14a1055613a826704f22314322864f023223746539325167e1eb4a4a948711a215f455783330a1e14ec0d08cc102620ef43118425011a055441d83f88f5b099c13c88c511650d6e13a826704f609e4462864502321eb44b3835b119e2a2a470c119119d09d61338279118a046413a88e1259229461338279193a099c13c84dd1925238632294690c92193c3b488dd194e333499286211166109445c8cc1077a0f1c21f923c9167332c3c1c4dd195d0d6e133827904f64f8c7f3427584ce09e413a88c50c8a193c08c912323d61e0c4598ca919a62acc99286210efa06841ad808d0a664edc1a38cc514a232223c1c26704f2327c133827915560d6c3c188e1184947ae32294690ede2abc46e8b13199a0d6c9928621199630bc1b382fb09ae476465c92dd0619448e1338279193a099c13c912309ba32d2891c1190c8a51a4133862104f204641b388c300de1b14868947906ae1a846144b9f8232071253bc0ef01e62a72528c53508be523a477c6a126b12386351938691bf4c94008c0110391231608c88df0c9a193c3b788c5264a3bb4a39940d1455237e322856723d6099c13c924891a7134c52848cda4d640ba45cc53d285d22ce470827911dd1eb63d688df04ee22e23d6c27904f622ca133c8cd2246099c2fa86410c7e04643b794f30f5a524c5cf8a7711a553ce89194f329ea1eb2368c34b0da11eb63d68840a9f3136c4e64267973e099c89194f5a9262e225cfd4f3139a448c32086430c7e04643b784d5173e2e12a79c9cd09b62e0a133c7ad04ce2ce2a77c5c30bf1099e495826715dd53a60d2834b06f921064208b6ea9cb1d1431954e3a9e2152a466c9cd119a2e32a68ce23042d509e2c885930ca123368ff94272246524c89187ad0232210432086430ede23349ab84d7281a2dd2891d12317152e465c883bd17314cb65b98b3b04d624b26e5d40d26ad1f260a987c926591c4e0c184c689eb0ef40998713259e13d422582891b95532e0e3802f0191047616c82d7023a079a7bcc32b1ef20cb2a64c193019552be22d84c6a95707ac10b54a58316043a891c7ad2245521e3b4854729031adc3a6547b8a6a15c2a3cc65321ea1964a2790f2a8d3182431648d18ed22342a33d2cb2555513e2e185f694df09b45374b47967609b45b948d18e9e233e304862e90e7192c43947ad8f5a19145c547ad823223443d68b47259206e44678570973f50346c185968f5b2e7c46887ad0232)) (q (ReplayFast.packedGroup 6 0x16dca6454f3a6ea1b543598702a9d3112494754cf8a8215baa64c6d90e01531e1418380a95f10dc3218678a92f0f1420f5487836a1bac3a5816aa90300b4035547d8d661c02a3cc6d909910a562d2885d0d020a52a3ac5870b1650048d7846d002a0ed28cfd19f0906460aa39c63901fd32362e78778967f389c2fb463da93618f23f7d3bb04b2193c59f463d993e0cd4646424b8c7a4ffc3f7824aa8cf1a34233504b8b2217da4c6c98d20960a0c13b8b9c931b26344b04999933209dc5d85267a4ce519c5a7833516cd519e1a48337183d499e5b99267185126364c682791259412e5b9904b196151965be8fe7199d517e5838b4b16de0d345c74b07960e30941a88c44960f0d24583494f929e30c413d8946929f09e44a754518b22013290ed21d22fa467c24a90a8a85f161ca8753e3885a4eb29e9c03507314f361a687812a3a51929e2c615078d4ede2a38754a75f1da433a53938ed24be433a538da8ce4aca9c3c7670e014d7e92b916ea6b317cc2f692e6a64f1d9c39d8700a63b17bc2f492e6a62f4fec9ff87ef90861fba97cc5eb0be24b9a04bc097003503fe3c593cd06f503e62fa8678800703fc00180f8a4eb00f432c859b03fe49d297ac0d501a646e294ac38d252939160118e44863306cc18c4bc583522f1296fc6dd295d2cb638c8b2c9e67009479952dd8e324e4a8a3c6e5228d48de2e992368fd70d743f547cb8aba1f2a95ac565298d36162058d849fcb19ac7f252a9a2ca455c1fa9038a52b172c2cb5083a5be420c1f383ef07aa41ba935c3f307ca41528d1c6f10dea468a932c5c30b5617e25cbc9cf173613545cb5251a21a122424590ac93a3133426d89d0a44b18441e35083a1060f5c1f49224a10741e41e89082a46701246c250eda4664cf4245847521d949362d3862ea48716c4a5c523d8b96103c367507d87b241f2910c3ed07e645ea90ed21d215a123c851521d892612448c152178cde032290ac66d0191481e0dc8439018d47b605080c496d32da466551eb8f124e34332488b91160e028edcfcb22c607e487c51ab8b8616b42fc4b6596de1e745c44af795da26e41808af68ca3172c205865094f329e45b251a791164eba553c6ed24c9222e4458aa68287050c98d514580824bd2893c2470e55448e85c90c908fa4302395c1f90e55446e88d849508fe47e288dd1e909024782886d183091a428a85bcce919aa10a46734fe58b86169c2fc4b2399e213445174b1d96462c7c2698b1c99bb108c66e4eed96462c7c26f89bc9dab15042b94d79876236146e58ed509f635e276acd851b9600542364e47805612544494d67807a00ec87f4bc78d322f1a5b2cb65155d34a668392f9146131f65518aab16de0d0c63e4cf5a24e08ec8b94c85846e49348964a7f9a5229fa5eacd671395199e3c5866727612d96642834316f12a8e551834f06722d92551ca75066e2a8a49ccd671272275a54fc4251da927964f28a9e94ff2f7c53f446981c611a24f2c30113c9133e2678bd519d6134467a4dcb8ede172ca008b3e9b8f49446804b3d967a2732277c1310a2e13ba6a2ceed10c628ba1c0c78b07012da665c84d7143d2a9e3c5866494f32da4553833714f12da61a7833916d134a65ef81ab034a26c265dc0e9095d2a7e54f82e91369329ea2c854e990f0f748f64c218c22101c1e34c098a761d3244fd3172442227c1fb83f32449301e29c938e9807415405a8fe483a701040e9475b8a621d6a4c9c5410ea124ee4c9893a97ef14e49df47c986b21f220acc0ef02b12fbe2a093d317de4d5a5fac5410ea52f160d581a1121d264e5e28283132509763c6825c979f2fd450a4bc781d211b24b5c5370e99241e5e3890712d60bec47c490785e60bd44834bc79886251c18088f4978b2f1463249558082481a49dc951127625524abc957299e0c04177895092af25ac48382e912ad2f161378bc4932709ac5e3493b84da24ea46bc66b11ad25065e7899312812f3e5e7826f04d632ea5e7cbcf05062fda4c9c96304da264a600ce3506192fe606f84a897eb0bec6124bf194ee4c9a5f7c76929012a06346930692371da43b7891a93cb269c17589a293c31d149ca49af8b5e18aa490c0c12721234e0a089ae912b083c10282da901714ec50e428d851a202c4698a5c9017137c26b8d3283f724840fd880b11a62a020fdc921112a07ec4f249219242202c54084d3143609b44f0480b89be135c4054921912a279426a892097d7485c32c921497d30f7486e48b9917230c4643833f15612f7e0d981a7035a269a5eac4dd09ae338a267ca291456133c5194bd18b52513a5e6c5ab289d2f264f48bc19c6a26b25b5d395087d2cfe2e583b094c7060c88649e593ca298a46ac58711a90156009800b03b649c402a4aa9855246b2545d1db216e0ab48d349e5944609b44f24a8194ba287c13689e294ff287c0d08aae94a313244d6d47528f9251650a8c9d09be3262458c8b11dda34a24a1c30105ea27ba22dc68f08b524865fc826d197920ee41d8c989017202c5fa483b90763402477c7870f16341a473cc95193a133c64948e589a62f7a0acc34b29d250640ac459581ba165246ecc9b085e326246bc5a7289d23562c4865080bf20b43d4805e8b2b522c2ca829c917322e454b8339184122e61a58335155109963bb87690eea099245ac6110795) (q (ReplayFast.packedGroup 6 0x3c62520cd5507ce35623adc531287e1d6a4c2c3e507d63c9245bc64b075e10721b5c0350ab2155c210836b116e1dbc4c2868d098e060c2ba8cf8930b1dbc6c180350b6e21ca45bc36b006a155421087dd083a19cc1d7803508e2260c45b861b0ab21084acb9391254a56624c1c5b5072d22de1c78035116e11c4792848b08ea38949a48f7693030e3c45bc5af2b0519cea8f868d116d0dae1b584210fba118c210841d075e1f741e1838f006a15543398597130a22de3448195098d19ce1c7868d0b2d118e23880350aae10842da85af0b5219cc23188b71e3e195c680856f09ee28c43899310916f00d42da85af07ce118e792847509063ddc27b8f8286d755ec01a842106d61a343b78d8310e5106601a85af0b6a0f521b5c76f1476131c2078860806b1084520957b13023294aca8575030606141b588b7006a1f7420c876f0c96191c1c684c708c6165a45bc36b194a10842ba8187030a060c4c0856f0a6a4e44aca957b0aaa260c45b95a3130a1dbc4398463098d2616ac887790fba1b745f0498386d6329421089810ade14d429b850f278610cc55c8c9319da1a863b1817d0eba0d4ca4c87c7114e1ccc30d92a519d10dae6528981084215bc29a855d19aa1a845208981194a10842b785370aba564c65284210aea061c4c0856f0a6a5654abd85550db21c4ca6484f9072e4ab41b546a1994a10842ba8187130215bc29a853727225654abd8a410aba155435086d90e2613e43bc9469072e0dae520957b13023294210856f06d60f52350c98308661a821b5c4f706d65542350cd1f0d4234724c1c9850d42260aad1c591075e345a782cf0519d956562ae855b19ae32944c084210ade14d42ad8ce3194a10842ba8185130215bc29a85372af629041cb95510fba191c321862b07ab56541ea8f0c806b00d4aa855859a1a0e7e29a856e806b11c41cf8035090a561427b848d08ee3862acec4852b095546244848508ee3c6427b8f14a9230034aa84ca58aba155c6528cda9a33118c36e9400994b2604abd8555084232941c8958d08c621cc68b84bd075e56442cb83c30fba06643bc4d1790e6105c20e83c3032655642cb4ca58ab6155c6528cf090c3062c0c988610a1932964c08421147632943b78769081e52442634ca5884228ec1d7838d130255ecac88421147632942608555032a1de2652c42114760ebc1c689812af6131c3b386dd15961f745f0c3c30b2d2b2e0c684110a1926062ac8557130233e251dc4c50986064c3b7841c9303260464b47138aea1b64389498188422f844c084c7030615d24c0d59d08421dbc36c856f27224f0c2ba850f030a28ec3ee898094772f842108575030613141c693910dc21b743b7957b0ab2165c30686772b3126062ae855902fa05e43ae8ca51596260451d8d171a320c041a994992b4350641be559d88422f84a6785750306325c26386d92b39325e2ac855b19dd2f86ad095972b3610842ac856f27224f0ca67850f04d756642ae855902fa1d7466c8c9719fe2af44ba864306a6021c3ee8e371f2e09ac9b88be0ab43565c21093c32b4215442b755a18ab21084acb93912b3215d40c383910aba15542ad8cef19b2567436c94c90c86567e98e8778ab3b15646728cfd09ba28b2accd59919f5566e2109414ab3310cc4ba55978ab2155c67c5443a9720322283c5050a0e1da4a2153d9828a4f621eac3d51e4956561f483d11b99564e66f86a119c1246e48d8416ab231c743908596ab1f536c1d34f7b8b4a3deaac6c55b0aae33c2ac5c07d079956263b7840f0995561e1f583ef1bb50dae246847706d6386224bc497072d56162468e1cab0718342cb558187da379aa0dce291092214ca0d40758aba156403a8607078155fe2ad8557191e2e8c1a28d36aafb163c3174d138aba156c2ab92f31a25506e2ad8557283555ee2dc9577aaee16cc79283ef1b8555e61f38f82aaef0fa42d983e71bcd55ce40f88552ae555d624d9348aad3126c7654f7b88fa3dea9a5d34b07293dee1ca934b1c5315642ad867f08a1290652095691e5529065208e292aee36644288f7b2aea55e46f648518ab6155c093847909c655bc4238850aaf30fbc1eb83ed1f323d747c3860d092e38ec006839eaaef52e4abac5b11f320fbc6f6527d90aa20a2018c03124f955ce09384e2aae3008c01d94cc9c9b15742ad8e4caadf15642ad80d508a555b60c184c4aad700f41d34a419bda55a479583ef07da3e645208f86aad30fa46f655678042016a10ec5bf0076206c10e927928a914ae29583531d4155963c4856a8497026c125511f8366447aab1c6b30d7221caab0c3730db61de2366c6cd0ede0b0c0e5825881f3191407c4f9780fe3e5aaadc0532ab5557e2f785e90b2d557636c8702a49f493c0f54a7194e22494046890c94e3021c0448a70923b022448e555b8ba60ed2aacc6e10991514e1919452aa5b1914950952d04a9555e2c785890bf55556349829aaaa738d426750efa1de43741ec90e4aa9b4a6ca9b83caaa931a543488778aa8f1b743bc86950995550e3058632a50f4a1c6cb553fa6364a6ca9bc0a504ad54c624b93c6aa5b0294116552984220422a8fc68b0d121de2a8ec5b70d91546e38d8330aa3304040819372aa2f06bc13b833706fd4db604d936caa23169c2fb550f8dae1b542cb55058ec21cbaa7ac1c50212) (ReplayFast.packedGroup 6 0x448a1f3cc23212a41ec1f3908a87d70fb41f590789847308c1f483f5248d308e91c83ef245d305e30683cc97e717d433d4be18bda17cc2cb4bd5a4d206725afcb5f20a241541e8905296bf2d7c8ef83d723b92d7e1f48c868eb70f9c3ad493992722f525a1c47509124232279c3bd09e52cce31186251a592b2ea388bb10c4a352a564c58f0b1217da527ce35246e451a520c3750c8a1de251dc5f5060e1c1a51cc6db05b12616a07816892374d5c33a41d19e720742474c4051df522de5af82e913a91d7645b8f230eba37041b8933107c63c2a3aec8b71e463a041b8837306ea39943ae8235166a2ccc4748b3128920a2c75548e991d23b9c1b9837516660dc459a8e0712363aac1458b3092371db41b8837306ea38cca6e8f131e520d841af84810e9a151c59d48e986ea0dc459a8b370eda0ccc19d831516863aaca6e874e916f3a041b88375116e305c732875d04622cdc59a8335166122de773886186e2061c0c7951318460d823b1d2af26351d7603082471cc91d6e1c988af07d20f94847471381b600b408546bd80e21e3a350d4e71e361a847a883dd1bb91ad62d693f68d43539c78d95071bba0fd47c246738ce218c232ec1bb228915ce05a92748aab158c2b281788a1712dca534507885e559220bc78104f21884a8280fe88270354240867f08ad103e28d943c87ab1b6426143918d7a1ad42cb436b86ea19343bc417da6ae19e20bcc5c7076100d60bc803502fa09ae250898282f309ac2ae855902f233620bec4210ade104a0bcd5770842104c70d826b006a1d8c2ae817d02f21d742ad836b0b22141c55b84210826142c13580350d3a1d8c2ae817d02f21d741c8845919aa33846488417144d0e4621084130a1609ac01a869d0ec615740be81790eba156c6518d151472105cac2436b8842104c70d850b04d600d43b1855d02fa05e43ae855b07221a2c34683d519462b24207853506d5103e68a8d0d0d3a15ca1eac26b1a310e46210855b0eba05e40be855d0ec600d413584130a0e0e442ba81810a1656442cb83d50a6a103c4c2450b8a6e15ba1eac4210ab61d740bc817d0aba1d8c01a826b0826141c2ba81870d3a1554360856f09ee142c1ea86090ef21b646868ca31a2a15ce20b8a388a17104c0db81b9030e09ac2ae85550ab62b2448986d908661de431f8acc8a0f15d40db81810d3a13742b785350d821c4c6868ca31a2a28e420b8ac889bb14dc08744138aae15741358cda8823164c364440fab222604285436b8a1206042b94359a7ce0dfa135c035084209ac1b583590d1a1a24207959710c2131a207c03506b21a341b58555084219cc2078a3a871b03bc6244359806a0e342d78413082209ac1ac855719ce129429e875b157e30fc20cc0ef145d0e36210836b08260e342aa8418871b0e441c7838d1235106643995a31a2e56442cb83c30fba06645658778882709acacb441184d6565c1b5826b06b2155c21084110a0e1164673441186d600d42aa84dd0332104c208951f08321b8465244dd87860dac01a8421116e13743b387690d160e3c01a8597130216d452044dd8aaa00d41b584dd084222dc1e1838f0cba2f842cb465d8aaa00d41b584dd084222dc4c044dd8d1a14240c5818f2b12547a23dd5910b2e0f0c285436bab1a09ae1b580b127b6143c2ac84210aea4f0c0c2847b0a6a533c135447b88424f0c1b593db0a1e0d642ac8ab919ca324c29b8ced08661a821b5d3db0ab210841b58535272225d21b5c35908424e444b8435986b210841b5847b0cba15642ad84dd0ade14dc52648e38d161a346fb447b88f619761ac86e908e21b1401a4415828a4f64235841488f7156c2ab836b0ab234bc210803506b21ba4238865d08f614fc56d874518a203d4037875b9c4a0fbc6cf447b8ab2155c2ad8d2f0e3223a423885550ea611ec2d783c30eb62b6c2978ef511c6523c647833f18a1238e2388bf28eb71c643a985af0276393c34694fb0b2e21cc0b68185030e323420e465d806a1d243a395872b023e0a23dd2d50d1a141a20ac72506590d6620a836b0ab6155c1ac8a4e88c73ddc23f8f2486b30dac20a88e30ab2155c2ad8d2f006a0d6456d8c5101e611ec69b8e4f29f6353c231447b8ab610542ab836b18a211ec1a68cb888f71ca42ad84150aae0dac01a88e318a203cc1ac8adb0ab234bc238847b0d921a2c346875b1bee190ca348d330c3e38940b38efe88f700d42ad8557084216d42d785a91a2634cc32e8f251c4a3bfca7d81671eee11ec7c1465d8cba195c74d475b8aaa1a2c346951f1bee353c0b38d5286b3156c2ab83591971118e2ad855711d2156469785550e32558cab0877918f61bec1718e0086b303c40a3855b0aae23a42ac8d2f08e21d8c2aa817d02f21d741ac8d370e32558c628806f05e6353c70086fb0ef10566179815886b31a743ad835906a630aa20ac36b082a108470d80350d3a1d8c0be81790eba156c2b78537192a2aec5158cf7082f0d4c3ad4415992e0dae20a85590aae33e4acd836a882b0dac0cc8555006a1054a8f842108322b2c20b838f08c6345a652c38f006a10846528d1695971d9c25e8aca883306640c9855508421de468e838d075e104420c95909a3b132c2808416882b0dac0c9876f082a1322652c98117c316d44c2c98517c129062aa898514821de427e8be1aaf2)))) (q (q (ReplayFast.packedGroup 6 0xfbc8db808f220a0fdc8dd91bd00be03dc2e4914d0482081c004801300fe079c133825680130fd4a7391bd00be023c88283e3236a0fbc8db820707ee46ec07b875d1d5e0154023804f001203142b687ab026e083497b91a914722c3a106c61509fa0f3209bd5570bfa10ec1e5405587ea539c8de805f011e44141f191b507de46dc029820707ee46ec07b85c90eba3abc0f381e905a613dc27e84ff041a3b6c02a82cb033a15b43d585ad25ee4d6a02ac38f0eba3abc02a80c3033a00bc9384055818a298c2b68a391359014e202955a8013539c1fa808f220a46f4103805529ce0fd4047910500a646cc1f191b507ee46ec1f791b7237a017c07b85c921660e3c3ae8eaf03ca0b4c27b84fd09fe13ac8dc8407078600242248779026e160e2f7950e85a73e5c9b883c880ab539c1fa808f220a014c027804707c646d41fb91bb07de46dc8de805f01ee17241c7875d00aa08341e483cd0b121854aab92b5147108361fa94e707c646d41fb91bb07de46dc8de805f011e441407b85c90eba3abc27e84eb080e558409b40098b921d74757856d0ef2067423c82d300124a7c1068fd889d713fc27e85c9253622d422082570ada493c3bc82d3033903de85981930096102404194b509ee46cc8dc80f7088214d429c84c5096e11e45688087130d03de02585c90142081c0f3408fa9ce0fd402f90b3004e0fbc8db83f723760f8c8da81bb011e01e4204808307964a6c27b858f22624bd48dc804d00e20e248d980410f361f9457f408f87ea539c0e580f7011e44c41f191b50c3201fc068d28d0455023e03883f507de539c8db83e3236a03dc20383fd011e46cc02085c1070a06ec02f90b3004e1d7475783f7237645346aa87e510561e6c1d680d125ea12d427b954908dd03de1fa83ef29ce46dc04791b301ee110c1f191b5253644c40388041070a06ec02f90b3004e46f43ae8eaf07ee46ec8a68af51aaa091c10987e50fc217f43cd87d725ea424c27b81ef18424f1497b91a881ef539c1fa83e3236a4a6c898807100820e140dd805f2166009c8de83ef236e1d7475783f7237619bc8a68d55048e1f943f0879b0fae4bd484984f703da07bc1e393c523524bdcaab408f8376539c1fa805f2166009c8de83ef236e1d7475783f723760f8c8da8e511da610142e383b1296a44c442f84b50072004c0288071079222d427584f709fe4bd48dc819d071215b43cd879710de1f943cc92a71aaa4434229405f87ea539c8de83ef236e0f8c8da80f7011e23a402f91b3080a52d400983c8810701e420483c880bf539c1fa808f220a0fdc1fa94e723760fbc8db875d1d5e0f8c8da805f11d230842c191b9096e3e5c89892c1010620b257fcd55229923a6a7383f507ee46ec02f853900dd023ea7383f5220a017c1f791b70eba3abc1fb91bb07c646d430d808f09d613dc27e91b90f5623a495392f7238246a433f8477176e4a6c21f844122624e8c34b914d03de091c57f4bb787fa10148d985c1008212dca4f83ac91d3017c6a2486f87ea0fbca7391b707c646d494d843f088244c432980b1047645341238d550fc21fc414381ed026d1eae3378407087d1c762c8858b0bed023e04794e707ea0f8c8da8f97226218141fb91bb00be152c0b3854907de46dc61081bb0eba3abc2c191b907121c743bc873b278a47041fe84050b4219fc8d985c1008221bc25b882707591c7602f861b0ece1d3c2d493ee811f0fdc1fa94e72376017c2a581670a92186c04787670df21d3a047c3f529ce0f8c8da83f723763abc3ae805f07de46dc61085490b0646e41c48f9722621814038823b0a96051c0dd838f0ef2185439d93c5079a470420280130b4219fc8d98d8326b21704224886d016252043d58fd90042023a2c1d5491d9503de1fa94e7237a017c07b43ab89fa4f1207bc2070b920fd41f794e7236e1d7475783f723760f8c8da85ad26b617e433780f70c2a1864ab081e9266e012c12b40f78cde17241c7950f0b2e360c3bc871d10be10dc2a4405f87ea0fbca7391b707ee46ec1f191b508e2129424d91c12372168433f805f1fb223a48d984b7229a03dc1d5910481ef17041c483e307ea539c8da80f707fa4a6c5db9130875700b4023820d00d503de1f183f529ce46d42e08041075a20b441487e70f323554228913109d63e5a02fc3f529ce0fdc8dd849b237212948e0867f08e20fbc8db83e3236a017c8d98e51080a171c89894b52ab60ec40099105096a0f242758451109e020e8a687e71aa9017e1fb83f529ce46ec24d85ad237212dc01e92f103da0844103914d2352441405a812b00be4b0202cced3080a49ec005800d29c20ed2004c12701aa0e24013803d096e37742c1857f075620b43df87a9001203dc04180589bbb049c06a8027007a12dc22a8ddd109d380620283b49bef00f425b958f08a537763df87a901ee021c02c4dc18d1a13dc236444d83aa0962207c44d0ec2103a290c2e904da222a0bac52102e9360e337959e882316242084d598506252a6aac247043d354e2df943a9a9f0dc47164d1f89ee39ea68ec563280534662c5862a9a2f0a0c21691a69a2b16bc3174d13811a38da686c5af039132963c081310a4238da64bc09527c521361ed884c99231d7c18b4c8faab638d2643c59f1ad531ee3c4941089eb089c03b84f498a31b6c3834c23a236) (ReplayFast.packedGroup 6 0x2e8a6b4c0511ad14e4e3c493b2a70b021c0bd53758efa1a8c17a872f27ce54ca9b9c279234d4d662938506a6af4c740b5407f80fe186411552f18c7209e431191a69fb30d3c9d0425d885e097249ac7810c4a0d4449a4ee78e921a349029340991b1164a2c853b29491b7610892f081f7130c71a86dd05390006000800501f5115e06a84568bbf069c2ef482f8ede1c0a379c49b2685179e29a8571030651622f2c5271fb115de2f385770bc9197e01194cc8b97197c37985e6875b172c64640418b82010412383ad105e424a008c0111dcd266600889989fcf00447f353558022511a2c1c0110b0515ce008857297c300445f0439180220e4223dc01108f54d1600895909237004448d4985802226120bec01102f94cde0089392a64b0044a8c531d8022503a97cc01125f14c46008931ca5f70044a7952f58022543a975c01127b94b9e0089562a5ab0044aaf4bef80222fba469c01111a504d6008813490e700444394d8f8022363a95ac01129294a96008948aa53f00449ba524b8022492a946c01125f549d600892ea82e700440b9527180224b9a934c01124e118d600886348d970044365401d802200722cbc0110b2d0b06408880d0ffe2014160525782124f0433a42d3a5360b4c9129536a49f004495386170721491e0878362a3f31da433c510d831e443222dc58b08b5329617f91f88eb70d4c652421d88421d6a0fac1f50439302638c8c08863b0c743c146d18daa1b428dec13d237948ce0d794c69483157c5204e178daa51f201ac0351c2d3c4601a8f109b1300d46c44f67806a3d9a7b1c0351ec53ace01a8eb29ba300d46e84f6b806a3daa7a4c0351e913d8601a8f609edb00d47b64f2f806a3cba918c01126e535e62e58d7888b7164422d4159835605623c1c6130f051b462c8940c8bff06943684133826617fa913d51b06bd345e0d78d16a4331f0c4078378a42710bc88f520d8e321d42901c42f23c314a49d04c918efa188439742c199220b02860d0c108ea11e485c50c1a182122c8f051f984fe176c8d94737836e150c0b547358e6e1d5c39a51dd9ca63e228dec291066146ce0d984291b4718e48d947d98146368a11ac2350fb12cae336951e87472cac1d151b9805646e28ddc02b01aa46e6a9e8394839f33946458ced19c6073c635465d8b8219728dbd03f22f20fd48c651b594320de28d9c78b2a6946a62d3862aa317148c3ce508b8ed21d42842d1ef20ad21368ce884d231541ee3b387509a2704c428f834f1a2540a68149085244e0f8c83d4997932e484c90583d92431108e211908a89df03bc277514d8326107a580c6430ce9229e0aa8674914b151c258473386aa480a0bfc2f70606310a0bac0a1089902ce098870d0ab205d439988a7114a05fc44280b30cc920265808808a1b343ac86d84792461345e31c8d1688e711cc86c4c7b98f6222271bce37091211d48fc51458146107a898c63b23d541ce5a1907308ee41ea897c0871001448e38687810e61446e36d8704a21b06443bc40bf822a10d405f5105840e07a251dc6db147542ce95d8394a12b1d9c38241d38b82074a846c7670e9d422e2898afa8b1b0f6c82340118b1a00420b6c18b030605b282ac0ad2515201e40392cea06b026496580e5021d3f9e2c385910bd2246a7ecc42f0c3e47aa13ec92b04fa2dba280c7790a023c8a7c2c4b31a893d4639f87789e7344646214ca7994e154a794c40526353c8eaa4846c9e37069c28b93449e27185c115472789f21c9a785c74114853bfe32192329df7026416e4ef58c12182c3bc4ee7a64a165c30782569da74d1c4d980f513f53b2e39c873f09653aae304860f27553a062c494fe9cf7046c3cb49998d661ae42cb4937a8ca26647f389369ccb3994865848921a53996245848d2419394e982929a9a7734ec6a384d514c92fae92b8bea9c6f478423b91e89c5b122c24490f49c0f08ac1138ddd8c2e0cb26e0d32b0e11360e10794a29aab04640e44c858aa6153c5fec4f7095d2476307891c976f028c04e83ca96c3055433c4aff8d1a2602110c76f0cf1001e18a80070441261e18a8b34923b552c114807704b123a63a28e2e91531d144d7486f8db21c1a415d3870e9d1fc68cb848922f51f9605082588fc300bc03447ab8146190c21d87dc8f2f1b6426345df8c4610bc29491ea8ae70e44a6444fda70a000a275c333205e40d4642438f95de24ac02b89cc86831b949aa4287a34a412411d912e850b1c8c19841cf86820a2ca2688a90da503de2df94ec81a300ec047c1f51ca500e648e892a8013539c1fa83e3236a00e403f9131001203dc7ec808f220a00ec06841378932370207bd4e707ea0f8c8da803900fe44c411d800916c24abc0f680b1229a196410291051aaa091c3f087f1050d034607b914c8073539c1fa808f220a00241f791b707c646d48a680391fb200ec02a80f7236639448984039a9ce0fd48a6808f220a0f8c8da800907de46dc01c820f235204dc898861925361024068413783e6196412085bf0b36355412387e10fae1e543f881cf0bbe0bac14240398012023c017806b29ce0fd48a6910507c646d401c804301ee44c430c80d1253503de0f98d55048e1f843eb8bfc811f00241f183f529ce46d41f791b700a646cc8a680551fb2017e102802f2a89015601085728013539c1fa83e3236a)) (q (ReplayFast.packedGroup 6 0xaf40a444b98432065c25d8def097248fc6cd44b98296009c0398f7d01aa0e240cb943f0972080c72b8ea5037608f4a7e44b98fc60f7479641d188aa065ca3880190d423bcc7028f03071203546df81d104221c443f187450aa9074625c8dbf079e3bc4039819728e2381422a8f031b0635ec01180b3011e0ae43fc87fd0d1e1dd40cd85630312006c04b854d287e07e40dd81d10f3609143ed9455057a1b4c14e801728c219d473f80c5128112e622a8f030b6e1a3c0cb80190d421dd43b5819b0abe158c0c8832f013213b414d800f04b6071c10883071cfe4c1c3a284578cea07ea22ac2a903ee0ad46df85610ac6065ca3884552a4a0aa40fb82b51de6035433f8389003616742a6802708ae398c0de807109721f443cd943f1af6083c3f195230aab3bac1fa8f00897315842b286050c0e3d647804457855207dc15a845729ce3baa22bc2a903ee0ad41e783dd1de111560598ea9056a37fa154d529032d06fe05a8922832f023c2b08565032e36e40df8edf2a063b3ca7383dd1d8906fe04783f529be3b120cbc5890b6616e404785610aca0f1c8f841499e420a72059c08f01660aac15481970292530c70141979c561af46a14149829207da059c289011e0064350876b032223dc15680b31d7e0cb47818e691b063bcc6bd80230292006c04b854d03f200eca1e847900ba1e843d492791046515444e828b1dd6128450841498dfe084418840b391ee0ab4144808f00321a840cb877101660b647728e690b6e3b440a4801b08f206fc71c8207296644120dfc08f00321a847348ed10aaa12dc76441498bae157c2b187710e0e26b2059d23f11ee54a449d85b7038a06240cd80c511ee03b404b80190d421d24734801b0a9a034c0df855f03da259c7058a590af636046a68d8b1abe266c2cf8687072a206c40e88470f2a115422b85e30b96178425c84d709a6198432c8655237629844818149016515ee2b08565007621fc2bd859f0b363714793865f2a061e843c78f0e90ff00ec2a6855f0ac635946e280b5024e197c48188ff0f52134c43f85e29acb15346da8e4494b3006c6b88e850076167c72287a38f46197a4b3c0191b261a8249dd52900360ab46cd893b0406395c7528def12ce539c7964967816a449c1ee84ba92770ab414487e327823cb46f783f51bd123de0478f4b1c062256a9481f6908b002c42246bd8d5e3b92047c0190d42296473488950b5a2c9c47b8d711d260e2449d8e770d1e259c6fd82af0046035473f8db11c7a0b7c0cb877105b638c414d81bb0076023c18d87a10d7a396a4b3c033094a509249dc8f714b2006435082a5054637ec0a78e7e91ef062416f8895164e066c0cb8771127603146f982d91d7235946d08967025602d417088f69d73065c16f877105b2225459382a51b6635d405a812511ee0b8447c4df3912a16b46f98e3d840e07126f9ca590d1e062444a8b27033603140cb82df0b5a1dd43b882db04b2280414e800f038e17d443249679aca06240cd855f0ac6368406280b512ce258c26a88f89277062452c8895164e0064350819b0abe158c01984a5284a24ec15183771aea03146d980b512c2259c2668962927700cca0380190d421294a12819b0eea096416f8771032e0b6c0a7938b164e38f475482bf1af606240cd80c51b7e24ec05a85f512ad29660cb82df0ee229640e582db0e0a280252cc8950b5a04249fb82071cae0acc6f948958036350c0fb82b328e6025c01f8a59032e1dc4a738f2d1e12208c3d48eb926d222549714eb985be512475c8d9aa8e70b7c3b8819703960b6c3838a00a6f70ab49bd4eb98402008c02e89951d7151267728e2b024a366a705ce0b005600946b24e0b9c16008c6c051058b92441225bc4b72892536c71f4c6385c6318a4dec9bd05ee0bc450a49bd937a0bcc5884105805a0412a1dc5c90bf13416682943b146951c63578d42a8cb0c1c14e44fd805613f2a24c4b72581511e30787470c590a561568294a87b049c6bd478f80e61e3aa1dc4d519ed0e8e2af856307462ca27cdc26d234d3d66a818ef09e974fdc2d68d429d7300ec2ec4de99d720ab47cd4dd383664dca6e7c5930b1618ba00cc0191b9e37a42af8565087e0f841e98dd2803315842b2950700320f1a6e7cde90abe159421f8f4b07da373a6f4c7751bd219d46f487750cf250f42b285611eb20f1c2af944728763c3aa23d43d0aca15847ac83c707e6373aa1fc03b007a17626f4d43d0aca15847ac83c71bd2373c33883ed1e9550f62b285611eb20f1c1e983e1287a374c3388de8a87b0f641f083d30eea19d46e2855f0aca50ec6e94f599eb2163c2c9929f287a1584293851319fd50f67ac858f0b264a7c2af856119f21474682543baa761102a08cf1726f23aba7acc0191bd350446f483e11eb150461fb83df1b9d00662c485610aca0f2400c94111e4e0fdc6e2541187e20fcc6f4540f8a4e1e723fac5130a0d1f7e21294728e5b1e04299808702b11b76293911e8d5f16b436e40078d02168439686050d5e22343ef87f5000d50362dc93f688ab035423f845481f703ec08d84c48e2316a437f8710a503207c40e88770f2a4a02a01c3f723014fbe29393a0a7cf1b6438253e3a4f21e5474b82bd29a94f7630f888aa25f14a489753db88b213129d9cfdb0cf12e5e2d486c893a32e5c4e889d309a2) (q (ReplayFast.packedGroup 6 0x30466088231047a40b26a1cc71120a09e413d895105c6251a482cd4304f224126a1c8f904f62882637c1cb00c2157c16786a10b2d31b6827824123b130ee6d382411be930ae0e8812520213046827823322652c961038108923f16cc592427184e2247a5f1c2af18492f563c68158979f233c12a4bcb8ece1c0a54cc0a11d562a6201fc48b024e39148dc8823000a00fa5ddc76f02320554304946913321c0a470c8e104b125762b384e084e7098413d872a84e309c4139895c96db16bca724b3f8b5e25043194b11992609dc4b849418c521c4439c8940923f2c4413b891e90ff3ccc376887f10392a6654c825896574bd422b4b298dda12249408f32964b3aac3174b238592223a58bc2bd096a1b9a52cc5cb0b2d098601d85bf03fe00942cf92010bc209847e14a4d807616fc706490b8cd6242a51dcbcb13be0c045f3493f927e09dca094a2b8b4e55f42fb49f5979e32724cdc5f5262628ec4b3c4b903d5250625c859692771c1c38485af25e9248e2d78632921717ac2d3854d0b2d242606e801c9203240448488f501ea23c2484c0f101e62432480c8fd129603bc48a48ff836a04e40b548f781c2048a472cc2b13ea0ba460848a3a4fa138244dc85509c1225636c9400911f157c14e4429988230dc2148c3e8d5b050409e801c86332d2c6128c3d1776307418c8c3e83fb1bbc35681fd111e21fe3ca857690bb1304a1547fd8b4e38ba3fcc49d13050f5e81e917b07ae45e22d8c5b10cf637c406445b18b62510a3f4ce4906551f5ea788bc68fa306d42aa479b89a6137c5264793844605049f682568f1f0c6c96544fb897a13e427d83a3003236121dcc4050771013e027804b03391dfe2ce8d7c81d303a434c8f1c8ef3126ca934023807a080401147758b3a49da011c125004601723b8c49510ba1fa4721419b86ea0dcc0cd80608ed701ec0ce4731962e1c4e3118b6c8d170f2c1e486150a111a2636087130d121a2c33783a28e27412c36044a189424d8a00cc0191ad10eb600c83ac8e23006459546d38032493a35ec0192aa91a8600c8ef48a030064280469380323c8a343c0191ea1198600c8bd489eb006427a436b80320daa32ac0190e2511a600c84688c0f0064aa345ff80322c922ecc019167d173600c95488b970064a8f457b80325582086c0190219159600c8d508ac70064713456180323be22afc0190d25155600c93a681c70064071454d80324ff2266c01925fd12ee00c889a897300642e6448180324bda22bc0192519115600c92a68857006495643cf80324b321dfc0192539036e00c80da874700643bc419d803206721c3c1a5067256849b2430f834a0d2c90c85fe85530064aa4911c84b7287c2668a1a83ef00646b483b483a3408c1028fa6833731bc0e68be2832f134c47281cd18d906460988f1a81672c8c26684db1455006600c80b313dd053e64a84d5142902ce00c855f0ac652dc61d40978b4a4dea02ac5a526a100fe3d4865e80371644363401988ae065ca948197012e00643b8801b0e0200fc2ec820308560c3c1628054812f065c04b80b3247e35c2059c5610ac602cc04b8e772a4a065ca38889500323a94246812729ce12bc5144097812e539c0a741898cb208d20a7c19728e207c401d8895003202cc2af85630ee2053c154801b0e0222c432f84af0f52112c411889d2821025ea73814f0396066c3ba825929ce065ca3880190166158c3b88561012e357c6f78db3041e2c9ca92801b0e0212bc37681f31651025e0cb809703120f3c91f8d8707ba36020c4c19728e2006405985630ee2158472f8d6d2a4a083c59384af00361c040f983a2812f065ca388895003202cc1198247167612bc22593792822025c1fa820f278237a20a7c19728e2006405985630ac2053c75e9525269d053e0cb88950166120424a941081ab07cc25d40978ac615846ba95251b1501560cb8895003202cc6ba8de91b66015473b408f9ed2074a00cc197032200643508749011e1c4400d854d012e1a3c4b381d1029e39a46c187ad2a3a382c374847101aa36046b8859f03e60efa06ac189033603140dd801b03f229642bd887f01aa167c78b408f8d3a02cc047819106660ae43fd88a303a200643508749032e066c2af81890ac236cc6c18d751cee031409380b512122404481870d0efe1cc20e8c19100321a843a4814f032e02cc0fb87111bfd06f610594ba832302cc00c86a108aa064473493791d79064622a81970166006435081911d7a3ad46c18d750552006c04b81bd1b263aba0dec1f90a9a065ca3880b31bfe008c2cf847f113a36d473b4191832e54a43b5819103a20cbc22a838729ce07dc01384570036065ca38825b1efa39cc6cd8f2d269e0e2406a81bd00e250fc9cb889c88af48fc0cb438788aa065c1c38d831bdd0e1e3b5819103a20cbc22a94e71bde096e0fb819700321a843ba819b0abe158c34785b7012e0264276829b001e096c0e381ed060e4c1c3a2845714b107460e88455032e51c40c4819102d20aa400d81f70a9a12e46c185b7012e07140f683871b62357c6ec802312ce37142cf847f097736d444e43878336065c0c48d83018a07b41e783871b0e006435083dd1b2636021c3c097003615340fb83cf287e12ec1c38e8c897707dc0a5823d016a242a1c3c073070e009c0dd868f1d2603543c987d728aa) (ReplayFast.packedGroup 6 0x16cc307864506ea1d041d192f50dc61d1c3a5951329ce0c3410b81d9049a00442e68d1d0962133a130c32306c1093e0e09381047b16cc9be40eb86ea088c191801d074603ac22e84610dcd07060e08c3b17c6319457e81d104c250dc10b81d9047a093c12b8769023220bc46f8c110d1e392a127c24f120a350c119424fa9ce074401994c3264a059c918898d1a86037c5dd925b173d08f64a78937047a093ca6182331209319661d8ee084c307041018f891ee9075e0eb824104c130ee01782051aaa09525f1c1c115fa07441af83670e362f8ca1b821703b230449d58257129e06341988c2b0e12093a615d30d029130460aa8649133220ba5f1c1d106ce07041018255023230ea391c7230b2d0a5e14b83310e4a119a13dd331113d0986615827b1f72098486e41d783ae30aa595c12b02523ee24b6d31902523e7213dd019048243c2127c93712da08f617282f504f5075e7ce901304c240620e0cf75014208f49378c11014208f457e837503a20d7c11281d700660704632821703b207541278597165627a42e58be298cb028410182591877055470b88de98574024120909883af07441af82231822028411e94e715fa07242db81190fca080c0ea81d7003a30ac38489e917c530ae03780df0e1212a44f4853b1f2e47c2608c0a1182208f60178205047a0722608c0a103a249bc1b34be981c64cfa5f1c96d14662f3e5e7824129052f3e98c8fa496472fa487249fda026406c1ed9014892732c452482e918ed12464fe8491092647a24fed1e3092a47f2247c48f218508ce59189fd024e08cc7d24bbba0a208cc89a4b9fa26e08cc82b4b23a01e08cc84e4afd83a2544c2d983750392003c4a88afd177650dc12b818d030a265495c816a95fb25442d98203179d2a661d683b4932b0d7c1b3888f2a3525462d993668dc71b8c36f85969217193432483911fb5185630a83a291c3266438048cd8df60e8a42ec91d04a91f6e30785968e57005c0914321a0b21bb482e427b92a209ec6324279a57212ca139c32100f6552a0a7c14f1931098e9a38ed3145107f63a083a283a307440fe8afc847f2e7c33a41fd83a204240fe423d823209620fec23d03fa4e0211ec1d116c508c62d9863283fb4f040e8c1fd03a2233403f94e7187607f411885ad042231b49fb8b27047e08f46b4901b055e27ba118c1d103fa233403f94e70462083c131423183a207f4466807f29ce08c41018263987607f40e88e0517c908c60fe94e71af907f60fe85b3039200bc0e88be50ce2032449f41fd83a216cc0e4800d28c200bca7381ed03fa37bc6b88de904c235d41188653127e02c4064843b1b7237ca118c1d117c907f60e885b303920034a30802f2a26539c118823d1f42402c591820318220abc09289ee83a307b4122826303a207f42d68b27040e08440e493f71b024c146bd8c6d0016007ca5a803b10ba424c3ed87a7132a016c6a6901083fb07449c081fd005e081470141fd83a207f4636821703aa37ec13c8c7083fb080c10793051eea028457a41d18b660724006890b0b660724006802f04e6085c0ec872b11c2194c0ea81cb003e544c13194e703da07449b88c111bde37a46b8955b0b3e37646d992990dd202d4615933a83a316cc0e4800d005e09cc10b81d90e562384322865303aa072ca89826306ea539c0f6860f2a96165c38f81d10746347497a93bb1b66474c8eb8fdf23a202d46dc41d18cfa191432983752022413c0e887110b9a07f4159906c83a303e40e889568d074d9c9b842738b6607240078375040609cc1018a991ee9098e11f823d04c61a0c63683771bfe16b49fb8be3203537fe34182631bfe38166a88b069bff098c6ff8217005e380e0e481190fca3dd26ffc2630d0631b41bb81d51bf7309462fcc5f05c62852341c5b303920034341890b840e1cac96892a10c1e552c0c6890a91c319149d580a1220e552c2a680108d071cac32282630b660724017821703aa0764007800d2a2608f41ba94e7160e189c9c4894125f649c494f888f0ea234749dd88e10d0636cc608468386ea1734126954b0a9a1a0c4f4928b201e41746118441056a150461c48e1a756441c9a0954a8e57247c7ba4263a9ce0844101820f04c6080c1ba85b30392003c39582738c8a4b44950860f123a063431982730ac11caea73823f047a0844101820f1eea091405880a126d6238483c9091204e1cac7d84db18d2e219242ed20f04824182028c05110b928ee36592a50101097e51d825f1b6137ceaad8dd89bdf417c119913a9bd341a4119913e9bb34184119913c9b8b1ddc33a4dbf9926097c5ee48d391a60cba6dcc0250b3e4a626dac6330e2a165a6d9c95704ee36c66c88a149b434bd43814911811a022448841fda09e41a4836905f20ce11f40fe4d9b8d421a1c3194d93a20e1baa6bec2631b0235ec6be8241243609849054d8ba7aa07226c3c25926aa064c03b93cb045936067f782411f4d35f6834826120bd2c8e118823d203e40cc7d08261206109ce591934084c708fc11e8fb12122409c83c826184e6098c1304d7ba04609048894d75a1ee08cc8114bbb8c9a2eea6b8cfc904663e9a6b6c82f0d2d35a611f823d203604947d84d658db61c0a6afc58703d1354633a811902aa117c359882e9a9b090405a8fee83a3074405d906498db31b411f823d20b5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x77ca3092fb02b505862fa869727023f9c6b6863f0b6e26640b04b15824217d46084b118e8e189c5074a838d422cfa507c6291329048e36c812292db2264383490593323f6a40bca8f0a5230fa0adca4327461f4a090c8171ad2056c06485b3242a19c421e951329ce35f431986a10c16441c09081c9001e35c240bd41d02b50d1e1a38d908f57072c03081eb1e16259a1e8c3d707d20f4481f434785d20c04639431b8b3e166c8c042d5809a4b820adc2d502420c6c1a3820311320324a73843d087610846b48a63061a056c16e478fa54a49ba0adc04d22560ccc4d68d4517824b7c0ad878f0b6e246a3c7c04d050e12cc376850f193a4e84681415b82b654aa1a3c2d502420c6c064843d087608fc10b955b17910b5618d80c9087a0484a94820705a90c6e090923f164e081433d843d05ab08fc50789e8856f16ec2df85bd076a43fa143c04d050d08fe02681d1a24a459411d90388243048402681d1019210ec2d994e7253651dc9fa41d1a83a0486090864526d6081c33a4121847e19ec21e889903a201fc3d5830d135a2f0409092ab2ab61e3c16e4277946a28544d4875b145908fe0e882151ad208fc90b80c9074610f4139c9ad0dca0c32138d037001245420e8c1d1113219ec21e8dc500fe1eac1388a63042e556c5284271a9ce01fc0268f5504e247c48d190a5025228ca138c0c30182019402683bf02ce4fd20e8c07f164e081c6af94e714c60c6c16a81c193d247c208cc12902563eca026c1c1009a471a075c6e305b101360269513038209c440b811901d6081c96840eb83a20464026881704ee19ac1ba85a70bd6183c2cb855f04e617d4a948207006e3d3442e92a11b0e064c05480ea84ef070413881190bd617d440b8375009a19ac2d381d12a52081c42e92a125a2089418d81930b2e0b542e585cd13d2308c40b8375009a046433581c11af62c42120c07b056d013608c810902320844026420b962a3162026c119164e16b49fb804d03820904482404d82322c9c1a38375023217d40aa804d03a209dc10592d125420294a2983a30be225b4371822506be4ea41b0496d823209dc2fa830c809b0d1c08c85eb0bea09dc10592a1260a26b40268c0084ef04642f8827727ee090213bc1c1142a09dc47d434782322c9c08c95290be24fdc1a3824184822f3a49fc4bd0745205e49f81c1902e07045b14817902e04642f781c1299619bc92b481782aa070492b4723964e0322120c96d04822caa38fc71f150628a238fc817133e03d44ed433186621c7c3914d7d8e8e1d2c7c24d7b8b9617342574d758c1e511c97a870497cb1a8431741c1838204645f280a1164e081c9828af49a87081c3f24be583822f9263bc7e518c71dbc3824b9f8afa115a4a7c5c72ab1097e1e7894e84671dcc0ca84c8838304640e0820726d5070612f80c9087a10ec08c8671084235a453181190be217d4a738c63023254a4119807f038247c2119c1d1023254a40aa8333038247c45cf89ad0a1e181c2629569046628bc88f8a1498c71a7ca5a425f964e04620e0cbc104bd046608c81c125c5265697a8700838307046a18995114e0464608c065041e37025f1c3d120fd2eee3a385af0c5b1a8431645d18ba21c0c36d81ea973f2eec5cf83f107e6416a11fc617047d2c5652e80ef15c1283e8a389ac8e4b1c9458a4995a83a04623ecce230b6e1c223e4c6d703d51c462d787110d911e0e2df85bd22111cae09e819d01c20cc2132c5cb28ad058622f863f0ed207140e4821700160034132822b18ed056e0b0815a8647004c395431981de1f2211fc3230451075e2e6933e8383070449f4119838224fc6a18be3047e441c6a18be31b8a26545318565038207443c181d71aa2085c1b08c110ed2046422f92590661075e883899503a2350c5f1867b036a1f64a73926f0382318c6a6843d0406075c6ba835d0a8e14fc18c8dbf01e6283c5178a2713be108c5164d759a861e0c88381d106c230443b7811902aa117c98687009823350c5f186748f07350c5f1899514c606d40e081d10f0619d25f1cd43132a07040e89107242a35a4937809d28c216cc6088be3038a07243198d9b001e182c6b8ccb906620d8265cccb9111d35a60c38199018926566a181d1132a19d408c815506ce385c22f49959a86441c0e881c1242a544c2d98d4f03920034007946106ce0d7c4ca86270dc615826afc227045235560068c658b1207220add3f702b631923e9c2170b661f4a541cbbd01de2a0a6a6c1b502d5350e0e08be499730b3c1648216863f1d9c18f82dc98c702740198167254a037c345c68b113d1656019859488c31d0c1d141c188c2070463193a304e132c631386290e8232ae37183a298ef0d8414987e898db0dd412a82570096093a632c58703ed118663184612701318e0e08b629877070c0e2800b1abd11860e0823d12a218a40e2424f897207a207dd2c501f507060e0938108c20704127937703a20d841af8c118e962f8e0c2818d1e791186230938103812bf66178c63143d11860e0824f25a207540ec9377031a4e8c2d9951329ce072457e800f06620a749628c2b0b26116c2304afd8c16253e38f85968dcf34743708596849f093c0e0802f039216cc9c04461a1da2c4222ec5930459096e12d8cab195e1354514425b84b6136c2688cb8849f07040e8824f2702) (ReplayFast.packedGroup 6 0x8d601d85bf046924167de91da91ff45748ab88e187d240e243ec3b523c521b6a0c815690bf066c58f47d58bea1dfe7f386750c7e241230ec61d1f560f6c7d8461d87ea0f747fe41cd97ce073463945e1951e30941a98c44839f073c61c457381c61a4a25dc5e11f8e2f8a21ec5270a4632d200fc01f0c390f3e314929f24e23472023c5f5008e0f3c2b98820879f371425d40478cf20f3c33d401fa9261dfc00f843d008d12ee44c8fe71ada12ec4cc457383960184314862712823682023c01f0ae6011a1e7c64125f5011e30e877f003e10f40238645079e19d4755893a8fa7117c1d140478c3a1dfc00f8047087b17d45774047879e011c4b640c3818603040ce404790be10f43ea81cb00c20f3c521804703b61b6c54185d0808f07ac02387d290bf0f3c42f867a8fab1f541e7843d042e507471185b71ad910f643683cf0efe007c57689b915f221f421e8b4115e521f633c826715ce0bcc8ae486d8efe007c210886d17e62bba436c421079e1f5442fc2210cf21c0c31f89229043507410b47d58bea1f520e9c1cb00c2074a373c6e7074515ce36093d10d76532221dd2dd174d0f3e1e787d50bea187219dc33b13950f3e30e801f10be208421d80c9087a0f3c33786c0879f032421e801f06be21b444c8fe7079e15ca436c66d0c4e1654507485f9042217c00f877f15de187421e801f10da3f9c34b863f0ae5197632e944516fd21b621e801f0b6618cc6b486a10da31b649e8443b9042217c21d843d036a007c30e86c127a2532436886d9298616dc22f891b1ad2441c6cd816a90bf208406445738d8215cc9e84821841e1f5600f877f15dd1f4697a89950e720e8a3d3c07d07911dfe3bf861c8f430d9c3e883608eff007ca4993d103da53d2173c2fd05ce271a360cb8329f22e2233ec5cb297d19be70b86bb17fe1d9c36b929f0e9d0cee4ec833b139119761a6834b14f9187600f949323fd0c0e913836685ff0bfc5be82fd13ad0bfe17f83031395181e57689b905d22ba225cc0610971022e47f8360803f007c04593c08bc348a47e390748103062c04092688bbb16bc360413d865e04f4447832a8b830dcc934801d033a039416e45958b5e37ac2ca45b1844205f42d787028b2b077c46643d387da0f4c1f2906e85f3181caac859682ff05fc2ca82f105f2288a2cac5951885166637085d48b2b0c0c17f89ec876b49ac8f983e920ad04861b8819c803f007c090867a870b036c07184ae85ab07e452642298c2e08a215bc03d0076444208ec3730b2e1b8c2af811c82c30e1432e41218e46007e0b08121003e1b6c0458287838a16dc38041618242022c2f781c4803f0484374843b0116013432980b10fc605842ca81c50386161c2cc85b70016007c01981e9076a4daca0f828705aa44ac6b382b70bba21f43d3882100b607e487e877f212d15de2bb8df48b2b048404594a30b1b3f6c33a457787c6497a275c72527890e0e8ec904f07ea474218ecc8f0681090e892916504724552090c12114c610ec0b08899011610f40e281c30b0e002c1da8a5083ef40e48b2824322a905860458108828313ac0268cf5205d0486971808b81160324109941d0cf5022e09081610116050433681f702420584045941d028317d49d784eb0cea4e043bd835b001a005c0a0832d265607246b6858b28c906ee2a384b2811706ec336808b024205840fbd10703ee544c58386eb266631f20fbd1070b66058409095130392364c0068c7d28c21534050936b03b200420e9c1dd027106ee21d816129ce074c275929b0375074e02681d2837701340dd904707b640fa0ddc04d04860f748c6408ba83a08149b58b2700c6539c21e843b02c2194c0f6804d09d601fc0dd82b70116074e81e82432301022e026831b0bc221f44108d4508e20e548db808b0b1906ee0269045048646820b0c16103762fcca0e80c88377048402681610bea45c4058865303da10eca7391690b3e06ec8b5955b21f6074c7e680251499074e21d92b71c4506ee0269171016207b46dc8c111f9905860dd80c902c206ec5938eff0cf10586090804d037645ac0648121009a06ec32981ed041e081459390fb0b6245c48b481610b3e0af46cb87d503a506ee09080b10ca607b4026843b087a539c8b481bb22e2167c0fb91730cda0e0c8b5955b21f616fc18e85b329ce013473e80630d9e2a642e78a430e32366ca8193f48707167c05881ed1b72365c7e68879040a1e4487d92c1096a26b218ecfcd004a00ec70641f7a9ce07dc8b441bb8242539c21d80b103da17c42f58207042619c433792d3037507de1fa903a837701348b491730b463f3401290fb007606ec1c18e7d22d607dc2e0885f00b60e8c3d0861d0f2249e443692c103a619f458b41f7a2e645a41ed916c82c327a48aa415b86920d541ab8ab48273189c31492711955048658a80c9162a04842fa815b060e080c9b581392a2616cc3368d4f03be0724006800f162251844478e4a8273048458a815b04060c1ca73843b0bea1ba432981ed1b8a4ebc34b8fe702c20d841b38139036a07dc0268367036a0d8409c80b114c649bc18e82d522561fa46b3831b0aee30ac962859510fa466c3d38d6b2ace40f20b0c63f1fce2264470415b8bea085c0e5806102c216cc33681df074615ec97a8eab02b5077e3a0954282b717d410b87ab0026)) (q (ReplayFast.packedGroup 6 0x241638d835e92074ccca7887a6915f162c0e447a385560ad4857463d988630bc18089f88bdf0bd452f44d38346240a1a3c34709a6085c45744d38bea22ba1a3c9ad228e134c1a3894489a7134c10b892289a7134c33885a7003e47fc026915d27ee046447d8431145d134e08e82170bea47fc08e82170bea26b48a38d4508e2387c0f689e9009a4fdc8ab8fcb22ca43e484f85a314960e5401d87a2868b295453084d314cd0cde19b8a25068a28321a3c34714060bac519438f8d6e1afc2cb42e7a3ce478c1fb905083c7173423340b3816626da08ec281023a078a140c281179e0476140863d003e241408e8c51200e4c4c49d860f18da24641c782e71f950476482801f115e0a0431e85a70bd23f943388575071e06140c385ef04ae24647e582e70cd20472482c8af120a007c140863d05fe0e3c7e58267123219e421b953f1f4a3f8c1ee87e31fc12416457801f050218f42d3867126b615d417f838f030a37a47e542818fc60a0460c81e38c7a078c3848aef171627345b7827f298604620f1c63d15de18f445782ff180632ac48281e325ca2c8c2108439170136064e684d117090a063f1863d05ee22bc60c82811b0210e421085d70c7a2e0657789cd16de2e2c5c081ab04fe368a140c63d05013606457863d27220a06140838f135e3f2a60cc01f0c7a0e3c17b8fe11fd20fd47d2466181061e9c1e480130cc115369a6854d2661046608c8c189a9302340448914998b0f648c64ca98c4233b25f4c4bf17d13226042903a9427556c5094c7b81c20a720fbc04d03ed30ce04a93e480a3014420f45538e92154a369c01f088117be30785ef0bd2160c38286d30df1300e1c782811f952f5e6198c0322b92e5e2b18596949f1b8c16d4a13a28e0ec46d585cf05b50cde1a883371425292e012802b1f69288e40f889b8dda226a358ca4b1a911aae35885790d5526f60d5838091e7137c47949b98c464592331cc7b0cc51be637c84570b962e5a457c63d23fe18f49e886d928421c1231ec63d284201344578a3302122f22457c04d0c7a05fc0e18033183118f6a10863c83c7293c0f1923703ca047caac463d82121c2225dc0a11d610fb6070829e85ef360417b89b8876b0fb41da91de88e743ac86c848708e50faea4d863d18890876457821d07d648d41f7907487a70f4c25d8a2313792bee6548bd7198a2bec6444a2387e641f250dca1b09a6288a584c18b1611057e0b2815f033909a600f8db304d114269a28508800f45bc8cb914f2252001c8ca4df59792310a6f9c587270517fe14f94270bfd27268509175055a452a070c0e1139137be00f86309bd742848b491750ee2452a6f4c2812542246206dc0db0215242e48587e49bb301345c14dc586220c246e0c6db0e0136fe02686c09b67099c3f24d978ee61c0a647d1ef210a323c1ec90529b272d4c8df89c49b2301348ff4b2395de2e342ed8b8a93fb27f459183e307ea43526c3c615078d36065a489c505fa2b9a6bed2630d1e048607280e102420a6a6bdc615079935c684f9167055a45226b6c3f52155359e6b3903d280645f26b3cd6707e20fcc8234d67a33a0fd482142f785ee0bc44e546078c0e46da6afc483091642a26a7d2e71fb534765148c3901de2ae25fecbfd0965346655a86c8968313dc3cb4ab5a84e172a30ac6110c2911962328796936f26dc5144a7d968200ac014900c937b41c41f0921e937340144dc49af94fa26f455a8c24882310444d7424f8af6093a689c6bb0e1133d635c84569977037465d46178c2e184c466466986e61b6c35042f98cd20be2655cb85139a135c5c64c8fa3de4142639c2ed235130aea3c93d09847061420f4c1586e632aa303c607280a411a303c3db0c0d22d645a83cb07921c844664c11a67e43b2303c3e3207917e69b8933120a90b9e173860685db163c2c485f885cf0b9c5ad82ed139530066748b1b04fe324a34dc76f0ed21a6c4394bf3a2ea428424a916897cf522455f4be5a2ae427c23f915e97c7467c244848522f92b4656a8ad109aa26aa5e7c5a70bf2163c9264bc9a346458c376916696c7237c12c4b41a07a009c8514b2b8b5e2f9258fd17b229e465c3b890a6962f161cabe4b158b263462589c76f05b92c4637d86a107212c2e8ad903907ba455a584c18302d1247e00f891e926b109497840078556001a32ec51d126914860d5852087a710841e9415b82b619723b8c02b0ee12bde24c8ee68bbf01342ef4793809a344a14ac4950529116e2c9845a8d0b013434240a5814a1e4a57ac42d273d12e60e584b88a4318ec290441786a2105a1ebc01f15e9099e026826687a30f441eb918907ba410217fc2ff15ed2c1e00f806c95fb477c85f849523ed0c660d08318937f26fc50f8c2f05ee2c4a57cc2f105ee28924dfcaf905e60bc44df4af993f20bf45854ab585fa27ba296cccd0a5a32ba25dc3d32476421c1ee922887a70f4c25d4aab942a03bc5554a839506411c9cd904095072a0c8bd83f523292a0e1f783e9230105fe0bf8a7d937a2c22528c3411359293695589ac9497135c69b4423943a283450f89dd0846285a507c2fb1965281e17a82f3149521f61798a3287db0ed443e83ed20a1276657e89d913f20b8450349d985d20bcc60a49d793760b841798a02939303940ce49c79d3e0fd46d641618d020582491c9051dd9) (q (ReplayFast.packedGroup 6 0x10840638cdc8ee3441c1814721803e1dc406441018202380a354d48f248d14162ce86a8845b523c998822d0e421412459cabf19321e4c67c4771916603120b0c0d302c1134e8c091a522a21dc485542398342134a003d19522de44a411c80069d8b013430345038a060f2275fc3f107b6438a75ecffb1fe60f8c7d440fb9c6a03ea226c267089a219275cc1d5260932ee65d888e9d6b099c4328375074527264e4934124cd36168069049055a40da296c811236910f621e852c998f149c663488f9b0a223a757c04d2659297e3508a5e9d57373c7c74ea986924dca361c5af0c061b0a536cfcf016e40f219ec355067a29b2752cfa303f24082629cc5309aa316a50cca19134d3a7e8bd848b214d3a5e23e917a86d7266497a836a8317062c9a04e73897207aa06acfa720d2408c2cf80d4998f144c6634c039ce6310a208c7450821292660190ca928328dc524842d11f908d60f8823482730dcc09c49038c4e250206ac02501a91a5694d89028c27007c31740e788d6039a2ccc64b0b31119630586948237046c23242518c26094205fc789017d28ee0328a3a8f8b068c3e242358cb208d22d8c5b10cf51a262d4868881ab16fc06a4297869a4dd2073c0e7052d3a4e026916f208208dc8944491809a124212cc25910ba06349a047d78fae183c9eb4aa3867e2baa550d31d02dd04061aa8aa3067a2a8200ec10302020072746d2c316f53a160db8984925b021c4964e7f84ce21744324bab92660a0c5d54b058f0e1e4a535c0790646305a1a1ca6b15ce0d0c58240e5853a0a6c07293329cef14dc9064e538f161e4a533ce5300fd09461288eb080f3299c03c8c169cd314fc2364a5b8a26296a545ce771cd124464888a8a927f126c49f42aba2aa459c15591489cef39dc85682af22e939de15882b3214139ce5468301134139a68aa9167056a427a3dbc1a30866021c3db451b8ec203fa1c3c51b070d04f63058371252e04f4731c37305921a8268dcd1b29c5397e26889ec907f12e441f4e5b957e2aec26a89a89caf049c7d14e499bd2107a71ecfc5205602dc8944e39a4fe4112526ca4d0619085610a92e29c634e544d64deb801e44e26c2c37105311fbe0248d848cab19540b4420984124b8a371c0a126e20f5a056c0ad298909be4fd88f504de276a352c4a90dc611ba056d3710d4902a63f780a9015a0eca352cdeb2ab6161c35240b9817602e47d44e2b929e51e4a884bf98e721762371cbf909650a4e371829325b24d0240bce03102d25de26f8ac2885f494c219842f12ed12c696584b0927f173449f4e27a07645a41ee916c9c1b12cc25480df2629382e238806f1cc9371e9b88f9720a91e3e883878f0dd535666258d59185133766e3842f19b9381658a942f0b5e2604a34841e902f31046128c3f102e484a701cc1d184a0ce45474dff9852320419f8aac9bd74dc4aad924b28a2094a553c20324d929f6019942487cb0f949ce919087cb488481e83e520811e7e3cf8e9681b354ac98a80d905b9272653e9175139245c48b48aa722950fae1f58dea9bf700446f4c18d030a05a23c7c10102061e3a6d9cc0f1161042e393810b24d2037416e4327858e0b24193910d0339100e64d8d0906a62b021d0c3a108052bee1d78e3488471e7457d84df084519463508651074536ae20e80a7182d368e37686aa96d72dac22141438286540a2ccc3af0b31345e31d80fe99972c8c2634cb3a38a0f74826416382c605740ce4c0f8682303c9554727801a530234ac73f0d2a1c9a636c5c50d0d24feaba84f9127e31b2193c19d064e0fb256bcad7155a245468b8ac698f72a4c28f8c4698f300547ad4c6d8b9a4d0a195ca291636015c4b84329a9e22f1c19583290d2a481262fc63b111530663b3876f0dcd303e5e394f12595300e80883dd21992f5e233942703c52e065c0829b284e1af25c0c32f027a0634a138c7a96471d9c3b787730dcd299e306958a8243048414e47d78fae38ca52fc3ad0b2d295660b854b07a5292e1ee83f524811ece3d98ffb07ee3ea24f2c9e50cf514369a2850c85d7059c9a942e585ca0bac17a82e118f128ce5c18c9312e233b46198cd485cb0bac63082e51965279658084409247013481c42eb988630a41758c0e9223244415982a72161244686982a523612106938874e8fe7013442047dd86e2075c9ec476b802a0eda2fac0770ed517ae1d883b30b1e1fca2f0d157068f40e41f9916085030a044914039922200e2140c5e1050217d452f8347050217d42f585e10b4e19ac33889e906e604e46ea83d08bc30d1c338801f17ae178447f417982f20edc00980ab182e1f721a3c9e5068e28cc4f49147099d28ce1a392a9009a50a22f8d2f90e990d1e5198347086e04742f88a4b259210dc52a8a5f809a2cf252acd670c0e150494d8367028224e48a38caa94970b9c8f885351d3a0f22519c67702aa2a0a4ddc9bb13ae317a501d3df139927d623e915e93cb17d408e49b780164bb211dc04d0475250e1fa8ff690fb27d44a1887d188508ee855909b047640322f0c04d1255124681c9125046e45520adc15b0bc1123e24890b9091e4322491c21702390bbe4f28a9b134e0bbc55940818326020203cc079033918f62e58739075a4a7a2f7c63d124617bc50f492385f60bcc66542e785ce248c1f983f523f5248e82d83f120ad) (ReplayFast.packedGroup 6 0x2c4e3068d1495b34b8c06440cda5c60332562d3a91a6929ce78983a294df4aac65548b798b20bcc52e47bd916e09b43de48b7803e22da52ac01f19b921165b7801f168d1e3e036811c8ee3171c70040e381c604da375cac50a7233841de8cfe8bcf14d422c85e70ae21d9c98f466187460b2435e4651840e084c1404599815241522b2c5372a05151633683ce86830ebc264432d8b320f3a149ca430c061f6c96841518346021c0a842858c4a1baa06ccbb51d9d00de06c9513006d036601b86af019200dc06c8307052606d48f683410aca0a142a294c9240e4b243938e89036a19849c3938f0e02057436a8c671c0e0cb42bb8141165d15961a08293006e553c0da910702dd128e0b393870e990d06149803702ce4e3c142405b80b64ce479f429381b200dc0f6829300de11c400f80b11d92056ca0687312436482c7f78c87007600f4889920f00a615da149c03701b20c1c149806f108a007c1b3835f0e3653243a68c0909463f6c65d843f1cca45147cb8770852701bc00f81b9240e53244568b6b06ce056c25185350cc215da113c65113f206ac61740d9806e1abc06c80c883f706e476a40d9806e544c01b80d900de06d4390803701b253dc39392070066242414940d994aa1594238803703da02c41868203281a441c3c794912a5603641a087670ede380c19687e502b6089c0fd8ed294ab15944e481b923da11c4210803703da02c4101940d0f1e056c52a804d1da5295600f8b38939315043aa4565806e441c5318565006e00cc0e485890406298ca48952b139208ac3f28b130619272601b952b0ee115962b289c924dd0a4e149830c9393027400e49c387460b344b345458a8a1d524bbc541285100de1088036923f32641a78abe9217324c47bc34f1571205e5618c9d19fa1d6c685476b99362b0467d875b1a111cde32b82d48dd7188c6684651835a06cc4f645ff858a048226ccb531692503c5ab407b858e01ec0ce441989be033a18fc01f28d90ade07d88f685270c742674279803e479206ac04d14de29ca04fc01f09b100de06a809f006e4a4204fc0d5003e18c404f84b3003e03542d9809f0e7e150429d891f0c5e233c306801f162e373c0648721087e061420f84af0ca21dac23740d5a9ce035211ac9a912ee2afa06ac09f0966035404f820304f2143c064842114c6441c16f860717fa477403f8083028206742b68b6481ab080c04f827903da03520c4c04d003e270a06ac01f04ce1f943c78471220e03240588ddd17fa01fc1498439080a32149998c7d046a062406a83f5056e3fba149c3c91aaa0f1a13cc09f003e0a4ca7382788527027c8838293036a1cdc3904293a9ce0a4a0fdcf89003e07ea149c09f05264bbc1b34293813e12bc199820305be0a4c18392c506ce3f6c48584b30a1e12bc0648421220e007c5ff853b1c2e1b6436b846f002a1c8421f83b7030a107c7cb951b063e205c6c2814f1ada447c20c8abe863f032400f8421029e447c41d4293813e080c18683670966032400f8293087e181c2028bc08527007c13387e508c21b940fd409fa20e007c04f86eb1a9a4ae4883809f1a9a1bac53181b515b247b42b2926f01923d34101801f05264ea429c8083063e1c0436c8bd71dd50c7e1b0831f06190a4e04f8285836a1c8204fc01f1e9a0a142d981c9001e003404f910704060a4c18393871fb61f94a30832f053218c488387011c2e1b6499f90ed1bb22722149c01f1e9a0a142d981c9001e003404f820305be0c3431891070192007c1498f89266636cc21c85ff14a90a4ea30860f2a961f9414988de850b027c7a6820303da007c0588285270e3f6c3a787e502b6382c7698aa3809a2a8a142c09f1e9a080c0f6801f01620a140ad8e0b1da61366026826716e62e743f2826d16750a160648f4d003e3ac43f2828503724f8406280831bb90a167a68eb10fca007c142807f1bb90a160a084d8813f441c101809f060e3f6c3f28eed0b660d9c1af81c90fa2003c307888f05093bb60648f4d003e0d9c38086d9016606e421c93e1018a2f5c0418eeba1da3764303409f8192298c1018d45037210e4062809f061a0d7c18fc31f1532554a5dbc615176d37766ee8c0d0c0d35b66b690a28bc73f0c2f14c738bfa0bb42d38fe518e64bd43434c45988a187c6204eb18ed21d3a6eed0290aee0ad44fe4d839d62377427a4beb97d64d7a185cd8306153af639891729ccb0eb41db4a6999d2324c7688a6894ab29540e68e6494f7324c3ce8ce694ab29ec5c1461d8c3a3af22a5c54b14aa087253dc04d1da2324c6748ab919aa0d3c3ef4a6f94de29ea652c34b169d2d1e8fa8b8a95472d1c5ce48af85320a6c00788ae94d31f7c66a43439926339c6758ce9194a335219ec343067a2a8c5344ee780fa0f2a772c5b30c5d2ce65c58a7516de2ce40ad87311e8d3b7e31c93ce9da32e0c3118ce88037161c00d445da4e21d4203dc07b064a11741f644cb9646132a6b5c0a91b8d06267688235031235ac64385a3243506267df8fed1f923fbc2df8188846b08d49054ed39f9a43ec01d8ed1a2d23f3464391709d9f468480181f1224108d69048feb221e08d489d41cd98fa4d040ad4197832e07323d3c4ff0f4d292e52583e32445194625e86509d932ffc701c767281612943a74da7985e2d4c1a78a948aef15dc6d340c7803e)))) (q (q (ReplayFast.packedGroup 6 0xf74317860d21cd16463188449275200e22c1d2db08f5157e10086f502564cea2a8d01d0abe3eec00f85508aeb167c0ff92871f15157e8568267009a2c9c2af8b8b283a19d22afd0ad164e43cc32c941d21e91546856804d1ffd0e3e328867a8437169c46b85f718da50ba073d4e701ce14ec10d866d0c86099c91283d08437039c2a385410e7e1d2c3a28629032a007c337867881cf0e3c2af80e704360cb6a8981708437065431486270e821d1c60a89950619039e1c780e706e60dc43b6830d06be4b1a073c1950aa2157c33c801f01ce110419681950abe19e400f80e70c52086c31e857519e9086e0ca85510abe039c314862704364bd44d645758e8e3832073c1950aa2157c33c86290c4e10dc9d48575009a160c2c880e7043718a4313856106be175410d45918d3e0eca2c1c01f16462cec3f94575832a157c33c84370c523a7498d93f48abf19b413383e48aa3080c1c7c629071e4fdc765438f8c4e065465d838f0972208210dc38f043515367a686508a974acc63791468a8b1a6c20f433b87e2331219bc337067513ce8a59175054e4552155c52714b50a8e40d93e31039002615582a305620022211c79b084512b61b9877329a511ae4eb814e88774ea421d442b98b2007c4a643fb8b5e2e5c5fc43f981f611aa066c0a101990db64c593a112c10da601b83108243157c090436586da0da45ad42778d5a4cca12cc7490e05093e87684af19d5075e35d854709590736164888e82af4c4c803824e81cf4bd465540a986ea189c314866d167630640549371260a35ac2cc85f903b205142a6835d253e1d2c34886a8812305f400a80912852180c2ee93c70b6610dc210801f009a28cc9fb92508123075c00a817d148607342d9801f086e19b42108a33012232542688258812318cc306860314861f6c0cd842101ce25bc670808906a24f943c08f43012200445ed40e7809a4f1c210861b02ae25f41a884f312ea2fdc713836527b2039c3ee41579466013428781af012a4f9404480bd0f621f0c41c83f907f6122c375834f02ad096647d8a35144e30cc50a41d7802a05f452181cd1b022e0a0e6c437032a22546ce94c882fb00543a5801f032a18a43a28627132a4ea42a083970a6e1cfc21b866d007205f42c884b9039a41cc5e3957504b21fcc92841cd99d62ae46498b83160a33920bec01f0072540c336929f02fa31f41b885450b9a5104473907311ed05f66dd905f2076418c2e68b43009a2e4200ac19502fa0054314874501f3189c4ca401582fa09dc00a8499085500560be82772a6215d40c393c3032a007c2a884f9039a1e3c628900710de03e40eb80151bd6259c14041cd832a4ecc2d786fb039914364b88cd5084e28ca13bd3c30aea061c0c0819504ee4eca215c195276509de5218603003e16bc5b689810336117c334850d119a154401c815b1c2a26ec82741cd8d1a13e43e9417d84ee15d40c181812786065400f803902fa18a431394cf0a6e1d2c6658b61178e073481d417d8c0606542d9817c84ef15d40cf93c3003e186c26794cf0a6a4c84655804d02b6205c13b84d719de33dca318c9482f305e46d59502832b23ac0ca43b79832130a10dc19b0ea218ca0cdc60b1b69065e6458b8312e22f7410d804d1c790656a7381950ce2169c0cd8633032e2e5c3a087190e7e15bc98592ed096605c4006854a8337065400f86a12aae1bf43c741978b4e10ac2b185830bf50656338837500c2072c47582691d1e061c2ba81950ee619ac00f81970bd2066c1db84c710be15a474a95310eba0fa46d6419b86ea01840e5826903350ede4db83b683373a3c0cc841d28b5065e33888eb030e15d4030819506e60dd49b0894f163a065c0cd48eba9ce1942387c2c518751a5e103943a86ef1c244754009a09a539c8e0800907ea0fcc65991cf239216cc3068ec0801346c400491ad165e454c026826706ee2d2415790b50d6a544c93991cd239e19645bd88990d2e50e43874b2fa2a646c400491ad009a0ddc5a482af216a1ad4a8993f7239a473c2c4865916f64ebc6a88f79165d1cde05b8736801300248a9923f1fba413405a804d1d764f0448c892a8013473c004904c9a2b13dc7cb44fd824e122c27e4919841e00da134c26912312aa63738e648d2735ec00b8692941f24443d1c7a315524322503c3f51df90c065148301140e283a180cc43060230a23cdc5130f3634c4a6c4d0b9d6219d2420c5ed0be62102328c2110ca133f635c86b31235296698893ae8037006c2db8a5887bf43bc75f90db07be43525dec74d19fa1c5c38a8be0848309040b54133969e252c5de8c47189604cc60f4cfd97961d3267ac4490cde1c5c38a8cf525aa4e1a67ac66f0e3233d44d6466f88921104321874f0ce2189c3378d0b0dce33f2685d1ff06e201340808e7c99fb19bc4d64cf588921104321876724e21c5c1a083af0326107c74e83cc9977544c259405183260142643c08d1cb532165bc808d155d31e61b994ad0619319e3848d44864f04d49714121864e04825fec58b0b0e31e478e4b978b521ce4313866b0b962e5a5ebc2671b612ed60e5806119e92ece1f99156824715ec0914b659306181a369d2c9087f1b4c21f4b47877a1ebc41e8af496770dd41d1856124e20764a964b39886e4bca445c639084a4f723dac88b102a1ed44218bb30179) (ReplayFast.packedGroup 6 0x195603086548c5b018431648e780c224fa46bc0611701058e030816283c701840f1467d80c219f2281c0610a051846030861087db01841f648cd80c235ea1c2c0610709038603080e082bf01840af461780c2185a30ac0610c2922d60308d869143018455a489580c222d2443c061177521b60308b2a8ae701842b943cf80c20f3a0fec06103f921860308b1081870184061471180c21c42373c0610dcd1f4603087d088c30184230426580c2099217cc06105f1217e0308a98908b0184466483980c2240a27dc06109f5205e0308b3e8ffb01844cd404f80c2013a3fbc0611b351a26030868885530184154401980c200621d6c06107591af603086bc8d430184350450180c21402343c0610d0d13d603084f488d3018423445d980c217622e6c0610b99172e03085ca8ac701842b147f380c22282266c06109991ef603092a289030184240445780c2115a3dac06124e911560308454877f01841df43a380c20e8a0cec06103391dde66a842712e11dce072935c812b06bc1418639012a1ed4919475d91be4eaa348cfd5024a42aa057c06129ee02bc06d43eb8d360faa12fc76704bd178e3488cdc8acb4dc421f44f3a712065495f44ad8d76018436c94c90e0a2c9c01b44a780c23462200c0610ac612e410b439d812218c21bac01f19d107ce20285ea83e31224245855081b307b49718375073a07c40f693c107ea03620f8c37503da07cc0ff81f10fc6445a0f9c37503da10040f987e31f8110060f687e31ff10e761ce8375080207cc7cf44019f5e0e768128375873a41141ce837503da1f8c98793c107ea46821cec37503f240841ba81ed0fc64c3c0fc83f52782440a1bac1ed1fa61f8c7e78ea52a420fd47ea41c784062ff40e3437180c216a40ca88a90e8a51a4a17860b08aa544219bc33721a2539c86583f520210c2e133830b1ee90d8e61084070a6e10fa19bc363066e3edc9218a490c1a3b921b1c19500c242841b182670c4e18a419b8fb72486432c1b890cf0e7e1b9c6cd804d14920dd4a57856486eb4bd45d24373a75210fa1b8c3f320210d8e2d983371f6e490c6ea8a48866f428480880b504ce013449581b106174eac34d422b80c208aa16ac14705e603bc43691b4857f363c4174269a6c647c2128cd49125a29d2117d15d15fa2a8a003d18f000e3a5c8cb4009801213ca0d0c87d1ae10666030825114e5063e32291c2830f1004224416983422f1450c406186ea1a6c03081691cf2205c63c406182d239e440b822f1ade01841b883730ee6061c73e8199094e37e4186812717fe0cda0c3c06104d601840b48e79102e0dc40c3818f06e61dcc0cc84a7061a05ac5ff836283333d3403041699cd605a416f87f682d305a474c80611be253746b78e7502560e746fc82a513dd05a62eb82df0959018613480611cf206642eb84ac80c306642eb822f00c209a43ae8187031e36b44e38089010e544c430816914e901861348d6f057e0664030875d004a167c16a86531b5a271c1f485911d1d0afe0cc806103f21d741b980b1295200ea134c3750d3508be107830a833306643ae822f1cfa3bdc2f18dbb0fe6281a117c06103960dc43bb87bd123a0afc3fe822f1b5a013413447fd8eba0f741f485e30fe63a2c6bb8e8e8fe70dd40ca8864857f0dc43bb806103961ef448e8199030e063c1ba8e991cda01341238b37166a0c5419c8eb714ea3a1c0b4426980c20dc41b9881704d2396473a87f31cf109a640b82690ffa397415f8e608ffb01841b883751c42091c4c38ea68f7b1d741ba869b138d06663fe81990bc609a603081cb06ea09a43288864857f0dd40c4804d00c20dcc15f87bd16b51ff60cc8dad0eba0fa44e38e8f0ce21ff240bc21129611ff63ae83f307ba3a54745874b0ff91db638285f68bc72c9c6b441999d32013403081cb06e60dd413481991dae085c7aa8d97127106663b683710eee06643b9923f10c20d7c93786751d6900ee01d80250b3e16fc2f147f3857e0c545ac47dd8ac61c1a3e9c6ef04023cfa02ac12500a91f263639295119902de82380b72329197e01d865f0dda4ce43dc40bb816a02ec84447b983f21dd207ec14b004e034c34083150f7203f202dc03d00b51a4e27b8c210d2518768f8861d024a27f21adc6850c421df499a422982120a1a028c07f09ea08a41ad805107451b4636891fe84fb013413e8aee8f631ec41f183db29ce41da3e1ce7b1f211ec6840861b29ce292a18fc31f003e51ba3cdc19512751d0601280d08e570dc439546f983322eda281c1830e8107363b781cc80a31dbc0284341860e4b8a11cc6e10681029e0539496834f069c11c407d80fa140a0d8c01f12a102fe0d880be8c2316a437c42f98ede32e209ec60902790a8630882a0846708cc17c4785832a38aa3a0c19317d1015615980548dd71aec3a646cf837251ea354c71912d51a6e3f9804d10891a5e3838c510f9119de33c81950ced1006321843e82a3025409883bd02a21f0441e885908021d84443422b8bea08aa348c01f28b506860d081a3034a23e2184c037061119be982843e8cd749642cb81dd053919a60508b6286d70dac6d0463d8c7a1e143c38c988c7b340c3c68c9c810b25240428a8e8bf311c460845e98fc2085a2a8d4e721be154487a83f5203917762d686968bab101436745518b66539c86f8551203a)) (q (ReplayFast.packedGroup 6 0x16cca3b40678fce0f741f08f190bae15742ab8e6700d64ae400f8e83009a22442bf82471c82019c6bf80b5087624ca035ce6707c23c642ac879908263c54774814b056a03f411b8a751d5a4c242d9806b062618c431984651c6615fc3508bf70dca55fa1c6c2c30dee370c6e6838d106a01d46d4860f0cde36ba1c6c49500560e346e485590ab6155c3cc84131bae13943368daf009a15fc1ec8ddb09f20e8c1d684bd0b820ec2272c877092a18c439483d91bb64ae46de82b51b450b0e37b855b0aae12341618dcd1bc2169c3388d7326ce233c3058ac91b52120437480751b6e20d4094885509c90b0e246875f1e1a3d4c33885a71ae6233c3058ac907e612043748f4f1d9a4ae415982c31ddd1d7e1ee80731e3e19c42d3855d0ab219cc6b988cf0e5218043058ac907821ba424088351d8621dc15986aa8def37447a486cd87ba3c42280c0410a02374436686f5a9ce3c42366c60d0d9a3d9c3a883f31ec61cfc37a847d0dee3d846e784f70b9a190c1e346f5805218341c68f2f0dea207c44e8d890b6648f402489508ea3183411846f7892a11f401a95691ec11bd62ad855711351b36306819524991406366860d1ae601042d9862f1d361bb44ca85008d9b1834337c5b30c9b099c026855d0ab6155c31786330afe1c643738b930b8310dc5d1457f8aba15642ab8b95086e2e9a2bac5a51c86224c40e857f10f5141e2ac855b0aae33e46738cf1164651aa280c55d0aae337c21b8d02892737447b183f31e2110ee00f94af0a6a25fa1e9c4771e290e367218381a57639321a1ca231c850b0e2ad8557029604a42728857000507ce2ac855727524b74693406b8ab2155c21d40419bda01ac7ae83431f323db4a738f2b07e63e1c0208f451e52101400981ef8756217a020c06b1eba539c79583431f3216cc30680411b323db42ae8d730c5e3e4c32985751d4501ae1ee82c2808301040248f6d0fde0d0c7cc855d0b6600bc1c08b271f0201ac7518f5d1f263b8c102860d03e639442028e551e6e39c4a6482470dea2fb2020c3431f323d142d98f811dc60e047ae805f1d4615742ad8e5503de01045338e7087030d0c7cc92431e560f746f643759c9a4a0c03a43439bda0fd4161d4e71e550a662ae855b2ad5058e14c93c10c4e18a400f8643074602a40b9875126de058c9fb8b0882c70e8c37381e30a1e4bd460a93c708420b0c204816321da27a47578a7a85874a14005803312a2392214cc6290e7e4fdc0b8421d85323e5414d4079843a01e41e942878e22265213fc6290c4e1f42129c1550ced046e0268fd8821f0eec9da40cd948e0e3456a40a5813e2c6c00f8ce91926033408782530149043e0d981ab148d0296514801f1926027c05280cd17ba339c087834319aa46cc05985d70db20a1a087cce7003e02941c0881510ce193c9ac8ced0a0e1fd4287852919ca218c0598ab90276046c9cc810f0db21402066cc93013e2f74066825385fa28a2066c0cd06ea094c0d58a2884a71e2c00f80a50702204c4428cd50c723b442128664819b10e40dc80cc814b01345ce827f15e1027e6498bdd013e376407080a50d3a028400f8ce914522e0c4de8811101e1ffc440825318d6044c3668493061a1bfc61c83490b82072c0ec82c30ebe32446768e170d72237c5da45c1814207b405887e50c9a1924a73899914c61e847694493814a03841298c6b003e33a451489bd1022225c3ff878b0d3a124c675948528621bda249c0a50142007c6748a29137a20443ff825318d6044c3668b830b8219343248493133225f48aa45c1803e33a49d587e5036207648b28bb51951124e5c18ce90c9a1924443899919524592129c01f17063ae461c834914d10386032932a814b3d548f682df10d2253204fcbdd1926027c05287231b7e038416f82530b810386070930514aa24648ae40e1840a0322052d391013f027c052801f084219bc21c87b512d6124c070804d0c46261c0d582e9126a31d24c3c9ab1dbe28da4a6c94d140a0b844f9496b85be094a3dac66f014a10e46ec801f14d119be3da8037041219ba3dacd450e12318c6a1425383aa31dc18040e196ba0ba44e7409f81c202843da8253013e06c4998926f285a181a3dac0a1040a49ba2e0c70905c9088e0da81350ca90386050926f040a06d405087e504a61dbc111926f164e018c03285c10f6a2dc438184ce814b499c4b58333014a03844bec97d06920d44626497d97420d345a740e1836a02843f5926f01c21b2a4b5c96b069e32924b5ca7506922a4a2e0c06300ca17024a6c2e918d5036e1d18719116900b606d802d01891886026862123d5076e0ee81db24e225324a4c26704ae2192482c755120a1d32042c085129230946208c97186d0c5e9678317025e2b4a4b3ca75034a068c494438790fa310c61c8a8f187a307461289ef0f0e03c41c346939ace21d4303406180c21a4a184c06106111f2603087c88fbb01843ee405180c2014206dc06101b50436030810c86d301841b443fb80c20fea10dc061043517d603085f48037018400d491980c224624a8c06115510ede03083b682af01840ab403780c200da330c0610cc1253e0308e6480f7018403d412180c20482071c06101c5253603089c2927f01846c1493b80c231ca496c061173d24760308a5e92070184658407980c201e247bc06114d5) (q (ReplayFast.packedGroup 6 0x5f40db816b027633bc3fc84c482fb0164083850f1b4a009c2da85590ab6155c1cb8cf927b633c20a1c06b004e09ac0a14161876e0f546ad41439c3a009c2da94b91b1a1fe40a14107807a009c2da94b90ab2156c135839724f61fe4238800f020e05846b18e1d1c3205f46fe868f01320a74a4792ab19dd05f62ae855901ae37dc707805907c2384a0b0c14d1b1a050e4288f6e820f15642ad8557157e2aec2f38abc81fb183471788a90e72158c57f89810286101c2e540738892110c9d484070dce2aea01ec03d1b3e01aea61802680cf00cc605403d80d6370c07e8ddb00ce01cc6e68dd10c1a041c0398dcd0c1a00f423881611036211cab78dd700d6370c6e880fb1b92101479483c7002611641d9416180e6373407e8ddb00d6370c015803d08e237441f88de70c1a037c083cd731bc103f60358dc3005600f423880270932375cab78799103e037c6f083711bce168c1ca40df8b3e0e52039c06b1b8600ac01e8471004e0f6c6f380731bb60dc424c8de11bae01f62cf934b2add01ce03583d91b8501ae01e8027093a16d46eb94b910a2357201ec03d1bb637442ae848700d6370c0398de101f6372466a83d9080a3732039cb27007a376c2438ba91ab901ae4c18026807b009c01e826b1b8500f62458dd1004e00f46e1806b1aba01f46e480df1bce1d1403980fb1bc101ce2d7867128d201ca07dc3811e11037e1ed8dcd1ba215742ac855719aa339467384f709fe15b4a4e84dd1e0901f66e18dd10fde01f46f383db1b9a175420285cf07560e8a03ec0270aae1d141ce8ce680e719c434491a900e3182c22a406b807a370c013855b0aae21440938dd709c61a3442a881f1c8a168c6f28de6807b09ac013d4e7007a009c035406787e2379a013c02700ce379c1f88dda80d7009c6e14041880a1dc43d3843f0ada006201ec0270082370c01e8d9f005612540358de101fa12542ad85572ae63cca01ec027008200f46eb847d1c521e6440f80711e663572038c02700822c9c6f0847d283500f6013803d00e2373201ec03d09ee55a461085cc80e3009c03383db1bcd00f66e88027804e019c01e8f6a809f037c083403d87ea1bd2013c03d07ea539c0f98073008200f42d085590ab6155c78680271e2a0e2433f8e29109e21243cc87e7104e01c421f84051e0e05f4720804f1f2e23b46978e671db6181410f8585048a16ec2de81e5040e3c7a027c1f31e1a01c4020803d004e3c5421f84051e0e10240398e2907ee3c6442488270ab6155c27f83c500fa14ec0278d2280fb0fdc78c855b0aae01f429e80fb1a6e2b6c30f80871a66007c4c840fb9e0e3c547148849104e013e76d956d02fa39042ad804f033a441431a8f1f005e529c6bf407d8aae34ac3128b9a80e300f403983f71e32019c03e86a900e101f6039855919ca00f401381f31e1a020c1fb8f190ada12bc2a18385262901c62ae85350a7201c46888ac70c3e021c687801f12fd01c629c853508720942013c03d004e0fdc78c402783e63c342ac855709ee33e40f98f0d1a2a399c038803d0c0a13dc610808300e601042d0856d0b9a0aa4aba8e09004e01f420284371e0e085478f80fb0bba3ab40b08e4080fb01f445a84bf033907ce1f1803c80e70104238807303e61224ace93d31e3107ce238803d008207cc24482372a9e0f8c78695690b261c9c71d423788e212242468f4d1c1107ce463848907a505f62ae855b12a901d61f183f51e1901ce2428040807b019c0398f25008207cc03a8f41007a365410a8f8d0b5605f210ac55b0aae1bb44518e4c807b019c0398f2503e601d47a080410aba156c2ab803d074e20a442a84e109c61bb40938f8d27d638920f9c067008212342428e252a9e3e0a03ac06700e63c9402c8f5700ea36542dc817d80ce01cca5c8f2480eb019c0398f250b72019c03a8f7707c2125c7c1407580ce21441cd8e2480e7019c0208029091201cc1ee8f8d1eae05f47a080751ef63dda0bec067008201cc7c684890ab6155c721881b103e1e4442a829909c2365437882151db901d62ae85590b8e10141d88cd908b23352039c48900d5019e11b806729ce01cc03a83dd07b2376a07ecb271ab901d6a898e0880e70104a738237056a16cc033850100e60b0c3fb80fd02fa370c704807508e211dc78a85cd0de6140c37087850fb63c7c1ba8e6680eb15742ad855703e6399c03a88351062215441384e11c9a0e943748f1f0b7635820f9c1b10c1e00e4319854703e505f607e85b30b4a0f74244831300ea36a430793670c6605f428343138aba156c4188825104e206c69283a6856b1b346e840fd9e0e0f746e440738b660b0c11b806729ce01042ae85590626239c15a8dc31e2a01cc23b8e29109620cc1e0860101f90ad62d982c30082539c03382370626239c3fb85cf07ba375c5a18e29056a212c39488330c0601d43ed8da8862738241ee8d9e858719b446742b58082122433f8e290f32211c40f888d1e6614146ae8b271bc108de28080672a26384a033d4e70a020104161838d004e019c786849500d7156c2ab834280cf010428094e7091a0e341ee80730dee15742ac8067106a0f04300823680cf1bdc1c682c307ba01cc2ae855910ee0f8478c8067106e01d41e08e670b020ad40358ee8856b0ad4a75406787ba019c30782378b6603f63268e8280d7) (ReplayFast.packedGroup 6 0x359a03ec079009a4f043a6853f29ce070c0e2800d0b120f34303407980f2014413e407980d60d7403c807d0196070c0e281090016161c06b8aed01b237040f440d78212035c5758dc127822ba4145827081af07142c381c30016042417880d91ae207a41668228819701ac1ae93a92596032c238919b043a4aac4e840cb80d60d74965807d0196075c5b940cba7520144035833306ba0a249658e4f019601f403c81af01c6203440281d701ad038e1bc945d05e22bca065c9291266249c498880728b901f607193a9019601f45cd40e388e2038ca7381c3038a4874007858b1cd1038ea73919a8197032c5b9807d80f2151c035835d05fe0c4403e40cb85fe01e4035833328ba203440280cb01ae0c446b840d786ba2d9c199828925964b3c7278b988197539c0dd407d9ae2539c258407980a2249457382f700f24b8c4e2831126fd01e69e0806b06662d24028892500f24ea45a9945d102a219c3a6871914b22d442888b5480f34ea45a9850f08624e82035d3c11d6201e46f4825700d60134a73869280f3507c0a0806ba76e01669d486c080a3539c0da93a90e42014403581670a8e016497180c1044501ae0da806b24ba05bc193926e80d701ac1ae80790d364dc40d8827a80f30dcc02c4071985647fa035c0512a26359a028c0511a9a0c9c88340518a8e01640da93a90e4210fc59392e300ca018c4c2835d0e961d246df9251014a1b04122805112320744384830080b306d473780cb01460274a73805902d6521c29f83c9210501660da80cb013a028456c80c900ca39bc26688d100b24ea448487eb00d6151c0b384f51d261b02035c1b50196027456c80c900ca39bc26694e711a200745818e4f00f101660da93a90196028c52a403d8c4e1e6a01ac0351b1e00f201ad42f006900f61fd873908a900d66c785a92a2201c42cb4027803e177200cc027003201f401e8059005215742ac855b08ea00d42298451000a15e485983a6806b016400c807d004e11d401e80290aba156c4248799104e207ca0483a4804f006403e8027006a04a406b81370ada038c03580591c32122c07d80fd1ee5006601a812901ae04dc2b684050f4e0eac00c407d804e00d409480d7026e15b4071806b007a01640148e0f02863cc4245807d1e75038e27b808301c5050e02c806b1c1e122c01380fd8b5204dc01a80d7007a156407e814319c903f609b80d70252009c2ad85350a6e13dc0b08ce281af00f402c806b01ae0fcc70e40d7829604a409b803500b2157407e80d702e63dfc07d8f35080a17aca8185e719a905ce02c83f3007903f60948035004e035c0ca80fc829701ac02c848b09063872094c12900b200f41ee8059007a052c1fa8f56829704dc0b9814b0a6a157466a8137029614dc01a84370c61052e01a8059007a009c2ac855b02fa0f741fa8f570b5e1d140f28d210296543436c862c83cb00f401a81370287150c0a1417d807a01641ee817380d601642458e12826f00f409b808d0aae2e2209bc1370aae2afa09bc13701ae01ac09b8171004e16bc3a386330c1a04a209bc5590aae33e40138137006a14f4208814b8e8a1c4209bd5970a7a01ac02c8393007a155c1ee83f51eae389427b846319cd04a602c803d07ba0fcc7a741078e7205cc1d140198032217a06bc059007a0fd41f98f82806b00f402c814b004e04a401a8107094a52f42ad81371ec215640be8027025200d40838de31d66035c229884910a6155c37484e082fb11d402c4129807a0164094814b87ea3daa094c1291ec204de02c839309260164013803d026e0f747a441378c1a38ec00b8136825300f402c8029004e11fcab78799103e0fd47b585af020e1d141ee8f491c5e065406f8f66820f01641c9849281fb16a407e4075880a01240f740598dea01ac01e855d0ab2156c2ab805919de33c466b843912e6021c55d80738a7204ec0db816a80b301ac02c8e090dea00f4013855d0ab2156c2ab810700ea3c640a68ab7157e2af421c843707c20fdc7868f25078616bc717871900e501d6083806b00b2382437a803d0aba04a42b6814300ea491466a8ab701e2289a03ac55d0ab2052c0438ab7157a01d455c414b8aba15644ba897112de01d623c807509f63c520a1c55d0ab214d455e8cd90872021c4ba4129820e01ac02c8e090ab2156c2ab8abf19f204a423884591e2a55bc424885309c6138407791188253155c013805900d6382401e8abf0296154c774410780d6016470486f5007a15742ac8557020e04a40a18cf919b614f46738075804e11e478a868d09ee01d479285af2a1621cc8a694788287156429c8543145a33940798c3c825315742ac81290ada14e42a18cd919ca102c20684790ae63c52094c0270aba15642ab8cf919b614f4202840b075e01d47928a2f1a8a16bc0949345108a3b0a083c0590dea00f42ae85571e32041c0be814319b505f602c8f190dea01ac01e855d0ab206dc0b5813b19b2050e20283e11e19041e02c8f190dea01ac01e80270aba156408393a9036e05ac0c6813b19b210dc70283f71e49041e0358da5004e15742ac855719f2336c471813b0b6e08e423d40598dea01ac013855d0ab2156c2ab85b5020e050c287805902fa33e466d8cf111c604ec23d887302d60ebc611417d820e009c2da92c9072d0166083850f1b4a009c2ac855b00b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d1c07d800706660a2434e81c927ee00343bd887d1956021411d82b915561fec29640fb81f21d2471840f98d1e03e42db86c681f31a3c39e8e350dca014435f887310be002c99540eb936a269c17a89a08133053485340898972079a035c4ab08e60464514403f862a2d9a003c03f2842001a01fc007007e1d143a394c302e1011e5b48a1b09aa137c65e403f807e011c065401980321f3202cc0190f9d014639e83a2807f00fc00380590d7601449d4804d126e0a3c044828311e601aa044c00700b21aec026803f00a224dc9d4865a80d701345d5403f807e23ac33a405980b2035c023c03f000e1cec1d185cb0a8e4ea400485b729ce388c0e486c700161bec2bd86d9042e39cc0948ec513a100fe01f8267019500fe0238007007e1dbc29f88b504ce12843034047800e00fc2d492e70c86513a01fc0072986001c01f80470d1e16dc4394047800e01ac01f864b25ce193c3b785b71c46072400580470f7a3b62035cb090e923692023c03f0c9e192c3b780070112085c3a48b090f7900fe023806b01123d3401f4089800e16dca6182670ed21dbc8858da51eaa4caca738401042e002c007809905b21ef4324836b00f327a4954406b800e16dca6187690ede151c95a910b1b4a388c0e48401042e002c00780990f79011e3b78007008e442c03586bb061a530c101932b1b4a003c77d406b808e01ac1338d6680d7260c00340478ede001c29f8547116a011a01fc53f0ede22d401f4047930600fe13386068013115433e400780f2001c0358051007e14fc2a3808902ce0024026886504ce3abc02380fd0c52189c39f95410dce30543bc89391c6d0026075803f0112059c2a3800714fa0022075c089000e544c35a80fb01f102a65a289c4811300fc2a3853f0a1e01e40038051275202a443280eb0e96373c5458089026611b400780170716305c22483d082674f1c8cd408998962f745a7894b1892022440040eb81d600fc2a3805100f202a443280071e9a4ea4997842f045e465c15990a681d700fc075835d0666014403c80a910ca151c29f80070266050c2a38051265e4d8c54141439bea0964aae86d508ce3d348cd40eb81520144003807910ca2a2c84680eb0b5a03e63818df481d700fc2a38f4d0392003402880790152219401f8607041a1d3a054c06b007e151c02893a90a9a279401f854700d615347a68007008e14fc03c873f0b66189c942941d0016003410b8e73182e30540aa866d07a100fe0548079000e01ac0288729028e00fc075875526a615f45de94e706ba03e44578865243a050c25982e48287455c8b3909f052a4522075d4e7007e001c07589bb0bc103ae0548079000e01ac028804d10ca011c0738eaf1272123a01fc0a900f2001c0358051028616cca7380eb007e219413381d30c4e240c0b68a4e81d70d740b8403f815248740a185b300f2001c942941d1b4a002c00780eb114a052c14f8593149e2c942e88301007d052e90e8a3906021782075d2cb25660b6407586df0c1a052a01fc06b000e07b40a3915722ce427c7e585a5007d050e0548079000e01ac028875526a615f45de94e706ba03e4432814282974b742374143a43a3694954830109620b62054d51300a201e40548865019504de0248216815301ac05494a12a2615f2054c1950be101e603c800700d602a43b7857d0c8a19248458143026e50dc43481d504823aac16b41378152001c133864f0c8a01449d48c6313d2063c92a915c815301e403581370152052c99b874c829701e400381370152050c03580472752039c42e81d9079e22c20a1c71b14a504de03c800700d650e40ea935320f60d7442e40a9800e01449d480a906ba04dc4f494e9088e49546c8915c826f02a4003807900d62ef4384835d10ba081c03540a980f20cb43aa4079815213cc054812900f2151c7a69083162e373ca8985b31bf504a629f887526e20b4a054c07900d601449d4932f087e02a407ed3370e9d01e602893a901fa063c23081650e8614fc9d4843f26e24c146e38d6b098201e207ec74b06ba151c29f928f05a63d3484140f988c217c433a4007800e03f4a73806b042203e4094867504ce15f4321853f244a181a094c0512752039c336844102c6240c186400781fa539c0358211041e03e4003805127520e3c33c938904a616cc07386430392516c0069197214e45eca30849527f2065a07ed3a900a2112407e410b8b7e0a8a07ec06b04060844107800703da01449d4842f01fa464c8cb90a72202197c7e840fd80a23dd207cc00700d601449d48147060e03f4a7395290b66080c942800f021603e42178dcf08920a7458f410b80a2099c44787eb01f239fa07ed52900d60c1c0038051028e3f6c38087d5211a4d4c36c835d0a7e151c0f186bd29ce43b44c68ed109a503ee175908c800f544c035800701f620ac0359513000e128c07dc8410be617b437e81671259001e357951301f642349db806b000e0c340ea80330215001e9d480512a2603ec685842f2a2603ec9db93a900a21d54a068d0b10ca05740198727160650947038449000d03ee35a951302ce15f49a9835d00d6014433a94e727ee4a4c2c58f8f061a0b740c9844d1acd038e0ca85f3119e120203ec195145501ae939806a80f30d742fa824d2a96057c3a6406b80f201ac9e0807d0e86035e02680cba9ce) (ReplayFast.packedGroup 6 0x1d1473b93e7010206546e784671c6e09444c6903881031d1439f874b003e373c15f8541278e1a1c36c8e770af6078c30d8bcf1c6e4e4404f8c6b145233a464984210a4101d63a2801f1b9e0afc39f857b14061d146e782bf00ea1b4434340758e8a459c34386d90e7e15ec3a581b90a8239dc47b93c703c6456c20d915713ea2e42039c075283a01cc43e804d247e539c9544075964e48fc3ec4073a47e018c0398b270da21c1a039d1ff00c748fc0dc92e300c601940398075026a030c0b78e8502da150ca1281930101030e03980e104c2491494d8075283a539c44f91f10c0e150c0268267285203062bd89ba8103028449f407580e6491494d80e106ce056ca0e94e70aed01ce080924501c24b8c59381b9283a018c032813527860304061816d06c24b24016942d03ae01cc03a8a3b01021cac98981c080eb01d410f88b505a20ada10fc36109d6392a0b6c6550a8605ba080c0e1003e056c1b3830b02d90386a0e800702024b8c032806306be1ab4070830300d624142a086a90e3606e49228c65285a4b8c03280630d5a0f1c51d872b0182420a070d2e300ca001c10f941d164e491494d88c5285a03843848ec50451038607092e282034b8c0328007043e50749f8822304563e5c4628f55000e5074593908d0e9e1c0c38d8229020215da115d2e300ca50741118007043e018c59382771c4616dc4e4908d0e0608a4026810117e60c041214229933a2cf405a4223873249ec2da89c8843f06e449083be843b1b6c4368d64842b0ac41578550806b00d438e86b316290846010859b0e6d0836103820c841f2404461828304c5083697182cb023907fe74083c68133026482041f3a14e0acc15291970f5a453a0f7c06f066d07a62b1819e83cf021c9d6408b811605c20f2c7870f02352a0ebc1b526ad0756003806e83a3001c31841bb8e8a15ba0cfc5fb11d617da0b5c433084a244a084c01111d604220b1c8eb02c500460088645003e05ac0be40118c8a067c9c085b302d626540088a430721067e00892c90c8a19e49c0860f0ac900469c086450cf206ec2c785890b26183c0089371030a10fc2b893810c8a05ac33c819f26e210fc369839c837705ac33c85b3050d067e322938102d608f208fc4c70986047ca5a4199a02e435c1fa90e8816b067c0cc90bf03a2431c05a8671201e0f7496b90bc816b431484f80b503a2431ca0e8fb5201e06ec0ff83dd217a183445485510b6618ac3948b28816b403c0e890c7283a3ed40cc90bf0726194c140909f016a07fc1ee8db9217a014c85d41d187ea403a0ddd4e7201e430c1f990b8833306640cfd4e7217106661f4900e832f01bc2a8418f84fa007c69c417d86ce056c0b6804d171e29d45b78b4b12561cb44e6416d82da007c0b9c039207505b63188ebc82d709fc3bf41678df6014435986b911bd050e34082ad1c8d04de09b81431351059643e816702ca164c16f879a82cb059c16f81650b1e1e6a0b2c16502ce0b7c00387090b661b2416f816502ce16cc38386db135e05ac9428e23001652aa0b5c2df02ca059c2d887070e12260436c85990da5059e0b282df12d9059647582df02c7007c3c741618e760e8a081c1b502e2040c550415f91d619ea0aec5fd23410556342835726023d7a0a5d289230105260d893aa828703c407a89ee826f03c40798a8e8253464c1008fd0804f007c8d58027026e04a40a18647087d00b603781b50059050e2e18b27003e2f442d481290b2e1a341c88a63199602ca09bc5c30ede2c9c00f80371c3e1db2094c13704ce007c0a185c30bba04a209bc01f03722c9c5e69265026e1bfc01b41438ede1a8492641378ae212846314133938a188c4fd41298c0e0a8454141218952173435240fd9abe121c85140fb91d6007c09b85e881f310740c984c8817714d445a40b786c2097c7254085817602da03dca670c0d01de5e38af6808f16dc035804700f61a3c38d84ed0cd20a7c00b93f302820a6c03b81b901fa47fa03dc07b01090396077834b066d02167c080c880f701dc0c2818303021a3c061807b061a0b241d1887307ad01ee03d8077030606e434786bb0c2e1f2411980b280f701dc0c0806b0d1e0cbc14f800f0391011e03b81b9030606040cf806b000e007c16f868f0c361d1439c81b101ca1d7419782c91cc64b2c81a8661123a132c31b887300f610849e0830702aa011a03dc1b900f501de035801f0d1e048403b8739036203ec46b8e630c2501ee06483411499011e211828d008e29e48d340778d1e01ac03b8d7d07da0b1c38d819d064a441c46992e280ef063403b94e7000e01ac347807b01ca4ccc1629501010a1aec37f8307133a036419e8336810b4b2c051809d031a0214345407b813a064c03b94e70d1e0484035822b09ea3c4c30b86c717ea0c3414883110d9603e406440778d1e0484035814100f601dc25d8617061a0b240cc407b80f635f2090c669014217fa07ec6bb181e274207dc8730146048207cc30d058e01ac042889f0d2a101403840858d1e1b1c24c8a6e80d7021435c873d01f215ec34788730e921d1c3758f4d2986099c0e28e23060e284c1fc806a810b021407cc68f0291021607c80850d7e133a042d4e701f21d24718808500a21cf416782c901f6534432885d881f7021402882c90f1d021634785b711be055407c887308be)) (q (ReplayFast.packedGroup 6 0x4e4267418d80de007c33b864304ce000401c8777026e40320b9c0e3027b007c0be4121a76a4efc1af40e381c604847ba81f30242038c2244121a78204842d781b101d2038c21f93710c6221b446780470df60c340ed8a5081c716cc31880e313c2038c090c9192781038e317863127524d9c0718121088604f463e937110ca05ca090c631037618bc306863101c62c5c0cd8993278e0f449b394151291038e318874b0ade18c43a593950c6218bc306874b26ce110c9b8886501c64f1c9fa40e38c5e1834318874b047e4ea41af93b526ce077c4678dcf2782063407194c929ce04820c6c35f0d4218341868e630dca46f4181846f031a151434f894e84af039c6a2425394c61e5a126cc7d0e36056a124c7170e2a2f845e542458ad22f52121d03d208a3e8c43f904881fb357c07e917c848323ac01a423f8e8e18cc30487470b2a1b0a0a5c84d0676052a11dc1a50a2e3b1a0fcc1f91d2108e632c804d171508de29a9207079108ce00f8a21156203bc618422f8b4e160a115c5c501c108a631d8f9a8447007c8e5421f9316245428b8988842b14cc9c242098a3a448a0a1c5ed028504e69558e35097a04e42b08afb25960c720e8c1d1122107e645593b883eb1ecc7d68943200107ce2178000831301bc480833703120794492834f121907961a5834914e906264a3892906aa243a06ec18901b9025e19f809680ef126403b4095884a025201dc1f90075075e36b87dc82a3109c0a841d1842a1e8a0e3c78b03c9070635d8c08809f126c027418980ca0622091c1230745054628f8150837b09b468b40b9817229b209ec60f0279067e36c8c8c832f1124000419386c2001c1af40f78b3e03da0c3c8eb01ce19d20bcc01f03a1045608a92fc82df26d41798ab282db28c40b1c4db1a01050e36d85f308ad04d6032869a825338b486e848d247104365eb818e8217425498985ed0c21040636d92ea802b00542b740118022248c026916129ce2eca008c23f009a01d431886030ce6458c2488653009a00448b385b3009a539c0e2941d22ae07b443f8fca80233434a10800b10e2208400887fc80e301345d8893716fa01c449740df803e01c441d40d3809a034c6c892c92851034e0268a75171a2e3c8a08b4b031e273426f80ef06322e2426b8b8701a62e1436185e7032d03760268ae513a90196080818f00e201940268245139a2e2426d80a5095a4f42032c071000e063c13387e5014205d4122804d0372231406f89cd014a019408680dc80e301c4080c0631b2101c6038806380c6037a038c07323da03a40da818304ce1f949d5814929ce013403893bb1ca21b64653889e81d301cc06440df837247b206ec04d0412280c05a80f31695034e47588a681331e041ac9122812f04bca25408f809a000604b91972a2a0264000808f214e45ec0158e9f012e465c8c9859f0b6e3e048ae80f7131e4402000c08f1d3e026400091928133025c8cb85a9013223ac54183e511d20f4204cc0972842465a04bd4e7011e429c246917b0056025c0178b2723261bb406f8143103a453c3ca816f038e440406c8774812f45ec04790a7091a3f440008f332326208c3d4809722021d04a94915c812f3f44799881f10aa21dc4118803011e429c0938097229e1694246820725da032400581bd220a45740b182bd0de20acc47a89fb060a1aac274852b09f9023ea73917b2a2646541fa904080ab065401a40019fa245ec00090a7011e453c04c915d00aa22740fa9101103a1e5440f88550b3e1f4c377918502564eec25a84e681330374019917b0bae00940e3910101b216fc08082bd24c604d48cb408f8002429c019917b1fa222742cf808f22ba02648cb938b07fe07b408591008133429c8bd889d103a1e5437687b925264402047c001214e45ec7e8889d1036211c2cf85d7004a04a40fa9101011e30e40b69197093e463c2af8e3f230a12d49dd408f854e0156a619196800303b406980ed22f63f4444e88230f521efc2cf85d7004a023c8ae8129024a07d4011805d220246140028001277601548dc82af232e45bc347806b013207cca8e919109321f0a047d17b113a208c3d485d7011e4614553910101b255c2047c89d10361e44047850b231d023e2eb92c501d20af488080d9011d034e8538fd1024e429c8a780d322f6167c8dc81472082032401c416fa2ba1a742eb837682db1bbc2ba41358d3a45ec3f880df0dda54e2080c79f1139016602c87ed049103de07b943301bd03862d3819e81872a145e98e5317f5030639f8745018601d463180c0818721f403a40b380de02d404fc1371a3901d603a874b0e8a1c24003809f00720c848278b8d15860d3c64e409f800e1d1403a8709013e02cc2a0853b0c7a47fc4a28235116601341a78793240633ea059c74b0362001c3a280750e12027c58b8dcf278e319ca1484cf1cee491402685b3119e152c0598e370fae0ca49a48a0f070d02ce53485412752242c5c1409f8e8a01d401e801f000e00e481c804d06422e32040c06f118602d203ac73f0ac6169c3a5850f033e065406184210102112421f809f03624dc4343869b0db201d4059814f0a8e1e74643891f209d030e061873f0ac6169c0cf874527ce020405940c38a76539c39f85630b4e067c3a28c6327ce05e45af409f804e061a040c7450e1215049e3874b2752) (q (ReplayFast.packedGroup 6 0x1084067812322ad00b601682df009610845c78b8916de517c36e402d803e012c02d80cf009a00b4374802729ce01cc0589047011a54a401d820325261c3ca1084d280b7016c00f8285009a009c0258079087a467402d8079013a00b2085ccb509b6289204ec04d0096096c2a4802729ce01cc5318b410c0d01e602d80ff00f214f404e40ff803e0a14026802706ce056c8b9409d80f2013401394e70c0e012c2a78083036a01cc0624079803e016c142804d004e327c293919c80b7013401682df009610843ce940f2316143c2898079013a0d240ad897d18ae016c0ec409d85be10848c5801f013a02940de8ce8813b0b7c210879d0a52144c013814b0a1e503c01680710fbe027467f86d900b651ac2028ace813b012c68240718096108400f807080f301340258421003e2ccc3118071813a06cc6a0805b8db2516422c9261291e0d82016c2df009600b403c804d00e60da4362869d061a0c4416f804b0842007c02d807101fe0d440e3837b101e220420b87350e5e082469f85330e162b84708828c81ff0b7c039836906220c34362805b00e2012c64c407188420134a07804b1289016e026804b084203fc0388cd30f3a016c51f40ff809a012c210801f1a8e333462d8349037a03fc60280df8c6e05d2038c04b0842137c0268a250f3a0aac02dd43500b500b60258421003e2e2c016807109b22ebc06f8bad281e2df206fc65b052e0d3428d40718096007c03880df09be0372016c04b00f1009e05b8def018200b40f882410b4e009ca73801f096612a403e8dcf162e4b5c25682492a5e048422e402d805a02dca73801f0c6203040cd402d816e007c4dd821d10f9009e05b81f300e607c40138149021600b410b92850af620fa016c0b703e607c4013810b005a02dc0138241009615ec9f3846a804f02dc0139006805b012c21f81b1016e028c9b8802d016a05e405b861b0096108400f8a7f01ce020438f826d18bd07ce0258d4483e301cc0efc0b70239052ea73850f0295072602686230cc506e600f92108367007c5c581b306a24fba0d9c01f15c607248f0419d803e33a489880a4826f10840d982290a4e279a091c61f07e21e745bf403ba3423f54881803b2301044e013882e813b007c69d4079803e0c7c20c8aca80b70d1469e86b080430804010805a80c73a046f983c71dce1422025c063022610e40398079024604dc04e821707ae012c34b887c813b04dc0dc801f048202740bfc21b0ae1027604e8704826f06e400f817f161e15c449d8c508247539c09180630d36044c585412380f2018c34d81130872007c98d860d2a0600349488053115214d427b8e37026d01e6031869b022610e403994e700f20f5c95486070df2027636d89ba80f3539c031869b022601e409194e700c61a6c089843900e6284c71a83d70c0e027411b84ce8247539c031869b1acd044e21c8063024601cc01b869b272a09ac05b81b90226181c0ce94230d8a4f841e3419d915a14d40ff41138872018c0918073006e044c34d939504d602dc0dc83070df6181c45a861507960c8c3f94113822601cc091803708720c3418e80470f59044e0398123006e018c0dc8439003e1bec2b8819d0746044c24c8dcb07a9044e46a88a11af2044c253419d806e007c0dc85710df654a49938253093213e4a3a84a6826f06e400f81de824706e42b881f1024609ac6e24123887206e41888571026e1b3c0f9801787561e9c1e48c21010606740098017024507ce031869b016e181a0f8c1370d9e02dc0318439003e0bb4a7383c70d36181a09bc1b905be10e400f81371802077e0528ce91452335464981ab137a222c40a8ced10864f8454f8ce4826f06e40398137013a031209bd529062202dc0318439003e539c6e288a1112a4e2ca8e93a9026e27f20edca651a5a136c6a341d998a627fa0dfc5c50b8607f4a1741258002063c0df820503b2076c91680b723be01344e695130249076600081bf040e063a0dfc001031e06fc000818f03b648b405b8820837f23ac10985ad037e07649b3922c837f3fd488a800104ce450c12a8247000201348388723037d07660ed82070c3607620edc61b000248ac33d823883b3299c84141cd884e505a0e4c01f17162b8c1a78cd0820f041c16b41bb985e10ac1148bbe80a70b9c647860d0b6618bc2f0801103760b9c2d98c8f076a0a0433680530d3618340ec953f1b8e165c9b880a70b9a08b20ddc18f0bc1066e2f082e703620044371869a80230b9c647860d002216cc309401185ce323c3b1801105ce0ed40cd8f75068d004617383b5191e18343cd843700be299c00891fe83371644828418d803e0194606417392ae021c177417183e248bc24690d682df05bc54689a105d22a220b7c16f134e0b844d1416f85e60b8c54d40eb980603ac17d816e827309d407880f3152904967fa812521ad044e9f091ae820f083416c40e780de098c05a40e3825e0bcc0d2834b02260a2c160837d0eae1d644048096816f039c003823d01ce001c3018a4301c616cca8981c90336117c0078107074605c40e680b6820f038c2d981c9001e539c07380070c06290c083845f0336544c3fb81cd01c604e40738007028e02dc3f483ea8273039c00380e3278216cc1018292820f515c4308dde81cf038c0b986290c4e4f04073818d0cda041c4758995061a) (ReplayFast.packedGroup 6 0x4c4c0eb86db03d620843c74037805a02dc009864300461d4420f90550ce2007c3298265006e539c34d887d22ae458c8b38fcb179225ec43f4037802602ac00f87e080275074a738027005a077c00980b7087e19c42d981ed0cda0a0400f8653006e189c3e893a903a620e403a8173048500de21f801f01221b4c0be4013805a077c05b85b3050219b421f93f50c1a5534a81931b102e18cc73b801303a61eaa016c0270001008e00f80b70f1e02dc01b8a130c8600b48a386e503a6008a016d3bb005900de01685d32776556c0568643079e08f2016c0b701f5008e35082308043009c541941d006e00b4013917722fe049401080c9017225e2010cfcf0dd200842ce9183007620b43d480232986428a01dcfcf084a3e2a01bc02722fe455c05b81252302195c016923f1f9e28c401b8b2100ae03244bc4037816e460410190fd042240f2010d03d1f9e02e4010402d804e19e433d82210c8218fc05b870322ae0e440b2806f013e428a013c1351eea063c34d804d11d619140138007030e19d453a8b83016e00f459e803900ea14bc82b40278d360424069401d806e00b402d8065003a009c025842105be001c04689050a1e00ec9d089d9137e3594089814280770ccc126874e806f00b4039809d006e00ec18483692a52370201dc03b00ca009c0258073003e02d410591650232188c4e9403780ca009ca7392a9005a01cc01b92728077016c032802729ce10843ce850f1acd00b602d8065003a012c210801f01421aec0038a7f005a00ec3ce918b0a5233a40528a751526188c31d8ea8807700b400e80a1000e1aec037805b004e539c0258071014601e419b80470df61d241af805107be029c610402d80960074050800714fe1aec037805b00ca108404589d900e2028c01d802d0db60cdc31180510c6e469a045c01d0142001c35d805b00ca108404581e505e64e848f085231355022e025801d0142001c35d806f00b6019401394e700e6007c0458a9714ea268431186908117001c16f86bb00de10848f0852906660d3c63e824d01161d4c68d8b450af641ac30e40a7a0d61c92051c1e51b4d023602d8065003a012c00f80070bde03ac7f8808d24050286050804b087e016c032801d004e539c11191ff1e72188c1a480a314124592051cd450d6e1afc43989ad271a2f04a1a86e52556101403b8051132d0286025843f00b6007421082df061a0c4404e80a11a8a088c8ff8f39135a09cc11a862304ba32341a481bd018502863278174811b0794075834f1b25022e4e2811b134101e603780b500e304e4066405b8096016c5bc801f1992188c04e8c8500ca009c823405b803a01c40ea807100b6272c00f8a210c461e2400e80270842001c07689ed1396269c1aa8529011a423c0c8880a80e3016c4f68071013a2aaa038c9cb003e28843118065004e42aa02dc05b013a2a345a4801f18620194013862328fd016e00e8007003a49245b7802700b6143c48284db00e1016e21081ad00f2016c924801d16de136c0388dc10bae072203cc05b0096007c0458cc3013a3a34558807909de145c09887570f822164278844b255609e204ec0070039022e00f8027249200740e084db19d101e6210801f1d1a2ac4119819080b72dbc00f8079061a2804045806500b5022e26f8cce80f32dbc00e804b00e6136c038830927ce053a038c01f0d76001c67480a5155a18ec2ef4065809a063400f8b8b01ba012c032883b003a001c06a807109aa2dd40c784df09b62df42568aa280e30bcc12e403b96a60bcc4e9402d8096007c45b401d804e007c016801d031a31148b2801f003a31140258227031a00b401394e700e6108401d8c3518b631744ff82fd05d22c3460d8071178618ec09587b323d501c603980a1011500ee01d801f003a31140c6802d009601cc2108071014201e41a893ef137e2764045c869018901e600e818d003e311401d807100e63b8407f40718096089c210801f016201c46178c311772149c31d862080e30d449f781ba8077012c00e8227031a007c5c58b4916a627145ab82f70bca2d1431b863b02ea2cc200ec135005a009c01d801d00e218948b24071803a00ec0168027003e01c4142916480e300740258421003e01e46a3879d0372076c287851300e101e601d801d005a016e01389b8803b00ec0258421003e007457c805b05e60b841a4831f138229845328a0b2742374c06f813680b72be40258421003e0a146668b1919a228940d682e318d2016c26a91eb197e042ca1a8cc680b7007c66886370c7605d45ec401d8096007c00e82f300b626fc4ec8cc900f218dc31d817517a501e600e82f3003e012c02d8cc90efa00ec1ab862508424c0c3328cc11112220c3e3888110d632bc03c8aaf0a661cca03cc02729ce01cc29e812b03e9016e00e82f300760d5c312804b0842007c29381ad09b64f2428a819d0ec218846388cc3286a09e200ec03b009601cc210801f003a03fc510805b0c72285c051926e80b7287c2938357260605541ad8a1d0d4e1c2c5148e11029d007601d83570c4a00b40258421003e1e049f789bf13b217bc36d8d5714ba016c342930326e622244418a5702ee29fc421888110d6291c29e810306c24ed41dd93bd011628f400e8407080a029a02dc6370c7605d44f1403b9fae00b40139165003e2e2c01694e70096)))) (q (q (ReplayFast.packedGroup 6 0x136c4d089eb0a4a535a01bca93006e307a01dc1a3007501fe37687b880fb06bc03f405580262962000c0310001003e00880b700fa015400985dd001e169c38286d50dae1f6c9258c0d001e015459380b70d6a04644f7407d80fa0152007c0550b4e00440078013016e1ad40e880f3037e03840c992b91aea15c40c0833080ab015400880b70e12004c0608c43181a2f22060c055002202dc384800f0182004c95e40c1aa26068202ac0550b66004c3414055816e004c0798047006203e2008c00f008e1d1ca738745000e16bc00980f31dca4d9c5898571252e061463e80cd1c4d003e0798047016e03ec02a8c51275254ac00786992556539c22d84ce801f02dc00880fb00aa16cc08e92850182002c0078571053e060c17c80b70d421d9433582da81f716cc6c585b30026164c31740f9818215ba02ac0b701f21b6c02a870481f3004c05b80e10456172416d818302fd03ce00980af00b600b2076c8c31bfe0cda00ec01d031103a600e821e81cf007408640df803a29c206ec01d02d5036e00e894081a7007410740cf803a259a066c01d1291032600e832a818f007412840c5803a0b52061c01d02d102ee00e836c817300740d340b3803a2b5a058c01d04dd02be00e842e815b00746ac40ab803a2402053c01d120d029600e88fc814700744a540a1803a251a04ec01d11e9026600e8928812300744ac408f803a24f2046c01d12bd022e00e897080e7007447d406d803a25fa034c01d1229019600e895280c700744b04057803a256a028c01d12d1012e00e890c8093007448b4045803a23c2021c01d11f100e600e896280630074221402f803a1112010c01d12c9004601380731826015c032803100e6304c01792af00be0044080802700d2010c024804528f226ec01092c9036e3d34a7b84cd0aaa04ec0e7846917c9008602f8073182600bc9578011020226ec034804900da084c01391630f061ba40f6802129ce20747b29156806301cc609802f255e017c008810100da084c00389bb1a2602ca008c0731826015c013801100c900860398c13004e01b410991631bd6041405994e7016a11c47849156802300c40398c1310fa017c0178069009201b4109802722c61e0c8ac90f90042015c0f6915708860ff41d4879110f24ca45e48039000e02cc2a0801080732a0436287ad22be11c425b91488043008403994e7004e304c43e88fe804301cc0368213005e01a402494e7004e000460992af00be040401089bb11c100ce34c9568803f009c7e6401782c2036c44f40158072005c00a86c5002a012c00988eb0b6e246c34680391672226400b801f0176018a00fd4e7004e181a00ac04b002a4b2401c813c802b004c475804b00a2539c44c93af14822ce400f8027011649445f180330ada0052045c039002623ac0258b39003e143203fc1a91429012e00f88eb0026279201cc8eb0026007c33a89e5000e004c00f802717de01bc01c809f2019005e4758013003e005c4f2403d80de027c19b4017802623ac00b8cfd00fd005e025801f02fa06dc475803d00262ce4603938f002e004c0138b6500ff23ac009858c807b007c964817c806b28c4046808b00fe00f46748c4101e6326c17984d101ce02d4679872710de1b649f38035180e2334134407f80fe022e01e816d19d101fe16f8b8b193601fc9d48a311a1206ac603865d19f501fe560808b011a326c05b82df007a33a40138c4106ce0d7c1878cfb0a6e1aa40a293b500d6059c03f8302811b00f4694408b81162b046208a311936023c0468d08811f00f467493a902c502360d5803d19d21a9c1a684db1a0200f467480271d124ea467d8d090a320262045cc4101160d2c64d408b807a33a462080f5028e07ba01ec027007a01e600e8065885e065a00ec073003a032202dc01d089100f602d8c9b11de00f467d806515821e4c5c54065993628c401e8cfb27523424386805b1a0e147462086a32799016e01e8cfb004e4b24560805b0a1e15046848c9b034a1d6c0fc835307c64fa202dd2c91462326c032805b1a11019635d939512f2326c2b7842125922b0401e8cfb004e147c043806505be02dc4e4833302f620548da40658d7652349f394e70daa1a9201ec03d0a6a0194684871900f21bac2b886bb299e02dc0c0870916d6075c1174079807a28c42f3808b19e5019601e92c91462016c64d403d80ca340421880b1007901964bc801d1936019468481fb011901964bc8a3100ca01e400e8e1b036a019403980c6811b28c4680822309aa067c679405b804e2b0403c81ab0f021ca4201837f102a016c10a897880f306ac3c080270e52100c1bf88150f8e2b0403c808f19d2023468082451881023e29893a4811b009c03c87290ed610841cf408b89ae341a03cc4211582021c074897880eb25345148c6105c630a2032c01d0059016e00e801f011e2e2a02ccbeb19d1015ea73801300ae2c1c47588990e0e21f202bc013004e4aa200dd42300350146009867a8097004c0af4047802618c201ec027032d00ee04381cc806f069419c837e80470dbc02c40158e4e02ba009c0130842008c05b819504421c1c00a8643295e00da00ac0150bc6004a00ac0130842005201bc0f91359004e009802d006e007c05b803d086e095c3c740378026190c0118751083e02ac82a802d0ce2007c05b80370e0e) (ReplayFast.packedGroup 6 0x1d3c84a9529270d000600f800100221ae435d8397004e03f2000c0010e921aec003803c800300440058001002e136c61f401780161ae4359801710e6117c000842911be143c00389a1013a27ec4fc89db01724bf43c48f711389000600586b30d72005c22f88df10e6001c29b80011342027405889fb13e201544fb400180161acc35c801708be237c4398007181a00640258a97152210b400040198022134400c86b30d72005c22f800b11be303429b876f0e921aec00380f1069e008c010801c80471ae435988731699008601d81510f5e313c62a883d074246ba00cc53700161ae4359801710e61aec00388c3185a309c54681510141002e35986b9002e117c46f88730c6e1dbc00880070186002c1a580f5067e008c29b803709a200640478021011a00e4048836f02620ef404d8077098e044402884250f95006600880f506961ae4359801710e61dbc3a48019008a01dc0218ca2808b004407a834b0d721acc00b88730ede1d240a88019196e01dc021c4c70f86062a01bca170086054450e402380160cfc1aa834b000e030c35986b9002e117c46f87490a1e237401b8023144100de005834b25620042011ca1f0086277445f88c1141a1e2402c400b800e1acc35c801708be237c439873b0e92143c00880d50016008c5f380370092269c45d88bd008a26c44cf8349022a0302024c4db157d00de4d984db15c1008e00380110d721acc00b887308be1aec3a2873b00de237c06a800b0ede1ba429b9225004622e456f89b3159a2a1c02488cb04c6232403b83bd09a2109c87090e5262e092c56e844f023e1ec42cd86051aa5008e00386b30d72005c46f845f01aa21cc06e80008017117c0f694ef11be07b43b7870701b2022400583fe802f1aec39d83a30db21d2401186b925ea15ec35987730c321054a33801f002e21140088007006e05bc4728e5f069e02a201bcf4d2181008e0038c7c803f1aec0ea4017800e079400b4019867e320c0a88c7e802f1ae439d83a325ea1b64422857b0e8a1d2400886b30d76001c63e877304321864112841501ce005c1aa816f0101005e53a8b3706ca02640678b5b16ea2ddc049811702620064011885b081d004635d8017006e21142bd86b900c600444a6839700a5004603186bb002e00dc00888450af6007c003874903ca2534a738382806f1aec64986bb000e00dc287807101861ae43598873001e005c3a9806b0666237c22f8aa319d22f743b7801f0f160dfc40692e9012a01a403680a526da4fec0e582190ae206040c1951b05ba015c0718064812b1aec01b850f0d721acc00780170ea60ccc22f8ce911be2f7404980950866079a04ac6b90d6621cc0078017006e143c3a983330d76117c6748007158e02cc1fb8c9680e31ae43598873001e005c01b850f0ea60ccc35d88df08be2a8c6748bdd0c6e1dbc00f80070d3a29fc85b806300e208a4034809307ee4eb2038c3330a1e4ec433388150bae210c383807101d201b49ff83bb024101c616f93b110221fec04993ad029a0aea031c6bb192500de35d86b30d72237c22f8aa319d22f74439803700e2018c85b8ce7225e02ea031c071006e1aec35986b911be117c5518ce917ba21cc04a80631942068c049842d012e02f43e287af025e04c441e8c81195a2bd429b810e812f1aec04a8063010e01c204ac071006e1aec35986b911be117c5518ce917ba21cc00381a52762205440687c725d2025403693fb043201bc055833702a64d94035812d2a36015a04ac071006e1aec35986b908be33a446f8aa3276220543c58873003e021c0bd815901b501c601b86bb0d661ae446f845f154633a4439800700d22ab456380b3035e1e2c1bf8c97102a210c1f18af4806f1aec35986b908be33a4439801f000e00dc0348aad158e025417989aa80b302fc2b5403786661aec35986b911be117c5518ce917ba21cc007801f000e0d2c1aa88d91bfe236c0318ca1085a016401b8ce680b3018c9f88cad00ab2d1c01d4037817e4e4a00fc6bb1871005e35d80070e361c6400f8a930146307c61480551892005c67480ad0f1600dc40a87c718f60ce4097949880ab1aec00f8c29000e2a4c38d8c1f06721c6462380a30a2e3a8402a8ce8803f1c6c35d8007003e03346ff401f8d76001c39e81ef0d76001c02c801f100a203438d873d00e203b405580ef10321e34a8b82f3139d016600f8805101a1c6c39e86bb000e005c03780c301da33a4066878b066e034c1bf401f8e321c6c39e870b0d76001c02c80e100de03b4066833701de025c18b82a5002e0394037833701a6455418383410192007a072ca771409005e35c86bb2622005a02cc7190e361cf438586bb000e01bc07680cd01ca0cdc05580ef062e0a9402c91d5086a33a498891f880b3001c35d871b0e7a03b406680e50e721da4a94867900b103b603780ec81cb108400386bb00de2f7c2b386b924e21c6438d873d0e161d9c3c680cd066e03cc07782df012e0c5c1be8289102a219c07c823b01ca291207cc6b924e21aec0038ad1153a2bec18e40f380de0cdc0778317012e03cc5f88a0481df28440778aa481e70a2416b810703ba07840ab40178e721da43b394af072e005a070ccaf15aa01bc0728a46819b0cd41a58aa4812f025ca268ad28183001c26d80c1019a148c9d040cd866a0d2c4d240c1800e)) (q (ReplayFast.packedGroup 5 0x54a40054011801a000c05a830100ea000488d400d80064ea404f400b80064ea404f8015000e003c01185370ada000c9d4800b002e27f40068363081215442b9933d004e093c0638e388017002c1998007002a385c00094c90046353c28780032752009c0088a291872031c64980c51571004600a800700061084a738010802b003c00a401780063d3200ac0270195000e0138017000215040018b3d0029001ea7394cf2752003c00c806f000e0f9c0948171091212341f79012803315bc007800d2105001e018806f013e008404540038006001c0234003809a000c0128007800e003c06b40078032001c06f801d001e530c7aa804d000600648068e5700550076003804d001e000c00c801d0a82037c0378029005a412200ec01f003900b6246900c8053188c018401d801e0134a738a828033003c00e800700520064017804d0c46000a014c04d29ce00a43a487471acd00a6007942129ce01340a08029040601ea014c001003a001c02681f7055e029c64480ea803b001c014800f009a000c80694e7003900a6a61801900dd006e013801a802b539c6b380b70bc1004e2d481e8801b003400a80290059003600085410a6e508c1e6800d2655004600980108063004c674402f8026098a015c013026500a600980ae804b004c3894023802600c2010c433033100563a48745000200540a08977003d00561b187491f2e14ec00a401f8026016a00ec3f52145006e009800f0e62000a00cc013004e01e400bc0070a82003c4824005802601e2001c0031faa017c88180031faa539c8239181005248fc8b2801701ee001200bd4e72302005c23a84892332019c8d24017802e3f54001d4e70005005ea7390ab2302005c91f9164802f122c01592e30426468407b805f2205001659391a0800746040018a830c0e359c00294c3234a3ccc40d881f103a1e4442a8795002e466468a804f093600cc896917302820ca401f9150802f005c8d09529008245948c3812b0de24c8a00bc0130dda01fc2859103230e0ee420284b512ba00ba002c48908ea469468f91988007004c85581272302122c012803500f2159c0398003000a0e54411881f0f52215402e84e903da1ba42ed815c800b46042458127000a46e404390468007004c18d91a12a5245948c090ab024e122c0128085084200d42ee803122064c1406889df142a01f43d280930c761e2c11487bb0f6e0abc00140158b96006c005951c8027004c00a87e28027004c00a818f0c0e007400c8016803b00540099529038a070c2c4800d16020f2a00cc01525c5005e00a811c8023000487685f902e254240f1813f165a016a005c001001e) (q (ReplayFast.packedGroup 1 0xe004800d0022005400394e7001e000c876806113f90026008800d002a002c00394e7001e14dc2b680030ece1dbc00490ed0ae6020c4fe40118022) (ReplayFast.packedGroup 0 0x4e001400d8007002a15b456280150016000c000873b0025)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33447 : (runProg 6 (evenMask 217) (s33447,get4 s33447 0) p33447).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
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
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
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
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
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
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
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
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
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
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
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
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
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
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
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
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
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
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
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
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h44 h70 h76 h82 h86 h88 h90 h96 h100 h102 h108 h128
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s33447 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,Z6879,(R u1 Z3 1)⟩,⟨Z990,(R (R Z4980 u76 76) u96 96),Z7686,Z990⟩,⟨Z2001,Z5503,Z2001,Z2001⟩,⟨Z2700,Z6123,Z2700,Z2700⟩⟩,⟨⟨(R Z244 u70 70),Z3823,(R Z7013 u70 70),(R Z244 u70 70)⟩,⟨Z1201,(R Z5091 u96 96),Z1201,Z1201⟩,⟨Z2146,(R Z5656 u96 96),Z2146,Z2146⟩,⟨(R u49 Z2921 49),(R Z6362 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z492,(R Z4746 u76 76),(R Z7313 u88 88),Z492⟩,⟨Z1413,Z5219,Z1413,Z1413⟩,⟨Z2338,(R (R Z5783 u36 36) u100 100),Z2338,Z2338⟩,⟨(R (R Z3118 u108 108) u128 128),Z6528,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z742 79),Z4878,(R Z7529 u88 88),(R u79 Z742 79)⟩,⟨Z1631,(R (R (R Z5374 u36 36) u86 86) u100 100),Z1631,Z1631⟩,⟨(R u49 Z2518 49),Z5992,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3268 63),Z6692,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R (R Z6918 u70 70) u88 88),(R u1 Z36 1)⟩,⟨Z1048,(R (R Z5009 u76 76) u96 96),Z7744,Z1048⟩,⟨Z2030,(R Z5529 u90 90),Z2030,Z2030⟩,⟨Z2768,Z6158,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z334 79),Z3875,(R Z7084 u88 88),(R u79 Z334 79)⟩,⟨(R Z1287 u81 81),(R Z5127 u96 96),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2179,(R Z5725 u96 96),Z2179,Z2179⟩,⟨Z2977,(R Z6396 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z557 79),Z4781,Z7395,(R u79 Z557 79)⟩,⟨Z1481,(R (R Z5274 u36 36) u100 100),Z1481,Z1481⟩,⟨Z2358,Z5838,Z2358,Z2358⟩,⟨(R u127 Z3164 127),Z6560,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4907 u76 76) u90 90),(R Z7564 u88 88),(R u15 Z759 15)⟩,⟨Z1765,(R Z5402 u86 86),Z1765,Z1765⟩,⟨(R u49 Z2546 49),(R Z6032 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3351,(R Z6716 u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3684,(R (R Z6952 u70 70) u88 88),(R u1 Z104 1)⟩,⟨Z1092,(R Z5034 u76 76),Z7815,Z1092⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R (R Z5548 u36 36) u90 90) u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 Z2837 127),Z6255,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z386,(R (R Z4079 u76 76) u96 96),Z7112,Z386⟩,⟨Z1364,(R (R Z5154 u36 36) u100 100),Z1364,Z1364⟩,⟨Z2235,(R Z5743 u96 96),Z2235,Z2235⟩,⟨Z3012,Z6454,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z658 79),Z4807,Z7442,(R u79 Z658 79)⟩,⟨Z1507,(R Z5325 u86 86),Z1507,Z1507⟩,⟨Z2386,Z5867,Z2386,Z2386⟩,⟨Z3212,Z6595,Z3212,Z3212⟩⟩,⟨⟨(R u82 Z906 82),(R Z4936 u76 76),Z7596,(R u82 Z906 82)⟩,⟨Z1897,(R Z5428 u90 90),Z1897,Z1897⟩,⟨(R u49 Z2610 49),(R Z6062 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3451,Z6769,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3758,(R Z6983 u70 70),(R Z167 u36 36)⟩,⟨Z1185,(R Z5053 u76 76),Z1185,Z1185⟩,⟨Z2119,(R Z5601 u96 96),Z2119,Z2119⟩,⟨Z2878,Z6302,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z446 65),(R Z4548 u96 96),Z7146,(R u65 Z446 65)⟩,⟨Z1395,Z5187,Z1395,Z1395⟩,⟨(R u44 (R Z2263 u36 36) 44),(R (R Z5767 u36 36) u100 100),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3061 127),Z6490,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z709,(R Z4852 u96 96),(R Z7508 u88 88),Z709⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z5350 u86 86),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5958,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3238 63),Z6631,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z963,(R Z4960 u76 76),Z7646,Z963⟩,⟨(R u38 Z1933 38),(R (R Z5468 u36 36) u100 100),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2670 u36 36),(R Z6091 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3519,Z6819,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R Z6885 u70 70),(R u1 Z18 1)⟩,⟨Z1004,(R Z4989 u76 76),Z7694,Z1004⟩,⟨Z2007,Z5507,Z2007,Z2007⟩,⟨(R u113 Z2727 113),Z6131,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3831,(R Z7020 u70 70),(R u38 Z263 38)⟩,⟨Z1235,(R Z5102 u90 90),Z1235,Z1235⟩,⟨(R u44 Z2150 44),(R Z5661 u96 96),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2940 113),(R Z6368 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4750 u76 76),Z7334,(R (R Z508 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z5225 u36 36) u90 90) u100 100),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2344,(R (R Z5787 u36 36) u100 100),Z2344,Z2344⟩,⟨(R (R Z3123 u108 108) u128 128),Z6536,(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z746 79),Z4884,(R Z7539 u88 88),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5378 u36 36) u86 86) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2526 113),Z6003,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3272 63),Z6700,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,(R Z6931 u70 70),(R u1 Z42 1)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R (R Z5014 u36 36) u76 76) u100 100),Z7750,(R (R Z1071 u81 81) u86 86)⟩,⟨Z2038,(R (R Z5535 u90 90) u96 96),Z2038,Z2038⟩,⟨Z2790,Z6167,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z343 79),Z3879,(R Z7091 u88 88),(R u79 Z343 79)⟩,⟨Z1294,Z5135,Z1294,Z1294⟩,⟨(R Z2183 u108 108),(R Z5730 u96 96),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2986,Z6408,Z2986,Z2986⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4788 u86 86) u96 96),(R Z7404 u88 88),(R u44 Z581 44)⟩,⟨Z1494,Z5296,Z1494,Z1494⟩,⟨(R u38 Z2363 38),Z5848,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3177,Z6566,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4911 u36 36) u76 76) u100 100),Z7568,(R u15 Z763 15)⟩,⟨(R Z1788 u36 36),(R Z5411 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2569 113),(R Z6043 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3359,(R Z6721 u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3699,(R (R Z6958 u70 70) u88 88),(R u65 Z118 65)⟩,⟨Z1153,(R Z5039 u76 76),Z7852,Z1153⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5568 u90 90),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u127 Z2847 127),Z6272,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4177,Z7117,(R (R Z402 u70 70) u88 88)⟩,⟨Z1371,Z5166,Z1371,Z1371⟩,⟨(R Z2240 u108 108),(R Z5747 u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3016 u90 90),Z6460,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z682,(R (R (R Z4816 u36 36) u90 90) u100 100),(R Z7489 u88 88),Z682⟩,⟨Z1511,(R (R (R Z5329 u86 86) u90 90) u96 96),Z1511,Z1511⟩,⟨(R Z2395 u102 102),Z5871,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3222,Z6603,Z3222,Z3222⟩⟩,⟨⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R Z4940 u76 76) u86 86),Z7629,(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R Z1919 u102 102),Z5450,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2624 113),(R Z6067 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3458,Z6782,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3763,(R Z6989 u70 70),(R (R Z189 u76 76) u100 100)⟩,⟨Z1189,(R Z5057 u86 86),Z1189,Z1189⟩,⟨Z2131,(R Z5607 u96 96),Z2131,Z2131⟩,⟨Z2885,Z6312,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z452 65),Z4680,Z7156,(R u65 Z452 65)⟩,⟨Z1400,(R Z5195 u86 86),Z1400,Z1400⟩,⟨(R u44 (R Z2268 u36 36) 44),(R (R Z5771 u36 36) u100 100),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3071,Z6495,Z3071,Z3071⟩⟩,⟨⟨(R Z718 u70 70),(R Z4856 u96 96),(R Z7512 u88 88),(R Z718 u70 70)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5359 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u44 Z2465 44),Z5968,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3254 127),Z6644,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z967 u81 81),(R (R Z4966 u76 76) u90 90),Z7651,(R Z967 u81 81)⟩,⟨(R u38 Z1937 38),(R (R Z5472 u36 36) u100 100),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2678,(R Z6096 u70 70),Z2678,Z2678⟩,⟨Z3536,Z6827,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R Z6890 u70 70),(R u65 Z23 65)⟩,⟨(R u82 Z1011 82),(R Z4995 u76 76),Z7708,(R u82 Z1011 82)⟩,⟨Z2016,(R Z5515 u90 90),Z2016,Z2016⟩,⟨(R u113 Z2738 113),Z6136,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z300,Z3847,(R Z7034 u70 70),Z300⟩,⟨Z1273,(R Z5107 u90 90),Z1273,Z1273⟩,⟨Z2154,(R (R (R Z5709 u36 36) u96 96) u100 100),Z2154,Z2154⟩,⟨(R u113 Z2952 113),(R Z6376 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z512,(R (R Z4758 u36 36) u100 100),Z7344,Z512⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z5258 u36 36) u96 96) u100 100),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2349,Z5822,Z2349,Z2349⟩,⟨(R u63 Z3136 63),Z6543,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4890,(R Z7548 u88 88),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5390 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2531 113),Z6018,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,Z6706,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,(R Z6936 u70 70),(R u65 Z65 65)⟩,⟨Z1078,(R (R (R Z5018 u36 36) u76 76) u100 100),Z7755,Z1078⟩,⟨(R u38 Z2045 38),(R (R Z5539 u90 90) u96 96),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6240 u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z353,Z3886,Z7096,Z353⟩,⟨Z1301,(R Z5145 u96 96),Z1301,Z1301⟩,⟨Z2187,(R Z5735 u96 96),Z2187,Z2187⟩,⟨Z2991,Z6416,Z2991,Z2991⟩⟩,⟨⟨(R u15 Z622 15),(R Z4794 u86 86),Z7413,(R u15 Z622 15)⟩,⟨Z1499,(R (R Z5313 u86 86) u90 90),Z1499,Z1499⟩,⟨Z2367,Z5855,Z2367,Z2367⟩,⟨Z3200,Z6579,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z767 15),(R Z4917 u76 76),Z7587,(R u15 Z767 15)⟩,⟨(R Z1812 u100 100),(R Z5415 u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2573 113),(R (R Z6048 u70 70) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3393,(R Z6729 u70 70),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3725,(R Z6972 u70 70),(R u65 Z129 65)⟩,⟨Z1171,(R Z5044 u76 76),Z1171,Z1171⟩,⟨Z2104,(R Z5573 u90 90),Z2104,Z2104⟩,⟨Z2855,Z6286,Z2855,Z2855⟩⟩,⟨⟨Z406,(R Z4292 u86 86),Z7126,Z406⟩,⟨Z1383,Z5172,Z1383,Z1383⟩,⟨(R u44 Z2246 44),(R Z5751 u96 96),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3031 63),Z6472,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z693,(R Z4827 u96 96),(R Z7499 u88 88),Z693⟩,⟨Z1515,(R (R Z5335 u86 86) u90 90),Z1515,Z1515⟩,⟨(R Z2399 u102 102),Z5890,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R Z3226 u128 128),Z6616,(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨Z940,(R (R Z4946 u76 76) u86 86),Z7633,Z940⟩,⟨(R u38 Z1925 38),(R Z5459 u96 96),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2635 113),(R Z6075 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3465,(R Z6799 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3769,(R Z6994 u70 70),(R u1 Z200 1)⟩,⟨Z1193,(R (R Z5074 u86 86) u90 90),Z1193,Z1193⟩,⟨Z2136,(R (R Z5614 u36 36) u100 100),Z2136,Z2136⟩,⟨Z2897,Z6347,Z2897,Z2897⟩⟩,⟨⟨Z472,(R Z4733 u76 76),Z7170,Z472⟩,⟨Z1405,(R Z5201 u86 86),Z1405,Z1405⟩,⟨Z2318,(R (R Z5775 u36 36) u100 100),Z2318,Z2318⟩,⟨(R u44 Z3087 44),Z6504,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z722 u70 70),(R (R Z4861 u36 36) u100 100),(R Z7519 u88 88),(R Z722 u70 70)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5365 u86 86) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z5976 u88 88),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨(R u127 Z3258 127),Z6660,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z976,(R (R Z4971 u76 76) u90 90),Z7665,Z976⟩,⟨(R u38 Z1941 38),Z5491,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2686,Z6106,Z2686,Z2686⟩,⟨Z3546,Z6838,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3620,(R Z6898 u70 70),(R u65 Z30 65)⟩,⟨Z1023,(R (R Z5005 u76 76) u96 96),Z7728,Z1023⟩,⟨Z2025,(R Z5519 u90 90),Z2025,Z2025⟩,⟨(R u113 Z2745 113),Z6147,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3861,Z7066,(R u15 Z318 15)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5114 u90 90),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2168,(R (R (R Z5713 u36 36) u96 96) u100 100),Z2168,Z2168⟩,⟨(R u113 Z2958 113),(R Z6390 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4768 u86 86),Z7360,(R u79 Z550 79)⟩,⟨Z1471,(R Z5267 u96 96),Z1471,Z1471⟩,⟨Z2354,Z5831,Z2354,Z2354⟩,⟨(R u127 Z3153 127),Z6555,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4901,(R Z7555 u88 88),(R u79 Z754 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5398 u86 86),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2541,Z6027,Z2541,Z2541⟩,⟨Z3324,Z6711,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3672,(R (R Z6947 u70 70) u88 88),Z88⟩,⟨Z1085,(R Z5030 u76 76),Z7768,Z1085⟩,⟨Z2065,(R (R (R Z5544 u36 36) u90 90) u100 100),Z2065,Z2065⟩,⟨(R u63 Z2814 63),Z6248,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z369,Z4040,Z7108,Z369⟩,⟨(R Z1310 u18 18),(R (R Z5150 u36 36) u100 100),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u44 Z2193 44),(R Z5739 u96 96),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3002,Z6444,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z647 79),(R Z4798 u86 86),Z7432,(R u79 Z647 79)⟩,⟨Z1503,(R (R (R Z5317 u36 36) u86 86) u100 100),Z1503,Z1503⟩,⟨Z2378,Z5860,Z2378,Z2378⟩,⟨Z3208,Z6590,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4921 u76 76) u86 86),Z7591,(R u79 Z793 79)⟩,⟨Z1817,(R (R Z5420 u90 90) u96 96),Z1817,Z1817⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6056 u70 70),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3412,Z6746,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3733,(R Z6979 u70 70),(R Z163 u36 36)⟩,⟨(R Z1180 u88 88),(R Z5049 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2110,(R Z5581 u90 90),Z2110,Z2110⟩,⟨Z2872,(R Z6294 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z434 65),(R Z4525 u96 96),Z7131,(R u65 Z434 65)⟩,⟨Z1390,Z5178,Z1390,Z1390⟩,⟨(R u44 Z2254 44),(R (R Z5763 u36 36) u100 100),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3050 127),Z6484,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z697,(R Z4838 u96 96),(R Z7503 u88 88),Z697⟩,⟨Z1519,(R Z5340 u86 86),Z1519,Z1519⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5947,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3233 63),Z6624,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z950,(R (R Z4951 u76 76) u86 86),Z7641,Z950⟩,⟨(R u38 Z1929 38),(R Z5463 u96 96),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2656,(R Z6080 u70 70),Z2656,Z2656⟩,⟨Z3501,Z6808,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3793,(R Z6999 u70 70),(R u65 Z233 65)⟩,⟨Z1197,(R Z5084 u86 86),Z1197,Z1197⟩,⟨(R u44 Z2140 44),Z5636,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R (R Z2910 u88 88) u128 128),(R Z6354 u88 88),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨Z482,(R (R Z4740 u76 76) u96 96),(R Z7308 u88 88),Z482⟩,⟨Z1409,(R Z5207 u86 86),Z1409,Z1409⟩,⟨Z2327,(R (R Z5779 u36 36) u100 100),Z2327,Z2327⟩,⟨Z3099,Z6524,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4865 u36 36) u100 100),(R Z7523 u88 88),(R u15 Z730 15)⟩,⟨Z1627,(R (R Z5369 u86 86) u96 96),Z1627,Z1627⟩,⟨(R u49 Z2511 49),Z5984,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R (R u127 Z3263 127) u128 128),Z6668,(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨Z980,(R (R Z4975 u76 76) u90 90),Z7677,Z980⟩,⟨(R u38 Z1948 38),Z5497,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R Z2696 u100 100),(R Z6114 u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3563,Z6845,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3587,Z6881,(R u1 Z5 1)⟩,⟨(R u82 Z998 82),(R (R (R Z4981 u36 36) u76 76) u100 100),Z7687,(R u82 Z998 82)⟩,⟨Z2002,Z5504,Z2002,Z2002⟩,⟨(R u49 Z2706 49),Z6124,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z249,Z3827,(R Z7014 u70 70),Z249⟩,⟨Z1202,Z5095,Z1202,Z1202⟩,⟨(R u44 Z2147 44),(R Z5658 u96 96),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u49 Z2926 49),(R Z6363 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z503,(R Z4747 u76 76),(R Z7318 u88 88),Z503⟩,⟨Z1414,(R Z5222 u90 90),Z1414,Z1414⟩,⟨Z2339,(R (R Z5784 u36 36) u100 100),Z2339,Z2339⟩,⟨(R Z3119 u128 128),Z6532,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u79 Z743 79),Z4881,(R Z7530 u88 88),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5375 u36 36) u86 86) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2522 49),Z5994,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3269 63),Z6695,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R Z6921 u70 70),(R u1 Z37 1)⟩,⟨Z1063,(R (R Z5010 u76 76) u96 96),Z7745,Z1063⟩,⟨(R u38 Z2032 38),(R Z5531 u90 90),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u38 Z2769 38),Z6160,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3876,(R Z7085 u88 88),(R u79 Z335 79)⟩,⟨Z1289,(R (R Z5128 u36 36) u100 100),Z1289,Z1289⟩,⟨Z2180,(R Z5726 u96 96),Z2180,Z2180⟩,⟨Z2978,(R Z6399 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R Z562 u76 76),(R Z4784 u86 86),Z7397,(R Z562 u76 76)⟩,⟨Z1482,(R (R Z5275 u36 36) u100 100),Z1482,Z1482⟩,⟨(R u38 Z2359 38),Z5839,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3165 127),Z6562,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4908 u76 76),(R Z7565 u88 88),(R u15 Z760 15)⟩,⟨Z1783,(R Z5404 u86 86),Z1783,Z1783⟩,⟨(R u49 Z2547 49),(R Z6038 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3352,(R (R Z6717 u70 70) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3686,(R (R Z6955 u70 70) u88 88),(R u65 Z115 65)⟩,⟨Z1096,(R Z5035 u76 76),Z7817,Z1096⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R (R Z5549 u36 36) u90 90) u100 100),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z2840 127),Z6256,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z397,(R (R (R Z4081 u36 36) u76 76) u100 100),Z7114,Z397⟩,⟨Z1366,(R (R Z5155 u36 36) u100 100),Z1366,Z1366⟩,⟨(R Z2236 u108 108),(R Z5744 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3013 u90 90),Z6455,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z659 79),Z4810,Z7446,(R u79 Z659 79)⟩,⟨Z1508,(R Z5326 u86 86),Z1508,Z1508⟩,⟨Z2387,Z5868,Z2387,Z2387⟩,⟨Z3213,Z6598,Z3213,Z3213⟩⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R Z4937 u76 76) u86 86),Z7610,(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨Z1911,(R Z5430 u90 90),Z1911,Z1911⟩,⟨(R u113 Z2621 113),(R Z6063 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3452,Z6777,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z173,Z3759,(R Z6984 u70 70),Z173⟩,⟨Z1186,(R Z5054 u76 76),Z1186,Z1186⟩,⟨Z2121,(R Z5604 u96 96),Z2121,Z2121⟩,⟨Z2882,Z6308,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4565 u36 36) u100 100),Z7148,(R u65 Z447 65)⟩,⟨Z1397,Z5191,Z1397,Z1397⟩,⟨(R u44 (R Z2264 u36 36) 44),(R (R Z5768 u36 36) u100 100),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3062 127),Z6491,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z710,(R Z4853 u96 96),(R Z7509 u88 88),Z710⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5352 u86 86) u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5959,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3239 63),Z6639,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z964 u81 81),(R Z4962 u76 76),Z7648,(R Z964 u81 81)⟩,⟨(R u38 Z1934 38),(R (R Z5469 u36 36) u100 100),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2671 u36 36),(R Z6092 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3521,Z6821,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R Z6886 u70 70),(R u65 Z19 65)⟩,⟨Z1005,(R Z4990 u76 76),Z7695,Z1005⟩,⟨Z2009,(R (R Z5510 u90 90) u96 96),Z2009,Z2009⟩,⟨(R u113 Z2731 113),Z6132,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u38 Z266 38),Z3832,(R Z7021 u70 70),(R u38 Z266 38)⟩,⟨Z1236,(R Z5103 u90 90),Z1236,Z1236⟩,⟨(R u44 Z2151 44),(R (R Z5665 u36 36) u100 100),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2943 113),(R Z6370 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4752 u86 86),Z7340,(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5231 u90 90),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2345,(R (R Z5788 u36 36) u100 100),Z2345,Z2345⟩,⟨Z3124,Z6538,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z747 79),Z4885,(R Z7542 u88 88),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5379 u36 36) u86 86) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2527 113),Z6008,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3273 63),Z6702,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R (R Z6932 u70 70) u88 88),(R u1 Z44 1)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R (R Z5015 u36 36) u76 76) u100 100),Z7751,(R (R Z1072 u81 81) u86 86)⟩,⟨Z2039,(R (R Z5536 u90 90) u96 96),Z2039,Z2039⟩,⟨(R Z2800 u102 102),Z6168,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3880,(R Z7093 u88 88),(R u79 Z344 79)⟩,⟨Z1295,(R (R (R Z5138 u36 36) u96 96) u100 100),Z1295,Z1295⟩,⟨(R Z2184 u108 108),(R Z5732 u96 96),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2988,Z6410,Z2988,Z2988⟩⟩,⟨⟨(R u44 Z585 44),(R (R (R Z4789 u36 36) u86 86) u100 100),(R Z7408 u88 88),(R u44 Z585 44)⟩,⟨Z1495,Z5299,Z1495,Z1495⟩,⟨Z2364,Z5849,Z2364,Z2364⟩,⟨Z3194,Z6567,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z764 15),(R Z4914 u76 76),Z7575,(R u15 Z764 15)⟩,⟨(R Z1789 u36 36),(R Z5412 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2570 113),(R Z6044 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3372,(R Z6723 u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3701,(R Z6969 u70 70),(R u65 Z126 65)⟩,⟨Z1154,(R Z5040 u76 76),Z1154,Z1154⟩,⟨Z2083,(R Z5569 u90 90),Z2083,Z2083⟩,⟨(R u127 Z2849 127),Z6280,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4179,Z7118,(R (R Z403 u70 70) u88 88)⟩,⟨Z1375,Z5167,Z1375,Z1375⟩,⟨Z2241,(R Z5748 u96 96),Z2241,Z2241⟩,⟨(R Z3017 u90 90),Z6462,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z688,(R Z4819 u90 90),(R Z7490 u88 88),Z688⟩,⟨Z1512,(R (R (R (R Z5330 u36 36) u86 86) u90 90) u100 100),Z1512,Z1512⟩,⟨(R Z2396 u102 102),Z5872,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3223,Z6604,Z3223,Z3223⟩⟩,⟨⟨Z917,(R (R (R Z4941 u76 76) u86 86) u96 96),Z7630,Z917⟩,⟨(R Z1920 u102 102),(R (R (R Z5454 u36 36) u96 96) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2632 113),(R Z6068 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,(R Z6794 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3764,(R Z6990 u70 70),(R (R Z191 u76 76) u100 100)⟩,⟨Z1190,(R Z5059 u90 90),Z1190,Z1190⟩,⟨Z2133,(R (R Z5610 u36 36) u100 100),Z2133,Z2133⟩,⟨Z2886,Z6314,Z2886,Z2886⟩⟩,⟨⟨Z455,Z4685,Z7159,Z455⟩,⟨Z1401,(R Z5196 u86 86),Z1401,Z1401⟩,⟨Z2295,(R (R Z5772 u36 36) u100 100),Z2295,Z2295⟩,⟨Z3082,Z6496,Z3082,Z3082⟩⟩,⟨⟨(R Z719 u70 70),(R Z4857 u96 96),(R Z7513 u88 88),(R Z719 u70 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5360 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2478,Z5970,Z2478,Z2478⟩,⟨(R u127 Z3255 127),Z6647,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z969 u81 81),(R (R Z4967 u76 76) u90 90),Z7658,(R Z969 u81 81)⟩,⟨(R u38 Z1938 38),Z5484,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2680,(R Z6098 u70 70),Z2680,Z2680⟩,⟨Z3538,Z6829,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R Z6891 u70 70),(R u65 Z24 65)⟩,⟨(R u82 Z1012 82),(R Z5001 u76 76),Z7710,(R u82 Z1012 82)⟩,⟨Z2019,(R Z5516 u90 90),Z2019,Z2019⟩,⟨(R u113 Z2739 113),Z6139,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3848,(R Z7035 u70 70),(R u15 Z308 15)⟩,⟨Z1274,(R Z5108 u90 90),Z1274,Z1274⟩,⟨Z2155,(R (R (R Z5710 u36 36) u96 96) u100 100),Z2155,Z2155⟩,⟨(R u113 Z2953 113),(R Z6380 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4760,Z7351,(R u15 Z518 15)⟩,⟨Z1447,(R Z5264 u96 96),Z1447,Z1447⟩,⟨(R u38 Z2350 38),Z5824,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3140 63),Z6546,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4891,(R Z7549 u88 88),(R u79 Z751 79)⟩,⟨Z1712,(R Z5391 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2534 113),Z6020,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,Z6707,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3665,(R Z6943 u70 70),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1079,(R (R (R Z5019 u36 36) u76 76) u100 100),Z7758,Z1079⟩,⟨(R u38 Z2046 38),(R (R Z5540 u90 90) u96 96),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6242,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z356,(R Z4008 u96 96),Z7097,Z356⟩,⟨Z1304,(R Z5146 u96 96),Z1304,Z1304⟩,⟨(R Z2188 u108 108),(R Z5736 u96 96),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2992,Z6423,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z634 15),(R Z4795 u86 86),Z7423,(R u15 Z634 15)⟩,⟨Z1500,(R Z5314 u86 86),Z1500,Z1500⟩,⟨(R u38 Z2368 38),Z5857,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3201,Z6580,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z768 15),(R Z4918 u76 76),Z7588,(R u15 Z768 15)⟩,⟨(R Z1813 u100 100),(R Z5416 u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6052 u70 70),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3395,(R Z6734 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3726,(R Z6974 u70 70),(R u65 Z130 65)⟩,⟨(R Z1176 u88 88),(R Z5045 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2105,(R Z5576 u90 90),Z2105,Z2105⟩,⟨Z2859,Z6290,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z414 1),(R Z4300 u86 86),Z7127,(R u1 Z414 1)⟩,⟨Z1387,Z5173,Z1387,Z1387⟩,⟨(R u44 Z2248 44),(R Z5752 u96 96),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3037 63),Z6478,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z694,Z4831,(R Z7500 u88 88),Z694⟩,⟨Z1516,(R (R Z5336 u86 86) u90 90),Z1516,Z1516⟩,⟨(R Z2400 u102 102),Z5911,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R Z3227 u128 128),Z6619,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨Z941,(R (R Z4948 u76 76) u86 86),Z7634,Z941⟩,⟨(R u38 Z1926 38),(R Z5460 u96 96),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2636 113),(R Z6076 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3467,(R Z6803 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3771,(R Z6995 u70 70),(R u1 Z201 1)⟩,⟨Z1194,(R (R Z5077 u86 86) u96 96),Z1194,Z1194⟩,⟨(R u44 Z2137 44),(R (R Z5615 u36 36) u100 100),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z2906 u128 128),Z6348,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z475,(R (R Z4735 u76 76) u86 86),Z7171,Z475⟩,⟨Z1406,(R Z5204 u86 86),Z1406,Z1406⟩,⟨Z2319,(R (R Z5776 u36 36) u100 100),Z2319,Z2319⟩,⟨(R u44 Z3088 44),Z6512,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R Z723 u70 70),(R (R Z4862 u36 36) u100 100),(R Z7520 u88 88),(R Z723 u70 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5366 u86 86) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2504 u128 128),Z5978,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R u127 Z3259 127),Z6663,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z977,(R (R Z4972 u76 76) u90 90),Z7669,Z977⟩,⟨(R u38 Z1942 38),Z5493,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2688,Z6108,Z2688,Z2688⟩,⟨Z3547,Z6840,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3632,(R Z6899 u70 70),(R u65 Z32 65)⟩,⟨Z1025,(R (R Z5006 u76 76) u96 96),Z7730,Z1025⟩,⟨Z2027,(R Z5520 u90 90),Z2027,Z2027⟩,⟨Z2753,Z6148,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z320 15),Z3866,(R Z7068 u88 88),(R u15 Z320 15)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5116 u96 96),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2169,(R (R (R Z5714 u36 36) u96 96) u100 100),Z2169,Z2169⟩,⟨Z2961,(R Z6391 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z551 79),Z4769,Z7361,(R u79 Z551 79)⟩,⟨Z1478,(R (R Z5270 u36 36) u100 100),Z1478,Z1478⟩,⟨Z2355,Z5833,Z2355,Z2355⟩,⟨(R u127 Z3154 127),Z6556,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4904 u76 76),(R Z7556 u88 88),(R u79 Z755 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5399 u86 86),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2542 49),Z6028,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,Z6712,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3675,(R (R Z6948 u70 70) u88 88),(R u1 Z91 1)⟩,⟨Z1086,(R Z5031 u76 76),Z7799,Z1086⟩,⟨Z2066,(R (R (R Z5545 u36 36) u90 90) u100 100),Z2066,Z2066⟩,⟨(R u63 Z2815 63),Z6250,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z372,(R Z4049 u76 76),Z7109,Z372⟩,⟨(R Z1314 u18 18),(R (R Z5151 u36 36) u100 100),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u44 Z2198 44),(R Z5740 u96 96),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3003,Z6446,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z648 79),Z4800,Z7434,(R u79 Z648 79)⟩,⟨Z1504,(R Z5320 u86 86),Z1504,Z1504⟩,⟨Z2380,Z5861,Z2380,Z2380⟩,⟨Z3209,Z6591,Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4923 u76 76) u90 90),Z7593,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1871,Z1871⟩,⟨Z2594,(R Z6058 u70 70),Z2594,Z2594⟩,⟨Z3417,Z6747,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3735,(R Z6980 u70 70),(R Z164 u36 36)⟩,⟨Z1181,(R Z5050 u76 76),Z1181,Z1181⟩,⟨Z2112,(R Z5583 u90 90),Z2112,Z2112⟩,⟨Z2874,(R Z6296 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z437 65),(R Z4527 u96 96),Z7133,(R u65 Z437 65)⟩,⟨Z1392,Z5179,Z1392,Z1392⟩,⟨(R u44 Z2255 44),(R (R Z5764 u36 36) u100 100),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3051 127),Z6486,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z703,Z4842,(R Z7504 u88 88),Z703⟩,⟨Z1520,(R (R Z5341 u86 86) u96 96),Z1520,Z1520⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5954 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3234 63),Z6626,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z951,(R (R Z4952 u76 76) u90 90),Z7642,Z951⟩,⟨(R u38 Z1930 38),(R (R Z5465 u36 36) u100 100),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2665,(R Z6087 u70 70),Z2665,Z2665⟩,⟨Z3505,Z6816,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3794,(R Z7000 u70 70),(R u65 Z237 65)⟩,⟨Z1198,(R Z5085 u86 86),Z1198,Z1198⟩,⟨Z2141,Z5639,Z2141,Z2141⟩,⟨(R (R Z2911 u88 88) u128 128),(R Z6356 u88 88),(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨Z483,(R (R (R Z4741 u36 36) u76 76) u100 100),(R Z7309 u88 88),Z483⟩,⟨Z1410,(R Z5211 u96 96),Z1410,Z1410⟩,⟨Z2328,(R (R Z5780 u36 36) u100 100),Z2328,Z2328⟩,⟨Z3101,Z6525,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4866 u36 36) u100 100),(R Z7524 u88 88),(R u15 Z732 15)⟩,⟨Z1628,(R (R Z5370 u86 86) u96 96),Z1628,Z1628⟩,⟨(R u49 Z2512 49),Z5988,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3265 63),Z6671,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z987,(R (R Z4976 u76 76) u90 90),Z7683,Z987⟩,⟨(R u38 Z1950 38),Z5499,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R Z2697 u100 100),(R Z6116 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3566,Z6846,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3589,Z6882,(R u1 Z9 1)⟩,⟨(R u82 Z999 82),(R Z4984 u76 76),Z7689,(R u82 Z999 82)⟩,⟨Z2004,Z5505,Z2004,Z2004⟩,⟨(R u49 Z2707 49),Z6128,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z261,Z3829,(R Z7015 u70 70),Z261⟩,⟨Z1204,Z5098,Z1204,Z1204⟩,⟨(R u44 Z2148 44),(R Z5659 u96 96),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u49 Z2929 49),(R Z6364 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4748 u76 76),Z7322,(R (R Z506 u76 76) u90 90)⟩,⟨Z1417,(R Z5223 u90 90),Z1417,Z1417⟩,⟨Z2342,(R (R Z5785 u36 36) u100 100),Z2342,Z2342⟩,⟨(R (R Z3120 u108 108) u128 128),Z6534,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z744 79),Z4882,(R Z7532 u88 88),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5376 u36 36) u86 86) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z5996,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3270 63),Z6696,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,(R Z6929 u70 70),(R u1 Z39 1)⟩,⟨Z1064,(R (R Z5011 u76 76) u96 96),Z7746,Z1064⟩,⟨(R u38 Z2033 38),(R (R (R (R Z5532 u36 36) u90 90) u96 96) u100 100),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u38 Z2773 38),Z6163,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3877,(R Z7087 u88 88),(R u79 Z340 79)⟩,⟨Z1291,Z5131,Z1291,Z1291⟩,⟨Z2181,(R Z5727 u96 96),Z2181,Z2181⟩,⟨Z2981,(R Z6400 u88 88),Z2981,Z2981⟩⟩,⟨⟨Z579,(R (R Z4785 u86 86) u90 90),(R Z7399 u88 88),Z579⟩,⟨Z1490,Z5292,Z1490,Z1490⟩,⟨Z2361,Z5841,Z2361,Z2361⟩,⟨(R u127 Z3166 127),Z6563,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4909 u76 76),(R Z7566 u88 88),(R u15 Z761 15)⟩,⟨(R Z1786 u36 36),(R Z5406 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2549 49),(R Z6040 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3355,(R Z6719 u70 70),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3688,(R (R Z6956 u70 70) u88 88),(R u65 Z116 65)⟩,⟨Z1129,(R Z5037 u76 76),Z7828,Z1129⟩,⟨(R Z2080 u102 102),(R (R (R Z5550 u36 36) u90 90) u100 100),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z2841 127),Z6260,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R (R Z4084 u36 36) u76 76) u100 100),Z7115,(R (R Z400 u70 70) u88 88)⟩,⟨Z1369,(R (R Z5156 u36 36) u100 100),Z1369,Z1369⟩,⟨(R Z2237 u108 108),(R Z5745 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3014 u90 90),Z6456,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z660 79),Z4811,Z7466,(R u79 Z660 79)⟩,⟨Z1509,(R (R Z5327 u86 86) u90 90),Z1509,Z1509⟩,⟨Z2390,Z5869,Z2390,Z2390⟩,⟨Z3220,Z6599,Z3220,Z3220⟩⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R Z4938 u76 76) u86 86) u90 90),Z7611,(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨Z1912,(R Z5432 u96 96),Z1912,Z1912⟩,⟨(R u113 Z2622 113),(R Z6064 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3455,(R Z6779 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z179,Z3761,(R Z6985 u70 70),Z179⟩,⟨Z1187,(R Z5055 u76 76),Z1187,Z1187⟩,⟨Z2122,(R Z5605 u96 96),Z2122,Z2122⟩,⟨Z2883,Z6310,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4576 u36 36) u100 100),Z7150,(R u65 Z449 65)⟩,⟨Z1398,(R Z5193 u86 86),Z1398,Z1398⟩,⟨(R u44 Z2265 44),(R (R Z5769 u36 36) u100 100),(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨(R u127 Z3063 127),Z6492,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z713,(R Z4854 u96 96),(R Z7510 u88 88),Z713⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R (R Z5353 u36 36) u86 86) u100 100),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5960,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),Z6640,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z965 u81 81),(R Z4964 u76 76),Z7649,(R Z965 u81 81)⟩,⟨(R u38 Z1935 38),(R (R Z5470 u36 36) u100 100),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R Z2672 u36 36),(R Z6094 u70 70),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3524,Z6822,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R (R Z6887 u70 70) u88 88),(R u65 Z20 65)⟩,⟨Z1006,(R (R Z4991 u76 76) u96 96),Z7696,Z1006⟩,⟨Z2010,(R (R (R Z5511 u36 36) u90 90) u100 100),Z2010,Z2010⟩,⟨(R u113 Z2732 113),Z6134,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3842,(R Z7026 u70 70),(R u38 Z267 38)⟩,⟨Z1259,(R (R Z5104 u90 90) u96 96),Z1259,Z1259⟩,⟨(R u44 Z2152 44),(R (R Z5671 u36 36) u100 100),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2946 113),(R Z6372 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4754 u90 90),Z7341,(R Z510 u90 90)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5234 u90 90),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2347,Z5817,Z2347,Z2347⟩,⟨(R u63 Z3127 63),Z6539,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4886,(R Z7544 u88 88),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5380 u36 36) u86 86) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2528 113),Z6015,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3274 63),Z6703,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R Z6934 u70 70),(R u65 Z63 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R (R Z5016 u36 36) u76 76) u100 100),Z7752,(R (R Z1074 u81 81) u86 86)⟩,⟨Z2040,(R (R Z5537 u90 90) u96 96),Z2040,Z2040⟩,⟨(R Z2801 u86 86),Z6234,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z346 79),Z3881,(R Z7094 u88 88),(R u79 Z346 79)⟩,⟨Z1298,(R Z5141 u96 96),Z1298,Z1298⟩,⟨(R Z2185 u108 108),(R Z5733 u96 96),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2989,Z6411,Z2989,Z2989⟩⟩,⟨⟨Z618,(R Z4792 u86 86),(R Z7409 u88 88),Z618⟩,⟨Z1496,Z5310,Z1496,Z1496⟩,⟨(R u38 Z2365 38),Z5851,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3195,Z6568,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z765 15),(R Z4915 u76 76),Z7577,(R u15 Z765 15)⟩,⟨Z1791,(R Z5413 u86 86),Z1791,Z1791⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z6046 u70 70) u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3378,(R Z6727 u70 70),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3703,(R Z6970 u70 70),(R u65 Z127 65)⟩,⟨Z1167,(R Z5042 u76 76),Z1167,Z1167⟩,⟨Z2084,(R Z5571 u90 90),Z2084,Z2084⟩,⟨(R u127 Z2850 127),Z6282,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4272 u86 86) u96 96),Z7120,(R Z404 u88 88)⟩,⟨Z1376,Z5169,Z1376,Z1376⟩,⟨(R u44 Z2243 44),(R Z5749 u96 96),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3018,Z6463,Z3018,Z3018⟩⟩,⟨⟨Z689,(R Z4822 u90 90),(R Z7491 u88 88),Z689⟩,⟨Z1513,(R (R Z5332 u86 86) u90 90),Z1513,Z1513⟩,⟨Z2397,Z5874,Z2397,Z2397⟩,⟨(R Z3224 u128 128),Z6608,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨Z922,(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100),Z7631,Z922⟩,⟨(R Z1922 u102 102),(R Z5456 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2633 113),(R Z6071 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3462,(R Z6795 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3765,(R Z6991 u70 70),(R (R Z192 u76 76) u100 100)⟩,⟨Z1191,Z5061,Z1191,Z1191⟩,⟨Z2134,(R (R Z5611 u36 36) u100 100),Z2134,Z2134⟩,⟨Z2888,Z6338,Z2888,Z2888⟩⟩,⟨⟨Z459,Z4693,Z7162,Z459⟩,⟨Z1402,(R (R Z5197 u86 86) u96 96),Z1402,Z1402⟩,⟨Z2300,(R (R Z5773 u36 36) u100 100),Z2300,Z2300⟩,⟨(R u44 Z3085 44),Z6500,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z720,(R Z4858 u96 96),(R Z7514 u88 88),Z720⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5362 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2495,Z5972,Z2495,Z2495⟩,⟨(R u127 Z3256 127),Z6651,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z970,(R (R (R Z4968 u76 76) u90 90) u96 96),Z7660,Z970⟩,⟨(R u38 Z1939 38),Z5486,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2682,(R Z6099 u70 70),Z2682,Z2682⟩,⟨Z3540,Z6836,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R Z6893 u70 70),(R u65 Z25 65)⟩,⟨Z1016,(R (R (R (R Z5002 u36 36) u76 76) u96 96) u100 100),Z7715,Z1016⟩,⟨Z2022,(R Z5517 u90 90),Z2022,Z2022⟩,⟨(R u113 Z2743 113),Z6140,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3854,(R Z7036 u70 70),(R u15 Z309 15)⟩,⟨Z1277,(R Z5111 u90 90),Z1277,Z1277⟩,⟨Z2156,(R (R (R Z5711 u36 36) u96 96) u100 100),Z2156,Z2156⟩,⟨(R u113 Z2955 113),(R Z6386 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z524 15),Z4761,Z7355,(R u15 Z524 15)⟩,⟨Z1452,(R Z5265 u96 96),Z1452,Z1452⟩,⟨Z2351,Z5827,Z2351,Z2351⟩,⟨(R u127 Z3151 127),Z6547,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4895,(R Z7550 u88 88),(R u79 Z752 79)⟩,⟨(R Z1736 u36 36),(R Z5392 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2537 113),Z6023,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,Z6708,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3666,(R Z6944 u70 70),(R u65 Z70 65)⟩,⟨Z1080,(R (R (R Z5020 u36 36) u76 76) u100 100),Z7764,Z1080⟩,⟨Z2050,(R (R Z5541 u90 90) u96 96),Z2050,Z2050⟩,⟨(R (R Z2805 u86 86) u102 102),Z6244,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z365,(R (R Z4012 u36 36) u100 100),Z7106,Z365⟩,⟨Z1307,(R Z5147 u96 96),Z1307,Z1307⟩,⟨Z2189,(R Z5737 u96 96),Z2189,Z2189⟩,⟨Z2994,Z6428,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z645 79),(R Z4796 u86 86),Z7424,(R u79 Z645 79)⟩,⟨Z1501,(R Z5315 u86 86),Z1501,Z1501⟩,⟨Z2375,Z5858,Z2375,Z2375⟩,⟨Z3202,Z6587,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z786 79),(R Z4919 u76 76),Z7589,(R u79 Z786 79)⟩,⟨(R Z1814 u100 100),(R Z5417 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2575 113),(R Z6054 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3397,Z6736,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z139,Z3729,(R Z6975 u70 70),Z139⟩,⟨(R Z1177 u88 88),(R Z5046 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2107,(R Z5578 u90 90),Z2107,Z2107⟩,⟨Z2866,Z6291,Z2866,Z2866⟩⟩,⟨⟨(R u1 Z415 1),Z4356,Z7129,(R u1 Z415 1)⟩,⟨Z1388,Z5174,Z1388,Z1388⟩,⟨(R u44 Z2249 44),(R (R Z5761 u36 36) u100 100),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3045 127),Z6480,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z695,Z4835,(R Z7501 u88 88),Z695⟩,⟨Z1517,(R (R Z5337 u86 86) u90 90),Z1517,Z1517⟩,⟨Z2401,Z5915,Z2401,Z2401⟩,⟨(R Z3229 u128 128),Z6620,(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩,⟨⟨Z948,(R (R Z4949 u76 76) u86 86),Z7636,Z948⟩,⟨(R u38 Z1927 38),(R Z5461 u96 96),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2645,(R Z6078 u70 70),Z2645,Z2645⟩,⟨Z3498,(R Z6804 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3773,(R Z6997 u70 70),(R u1 Z213 1)⟩,⟨Z1195,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1195,Z1195⟩,⟨(R u44 Z2138 44),Z5625,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R (R Z2907 u88 88) u128 128),(R Z6350 u88 88),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨Z478,(R (R Z4737 u76 76) u90 90),Z7172,Z478⟩,⟨Z1407,(R Z5205 u86 86),Z1407,Z1407⟩,⟨Z2321,(R (R Z5777 u36 36) u100 100),Z2321,Z2321⟩,⟨(R u44 Z3091 44),Z6519,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4863 u36 36) u100 100),(R Z7521 u88 88),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5367 u86 86) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2505 u108 108) u128 128),Z5980,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨(R u127 Z3260 127),Z6664,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z978,(R (R Z4973 u76 76) u90 90),Z7671,Z978⟩,⟨(R u38 Z1943 38),Z5495,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2691,Z6110,Z2691,Z2691⟩,⟨Z3553,Z6841,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3633,(R Z6900 u70 70),(R (R u65 Z34 65) u81 81)⟩,⟨Z1038,(R (R Z5007 u76 76) u96 96),Z7732,Z1038⟩,⟨Z2028,(R (R (R Z5522 u36 36) u90 90) u100 100),Z2028,Z2028⟩,⟨(R u38 Z2763 38),Z6155,(R u38 Z2763 38),(R u38 Z2763 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3868,Z7070,(R u79 Z328 79)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5120,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2170,(R (R (R Z5715 u36 36) u96 96) u100 100),Z2170,Z2170⟩,⟨Z2965,(R Z6392 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z555 79),(R Z4773 u96 96),Z7375,(R u79 Z555 79)⟩,⟨Z1479,(R (R Z5271 u36 36) u100 100),Z1479,Z1479⟩,⟨(R u38 Z2356 38),Z5835,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3162 127),Z6558,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4905 u76 76) u86 86),(R Z7562 u88 88),(R u79 Z757 79)⟩,⟨(R Z1762 u100 100),(R Z5400 u86 86),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2543 49),(R Z6030 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3327,(R Z6713 u70 70),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,(R (R Z6949 u70 70) u88 88),(R u1 Z92 1)⟩,⟨Z1090,(R Z5032 u76 76),Z7801,Z1090⟩,⟨Z2076,(R (R (R Z5546 u36 36) u90 90) u100 100),Z2076,Z2076⟩,⟨(R u63 Z2826 63),Z6252,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z377,(R Z4051 u76 76),Z7110,Z377⟩,⟨Z1341,(R (R Z5152 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2229,(R Z5741 u96 96),Z2229,Z2229⟩,⟨Z3005,Z6448,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z656 79),(R Z4802 u96 96),Z7435,(R u79 Z656 79)⟩,⟨Z1505,(R Z5323 u86 86),Z1505,Z1505⟩,⟨Z2381,Z5862,Z2381,Z2381⟩,⟨Z3210,Z6592,Z3210,Z3210⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4927 u36 36) u76 76) u100 100),Z7594,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1873 38),(R Z5424 u90 90),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2597 49),(R Z6059 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3418,Z6767,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3739,(R Z6981 u70 70),(R Z165 u36 36)⟩,⟨Z1183,(R Z5051 u76 76),Z1183,Z1183⟩,⟨Z2113,(R Z5585 u90 90),Z2113,Z2113⟩,⟨Z2875,Z6298,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z440 65),(R Z4540 u96 96),Z7135,(R u65 Z440 65)⟩,⟨Z1393,Z5180,Z1393,Z1393⟩,⟨(R u44 Z2258 44),(R (R Z5765 u36 36) u100 100),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3056 127),Z6487,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z704,(R (R (R Z4849 u36 36) u96 96) u100 100),(R Z7505 u88 88),Z704⟩,⟨Z1536,(R Z5345 u86 86),Z1536,Z1536⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5955 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3235 63),Z6627,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z952,(R (R Z4955 u76 76) u96 96),Z7644,Z952⟩,⟨(R u38 Z1931 38),(R (R Z5466 u36 36) u100 100),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2668 u36 36),(R Z6088 u70 70),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3506,Z6817,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3799,(R Z7009 u70 70),(R u65 Z238 65)⟩,⟨Z1199,(R Z5087 u86 86),Z1199,Z1199⟩,⟨Z2144,(R (R (R Z5653 u36 36) u96 96) u100 100),Z2144,Z2144⟩,⟨Z2912,(R Z6358 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z484,(R Z4744 u76 76),(R Z7310 u88 88),Z484⟩,⟨Z1411,(R (R Z5212 u36 36) u100 100),Z1411,Z1411⟩,⟨Z2329,(R (R Z5781 u36 36) u100 100),Z2329,Z2329⟩,⟨Z3106,Z6526,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4867 u36 36) u100 100),(R Z7527 u88 88),(R u15 Z734 15)⟩,⟨Z1629,(R (R Z5371 u86 86) u96 96),Z1629,Z1629⟩,⟨(R u49 Z2514 49),Z5990,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3266 63),Z6672,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z988,(R (R Z4977 u76 76) u90 90),Z7684,Z988⟩,⟨Z1977,Z5500,Z1977,Z1977⟩,⟨(R Z2698 u100 100),Z6119,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3572,Z6861,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3591,Z6883,(R u1 Z12 1)⟩,⟨(R u82 Z1000 82),(R Z4987 u76 76),Z7693,(R u82 Z1000 82)⟩,⟨Z2006,Z5506,Z2006,Z2006⟩,⟨(R u49 Z2719 49),Z6130,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u38 Z262 38),Z3830,(R Z7018 u70 70),(R u38 Z262 38)⟩,⟨Z1205,Z5099,Z1205,Z1205⟩,⟨(R u44 Z2149 44),(R Z5660 u96 96),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u49 Z2932 49),(R Z6366 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4749 u76 76),Z7330,(R Z507 u76 76)⟩,⟨Z1429,(R (R Z5224 u90 90) u96 96),Z1429,Z1429⟩,⟨Z2343,(R (R Z5786 u36 36) u100 100),Z2343,Z2343⟩,⟨(R (R Z3122 u108 108) u128 128),Z6535,(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z745 79),Z4883,(R Z7537 u88 88),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5377 u36 36) u86 86) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2525 113),Z6000,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3271 63),Z6699,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,(R Z6930 u70 70),(R u1 Z40 1)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R (R Z5013 u36 36) u76 76) u100 100),Z7747,(R (R Z1070 u81 81) u86 86)⟩,⟨(R u38 Z2034 38),(R (R Z5534 u90 90) u96 96),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2781,Z6164,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z341 79),Z3878,(R Z7088 u88 88),(R u79 Z341 79)⟩,⟨Z1292,Z5134,Z1292,Z1292⟩,⟨Z2182,(R Z5728 u96 96),Z2182,Z2182⟩,⟨Z2984,Z6402,Z2984,Z2984⟩⟩,⟨⟨(R u44 Z580 44),(R Z4787 u86 86),(R Z7400 u88 88),(R u44 Z580 44)⟩,⟨Z1492,Z5294,Z1492,Z1492⟩,⟨(R u38 Z2362 38),Z5843,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3175,Z6564,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4910 u76 76) u96 96),Z7567,(R u15 Z762 15)⟩,⟨(R Z1787 u36 36),(R Z5408 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2568 113),(R Z6042 u70 70),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3357,(R Z6720 u70 70),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3697,(R (R Z6957 u70 70) u88 88),(R u65 Z117 65)⟩,⟨Z1130,(R Z5038 u76 76),Z7832,Z1130⟩,⟨(R Z2081 u100 100),(R Z5567 u90 90),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z2846 127),Z6268,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z401 u70 70),(R Z4116 u76 76),Z7116,(R Z401 u70 70)⟩,⟨Z1370,Z5165,Z1370,Z1370⟩,⟨(R Z2238 u108 108),(R Z5746 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3015 u90 90),Z6458,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z671,(R (R Z4815 u90 90) u96 96),Z7486,Z671⟩,⟨Z1510,(R (R Z5328 u86 86) u90 90),Z1510,Z1510⟩,⟨Z2393,Z5870,Z2393,Z2393⟩,⟨Z3221,Z6600,Z3221,Z3221⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z4939 u76 76) u86 86),Z7616,(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R Z1918 u102 102),Z5440,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2623 113),(R Z6066 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3456,Z6781,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3762,(R Z6986 u70 70),(R Z188 u76 76)⟩,⟨Z1188,(R Z5056 u76 76),Z1188,Z1188⟩,⟨Z2130,(R Z5606 u96 96),Z2130,Z2130⟩,⟨Z2884,Z6311,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4580 u36 36) u100 100),Z7151,(R u65 Z450 65)⟩,⟨Z1399,(R (R Z5194 u86 86) u90 90),Z1399,Z1399⟩,⟨(R u44 (R Z2266 u36 36) 44),(R (R Z5770 u36 36) u100 100),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3068,Z6494,Z3068,Z3068⟩⟩,⟨⟨Z716,(R Z4855 u96 96),(R Z7511 u88 88),Z716⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z5356 u86 86),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨Z2454,Z5966,Z2454,Z2454⟩,⟨(R u127 Z3253 127),Z6643,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z966 u81 81),(R Z4965 u76 76),Z7650,(R Z966 u81 81)⟩,⟨(R u38 Z1936 38),(R (R Z5471 u36 36) u100 100),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2673 u36 36),(R Z6095 u70 70),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3525,Z6826,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R Z6889 u70 70),(R u65 Z21 65)⟩,⟨(R u82 Z1010 82),(R (R (R Z4992 u36 36) u76 76) u100 100),Z7703,(R u82 Z1010 82)⟩,⟨Z2015,(R Z5514 u90 90),Z2015,Z2015⟩,⟨(R u113 Z2733 113),Z6135,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z268,Z3843,(R Z7032 u70 70),Z268⟩,⟨Z1260,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1260,Z1260⟩,⟨Z2153,Z5694,Z2153,Z2153⟩,⟨(R u113 Z2947 113),(R Z6374 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4757 u96 96),Z7343,(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5237 u36 36) u100 100),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2348,Z5820,Z2348,Z2348⟩,⟨(R u63 Z3128 63),Z6540,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4887,(R Z7546 u88 88),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2530 113),Z6016,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,Z6704,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3661,(R Z6935 u70 70),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1075 u81 81),(R (R (R Z5017 u36 36) u76 76) u100 100),Z7753,(R Z1075 u81 81)⟩,⟨(R u38 Z2044 38),(R (R Z5538 u90 90) u96 96),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6238 u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z349,Z3885,Z7095,Z349⟩,⟨Z1300,(R Z5144 u96 96),Z1300,Z1300⟩,⟨(R Z2186 u108 108),(R Z5734 u96 96),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2990,Z6412,Z2990,Z2990⟩⟩,⟨⟨(R u15 Z621 15),(R Z4793 u86 86),(R Z7410 u88 88),(R u15 Z621 15)⟩,⟨Z1497,Z5311,Z1497,Z1497⟩,⟨(R u38 Z2366 38),Z5853,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3199,Z6575,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z766 15),(R Z4916 u76 76),Z7586,(R u15 Z766 15)⟩,⟨Z1808,(R Z5414 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2572 113),(R (R Z6047 u70 70) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3392,(R Z6728 u70 70),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3706,(R Z6971 u70 70),(R u65 Z128 65)⟩,⟨Z1168,(R Z5043 u76 76),Z1168,Z1168⟩,⟨Z2089,(R Z5572 u90 90),Z2089,Z2089⟩,⟨(R u127 Z2852 127),Z6284,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R (R Z4276 u36 36) u86 86) u100 100),Z7124,(R (R Z405 u70 70) u88 88)⟩,⟨Z1382,Z5171,Z1382,Z1382⟩,⟨(R u44 Z2245 44),(R Z5750 u96 96),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3025 63),Z6464,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z690,(R Z4823 u90 90),(R Z7494 u88 88),Z690⟩,⟨Z1514,(R (R Z5333 u86 86) u90 90),Z1514,Z1514⟩,⟨(R Z2398 u102 102),Z5883,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R Z3225 u128 128),Z6615,(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨Z939,(R (R Z4945 u76 76) u86 86),Z7632,Z939⟩,⟨Z1923,(R Z5458 u96 96),Z1923,Z1923⟩,⟨(R u113 Z2634 113),(R Z6072 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3464,(R Z6796 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3767,(R Z6993 u70 70),(R (R Z193 u76 76) u100 100)⟩,⟨Z1192,(R Z5073 u86 86),Z1192,Z1192⟩,⟨Z2135,(R (R Z5613 u36 36) u100 100),Z2135,Z2135⟩,⟨Z2891,Z6340,Z2891,Z2891⟩⟩,⟨⟨Z471,Z4724,Z7168,Z471⟩,⟨Z1404,(R (R (R Z5198 u36 36) u86 86) u100 100),Z1404,Z1404⟩,⟨Z2317,(R (R Z5774 u36 36) u100 100),Z2317,Z2317⟩,⟨Z3086,Z6503,Z3086,Z3086⟩⟩,⟨⟨(R Z721 u70 70),(R (R Z4860 u36 36) u100 100),(R Z7515 u88 88),(R Z721 u70 70)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R (R Z5363 u36 36) u86 86) u96 96) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z5974 u88 88),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨(R u127 Z3257 127),Z6659,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z975,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),Z7663,Z975⟩,⟨(R u38 Z1940 38),Z5490,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2684,(R Z6100 u70 70),Z2684,Z2684⟩,⟨Z3542,Z6837,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3619,(R Z6894 u70 70),(R u65 Z28 65)⟩,⟨(R Z1021 u88 88),(R (R Z5004 u76 76) u96 96),Z7716,(R Z1021 u88 88)⟩,⟨Z2024,(R Z5518 u90 90),Z2024,Z2024⟩,⟨(R u113 Z2744 113),Z6143,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3860,(R Z7054 u88 88),(R u15 Z315 15)⟩,⟨Z1280,(R Z5112 u90 90),Z1280,Z1280⟩,⟨Z2167,(R (R (R Z5712 u36 36) u96 96) u100 100),Z2167,Z2167⟩,⟨(R u113 Z2956 113),(R Z6388 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4765,Z7359,(R u15 Z531 15)⟩,⟨Z1470,(R Z5266 u96 96),Z1470,Z1470⟩,⟨Z2352,Z5830,Z2352,Z2352⟩,⟨(R u127 Z3152 127),Z6548,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4899,(R Z7551 u88 88),(R u79 Z753 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5397 u86 86),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6026,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3323,Z6710,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3670,(R (R Z6946 u70 70) u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1084,(R Z5029 u76 76),Z7766,Z1084⟩,⟨Z2064,(R (R (R Z5543 u36 36) u90 90) u100 100),Z2064,Z2064⟩,⟨Z2806,Z6246,Z2806,Z2806⟩⟩,⟨⟨Z366,Z4024,Z7107,Z366⟩,⟨(R Z1309 u18 18),(R (R Z5149 u36 36) u100 100),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u44 Z2191 44),(R Z5738 u96 96),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2997,Z6438,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z646 79),(R Z4797 u86 86),Z7430,(R u79 Z646 79)⟩,⟨Z1502,(R (R Z5316 u86 86) u96 96),Z1502,Z1502⟩,⟨Z2377,Z5859,Z2377,Z2377⟩,⟨Z3203,Z6588,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z788 79),(R Z4920 u76 76),Z7590,(R u79 Z788 79)⟩,⟨(R Z1815 u100 100),(R Z5418 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6055 u70 70),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3399,Z6737,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z158,Z3732,(R Z6978 u70 70),Z158⟩,⟨(R Z1179 u88 88),(R Z5047 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2108,(R Z5580 u90 90),Z2108,Z2108⟩,⟨Z2871,Z6292,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z426 1),Z4360,Z7130,(R u1 Z426 1)⟩,⟨Z1389,Z5175,Z1389,Z1389⟩,⟨(R u44 Z2252 44),(R (R Z5762 u36 36) u100 100),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3049 127),Z6482,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z696,Z4836,(R Z7502 u88 88),Z696⟩,⟨Z1518,(R (R Z5339 u86 86) u90 90),Z1518,Z1518⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5930,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3232 63),Z6623,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z949,(R (R Z4950 u76 76) u86 86),Z7640,Z949⟩,⟨(R u38 Z1928 38),(R Z5462 u96 96),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2647,(R Z6079 u70 70),Z2647,Z2647⟩,⟨Z3500,Z6807,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3774,(R Z6998 u70 70),(R u65 Z232 65)⟩,⟨Z1196,(R Z5081 u86 86),Z1196,Z1196⟩,⟨(R u44 Z2139 44),Z5635,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R (R Z2909 u88 88) u128 128),(R Z6352 u88 88),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨Z481,(R Z4738 u76 76),Z7296,Z481⟩,⟨Z1408,(R Z5206 u86 86),Z1408,Z1408⟩,⟨Z2326,(R (R Z5778 u36 36) u100 100),Z2326,Z2326⟩,⟨Z3093,Z6522,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4864 u36 36) u100 100),(R Z7522 u88 88),(R u15 Z728 15)⟩,⟨Z1617,(R (R Z5368 u86 86) u96 96),Z1617,Z1617⟩,⟨(R u49 Z2509 49),Z5982,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),Z6667,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z979,(R (R Z4974 u76 76) u90 90),Z7672,Z979⟩,⟨(R u38 Z1944 38),Z5496,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2694 u100 100),Z6112,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3560,Z6844,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3637,(R Z6917 u70 70),Z35⟩,⟨Z1046,(R (R Z5008 u76 76) u96 96),Z7741,Z1046⟩,⟨Z2029,(R Z5525 u90 90),Z2029,Z2029⟩,⟨(R u38 Z2767 38),Z6156,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3874,(R Z7083 u88 88),(R u79 Z331 79)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5125,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2172,(R (R (R Z5716 u36 36) u96 96) u100 100),Z2172,Z2172⟩,⟨Z2968,(R Z6394 u88 88),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4774 u36 36) u100 100),Z7381,(R u79 Z556 79)⟩,⟨Z1480,(R (R Z5273 u36 36) u100 100),Z1480,Z1480⟩,⟨(R u38 Z2357 38),Z5836,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3163 127),Z6559,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z758,(R Z4906 u76 76),(R Z7563 u88 88),Z758⟩,⟨(R Z1763 u102 102),(R Z5401 u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2544 49),(R Z6031 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3328,(R Z6715 u70 70),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3682,(R (R Z6951 u70 70) u88 88),(R u1 Z103 1)⟩,⟨Z1091,(R Z5033 u76 76),Z7813,Z1091⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R (R Z5547 u36 36) u90 90) u100 100),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z2834 127),Z6254,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z378,(R (R Z4077 u76 76) u96 96),Z7111,Z378⟩,⟨Z1343,(R (R Z5153 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2231,(R Z5742 u96 96),Z2231,Z2231⟩,⟨Z3008,Z6452,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4803 u36 36) u100 100),Z7441,(R u79 Z657 79)⟩,⟨Z1506,(R Z5324 u86 86),Z1506,Z1506⟩,⟨Z2384,Z5863,Z2384,Z2384⟩,⟨Z3211,Z6594,Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4933 u76 76),Z7595,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1886,(R Z5427 u90 90),Z1886,Z1886⟩,⟨(R u49 Z2598 49),(R Z6060 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3420,Z6768,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3756,(R Z6982 u70 70),(R Z166 u36 36)⟩,⟨Z1184,(R Z5052 u76 76),Z1184,Z1184⟩,⟨Z2115,(R (R (R Z5598 u36 36) u96 96) u100 100),Z2115,Z2115⟩,⟨Z2877,Z6300,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z441 65),(R Z4544 u96 96),Z7136,(R u65 Z441 65)⟩,⟨Z1394,Z5184,Z1394,Z1394⟩,⟨(R u44 Z2261 44),(R (R Z5766 u36 36) u100 100),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3057 127),Z6488,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z707,(R Z4851 u96 96),(R Z7506 u88 88),Z707⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R Z5349 u86 86),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5956 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3237 63),Z6628,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z953,(R (R (R Z4956 u36 36) u76 76) u100 100),Z7645,Z953⟩,⟨(R u38 Z1932 38),(R (R Z5467 u36 36) u100 100),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2669,(R Z6090 u70 70),Z2669,Z2669⟩,⟨Z3517,Z6818,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3800,(R Z7012 u70 70),(R u65 Z239 65)⟩,⟨Z1200,(R Z5088 u90 90),Z1200,Z1200⟩,⟨Z2145,(R Z5655 u96 96),Z2145,Z2145⟩,⟨(R u49 Z2920 49),(R Z6360 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z485,(R Z4745 u76 76),(R Z7311 u88 88),Z485⟩,⟨Z1412,Z5215,Z1412,Z1412⟩,⟨Z2330,(R (R Z5782 u36 36) u100 100),Z2330,Z2330⟩,⟨Z3112,Z6527,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z741 15),Z4876,(R Z7528 u88 88),(R u15 Z741 15)⟩,⟨Z1630,(R (R Z5372 u86 86) u96 96),Z1630,Z1630⟩,⟨(R u49 Z2515 49),Z5991,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3267 63),Z6691,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z989,(R (R Z4978 u76 76) u90 90),Z7685,Z989⟩,⟨Z1983,Z5502,Z1983,Z1983⟩,⟨(R Z2699 u100 100),Z6120,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3575,Z6867,Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33447 ok33447)
