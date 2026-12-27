import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s25968 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008908582051905594) (lf 57349) (lf 57349)) (node (lf 57727649128485) (lf 8855392010868080934952) (lf 57727649128485) (lf 57727649128485)) (node (lf 1495254456089575498) (lf 9002677715489687502856) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 112434676557187076642734132) (lf 990895278289027120) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1663115) (lf 7822284257551779889168) (lf 1663115) (lf 1663115)) (node (lf 62126769446929) (lf 1135012667535654964) (lf 62126769446929) (lf 62126769446929)) (node (lf 134704470319301) (lf 801722102901522452) (lf 134704470319301) (lf 134704470319301)) (node (lf 3162371) (lf 7453367414664683094076) (lf 3162371) (lf 3162371))) (node (node (lf 116558232961156) (lf 123151745187864) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524279119897) (lf 8855401031261475225664) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103322218715) (lf 1098968476816900132) (lf 139103322218715) (lf 139103322218715)) (lf 3547567)) (node (node (lf 1319067) (lf 1134992876326256668) (lf 1319067) (lf 1319067)) (node (lf 516151) (lf 909808494965243924) (lf 516151) (lf 516151)) (node (lf 66527500754985) (lf 909818391173873702) (lf 66527500754985) (lf 66527500754985)) (lf 3342709))) (node (node (node (lf 1409359877) (lf 1080987066810892384) (lf 1409359877) (lf 1409359877)) (node (lf 101166412497032) (lf 9298239969427482083368) (lf 101166412497032) (lf 101166412497032)) (node (lf 62127843434513) (lf 8707628889501600137224) (lf 62127843434513) (lf 62127843434513)) (node (lf 2039929) (lf 1062960569982206000) (lf 2039929) (lf 2039929))) (node (node (lf 5301985295) (lf 8855391997673941401616) (lf 5301985295) (lf 5301985295)) (node (lf 33538661834789) (lf 1008926169741606964) (lf 33538661834789) (lf 33538661834789)) (node (lf 118211661586583) (lf 8707745989688981749780) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178773) (lf 8707854098070271393852) (lf 3178773) (lf 3178773))) (node (node (lf 1677893641) (lf 981890277923356696) (lf 1677893641) (lf 1677893641)) (node (lf 136352328261800) (lf 8265105228598277226574) (lf 136352328261800) (lf 136352328261800)) (node (lf 778319) (lf 7453331372673524531236) (lf 778319) (lf 778319)) (lf 3359055)) (node (node (lf 6510092321) (lf 8855392004271011168284) (lf 6510092321) (lf 6510092321)) (node (lf 1663171) (lf 882798991828877354) (lf 1663171) (lf 1663171)) (node (lf 8389533805) (lf 1062942977795948586) (lf 8389533805) (lf 8389533805)) (lf 3383707))) (node (node (node (lf 1105927) (lf 7895909104260166680592) (lf 1105927) (lf 1105927)) (node (lf 4094042149) (lf 7822347324439237607470) (lf 4094042149) (lf 4094042149)) (node (lf 133605361377491) (lf 9002893888271801679880) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727329366109) (lf 828760193340211250) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10805715081) (lf 756690501989793816) (lf 10805715081) (lf 10805715081)) (node (lf 93091568025198314593337380) (lf 8855392018564662329398) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1549291054145634328) (lf 6936723459416915230756) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3326245) (lf 111057654382666) (lf 3326245) (lf 3326245))) (node (node (lf 14698111123) (lf 1135023662652096536) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026805) (lf 8855401042256591503444) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990887) (lf 1062939679261327396) (lf 1990887) (lf 1990887)) (lf 3277145)) (node (node (lf 3557105701) (lf 819747494782468136) (lf 3557105701) (lf 3557105701)) (node (lf 15503909063) (lf 990895278490615868) (lf 15503909063) (lf 15503909063)) (node (lf 7449731119) (lf 8707746001783609655338) (lf 7449731119) (lf 7449731119)) (lf 1134996726765027356))) (node (node (node (lf 9740061023700435124228) (lf 7822203192758487072784) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288719401) (lf 864791188308672564) (lf 3288719401) (lf 3288719401)) (node (lf 64327135158341) (lf 765693303735009300) (lf 64327135158341) (lf 64327135158341)) (node (lf 1007727) (lf 882806687403638840) (lf 1007727) (lf 1007727))) (node (node (lf 1220629) (lf 1080956277062172696) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 9298276008120105762874) (lf 1515577) (lf 1515577)) (node (lf 6510321755) (lf 765702101975515172) (lf 6510321755) (lf 6510321755)) (lf 3424567)) (node (node (lf 12684894365) (lf 7084306414808068325404) (lf 12684894365) (lf 12684894365)) (node (lf 4094074909) (lf 9150666042126304673878) (lf 4094074909) (lf 4094074909)) (node (lf 6778560549) (lf 882796790993518630) (lf 6778560549) (lf 6778560549)) (lf 3211625)) (node (node (lf 6715398561535624495238) (lf 7600923341861002149928) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129207314768011) (lf 111057654505546) (lf 129207314768011) (lf 129207314768011)) (node (lf 16443662547) (lf 1098976173398310960) (lf 16443662547) (lf 16443662547)) (lf 864786796906020910)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135012670153392192) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061833) (lf 8265105207707556298792) (lf 31339370061833) (lf 31339370061833)) (node (lf 100949364644900102929432590) (lf 6567779555349635563528) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104933028069) (lf 891820483057057840) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624369291) (lf 9150449830861283524624) (lf 13624369291) (lf 13624369291)) (node (lf 92487031319405306755432466) (lf 1080977167783411764) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510330671253) (lf 7231952420594004721684) (lf 121510330671253) (lf 121510330671253)) (node (lf 3285391) (lf 8707746011679214305340) (lf 3285391) (lf 3285391))) (node (node (lf 1677910035) (lf 864791188308672536) (lf 1677910035) (lf 1677910035)) (node (lf 66524279021593) (lf 9150593972437638709312) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103053766813) (lf 8117369123332002562084) (lf 139103053766813) (lf 139103053766813)) (lf 3293509)) (node (node (lf 1269903) (lf 9297996768450533867548) (lf 1269903) (lf 1269903)) (node (lf 11806208975238779568176) (lf 1062930883168428052) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 13282160193960349040680) (lf 1098969576328790054) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3449251))) (node (node (node (lf 4630683653) (lf 783705503086870544) (lf 4630683653) (lf 4630683653)) (node (lf 129205167055019) (lf 1080959575597154350) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192721) (lf 74772159791112) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121131065) (lf 129749620490288) (lf 8121131065) (lf 8121131065))) (node (node (lf 13892722831) (lf 8265105194513416765456) (lf 13892722831) (lf 13892722831)) (node (lf 64324987412517) (lf 1117015860944044084) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430027926) (lf 1062930883168305172) (lf 14430027926) (lf 14430027926)) (node (lf 3326229) (lf 9003074060844199149628) (lf 3326229) (lf 3326229))) (node (node (lf 84626873552489231146975240) (lf 1135012667535654936) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124558541550665754) (lf 8265123242996786741326) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101304993) (lf 8707709969688055742500) (lf 15101304993) (lf 15101304993)) (lf 3211601)) (node (node (lf 12953329809) (lf 8855446047466539712540) (lf 12953329809) (lf 12953329809)) (node (lf 15369674949) (lf 6375997488) (lf 15369674949) (lf 15369674949)) (node (lf 139104396091627) (lf 6936804527508742930474) (lf 139104396091627) (lf 139104396091627)) (lf 95668450738200))) (node (node (node (lf 9597689991) (lf 6420223621556246741008) (lf 9597689991) (lf 9597689991)) (node (lf 1351139265865973802) (lf 9298086850338686091310) (lf 1351139265865973802) (lf 1351139265865973802)) (node (lf 8043744303020015894674) (lf 8707854069482969071624) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 14020088513050138345532) (lf 8117414167024857743410) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5570207763) (lf 1008892084880637976) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796967) (lf 9150666024534118629430) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961290) (lf 7748380198661611896868) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3391789) (lf 1062960569982451786) (lf 3391789) (lf 3391789))) (node (node (lf 1286173) (lf 1117010363385823256) (lf 1286173) (lf 1286173)) (node (lf 4094124085) (lf 9150593983432754987092) (lf 4094124085) (lf 4094124085)) (node (lf 1990819) (lf 990882084955062308) (lf 1990819) (lf 1990819)) (lf 3490139)) (node (node (lf 125355399856260) (lf 963862685005807656) (lf 125355399856260) (lf 125355399856260)) (node (lf 1622212) (lf 990899676537126980) (lf 1622212) (lf 1622212)) (node (lf 62129722695729) (lf 93465468338218) (lf 62129722695729) (lf 62129722695729)) (lf 864783498371137576))) (node (node (node (lf 92918464454791) (lf 9150368766067990708240) (lf 92918464454791) (lf 92918464454791)) (node (lf 35737416622121) (lf 864793387331960884) (lf 35737416622121) (lf 35737416622121)) (node (lf 7852499029) (lf 801722100888240148) (lf 7852499029) (lf 7852499029)) (node (lf 14093861976347205419070) (lf 8707746009480191049784) (lf 14093861976347205419070) (lf 14093861976347205419070))) (node (node (lf 46732801155093) (lf 819750793317302296) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279136309) (lf 8265069192104676802624) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369947) (lf 9002776810074652622884) (lf 8389369947) (lf 8389369947)) (lf 3309881)) (node (node (lf 14832345237) (lf 8264898035527627112476) (lf 14832345237) (lf 14832345237)) (node (lf 106115557187741) (lf 9150666047623862812768) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443547845) (lf 1062940778772693030) (lf 16443547845) (lf 16443547845)) (lf 3342697)) (node (node (lf 1384489) (lf 8265006128515753967656) (lf 1384489) (lf 1384489)) (node (lf 1053962173196812426) (lf 115455701016658) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2007157) (lf 909828284765110320) (lf 2007157) (lf 2007157)) (lf 1080959579020197934)))) (node (node (node (node (lf 1335429) (lf 1008919577168183374) (lf 1335429) (lf 1335429)) (node (lf 101716168335525) (lf 8265123222106065813544) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893189774) (lf 738665112659066888) (lf 13893189774) (lf 13893189774)) (node (lf 9298276040563618513108) (lf 107759119401008) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 85771571773572) (lf 8043708236831480463376) (lf 85771571773572) (lf 85771571773572)) (node (lf 837769598262853778) (lf 981901273039798324) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 990909030104334484) (lf 9002839851673342902292) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3211529) (lf 8707773033276978577468) (lf 3211529) (lf 3211529))) (node (node (lf 5838921751) (lf 1116992771199516696) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184567) (lf 9298276011418640646208) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103053717661) (lf 6936804524210208047140) (lf 139103053717661) (lf 139103053717661)) (lf 3227975)) (node (node (lf 2214830097) (lf 9298023790048298139676) (lf 2214830097) (lf 2214830097)) (node (lf 12953559225) (lf 909817291058266148) (lf 12953559225) (lf 12953559225)) (node (lf 1925227) (lf 1098969576328986662) (lf 1925227) (lf 1925227)) (lf 3375485))) (node (node (node (lf 11074084997) (lf 927820693310210064) (lf 11074084997) (lf 11074084997)) (node (lf 1053937981793255562) (lf 8855274920576303972398) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102157552558725185994768402) (lf 9002812823478508863496) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712106168) (lf 1098993765584617520) (lf 16712106168) (lf 16712106168))) (node (node (lf 13892706439) (lf 8265123208911926280208) (lf 13892706439) (lf 13892706439)) (node (lf 64325524332597) (lf 1135043453861691444) (lf 64325524332597) (lf 64325524332597)) (node (lf 8120967255) (lf 990873288862040084) (lf 8120967255) (lf 8120967255)) (node (lf 3473693) (lf 8117513256112264724548) (lf 3473693) (lf 3473693))) (node (node (lf 3959660571) (lf 1008919572671741976) (lf 3959660571) (lf 3959660571)) (node (lf 103916399583387) (lf 8855446074954330406990) (lf 103916399583387) (lf 103916399583387)) (node (lf 942183) (lf 882795693897973796) (lf 942183) (lf 942183)) (lf 3162451)) (node (node (lf 319523) (lf 7084333443002902364200) (lf 319523) (lf 319523)) (node (lf 56630151012359) (lf 129749620613168) (lf 56630151012359) (lf 56630151012359)) (node (lf 131957302051044) (lf 9002839863767970807850) (lf 131957302051044) (lf 131957302051044)) (lf 117660831105048))) (node (node (node (lf 11208351879) (lf 8855193839290336739344) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122169870) (lf 9150539919346505515054) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1744981) (lf 6567779561946705330196) (lf 1744981) (lf 1744981)) (node (lf 16980549821) (lf 9003001997752602951730) (lf 16980549821) (lf 16980549821))) (node (node (lf 12013707411) (lf 819747494782369816) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 8855301948771138011194) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 9002758795676143108132) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277107) (lf 129749620686928) (lf 3277107) (lf 3277107))) (node (node (lf 10478164998020239958042) (lf 1135026961187029016) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8389107771) (lf 9298276022413756923988) (lf 8389107771) (lf 8389107771)) (node (lf 7852597349) (lf 1098968476817358884) (lf 7852597349) (lf 7852597349)) (lf 3473761)) (node (node (lf 88859811084653856798556166) (lf 1134999473396023336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1622152) (lf 909835982755938374) (lf 1622152) (lf 1622152)) (node (lf 13577312605488510795824) (lf 1062942977796407338) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 1008898686447255592))) (node (node (node (lf 9731907717) (lf 954842291477315600) (lf 9731907717) (lf 9731907717)) (node (lf 62125695688721) (lf 1008908577555300404) (lf 62125695688721) (lf 62125695688721)) (node (lf 7852433429) (lf 81369229557780) (lf 7852433429) (lf 7852433429)) (node (lf 2072769) (lf 990893079265935416) (lf 2072769) (lf 2072769))) (node (node (lf 83418980840614172431630340) (lf 1008901980485435416) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772715033) (lf 7896161332227578953792) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389402717) (lf 882795691481890852) (lf 8389402717) (lf 8389402717)) (lf 3522875)) (node (node (lf 270363) (lf 7822203199355556839452) (lf 270363) (lf 270363)) (node (lf 105565801365660) (lf 945830694914506760) (lf 105565801365660) (lf 105565801365660)) (node (lf 1892455) (lf 828753596270444582) (lf 1892455) (lf 1892455)) (lf 3457393)) (node (node (lf 57727112241189) (lf 7822347321140702724136) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315529803) (lf 1062970465587028060) (lf 7315529803) (lf 7315529803)) (node (lf 68727597867061) (lf 101162049536048) (lf 68727597867061) (lf 68727597867061)) (lf 102265520603188)))) (node (node (node (node (lf 1335435) (lf 1008923975214694486) (lf 1335435) (lf 1335435)) (node (lf 828755251310133384) (lf 8855446054063609479208) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7583965263) (lf 6936723444023752441864) (lf 7583965263) (lf 7583965263)) (node (lf 1135041812513980628) (lf 108858631045168) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10470113412) (lf 9298086833846011674640) (lf 10470113412) (lf 10470113412)) (node (lf 33538930286643) (lf 1135023662652096564) (lf 33538930286643) (lf 33538930286643)) (node (lf 1098999269653250196) (lf 9002857866071852417044) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3408145) (lf 1062952873400860732) (lf 3408145) (lf 3408145))) (node (node (lf 14429642887) (lf 1135009369000722456) (lf 14429642887) (lf 14429642887)) (node (lf 1116998273120780456) (lf 8855392031758801862734) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1135030266232471708) (lf 8707691955289546227748) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3162443)) (node (node (lf 4362346521) (lf 8265069172313467502620) (lf 4362346521) (lf 4362346521)) (node (lf 614467) (lf 1062939679261450276) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 891806189405732906) (lf 15906726059) (lf 15906726059)) (lf 3473789))) (node (node (node (lf 1613957) (lf 1080943082922508304) (lf 1613957) (lf 1613957)) (node (lf 7315267627) (lf 8265006131814288850990) (lf 7315267627) (lf 7315267627)) (node (lf 133605092925651) (lf 846751502105542664) (lf 133605092925651) (lf 133605092925651)) (node (lf 8389615675) (lf 129749620686896) (lf 8389615675) (lf 8389615675))) (node (node (lf 44533509398537) (lf 9298167898639304491024) (lf 44533509398537) (lf 44533509398537)) (node (lf 33538661720085) (lf 8855301946572114755638) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510256153) (lf 6272640672762163413028) (lf 6510256153) (lf 6510256153)) (node (lf 3178789) (lf 1062957271447568452) (lf 3178789) (lf 3178789))) (node (node (lf 10537361547) (lf 963886874261880856) (lf 10537361547) (lf 10537361547)) (node (lf 103366643826842) (lf 9298239990318203011150) (lf 103366643826842) (lf 103366643826842)) (node (lf 1990885) (lf 8117477209723059650596) (lf 1990885) (lf 1990885)) (lf 3424599)) (node (node (lf 1368227) (lf 8264925063722461151272) (lf 1368227) (lf 1368227)) (node (lf 12027736550504384708614) (lf 990889780932476978) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211051) (lf 846770193803214890) (lf 7584211051) (lf 7584211051)) (lf 783715955829489692))) (node (node (node (lf 13356032135) (lf 6715398548333900709904) (lf 13356032135) (lf 13356032135)) (node (lf 11745444006) (lf 8855446057362144362542) (lf 11745444006) (lf 11745444006)) (node (lf 5704933397) (lf 738671709728833556) (lf 5704933397) (lf 5704933397)) (node (lf 139104664527037) (lf 846777891995222072) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12013756563) (lf 954855485616750616) (lf 12013756563) (lf 12013756563)) (node (lf 101167352135846) (lf 8855392020763685584954) (lf 101167352135846) (lf 101167352135846)) (node (lf 120960977551514) (lf 6936741473815424745508) (lf 120960977551514) (lf 120960977551514)) (node (lf 3391797) (lf 1062964968028962898) (lf 3391797) (lf 3391797))) (node (node (lf 12684861595) (lf 1117024657037197336) (lf 12684861595) (lf 12684861595)) (node (lf 68723839311925) (lf 9298140915524447191126) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315693637) (lf 8707628905994274553894) (lf 7315693637) (lf 7315693637)) (lf 3162467)) (node (node (lf 127005338443943) (lf 7084387486198430908456) (lf 127005338443943) (lf 127005338443943)) (node (lf 99740291233317385788735498) (lf 1062958370959122502) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679251) (lf 97861903990832) (lf 7852679251) (lf 7852679251)) (lf 1116985077504344104))) (node (node (node (lf 5033517067) (lf 8855256889685120040976) (lf 5033517067) (lf 5033517067)) (node (lf 4362477585) (lf 954868679756480564) (lf 4362477585) (lf 4362477585)) (node (lf 64327135043605) (lf 1062930883168043028) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974497) (lf 9002956965054864048184) (lf 1974497) (lf 1974497))) (node (node (lf 117108525670533) (lf 100059182432280) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953542169) (lf 9150539929242110165056) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241820701) (lf 945846087204601892) (lf 6241820701) (lf 6241820701)) (lf 3440961)) (node (node (lf 221199) (lf 954848888547082268) (lf 221199) (lf 221199)) (node (lf 138551150198940) (lf 1098953083654496264) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047274535) (lf 8707709970787567370278) (lf 7047274535) (lf 7047274535)) (lf 3178869)) (node (node (lf 57728185999399) (lf 9150512894450206359592) (lf 57728185999399) (lf 57728185999399)) (node (lf 6241787973) (lf 1099008059235991647) (lf 6241787973) (lf 6241787973)) (node (lf 112434676557187077582389332) (lf 891816085010481200) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 136350381572148))))) (node (node (node (node (node (lf 155653) (lf 1080966176089964602) (lf 155653) (lf 155653)) (node (lf 31338833158153) (lf 9150539916047970631720) (lf 31338833158153) (lf 31338833158153)) (node (lf 1495254456089526340) (lf 6125057697579801018376) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 139104933028083) (lf 103361072824368) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476787339) (lf 7896071233846752313360) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 954876376337989684) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 801722104512135188) (lf 117112149942421) (lf 117112149942421)) (node (lf 3187075) (lf 882808886426894396) (lf 3187075) (lf 3187075))) (node (node (lf 954848892909928580) (lf 131948911951896) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737953443865) (lf 9150548936441364922432) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709890977949) (lf 6789203550022498926628) (lf 123709890977949) (lf 123709890977949)) (lf 3178821)) (node (node (lf 1319063) (lf 7084387479601361141788) (lf 1319063) (lf 1319063)) (node (lf 516143) (lf 945837291984273428) (lf 516143) (lf 516143)) (node (lf 62129454227497) (lf 8707773021182350671910) (lf 62129454227497) (lf 62129454227497)) (lf 3252619))) (node (node (node (lf 2483101701) (lf 1117015863829921888) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 9298275998224501112872) (lf 1400875) (lf 1400875)) (node (lf 7584096337) (lf 828737101985349640) (lf 7584096337) (lf 7584096337)) (node (lf 66528440295481) (lf 115454224498736) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 9731956875) (lf 9150539902853831098384) (lf 9731956875) (lf 9731956875)) (node (lf 33538661834773) (lf 1117012562409111604) (lf 33538661834773) (lf 33538661834773)) (node (lf 14430126278) (lf 9002893894868871446548) (lf 14430126278) (lf 14430126278)) (node (lf 3195157) (lf 9003002003250161090620) (lf 3195157) (lf 3195157))) (node (node (lf 3825410069) (lf 1008911876090232856) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 8855401038958056620110) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 846766895268331556) (lf 1843297) (lf 1843297)) (lf 3457359)) (node (node (lf 10805813393) (lf 9298113862040845713436) (lf 10805813393) (lf 10805813393)) (node (lf 1728707) (lf 107758515421232) (lf 1728707) (lf 1728707)) (node (lf 8389533805) (lf 1098971775351783466) (lf 8389533805) (lf 8389533805)) (lf 3408255))) (node (node (node (lf 2617319431) (lf 8264843985735028801552) (lf 2617319431) (lf 2617319431)) (node (lf 7315267621) (lf 8043708253324154880046) (lf 7315267621) (lf 7315267621)) (node (lf 120410953375891) (lf 74773770665992) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727329366077) (lf 8707691962986127622194) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 87970662170760) (lf 85765396856856) (lf 87970662170760) (lf 87970662170760)) (node (lf 93091568025198314593337364) (lf 9150539923744552026166) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1549304248285167640) (lf 7231871364596804927524) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 3162407) (lf 1098989367538090058) (lf 3162407) (lf 3162407))) (node (node (lf 12550627467) (lf 981902372551442456) (lf 12550627467) (lf 12550627467)) (node (lf 4362575931) (lf 9150548947436481200212) (lf 4362575931) (lf 4362575931)) (node (lf 1892515) (lf 1098968476817162276) (lf 1892515) (lf 1892515)) (lf 3293529)) (node (node (lf 88255274414891845003001860) (lf 864783491727261736) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14430036103) (lf 891820484734795844) (lf 14430036103) (lf 14430036103)) (node (lf 1974385) (lf 9002893906963499352106) (lf 1974385) (lf 1974385)) (lf 783718705078321192))) (node (node (node (lf 9740061028098481635332) (lf 7895990169053459496976) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4362477615) (lf 954863182198259764) (lf 4362477615) (lf 4362477615)) (node (lf 46734814781461) (lf 6936741465019331723284) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007711) (lf 7748515317645549535288) (lf 1007711) (lf 1007711))) (node (node (lf 15944596496389) (lf 1116985074618007576) (lf 15944596496389) (lf 15944596496389)) (node (lf 35737953558581) (lf 7822347334334842257472) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725987057755) (lf 8117333094534983532580) (lf 68725987057755) (lf 68725987057755)) (lf 3522871)) (node (node (lf 14832378013) (lf 7822176177757792567324) (lf 14832378013) (lf 14832378013)) (node (lf 8389107765) (lf 9298239994716249522262) (lf 8389107765) (lf 8389107765)) (node (lf 16443613413) (lf 909818389160394790) (lf 16443613413) (lf 16443613413)) (lf 3228009)) (node (node (lf 8486285992611741450374) (lf 7822284270745919422504) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173398212802) (lf 1062960569982378058) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16443662515) (lf 846777889042399280) (lf 16443662515) (lf 16443662515)) (lf 927837191689322542)))) (node (node (node (node (lf 1106053) (lf 954876381639639118) (lf 1106053) (lf 1106053)) (node (lf 57728186064937) (lf 8855401018067335692328) (lf 57728186064937) (lf 57728186064937)) (node (lf 113813078204559) (lf 6789140484234552836104) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028053) (lf 909834881834975280) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13624500363) (lf 9298023783451228373008) (lf 13624500363) (lf 13624500363)) (node (lf 102816619585683) (lf 1117005965339246644) (lf 102816619585683) (lf 102816619585683)) (node (lf 134705007206549) (lf 828743700665794580) (lf 134705007206549) (lf 134705007206549)) (node (lf 3350935) (lf 891816085681651772) (lf 3350935) (lf 3350935))) (node (node (lf 1677910023) (lf 954863182198259736) (lf 1677910023) (lf 1677910023)) (node (lf 94298575369917379513745432) (lf 9298167925027583557696) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 139103322218709) (lf 801730900605157412) (lf 139103322218709) (lf 139103322218709)) (lf 3342661)) (node (node (lf 1237135) (lf 7822284264148849655836) (lf 1237135) (lf 1237135)) (node (lf 11806208975238779568160) (lf 1098959680724262932) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282196222757368004648) (lf 945847188192903206) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3539321))) (node (node (node (lf 4630814725) (lf 79168327057424) (lf 4630814725) (lf 4630814725)) (node (lf 129204361715851) (lf 1116988373152989230) (lf 129204361715851) (lf 129204361715851)) (node (lf 12396716473473078771728) (lf 74773770403848) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8121032761) (lf 134148203872304) (lf 8121032761) (lf 8121032761))) (node (node (lf 11745222795) (lf 8855401004873196158992) (lf 11745222795) (lf 11745222795)) (node (lf 64324987412501) (lf 1135030259721961524) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510272597) (lf 1098959680724140052) (lf 6510272597) (lf 6510272597)) (node (lf 3424537) (lf 909834883848290372) (lf 3424537) (lf 3424537))) (node (node (lf 1269787) (lf 954876376337989656) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 8855419053356566134862) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101296800) (lf 9002857874867945439268) (lf 15101296800) (lf 15101296800)) (lf 3244369)) (node (node (lf 15100813457) (lf 9150666010240467468316) (lf 15100813457) (lf 15100813457)) (node (lf 14295801989) (lf 115455096930352) (lf 14295801989) (lf 14295801989)) (node (lf 139104396091621) (lf 7231952432688632627242) (lf 139104396091621) (lf 139104396091621)) (lf 10939170840))) (node (node (node (lf 10134560903) (lf 7084306408210998558736) (lf 10134560903) (lf 10134560903)) (node (lf 1351139265865973796) (lf 7896161322331974303790) (lf 1351139265865973796) (lf 1351139265865973796)) (node (lf 8929188018558074372242) (lf 1062924286098735112) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 14020088509751603462204) (lf 8707709977384637136946) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 5570453523) (lf 1080949679992307736) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855654) (lf 7822284280641524072506) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357895706) (lf 8117315080136474017828) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3457325) (lf 990907372917112912) (lf 3457325) (lf 3457325))) (node (node (lf 51131384569877) (lf 1135024762163740696) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064504349) (lf 9298167936022699835476) (lf 33539064504349) (lf 33539064504349)) (node (lf 8929278100447367282850) (lf 8707854084876131860516) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3318163)) (node (node (lf 1368103) (lf 1008898681950601256) (lf 1368103) (lf 1368103)) (node (lf 13289160840) (lf 107759119622212) (lf 13289160840) (lf 13289160840)) (node (lf 62129722499121) (lf 1062942977796210730) (lf 62129722499121) (lf 62129722499121)) (lf 954855490918711336))) (node (node (node (lf 9731907719) (lf 9297942718657935556624) (lf 9731907719) (lf 9731907719)) (node (lf 62125695688745) (lf 927843783054671924) (lf 62125695688745) (lf 62125695688745)) (node (lf 6241820693) (lf 828743699055116308) (lf 6241820693) (lf 6241820693)) (node (lf 2072825) (lf 9002893914660080746552) (lf 2072825) (lf 2072825))) (node (node (lf 46732801187861) (lf 837765192095219736) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558569) (lf 8855365002464456196160) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241869853) (lf 801730896981262372) (lf 6241869853) (lf 6241869853)) (lf 3359035)) (node (node (lf 121508719730837) (lf 8855193845887406506012) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472891) (lf 9298240000213807661152) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443547813) (lf 1098969576328527910) (lf 16443547813) (lf 16443547813)) (lf 3285391)) (node (node (lf 26940786663461) (lf 8855301938875533361192) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058124478159274122) (lf 1062964968028889170) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528306159669) (lf 101160438923312) (lf 66528306159669) (lf 66528306159669)) (lf 1116988376039227438)))) (node (node (node (node (lf 1138823) (lf 1008919579315667022) (lf 1138823) (lf 1138823)) (node (lf 92919941079177) (lf 8855419032465845207080) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893157006) (lf 8707601867903835865096) (lf 13893157006) (lf 13893157006)) (node (lf 1135043461982863588) (lf 1062957271447273520) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85771571773572) (lf 8265069165716397735952) (lf 85771571773572) (lf 85771571773572)) (node (lf 1089973376620322978) (lf 1008922871206674484) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1098999269653364884) (lf 7231970434992514236436) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3293449) (lf 945859281344397372) (lf 3293449) (lf 3293449))) (node (node (lf 12282159251) (lf 1135007169977434136) (lf 12282159251) (lf 12282159251)) (node (lf 136901614297257) (lf 7896161339924160348238) (lf 136901614297257) (lf 136901614297257)) (node (lf 1135030266232520916) (lf 7231952429390097743908) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3260743)) (node (node (lf 4362346525) (lf 7822347314543632957468) (lf 4362346525) (lf 4362346525)) (node (lf 106115490054304) (lf 945846088077295652) (lf 106115490054304) (lf 106115490054304)) (node (lf 7315742795) (lf 828755793683021866) (lf 7315742795) (lf 7315742795)) (lf 3391869))) (node (node (node (lf 13221568645) (lf 954842291477086224) (lf 13221568645) (lf 13221568645)) (node (lf 1053944578863022218) (lf 7600923345159537033262) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102158438002440724053245970) (lf 828737103596027912) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389615731) (lf 120953259130928) (lf 8389615731) (lf 8389615731))) (node (node (lf 13892968591) (lf 9298140877041540218896) (lf 13892968591) (lf 13892968591)) (node (lf 31339638464533) (lf 7600923349557583544374) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510272537) (lf 9003001981259928535060) (lf 6510272537) (lf 6510272537)) (node (lf 3490077) (lf 945863680867319876) (lf 3490077) (lf 3490077))) (node (node (lf 6107144219) (lf 1080977167783411736) (lf 6107144219) (lf 6107144219)) (node (lf 102816351084699) (lf 9150593980134220103758) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 8707745998485074772004) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195219)) (node (node (lf 352291) (lf 7600842277067709333544) (lf 352291) (lf 352291)) (node (lf 12027736550504854511682) (lf 134148203995184) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 138554573168874) (lf 7231970447087142141994) (lf 138554573168874) (lf 138554573168874)) (lf 123156241842200))) (node (node (node (lf 13355835527) (lf 9150341744470226436112) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122137102) (lf 9298113871936450363438) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6241820755) (lf 6789140490831622602772) (lf 6241820755) (lf 6241820755)) (node (lf 16980484285) (lf 1062947375842918450) (lf 16980484285) (lf 16980484285))) (node (node (lf 14161191059) (lf 837761893560287256) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 9298023806540972556346) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 765702099828031524) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309875) (lf 134148204068944) (lf 3309875) (lf 3309875))) (node (node (lf 10478164998020038606868) (lf 1080987063388209176) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 68723570860061) (lf 8265123247394833252438) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258181) (lf 9003074047650059616292) (lf 7047258181) (lf 7047258181)) (lf 3490145)) (node (node (lf 88859811120682653817520134) (lf 7084369471799921393704) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1605768) (lf 945864779774967878) (lf 1605768) (lf 1605768)) (node (lf 13577312605488242360368) (lf 828760191729549360) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 1008898681950724136))) (node (node (node (lf 11342520453) (lf 1008885487811067920) (lf 11342520453) (lf 11342520453)) (node (lf 4362477609) (lf 1080966172666970164) (lf 4362477609) (lf 4362477609)) (node (lf 64327672045637) (lf 945837291111579668) (lf 64327672045637) (lf 64327672045637)) (node (lf 2040049) (lf 101162049732664) (lf 2040049) (lf 2040049))) (node (node (lf 83418980840616371454885892) (lf 1080959575597105176) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524279136297) (lf 8043735284817523802176) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510321693) (lf 891802890870849572) (lf 6510321693) (lf 6510321693)) (lf 3350935)) (node (node (lf 270359) (lf 8855220867485170778140) (lf 270359) (lf 270359)) (node (lf 138551351550138) (lf 990866691188293640) (lf 138551351550138) (lf 138551351550138)) (node (lf 7449944167) (lf 828753597881057318) (lf 7449944167) (lf 7449944167)) (lf 3482023)) (node (node (lf 31339370061863) (lf 8043708250025619996712) (lf 31339370061863) (lf 31339370061863)) (node (lf 6241738821) (lf 1098999263142862940) (lf 6241738821) (lf 6241738821)) (node (lf 66528305913909) (lf 1062950674377408560) (lf 66528305913909) (lf 66528305913909)) (lf 105564055535668)))) (node (node (node (node (lf 1335443) (lf 1008923977362178134) (lf 1335443) (lf 1335443)) (node (lf 101166412513444) (lf 9150593959243499175976) (lf 101166412513444) (lf 101166412513444)) (node (lf 5436465169) (lf 747672311913824264) (lf 5436465169) (lf 5436465169)) (node (lf 1135043461982748884) (lf 1062958370958917680) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10470162564) (lf 7896161305839299887120) (lf 10470162564) (lf 10470162564)) (node (lf 31339638579237) (lf 1008923970718318644) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 7748515297854340235284) (lf 1761367) (lf 1761367)) (node (lf 3457297) (lf 1098981670956695612) (lf 3457297) (lf 3457297))) (node (node (lf 14429905047) (lf 927847081589604376) (lf 14429905047) (lf 14429905047)) (node (lf 136352328261814) (lf 9150539936938691559502) (lf 136352328261814) (lf 136352328261814)) (node (lf 794719) (lf 9002839860469435924516) (lf 794719) (lf 794719)) (lf 3195211)) (node (node (lf 6509830169) (lf 8855364982673246896156) (lf 6509830169) (lf 6509830169)) (node (lf 680003) (lf 1098968476817285156) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 93463857463338) (lf 15772246187) (lf 15772246187)) (lf 3506557))) (node (node (node (lf 11074183301) (lf 1116971880478343184) (lf 11074183301) (lf 11074183301)) (node (lf 4093992997) (lf 8855301942174068244526) (lf 4093992997) (lf 4093992997)) (node (lf 118211795902611) (lf 846751503716155400) (lf 118211795902611) (lf 118211795902611)) (node (lf 8255135803) (lf 134148204068912) (lf 8255135803) (lf 8255135803))) (node (node (lf 10035389081661512728584) (lf 9150666003643397701648) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 64325524299813) (lf 9150449851752004452406) (lf 64325524299813) (lf 64325524299813)) (node (lf 8120868889) (lf 747687701318516772) (lf 8120868889) (lf 8120868889)) (node (lf 3195173) (lf 1098986069003403332) (lf 3195173) (lf 3195173))) (node (node (lf 12550643867) (lf 1008922871206674456) (lf 12550643867) (lf 12550643867)) (node (lf 103366643761306) (lf 9298276019115222040654) (lf 103366643761306) (lf 103366643761306)) (node (lf 1876163) (lf 909817291662245924) (lf 1876163) (lf 1876163)) (lf 3178841)) (node (node (lf 1400995) (lf 8855220874082240544808) (lf 1400995) (lf 1400995)) (node (lf 14430101703) (lf 882806688410271800) (lf 14430101703) (lf 14430101703)) (node (lf 7584211047) (lf 846770195413827626) (lf 7584211047) (lf 7584211047)) (lf 89620667072540))) (node (node (node (lf 7305658333200028598407) (lf 6862972500923845558288) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745443982) (lf 9150593962542034059310) (lf 11745443982) (lf 11745443982)) (node (lf 51132995625029) (lf 8707601874500905631764) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104127525053) (lf 8707709980683172020280) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14161240211) (lf 963862685005709336) (lf 14161240211) (lf 14161240211)) (node (lf 101167352135830) (lf 8265105217603160948794) (lf 101167352135830) (lf 101167352135830)) (node (lf 120410617757850) (lf 7231889378995314442276) (lf 120410617757850) (lf 120410617757850)) (node (lf 3424565) (lf 1098993765584797778) (lf 3424565) (lf 3424565))) (node (node (lf 14832345243) (lf 1135039055815114776) (lf 14832345243) (lf 14832345243)) (node (lf 4362575901) (lf 8855446079352376918102) (lf 4362575901) (lf 4362575901)) (node (lf 7315693605) (lf 801731996492890150) (lf 7315693605) (lf 7315693605)) (lf 3195235)) (node (node (lf 100616656707719) (lf 8264979106917989695528) (lf 100616656707719) (lf 100616656707719)) (node (lf 129207314800843) (lf 1098987168514957382) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679219) (lf 990889780730806320) (lf 7852679219) (lf 7852679219)) (lf 95668450787374))) (node (node (node (lf 1171595) (lf 9150404794865009737744) (lf 1171595) (lf 1171595)) (node (lf 7583834161) (lf 1008911876090232884) (lf 7583834161) (lf 7583834161)) (node (lf 121510330785989) (lf 1098959680723877908) (lf 121510330785989) (lf 121510330785989)) (node (lf 1974465) (lf 8707854095871248138296) (lf 1974465) (lf 1974465))) (node (node (lf 85771907383428) (lf 105557411659800) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524816023605) (lf 9298113881832055013440) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718556701) (lf 990882084149395492) (lf 68725718556701) (lf 68725718556701)) (lf 3473729)) (node (node (lf 778267) (lf 1008892084880834588) (lf 778267) (lf 778267)) (node (lf 138551351550108) (lf 738671709124853780) (lf 138551351550108) (lf 138551351550108)) (node (lf 6912794663) (lf 882796793409601574) (lf 6912794663) (lf 6912794663)) (lf 3195253)) (node (node (lf 57727112241161) (lf 9298086847040151207976) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315529797) (lf 666607514862911496) (lf 7315529797) (lf 7315529797)) (node (lf 112434676557187077582258228) (lf 909830483788398640) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 136347495456820))))) (node (node (node (node (node (lf 286725) (lf 1135009371618508858) (lf 286725) (lf 286725)) (node (lf 57728185999397) (lf 9298113868637915480104) (lf 57728185999397) (lf 57728185999397)) (node (lf 1495254456089575492) (lf 6272631650169745866760) (lf 1495254456089575492) (lf 1495254456089575492)) (node (lf 136905641320661) (lf 1062952873400696880) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13624270987) (lf 8265006115321614434320) (lf 13624270987) (lf 13624270987)) (node (lf 32439284441139) (lf 981897974504865844) (lf 32439284441139) (lf 32439284441139)) (node (lf 134704470319253) (lf 9002812830075578630164) (lf 134704470319253) (lf 134704470319253)) (node (lf 3219847) (lf 8117450201319434911804) (lf 3219847) (lf 3219847))) (node (node (lf 116558702747780) (lf 136347495333912) (lf 116558702747780) (lf 116558702747780)) (node (lf 66524816023593) (lf 8265123235300205346880) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103053766869) (lf 6936777502612443775012) (lf 139103053766869) (lf 139103053766869)) (lf 3195205)) (node (node (lf 1319055) (lf 8264979100320919928860) (lf 1319055) (lf 1319055)) (node (lf 1581121) (lf 990873288258060308) (lf 1581121) (lf 1581121)) (node (lf 66528037642281) (lf 91266445082662) (lf 66528037642281) (lf 66528037642281)) (lf 3375481))) (node (node (node (lf 4630585349) (lf 1117024659922944112) (lf 4630585349) (lf 4630585349)) (node (lf 3959808043) (lf 864786790262145070) (lf 3959808043) (lf 3959808043)) (node (lf 6510223377) (lf 846751500763267080) (lf 6510223377) (lf 6510223377)) (node (lf 8121131113) (lf 120952453726256) (lf 8121131113) (lf 8121131113))) (node (node (lf 9731956871) (lf 9298113855443775946768) (lf 9731956871) (lf 9731956871)) (node (lf 64325524299827) (lf 1135026961187029044) (lf 64325524299827) (lf 64325524299827)) (node (lf 118211594469526) (lf 8707773011286746021908) (lf 118211594469526) (lf 118211594469526)) (node (lf 3277077) (lf 1062952873401057340) (lf 3277077) (lf 3277077))) (node (node (lf 3825475609) (lf 1080969471201902616) (lf 3825475609) (lf 3825475609)) (node (lf 33539064487979) (lf 9150548944137946316878) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321745) (lf 8117414159328276348964) (lf 6510321745) (lf 6510321745)) (lf 3539279)) (node (node (lf 12953329821) (lf 8043744272225569259548) (lf 12953329821) (lf 12953329821)) (node (lf 1613893) (lf 111057050353712) (lf 1613893) (lf 1613893)) (node (lf 925805) (lf 6936777505910978658346) (lf 925805) (lf 925805)) (lf 3539327))) (node (node (node (lf 4764803079) (lf 8855139796094808195088) (lf 4764803079) (lf 4764803079)) (node (lf 7315365937) (lf 8855364992568851546158) (lf 7315365937) (lf 7315365937)) (node (lf 133605092909203) (lf 1062924286098538504) (lf 133605092909203) (lf 133605092909203)) (node (lf 14020088513050675347516) (lf 9002839868166017318962) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1204243) (lf 864776894657298456) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593222676) (lf 8265105215404137693238) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1794139) (lf 7453232293481722200100) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 8707809069770579001418) (lf 3309863) (lf 3309863))) (node (node (lf 14698111115) (lf 1008923970718318616) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026781) (lf 9298122900026426048596) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 945846088681275428) (lf 1990891) (lf 1990891)) (lf 3342681)) (node (node (lf 92370051022980) (lf 927833887449972776) (lf 92370051022980) (lf 92370051022980)) (node (lf 8486466157489704943750) (lf 909834883244310596) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856946281) (lf 909820588586516522) (lf 62129856946281) (lf 62129856946281)) (lf 92369915904040))) (node (node (node (lf 9740061028098951421958) (lf 8264925050528321617936) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 3288719377) (lf 1080963973643681844) (lf 3288719377) (lf 3288719377)) (node (lf 64327135158293) (lf 765693305882492948) (lf 64327135158293) (lf 64327135158293)) (node (lf 974943) (lf 8117450199120411656248) (lf 974943) (lf 974943))) (node (node (lf 29139004497941) (lf 1134999473395925016) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813353) (lf 7896134310629814681664) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241869909) (lf 765702103586127908) (lf 6241869909) (lf 6241869909)) (lf 3178809)) (node (node (lf 121508719763613) (lf 7895963154052764991516) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570810909) (lf 9298276023513268551766) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906676933) (lf 91264834207782) (lf 15906676933) (lf 15906676933)) (lf 3260777)) (node (node (lf 8486322021408760414342) (lf 7896071247040891846696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 981897982089117834) (lf 1098989367538212938) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16309182643) (lf 882806686598234160) (lf 16309182643) (lf 16309182643)) (lf 963865988708352046)))) (node (node (node (node (lf 1138821) (lf 963883580894396494) (lf 1138821) (lf 1138821)) (node (lf 57727649128457) (lf 9150548923247225389096) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893189830) (lf 6936714436824497684488) (lf 13893189830) (lf 13893189830)) (node (lf 136905641205973) (lf 107757508788272) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10537279627) (lf 7822347307946563190800) (lf 10537279627) (lf 10537279627)) (node (lf 133603213631667) (lf 1135020364117164084) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470204565) (lf 7748461254658811691028) (lf 134704470204565) (lf 134704470204565)) (node (lf 3482023) (lf 8707755018878469062716) (lf 3482023) (lf 3482023))) (node (node (lf 3691192343) (lf 981884780365135896) (lf 3691192343) (lf 3691192343)) (node (lf 94300641405253634983526424) (lf 9150666030031676768320) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 123709890928797) (lf 8707664933691781955620) (lf 123709890928797) (lf 123709890928797)) (lf 3162439)) (node (node (lf 87971266216078) (lf 8265006121918684200988) (lf 87971266216078) (lf 87971266216078)) (node (lf 11806208975238779502624) (lf 882795693293994020) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 13282196226605860044840) (lf 990883184466690086) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3187075))) (node (node (node (lf 1122437) (lf 819734300642705424) (lf 1122437) (lf 1122437)) (node (lf 129205167022219) (lf 8855256906177794457646) (lf 129205167022219) (lf 129205167022219)) (node (lf 50033618231379) (lf 1062924286098276360) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872496543863466164280) (lf 990907372917112880) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 13892706443) (lf 9150548910053085855760) (lf 13892706443) (lf 13892706443)) (node (lf 33538930286629) (lf 1117024657037197364) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120885333) (lf 8117513229723985657876) (lf 8120885333) (lf 8120885333)) (node (lf 3391773) (lf 107759119499332) (lf 3391773) (lf 3391773))) (node (node (lf 1946378259) (lf 963883575726948376) (lf 1946378259) (lf 1946378259)) (node (lf 103916399648939) (lf 9150566958536455831630) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 7453367401470543560740) (lf 843877) (lf 843877)) (lf 3293521)) (node (node (lf 1008911880453062800) (lf 9298239962830412316700) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1026937276495052932) (lf 120952655151152) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1135039063399416036) (lf 828755795293700138) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 113260637044760))) (node (node (node (lf 11208302727) (lf 7600815242275805528080) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 8265096203806836424750) (lf 1433647) (lf 1433647)) (node (lf 8929206032956583854226) (lf 6272631656766815633428) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980549869) (lf 9002857882564526833714) (lf 16980549869) (lf 16980549869))) (node (node (lf 10134659219) (lf 783718697226534936) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 8043645209526441345082) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 747687705076613156) (lf 121510733439179) (lf 121510733439179)) (node (lf 3359023) (lf 1098993765584617552) (lf 3359023) (lf 3359023))) (node (node (lf 10478020867438799962132) (lf 1008926169741606936) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 68723570860085) (lf 9150666041026793046100) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876069) (lf 9003001990056021557284) (lf 1876069) (lf 1876069)) (lf 3375457)) (node (node (lf 30239724216359) (lf 1080956277062271016) (lf 30239724216359) (lf 30239724216359)) (node (lf 13289160840) (lf 1062957271447494724) (lf 13289160840) (lf 13289160840)) (node (lf 62129454063665) (lf 1098971775352045610) (lf 62129454063665) (lf 62129454063665)) (lf 963862690173468712))) (node (node (node (lf 11342520455) (lf 819734300642934800) (lf 11342520455) (lf 11342520455)) (node (lf 35737416622097) (lf 954865381221548084) (lf 35737416622097) (lf 35737416622097)) (node (lf 7852433477) (lf 846758097833033748) (lf 7852433477) (lf 7852433477)) (node (lf 2072817) (lf 8117477220718175928376) (lf 2072817) (lf 2072817))) (node (node (lf 83418980732527781374738436) (lf 864786790262095896) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737953558553) (lf 9150512907644345892928) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321749) (lf 828752495148138532) (lf 6510321749) (lf 6510321749)) (lf 3391803)) (node (node (lf 14832607389) (lf 9150341751067296202780) (lf 14832607389) (lf 14832607389)) (node (lf 139100906021021) (lf 9298276037806919712880) (lf 139100906021021) (lf 139100906021021)) (node (lf 15369543845) (lf 801732000116785190) (lf 15369543845) (lf 15369543845)) (lf 3375473)) (node (node (lf 31338833174565) (lf 9150449844055423057960) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436432453) (lf 1098993765584724050) (lf 5436432453) (lf 5436432453)) (node (lf 68727329415221) (lf 945857082320945200) (lf 68727329415221) (lf 68727329415221)) (lf 1135002774548742190)))) (node (node (node (node (lf 1204359) (lf 1135020366734786638) (lf 1204359) (lf 1204359)) (node (lf 101716168335497) (lf 9150566937645734903848) (lf 101716168335497) (lf 101716168335497)) (node (lf 113813011087502) (lf 9002749773083725561864) (lf 113813011087502) (lf 113813011087502)) (node (lf 1135043461982863572) (lf 1098986069003108400) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 9664807044) (lf 8855364976076177129488) (lf 9664807044) (lf 9664807044)) (node (lf 1089971177395601554) (lf 1080980466318344244) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1098995421161226388) (lf 846758099175309332) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326217) (lf 990895278289190972) (lf 3326217) (lf 3326217))) (node (node (lf 14429642899) (lf 954865381221548056) (lf 14429642899) (lf 14429642899)) (node (lf 136902151184553) (lf 8043735292514105196622) (lf 136902151184553) (lf 136902151184553)) (node (lf 1135030266232520860) (lf 828752496758816804) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3293511)) (node (node (lf 6509830173) (lf 7896134290838605381660) (lf 6509830173) (lf 6509830173)) (node (lf 565315) (lf 990882084351082532) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 846770192460939306) (lf 7315742763) (lf 7315742763)) (lf 3416479))) (node (node (node (lf 1220741) (lf 963849490866044944) (lf 1220741) (lf 1220741)) (node (lf 3288686629) (lf 7822284274044454305838) (lf 3288686629) (lf 3288686629)) (node (lf 102158438020455122562727954) (lf 828737105206640648) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389615723) (lf 1062970465587003440) (lf 8389615723) (lf 8389615723))) (node (node (lf 7600842263877932630150) (lf 8855446040869469945872) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325255864357) (lf 7822284278442500816950) (lf 64325255864357) (lf 64325255864357)) (node (lf 8120885273) (lf 1062930883168501780) (lf 8120885273) (lf 8120885273)) (node (lf 3522845) (lf 9002956971651933814852) (lf 3522845) (lf 3522845))) (node (node (lf 6107389979) (lf 1117005965339246616) (lf 6107389979) (lf 6107389979)) (node (lf 846779546229620890) (lf 9298167932724164952142) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1892581) (lf 9002893903664964468772) (lf 1892581) (lf 1892581)) (lf 3277139)) (node (node (lf 417827) (lf 7822203205952626606120) (lf 417827) (lf 417827)) (node (lf 12027664488512300269574) (lf 882803389875388466) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 138554371817700) (lf 7305757423382114566186) (lf 138554371817700) (lf 138554371817700)) (lf 131952334995480))) (node (node (node (lf 11208417415) (lf 9297915697060171284496) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 8855401021365870575662) (lf 96218744414351) (lf 96218744414351)) (node (lf 5704933445) (lf 6936714443421567451156) (lf 5704933445) (lf 5704933445)) (node (lf 16980353213) (lf 1098976173398753330) (lf 16980353213) (lf 16980353213))) (node (node (lf 12013723795) (lf 864783491727163416) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 8265069188806141919290) (lf 101717107859607) (lf 101717107859607)) (node (lf 120960977617098) (lf 6567806592340562624548) (lf 120960977617098) (lf 120960977617098)) (node (lf 3326259) (lf 1099008059235991632) (lf 3326259) (lf 3326259))) (node (node (lf 10478164998020239958036) (lf 1117015860944044056) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 4362575925) (lf 8855419057754612645974) (lf 4362575925) (lf 4362575925)) (node (lf 7047258149) (lf 765703199339659302) (lf 7047258149) (lf 7047258149)) (lf 3514795)) (node (node (lf 100617059377319) (lf 8264961092519480180776) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 990900776048754758) (lf 1663051) (lf 1663051)) (node (lf 13577312604388730732592) (lf 846774590507466800) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 1080956280485314600))) (node (node (node (lf 11342585993) (lf 1080943082922737680) (lf 11342585993) (lf 11342585993)) (node (lf 3288670225) (lf 1116994970222805044) (lf 3288670225) (lf 3288670225)) (node (lf 51132995510293) (lf 990873288056373268) (lf 51132995510293) (lf 51132995510293)) (node (lf 2040033) (lf 1062950674377605176) (lf 2040033) (lf 2040033))) (node (node (lf 83418980840616371656237060) (lf 1116988373152940056) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524279136281) (lf 8265096213702441074752) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057693) (lf 909817289648767012) (lf 68725987057693) (lf 68725987057693)) (lf 3375425)) (node (node (lf 778273) (lf 837755296490618908) (lf 778273) (lf 778273)) (node (lf 1135012671898730652) (lf 74773770788872) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7986815079) (lf 846767994779959334) (lf 7986815079) (lf 7986815079)) (lf 3506545)) (node (node (lf 26940786663433) (lf 8265069178910537269288) (lf 26940786663433) (lf 26940786663433)) (node (lf 7315480645) (lf 129749620686943) (lf 7315480645) (lf 7315480645)) (node (lf 68727329300533) (lf 1098979471933243440) (lf 68727329300533) (lf 68727329300533)) (lf 131952334995508)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080981569252753494) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92919873962120) (lf 9298167911833444024360) (lf 92919873962120) (lf 92919873962120)) (node (lf 62128917192783) (lf 765686706665242632) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147447) (lf 111056043720752) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154255887) (lf 8043735258429244735504) (lf 3154255887) (lf 3154255887)) (node (lf 31339638579221) (lf 1080981565829988404) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839151175) (lf 8117450179329202356244) (lf 5839151175) (lf 5839151175)) (node (lf 3490065) (lf 8707809062073997606972) (lf 3490065) (lf 3490065))) (node (node (lf 963870385950048390) (lf 954868679756480536) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136351858475176) (lf 9298113889528636407886) (lf 136351858475176) (lf 136351858475176)) (node (lf 778331) (lf 7231970443788607258660) (lf 778331) (lf 778331)) (lf 3391821)) (node (node (lf 4362346513) (lf 9150512887853136592924) (lf 4362346513) (lf 4362346513)) (node (lf 1614019) (lf 882796792805621798) (lf 1614019) (lf 1614019)) (node (lf 129758144315562) (lf 990885382684278826) (lf 129758144315562) (lf 129758144315562)) (lf 3539325))) (node (node (node (lf 13221666949) (lf 1134986279256260624) (lf 13221666949) (lf 13221666949)) (node (lf 7315218469) (lf 9150449847353957941294) (lf 7315218469) (lf 7315218469)) (node (lf 133605361361107) (lf 8707709954294892953608) (lf 133605361361107) (lf 133605361361107)) (node (lf 2072701) (lf 1099008059235991600) (lf 2072701) (lf 2072701))) (node (node (lf 10035389090458612408334) (lf 9298239956233342550032) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 64325524299797) (lf 9298023804341949300790) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120967193) (lf 6567788577942053109796) (lf 8120967193) (lf 8120967193)) (node (lf 3260709) (lf 9003074065242245660740) (lf 3260709) (lf 3260709))) (node (node (lf 14698127515) (lf 1080980466318344216) (lf 14698127515) (lf 14698127515)) (node (lf 102816283967642) (lf 8043744303011894837332) (lf 102816283967642) (lf 102816283967642)) (node (lf 1876131) (lf 8707773020082839044132) (lf 1876131) (lf 1876131)) (lf 3211609)) (node (node (lf 1466531) (lf 9150368779262130241576) (lf 1466531) (lf 1466531)) (node (lf 15503843527) (lf 101162049855544) (lf 15503843527) (lf 15503843527)) (node (lf 7584211023) (lf 8707709972986590625834) (lf 7584211023) (lf 7584211023)) (lf 864780749122306076))) (node (node (node (lf 1122313) (lf 7084333429808762830864) (lf 1122313) (lf 1122313)) (node (lf 11745411214) (lf 9150666020136072118318) (lf 11745411214) (lf 11745411214)) (node (lf 64327672045651) (lf 9002749779680795328532) (lf 64327672045651) (lf 64327672045651)) (node (lf 1139544861982818492) (lf 9002857885863061717048) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 14161436819) (lf 981877083783626776) (lf 14161436819) (lf 14161436819)) (node (lf 101167352037526) (lf 9298122885732774887482) (lf 101167352037526) (lf 101167352037526)) (node (lf 1810525) (lf 7305676355290286866468) (lf 1810525) (lf 1810525)) (node (lf 3359031) (lf 1062970465587101788) (lf 3359031) (lf 3359031))) (node (node (lf 121508719730843) (lf 1135043453861691416) (lf 121508719730843) (lf 121508719730843)) (node (lf 8389140541) (lf 9150593984532266614870) (lf 8389140541) (lf 8389140541)) (node (lf 7852564549) (lf 828753594659766310) (lf 7852564549) (lf 7852564549)) (lf 3342691)) (node (node (lf 127005875314855) (lf 8855274917277769089064) (lf 127005875314855) (lf 127005875314855)) (node (lf 120410416439435) (lf 945866978798223434) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986896947) (lf 97863514603568) (lf 7986896947) (lf 7986896947)) (lf 819750800632234030))) (node (node (node (lf 1269899) (lf 8855274904083629555728) (lf 1269899) (lf 1269899)) (node (lf 7583703057) (lf 1080969471201902644) (lf 7583703057) (lf 7583703057)) (node (lf 134705007206611) (lf 6789203541226405904404) (lf 134705007206611) (lf 134705007206611)) (node (lf 1843393) (lf 1062950674377801784) (lf 1843393) (lf 1843393))) (node (node (lf 954848892909928580) (lf 116553870114840) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339638497305) (lf 8043744292016778559552) (lf 31339638497305) (lf 31339638497305)) (node (lf 8389369885) (lf 90166933192740) (lf 8389369885) (lf 8389369885)) (lf 3506497)) (node (node (lf 778263) (lf 1080949679992504348) (lf 778263) (lf 778263)) (node (lf 532543) (lf 882786897200971796) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 8707745999584586399782) (lf 15503777959) (lf 15503777959)) (lf 3277173)) (node (node (lf 31339370061861) (lf 7896161319033439420456) (lf 31339370061861) (lf 31339370061861)) (node (lf 7315628113) (lf 7231790284410349322248) (lf 7315628113) (lf 7315628113)) (node (lf 112434528969722038816768052) (lf 103359462211632) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 136352529055796))))) (node (node (node (node (node (lf 155655) (lf 927847087293972544) (lf 155655) (lf 155655)) (node (lf 57727112224777) (lf 8043744278822639026216) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535523139655) (lf 738665108900970504) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104664576213) (lf 1098981670956531760) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11476885643) (lf 8855301925681393827856) (lf 11476885643) (lf 11476885643)) (node (lf 92487031301390908245950482) (lf 1008919572671742004) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134705007206597) (lf 6936804515414115024916) (lf 134705007206597) (lf 134705007206597)) (node (lf 3260675) (lf 882808888037507132) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 138546787024920) (lf 1237015) (lf 1237015)) (node (lf 66524816023577) (lf 8855446067257749012544) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510733455517) (lf 801730898994544676) (lf 121510733455517) (lf 121510733455517)) (lf 3260741)) (node (node (lf 1269911) (lf 8855274910680699322396) (lf 1269911) (lf 1269911)) (node (lf 35738222010417) (lf 81370840555540) (lf 35738222010417) (lf 35738222010417)) (node (lf 13282196226605860044900) (lf 1062940778772955174) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3424633))) (node (node (node (lf 2483200005) (lf 756683904919994384) (lf 2483200005) (lf 2483200005)) (node (lf 102816082649227) (lf 954858784151732270) (lf 102816082649227) (lf 102816082649227)) (node (lf 7583965201) (lf 909801896485978120) (lf 7583965201) (lf 7583965201)) (node (lf 66528306077753) (lf 6979977264) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745239183) (lf 8043744265628499492880) (lf 11745239183) (lf 11745239183)) (node (lf 29140480991253) (lf 1080987063388209204) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430126230) (lf 81370840432660) (lf 14430126230) (lf 14430126230)) (node (lf 3293461) (lf 1098981670956892220) (lf 3293461) (lf 3293461))) (node (node (lf 3825410057) (lf 1116998268757737496) (lf 3825410057) (lf 3825410057)) (node (lf 94905178124558541550665770) (lf 9298122896727891165262) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12986944728738600452128) (lf 846766896878944292) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3178833)) (node (node (lf 15100813469) (lf 8265105201110486532124) (lf 15100813469) (lf 15100813469)) (node (lf 11953940565910645915652) (lf 5369225264) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1024109) (lf 8707664936990316838954) (lf 1024109) (lf 1024109)) (lf 92369915805720))) (node (node (node (lf 4765048839) (lf 9297861653864642740240) (lf 4765048839) (lf 4765048839)) (node (lf 7315365925) (lf 9150512897748741242926) (lf 7315365925) (lf 7315365925)) (node (lf 8929206034056162730178) (lf 9002956938666584981512) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 14020088513050675216444) (lf 846774591849726002) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3422724115) (lf 954848888546885656) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 8855401025763917086774) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 747687703466000420) (lf 51133398278219) (lf 51133398278219)) (node (lf 3326247) (lf 8707854105766852788298) (lf 3326247) (lf 3326247))) (node (node (lf 14698373275) (lf 1080981565829988376) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311931) (lf 8855446078252865290324) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 8707809048879858073636) (lf 1925283) (lf 1925283)) (lf 3391835)) (node (node (lf 1026913085091496068) (lf 954855485616848936) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13356277897) (lf 945863680263340100) (lf 13356277897) (lf 13356277897)) (node (lf 62129722695761) (lf 8707773023381373927466) (lf 62129722695761) (lf 62129722695761)) (lf 819747502097350696))) (node (node (node (lf 9740061028098951421956) (lf 8855220860888101011472) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 7583703087) (lf 1116992771199516724) (lf 7583703087) (lf 7583703087)) (node (lf 6241820741) (lf 8707628896098669903892) (lf 6241820741) (lf 6241820741)) (node (lf 909407) (lf 882806689014251576) (lf 909407) (lf 909407))) (node (node (lf 46731190542357) (lf 95661001654296) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772813337) (lf 8043708263219759530048) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718605909) (lf 8707628904894762926116) (lf 68725718605909) (lf 68725718605909)) (lf 3277113)) (node (node (lf 12684861589) (lf 8043537106642709839900) (lf 12684861589) (lf 12684861589)) (node (lf 8389107741) (lf 8855446081551400173658) (lf 8389107741) (lf 8389107741)) (node (lf 15906676901) (lf 91266444820518) (lf 15906676901) (lf 15906676901)) (lf 3309929)) (node (node (lf 8486322024707295297670) (lf 8043645199630836695080) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053955576127045770) (lf 990907373118521426) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 134156727763122) (lf 891813885987192880) (lf 134156727763122) (lf 134156727763122)) (lf 1008901984982138926)))) (node (node (node (node (lf 1204357) (lf 981897979403911246) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 9298122875837170237480) (lf 57728185999369) (lf 57728185999369)) (node (lf 113813011087502) (lf 738665111048454152) (lf 113813011087502) (lf 113813011087502)) (node (lf 139104664461525) (lf 990899676335603760) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10537279621) (lf 7896134284241535614992) (lf 10537279621) (lf 10537279621)) (node (lf 133603213598867) (lf 963886874261880884) (lf 133603213598867) (lf 133603213598867)) (node (lf 1098999269653364932) (lf 8707691946493453205524) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3178761) (lf 8117477222917199183932) (lf 3178761) (lf 3178761))) (node (node (lf 3691175955) (lf 1080963973643681816) (lf 3691175955) (lf 3691175955)) (node (lf 106115288719529) (lf 9298239982621621616704) (lf 106115288719529) (lf 106115288719529)) (node (lf 139103322218653) (lf 9002812838871671652388) (lf 139103322218653) (lf 139103322218653)) (lf 3211591)) (node (node (lf 2214830105) (lf 8855301932278463594524) (lf 2214830105) (lf 2214830105)) (node (lf 11806208975238511067168) (lf 891802892548751396) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 13282196226605860028456) (lf 1062940778773151782) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3219847))) (node (node (node (lf 10000343173) (lf 864770297587499024) (lf 10000343173) (lf 10000343173)) (node (lf 837765199679471754) (lf 9150404811357684154414) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102158438020456222141603906) (lf 1098953083654111240) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712114361) (lf 1062964968028782640) (lf 16712114361) (lf 16712114361))) (node (node (lf 11745222791) (lf 9298122862643030704144) (lf 11745222791) (lf 11745222791)) (node (lf 33538930286613) (lf 1135039055815114804) (lf 33538930286613) (lf 33538930286613)) (node (lf 5839167513) (lf 9002956945263654748180) (lf 5839167513) (lf 5839167513)) (node (lf 3440925) (lf 1062957271447371844) (lf 3440925) (lf 3440925))) (node (node (lf 1946378251) (lf 981897974504865816) (lf 1946378251) (lf 1946378251)) (node (lf 103916399648923) (lf 9298140911126400680014) (lf 103916399648923) (lf 103916399648923)) (node (lf 942181) (lf 8117450188125295378468) (lf 942181) (lf 942181)) (lf 3342673)) (node (node (lf 303139) (lf 783718697629237288) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 6980100144) (lf 1630279) (lf 1630279)) (node (lf 1135039063399416036) (lf 8707691958588081111082) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 117658683621400))) (node (node (node (lf 13355786375) (lf 8264898028930557345808) (lf 13355786375) (lf 13355786375)) (node (lf 26941189349415) (lf 8855392014166615818286) (lf 26941189349415) (lf 26941189349415)) (node (lf 8929206034056095482002) (lf 738671705970737172) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549853) (lf 1098976173398556722) (lf 16980549853) (lf 16980549853))) (node (node (lf 10403094675) (lf 92362466721816) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 8265006138411358617658) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439131) (lf 8707610890496253411364) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162419) (lf 1098999263142838352) (lf 3162419) (lf 3162419))) (node (node (lf 85837127663781805736280084) (lf 1117012562409111576) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094124061) (lf 9298239993616737894484) (lf 4094124061) (lf 4094124061)) (node (lf 7315726437) (lf 1062939679261524004) (lf 7315726437) (lf 7315726437)) (lf 3408225)) (node (node (lf 88859811120685952419553314) (lf 1116985074618105896) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13289160840) (lf 1098986069003329604) (lf 13289160840) (lf 13289160840)) (node (lf 13577312605488510992432) (lf 8707854088174666743850) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 1008898681950502947))) (node (node (node (lf 92918464454789) (lf 864770297587728400) (lf 92918464454789) (lf 92918464454789)) (node (lf 62126769446959) (lf 981886979388424244) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704818709) (lf 882786895388868628) (lf 5704818709) (lf 5704818709)) (node (lf 2072801) (lf 8707773031077955321912) (lf 2072801) (lf 2072801))) (node (node (lf 83418980840616371656237074) (lf 954858784151683096) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 66524816023607) (lf 9298086860234290741312) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057749) (lf 846766893926055972) (lf 68725987057749) (lf 68725987057749)) (lf 3440955)) (node (node (lf 8117414157133615939732) (lf 9297915703657241051164) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139101174472861) (lf 738665112055087112) (lf 139101174472861) (lf 139101174472861)) (node (lf 1099008066820014244) (lf 9002812839971183280166) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3408241)) (node (node (lf 22542605918217) (lf 9298023796645367906344) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241787979) (lf 120953259155548) (lf 6241787979) (lf 6241787979)) (node (lf 68727597867093) (lf 990893079265738800) (lf 68727597867093) (lf 68727597867093)) (lf 100066497314868)))) (node (node (node (node (lf 1204363) (lf 1080980466318344259) (lf 1204363) (lf 1204363)) (node (lf 101716168319113) (lf 9298140890235679752232) (lf 101716168319113) (lf 101716168319113)) (node (lf 6510223439) (lf 747672308155727880) (lf 6510223439) (lf 6510223439)) (node (lf 1117027414004498644) (lf 108857020432432) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10470162570) (lf 9150512881256066826256) (lf 10470162570) (lf 10470162570)) (node (lf 1089973376418857106) (lf 1117009263874179124) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9003002017000365523092) (lf 8707709960891962720276) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3375377) (lf 103361072988220) (lf 3375377) (lf 3375377))) (node (node (lf 12282159239) (lf 1080966172666970136) (lf 12282159239) (lf 12282159239)) (node (lf 105565532897448) (lf 8265096221399022469198) (lf 105565532897448) (lf 105565532897448)) (node (lf 1135028616763703452) (lf 828752498369429540) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3342663)) (node (node (lf 2214797329) (lf 8043708243428550230044) (lf 2214797329) (lf 2214797329)) (node (lf 581699) (lf 90166933577764) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 882798990016774186) (lf 15906726091) (lf 15906726091)) (lf 3441021))) (node (node (node (lf 1351813) (lf 1008885487810838544) (lf 1351813) (lf 1351813)) (node (lf 4094042155) (lf 7896071250339426730030) (lf 4094042155) (lf 4094042155)) (node (lf 120410953392339) (lf 8707691939896383438856) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389615707) (lf 1098999263142838320) (lf 8389615707) (lf 8389615707))) (node (node (lf 1187857) (lf 9150593946049359642640) (lf 1187857) (lf 1187857)) (node (lf 64325255864341) (lf 8043645207327418089526) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120967253) (lf 1098959680724336660) (lf 8120967253) (lf 8120967253)) (node (lf 3490079) (lf 9003002007648207601732) (lf 3490079) (lf 3490079))) (node (node (lf 10537361555) (lf 1135020364117164056) (lf 10537361555) (lf 10537361555)) (node (lf 103366643826858) (lf 9150666037728258162766) (lf 103366643826858) (lf 103366643826858)) (node (lf 1925349) (lf 8707755005684329529380) (lf 1925349) (lf 1925349)) (lf 3293523)) (node (node (lf 1351843) (lf 7895990182247599030312) (lf 1351843) (lf 1351843)) (node (lf 12027736546106338197510) (lf 891810589130145842) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 138554573168868) (lf 7453331375972059414570) (lf 138554573168868) (lf 138554573168868)) (lf 136350381572120))) (node (node (node (lf 13355901063) (lf 783705503489703952) (lf 13355901063) (lf 13355901063)) (node (lf 96218677297294) (lf 9150548926545760272430) (lf 96218677297294) (lf 96218677297294)) (node (lf 7852433491) (lf 738671708118220820) (lf 7852433491) (lf 7852433491)) (node (lf 139104664527069) (lf 846777890384609336) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14161207443) (lf 927833887449874456) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 8265096210403906191418) (lf 100617327796375) (lf 100617327796375)) (node (lf 120960977617050) (lf 6789167521225479897124) (lf 120960977617050) (lf 120960977617050)) (node (lf 3375413) (lf 9003002015344788996178) (lf 3375413) (lf 3375413))) (node (node (lf 10537361557) (lf 1135030259721961496) (lf 10537361557) (lf 10537361557)) (node (lf 35738221977629) (lf 9150566962934502342742) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852630117) (lf 6936741474914936373286) (lf 7852630117) (lf 7852630117)) (lf 3539297)) (node (node (lf 96218610196615) (lf 9150404808059149271080) (lf 96218610196615) (lf 96218610196615)) (node (lf 6107553867) (lf 108858631249990) (lf 6107553867) (lf 6107553867)) (node (lf 1974508) (lf 882803388063301680) (lf 1974508) (lf 1974508)) (lf 1080956277062393896))) (node (node (node (lf 756683911430455428) (lf 1116971880478572560) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583703081) (lf 1135009369000722484) (lf 7583703081) (lf 7583703081)) (node (lf 64327672045589) (lf 81370840170516) (lf 64327672045589) (lf 64327672045589)) (node (lf 2040001) (lf 1098979471933440056) (lf 2040001) (lf 2040001))) (node (node (lf 117108525670547) (lf 1135002771930857496) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953542185) (lf 8855392024062220468288) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369941) (lf 90165322580004) (lf 8389369941) (lf 8389369941)) (lf 3408193)) (node (node (lf 221207) (lf 864776894657495068) (lf 221207) (lf 221207)) (node (lf 1135012671898730652) (lf 1062924286098661384) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047274567) (lf 846767996390572070) (lf 7047274567) (lf 7047274567)) (lf 3539313)) (node (node (lf 57727649128487) (lf 8855364989270316662824) (lf 57727649128487) (lf 57727649128487)) (node (lf 7315628107) (lf 134148204068959) (lf 7315628107) (lf 7315628107)) (node (lf 68727329169461) (lf 882808885621522480) (lf 68727329169461) (lf 68727329169461)) (lf 136347495333923)))) (node (node (node (node (lf 1089541) (lf 1117010366271782998) (lf 1089541) (lf 1089541)) (node (lf 101166412513416) (lf 9150666016837537234984) (lf 101166412513416) (lf 101166412513416)) (node (lf 53331750412305) (lf 6936741458422261956616) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986667575) (lf 990902974870536240) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301739535) (lf 8265096187314162008080) (lf 5301739535) (lf 5301739535)) (node (lf 64325255864371) (lf 1117010363385823284) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038389123694614) (lf 882786897804951572) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3522833) (lf 9002956967253887303740) (lf 3522833) (lf 3522833))) (node (node (lf 31337759285257) (lf 963875879145439256) (lf 31337759285257) (lf 31337759285257)) (node (lf 1116998273120780456) (lf 8043744299713359953998) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778327) (lf 7305757420083579682852) (lf 778327) (lf 778327)) (lf 3490125)) (node (node (lf 6509830161) (lf 8265096193911231774748) (lf 6509830161) (lf 6509830161)) (node (lf 1630403) (lf 91266445205542) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 93465468076074) (lf 1941613) (lf 1941613)) (lf 3359103))) (node (node (node (lf 13221798021) (lf 6420169578360718196752) (lf 13221798021) (lf 13221798021)) (node (lf 7315365931) (lf 9298023799943902789678) (lf 7315365931) (lf 7315365931)) (node (lf 120410819158163) (lf 7748515291257270468616) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727732084829) (lf 6936804531906789441586) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 9731956873) (lf 9298275985030361579536) (lf 9731956873) (lf 9731956873)) (node (lf 64324987297813) (lf 8265096208204882935862) (lf 64324987297813) (lf 64324987297813)) (node (lf 1549304248956272724) (lf 6789149506826970382372) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 3309861) (lf 990902974870585418) (lf 3309861) (lf 3309861))) (node (node (lf 12550627475) (lf 1117009263874179096) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 8265105231896812109908) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 90166933454884) (lf 1925351) (lf 1925351)) (lf 3227993)) (node (node (lf 1351717) (lf 9297942731852075089960) (lf 1351717) (lf 1351717)) (node (lf 13893165191) (lf 882808887433527356) (lf 13893165191) (lf 13893165191)) (node (lf 7584210991) (lf 9002857878166480322602) (lf 7584210991) (lf 7584210991)) (lf 927831143905607708))) (node (node (node (lf 22541666164741) (lf 7600842263873569800208) (lf 22541666164741) (lf 22541666164741)) (node (lf 96218677297294) (lf 9298239972726016966702) (lf 96218677297294) (lf 96218677297294)) (node (lf 51132995624981) (lf 747678905225494548) (lf 51132995624981) (lf 51132995624981)) (node (lf 1007735) (lf 7453367412465659838520) (lf 1007735) (lf 1007735))) (node (node (lf 7748434236364146507923) (lf 1008898681950502936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617260679318) (lf 9298167921729048674362) (lf 100617260679318) (lf 100617260679318)) (node (lf 53332555817045) (lf 7453250307880231714852) (lf 53332555817045) (lf 53332555817045)) (node (lf 3408183) (lf 1099008059235991656) (lf 3408183) (lf 3408183))) (node (node (lf 10805813397) (lf 6420223628153316507676) (lf 10805813397) (lf 10805813397)) (node (lf 68723839311901) (lf 9298167937122211463254) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564517) (lf 846767993437683750) (lf 7852564517) (lf 7852564517)) (lf 3178857)) (node (node (lf 100617059360903) (lf 9150422822457658785832) (lf 100617059360903) (lf 100617059360903)) (node (lf 129206509461643) (lf 990902975072010314) (lf 129206509461643) (lf 129206509461643)) (node (lf 7718199347) (lf 1062947375842476080) (lf 7718199347) (lf 7718199347)) (lf 837765199141748782))) (node (node (node (lf 1400971) (lf 7600923328666862616592) (lf 1400971) (lf 1400971)) (node (lf 62126769446953) (lf 1116998268757737524) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510330785941) (lf 6936777493816350752788) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135043461647171776) (lf 9003074058645175894072) (lf 1135043461647171776) (lf 1135043461647171776))) (node (node (lf 116558702747794) (lf 117653515960344) (lf 116558702747794) (lf 116558702747794)) (node (lf 66524279119913) (lf 8265105220901695832128) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709890978005) (lf 1062939679261065252) (lf 123709890978005) (lf 123709890978005)) (lf 3522881)) (node (node (lf 86441664369572614215221262) (lf 1116978477548339228) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516155) (lf 891794096455729172) (lf 516155) (lf 516155)) (node (lf 62129454243881) (lf 909818389563260966) (lf 62129454243881) (lf 62129454243881)) (lf 3309941)) (node (node (lf 26940786647049) (lf 8265096200508301541416) (lf 26940786647049) (lf 26940786647049)) (node (lf 7315628101) (lf 7748299118475156291592) (lf 7315628101) (lf 7315628101)) (node (lf 112434676543674628493180980) (lf 945859281344233520) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 864793393975787578))))))
set_option maxRecDepth 524288 in
private def p25968 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bb236cc7950db11b263ca86c88eb31e843ac47218f421c82375c7a10dd51b763d086dc8ebb1dac3be47418ed61d02373c76b0dcd1cae3c1872a8e7b1e3c39e47298f1e1ca235bc78d0d6d1a063c686808e631e3439846698f4a19a23adc7a30cd11d663cf86688a671d6c29946b78eb214ca343c75d0a6505fe35b817e80131a1c00446818d0200227e6c03d09123f22194c37f06510cae1bf832a893f147c24f44098a42102221ac39b08693ebe1ce8fae9f2306e47c84ee7873a3b9a7cac39d1f293e4e1d18f929ebf15f47af4f7b836e3dea7b5c19f1ed53d661d08f589ecb17947b24f4b87423d2a09ac37f02693d4e1d08f529e730e5c79c4fcb8a123bfa0e2c1b7038908be0dd822e846306ec1184fc9873a0eb21f5c3a107d50f961d083e487c70e841f144478746111a0f2c1b903c9079e0dc81e6846706ec1194291837a0a4214ac1bd0529113e1d1844e88930e8c22441e183720782149c1bd05250a5e0de8296878b0e7c1e243e787420f9a1f4c3a107d111361d1844c9f530e7c7d44f8783763e1a0e3c56b038d3cfe0de8f3e8ec300f43b04051818601440f14fc7805a01da355c7890d553f1612d81e08207034c08140af84ae02bc05380769f8700a41d34fc19eea0e9a7dfc5410c251b863c486e09f7b3c241434fbb8bfa3ee61d387090efd3ede0638aba9f6b159c7ad4fb38d4e1dfa7d8c0511f4e078a7d7c56507593eb62d485ab0a953eae0268059079d3ea602c857d07893e9e05780ab00390e9e1ca83a69f4b09d413b88869f47115c238846d1935112e1d1844a9f43029c12e4f9f83260d14098814e9d6711e42328eb28d6b1c0435a4f9d897612dc25689448f0f1e243c3490992123e7446a82ef11a13e7618382f513a5242618482f3060a24227b9c56d1ee53e6e6598eb708c63b5a55dc395005203c47ba83a6889717942254911957624427ccc3c109513e5e70a8c7b08c638c2225c0dd08952aee55d830305da275a55dc9ed05e22aea7cac03f0759244648888e305d6249a7c9c0d308993e4602681e4850f06d41434f8f84e228f27c6c3a301a6112a7c5c577008a162c0318f898ece1a4e3a586929f0f166c04582329f0b17c43234f83834a0e4a0e4c1b70ad607227c0c5530b153dfe24e84c28edf2ab4551876f15613bde0db821105b6079a533cc6b0242308a530cef71efe3e04530830714cd3e0617682f514fd3dfe77b890511f20bbc47d4f79836e3de2384c74b0e113df62b586128d4f1d2c3534f7b806e07127bcc03703913dde2b186590c253dd638586a98de61aa27b9c03f1e1d3bf62be8efc9ee302a4208476f8c6e168427486490ba21e4c3ca876e871b0df40d0835d07193dbe2df8f6d8b4617427b5c51b0852149a7b4c5db08e2031c07882870d9e1a827b3c1ab01351b3e3c686ce838f06dc01d81c69d7b3d9c2af855b1d793d9e69985571a693d9606e844e859b0e041664f638d221c127a0c37d1e813d861cf805301660f127afc2d11df93d7625584b312813d6e01b8f0e9eb302041f24f578b6e007409b818c8d9b1e8436647198e9e1ab63ca86ac8ba7146c2de84090ba61c643904f558352026e05380c2812f025c006809a83c706e40f14f5381020f9a77ec1b91df93d4671483f51c393d3e09984ca9e9b02cc2084f4b81020fa27a4c39f04ba104402c83c49e8f10f426b4f458a3606847a085271e871bf43a9c7550ea53d060d0838e8c7700d478b801c826b18ec09a83289e7f179406e82949e7b0aac23c80c701e53cee2aa81c29e7315ec02383b89e6f018479ac6bb0d231e3c3484f33806a03ea798c0d11e5f00d4796c16701f53cae0b680989e5302440ab815f03193c9e0b08f2581820242791c6430bfd3c8608d82da9e3f119406480f29e3b046c25346a581e6041635e876b0d4903fe082800f01fd3c6e03f80909b870e846e14f199e2e03ea6e1c59b01160f9a6d5cdab0c4e370a78bc0cf019a0632784c6cf0f1a1de2361cf090d853c5611f8ce29e27015c00e4ef1837a3bc2363ce0f07ee382a345c68b0d8d3c4636287158e961c5238cc7a10ed91c363c687188d071a0c3864f0f836e071a002c005000215e40e84f0d8e1a3c263c6875e8ec30e74784473587ee383a344c6890e691a1634287609e17162c29885f88da31a24368470f8d0a1c3a784c569091a0eb2783c78d0d853c160db81c89e0715e42c545b7822a046400e45b38b6e14dc2d94f01822e044c00e4eff827a135a77ec05903c93bee1be838c8d371d44346c68d0d3602f230dc06900de007230ac61b0a72185277ccef905f60b8c17b89d69df33be455d82e513d93be617482ff13a53bde77b8ef906020ba44844ef99dee2aec17389269def0bec17182f91221252625c84b709562522566c35515960d2456784df15992b2e1a48aca9deb17342e58e7c9de303442f182949c8b0b4418d428d8372150414681e69c7f391471f8ef11a560a6c7264e459c8a0ac414c82ad1a1d3bbe77782b1055a3402779c13b06713bc614f82b51a0938fe71f8e459c8a0a9415d8d029c8b346c1508e449ddf33b415d8df49c7f344471f82a91cb93bb677685cb0b8e380a776ce050b9a3a92729ceed1bbe17347294eed8b96171c6ee4eeb80a201540c64ee984de0a044344ee780720eb2772c03502053b8e11f8245048e334a770c1a10715) (q (ReplayFast.packedGroup 6 0xa2c00e4109811e3d5a004c10b02120a1c3688008827304dc09c801ca00f04fc0c6500589e60ecc3a787510ed61dc43388ab10b42174433083670c91400e10a825ca0030b5c14a476d8eda17427ffc13b06753ff609b80f702dd3fee2d98e048a1f2ab4195867d14fe143c55885b30b4a0d747024ff9844a3652128c5c104a13fde01d8f049fc7162c3a6c6850d751c7653f86978cfa2aa2264c35f1df5100634b80bc876313d41d9432b87623fd4200874d0992068c19584171fc510061d88ff5076210043368ab088033fdc53f81a11ff21d3419f863d0e7213c42d383730c6e0ecc09d8aa30e9e136438e83d508013fe60b6874c9fef19ec1d844c9876213247fac6791551132677083b10cf213227f9cefb1fe319243b7c76b0ded132643b8aa90ede132413c8a7e9fdf075416e818b04b91dbe7f7876f15613fbe33683b08edf132453f819f067e13c47d144c9833e1d3419f836f06d21dbc55843b186562ab41d88681155a3fbc264827b14fd3fbe1d8866f1fdb2ab45588f458b66168471444c98cfa0ec6556874d067e2aa421183b106de0db453f81a104f63bec7d186fb09ba1dc42d284e10ba22a8c2de85bf027a132426c43b195622aa455684f11e8a1d3419f836907613d1653f81a1067e09ec7d14f299e523daa3a6c74d1e8a3fae3378aa89e8b1d347f484230e9a3d147f4c66d15593e5e03a80c29e8b25fc0ca874d067e3e5c13d8a7f06d629d409884f31e893e5e4bf8f970e991e760bc879c9fcf070c7f2c6c10e153dbe78082dc8e9b2ac44bf874d15520dec7b7867b15593dbe27a832b067e1a3443b81a91ede10747f1ca8b1fc301d42bf4f6f867e13d434688770b46065419583b30e9e1d443b587710c9219842e88267145601d47aa468d832a10a413e8f6b1ede1d440bc868c9fa7136c26c84370a313f4601a80928f3b3bec34ec69d01791e5605280c28e9b19f41bd47219faa1c363bb85d08d6b1ad43ce4681884e106443b8a8b00ea18d60d5857f8152030a195c32b0cda18d42bf8aa90f2a29fc0d08ab1139e0cfc27882731f4518d62bf8aa91dc215fc5548405882e2a2c054841307763f4a1d8ca750c723f4439c412d832a13d41d9874f0ed61c74356874d0e42169c39c840502a20554200864b0cc218d431b863302f204b409784790bfa1de438686b70d020e641d884089fbf0ef42a54fdd809a078a7d8c23d1aa91e5633d832a8edf29d431c873989e2169c2c1cf29076515fe33c832a885b04f426c432b955a273c19f842d1552108c19582770caa19c47cb8a7f12fe06847d1836d1df6138437d8aa30b4a1dc409e85d109b216f42df84c99f0e2a2c515849f8166096a195caad1552108c19f8ab10cfe1684278849f07663dac0b8819510ee25fc1b48a7504ee18e4195864914561e44053825b0dd61e5224fc33f0e9e1d443b587710c92198413b85d0885b2ab44e7833f0cde19f45588a7f0b4209fc24f81a7085a21dc0ce84271df61bdc37d876b0ee21744330864909ba14aa216c9cf155a19bc33e849f067e13240d38aad139e29fc13f852b155a2ac42d085030ede16f454580a90822104c1ea83bb085a2a7a264c9cf155a19bc33e849f034e2ac42d0833f08322a2c054841108260f541dd8a9f0a5610b626e85030a1a2a8c54b8637085a192426486f30f35127e53f827f1562168419f87fb0fee25fc1ba84fd1faa1be437b86fb0e721dac3b8864b0c92197c33086350c6e18cc2e885cf1546109c20c857f0b06051c43b8a8b0d6e06ac05484130ef206341d783bb0bfa041c54f8457093d3dbe0ca8fb0865718e47b785bf044a1db436686eb065609427edc3bb081d3f66073814e9faf06541d94fd583263bea7e9ca9f096624127cbc33f032a13cc1d98fa31f2e1d3a7e8c19b12091a7634e86fc9f9f10dc7e54fc580623c3a7d8cf6b0e3205427d2c0a704b53e8e77d8f439e860eca7cbca7f0d5a0dac53a813102a13da60168f4f810202627a2c1510e320eca3bbc6ff0eed0cae0bc832a8eeb0ecc3a987748d2f1c8434b42538b82094a79ecfa31f2d3cee34487069e531924793c76b0e9d3c2e0fd8cfc9def12e454b4ee1884a21da488c04900960632484c55d1f751e961dd84a88a4f18dc29347a3806207123d0cf7307a51e7e3b885d08f2b088c195479381ba179414b478f8ed6192a3c6c0351e511e2677b81e28f071544785477d83723f123b9c1b51ed11d560dc8fb086fb0df47a245d3883a174a3a5c2731f490eb61d083ac8e93242448845278a3a3d3a0d7c1af1e750f660168f26877300a479e438f86fa0e3a128c38304a10e661cc83d88767146c2934397872e0eca1c0c39707710b3e1c082ce83a706c40e941cf8362073a0e8c1b103a1094e1c1825285970e04165432786fe0c9a0e1c1af03850a260da82888e030df4770438b86fa0e2a1c4c37d071110ce1cd8432876b0e5c1da43b7872e0eda217c39b085d10c61cd84308997147426544c98a3a132237fc7010dfd1bc638086f08dc71c04371469f8e021a7a0bfc75502fd1ace3aa86b28e3f1d5438f46f38eaa1d2234ec7550d391b0637986c08d2b1bcc34a46d58de61b523a1c74b0e851cb63a5872c8e6f1d2c39b47718ee61dc2391c7730e451b2e3b986ca8db71e2436d47398f121ce23b5c7950f251d1e3ca87468e3b1e5438e46ed8f2a) (ReplayFast.packedGroup 6 0xa041388a34a137165c7a950998ac6195c3084fb788f23eda818c62700dd080e013811f040640c284bc5ad212b151430950938016005408050919fca070a847c2930522150400a81e6a11b002c04a412d825a162a845c74d0b1142262ca86b69fc7155410282b31fc5421e0078fc8a0fb1544155907ca10b1a2438950838aaa3f8e7f181ae929f253c2708954a10312d425e88a8916f22b441d84b3116d05fe29080a102fd41fe0908062820b031c1538104a0fb176c837507b8afa01640f35079804e0acc08f8104a0ef165c7a550758026024a839c577072d41c62668f4aa0df189423885fca0db15a42438ee6a0d7165c2d650699112099451e506794fa09b451450658bc60a4a831c5671ef141861a28a76a0bf00ec0e4505d8916416e0b480fea0b3005c0804ee582d23b9282bc6570c2941562f086570c31414e4bb8975068e2602828c07f045d04160788105035d413e2bb80450701413601380f1020a070a825c5df019610ca824c02f090a411e0698100a08b00cc7e450438bb617f2820c5e11f2540fe018856b1e1d40f602681e08eb30dfc31c8758a0771b7437a5039837606e412c46498c72192281bc185082140d62cc85aca067104420983db1fbd40c60318f3503853c4e0c680d71e2540be0a384d6a05b028c052801c825f04bc0a8502b826218e41944ebf89c20f5c20b8ebea05334a461e81ff1c09409e71c8c4b03fe353a812c20319f9408e2b083a6a0433c9c3254c35986a082c0fe8d4e986b33fc1028e389817302c61a8d1703fe37c261ac20d040e33b2605cc23186a0804605501f8b6e12a280ec00b013118ee03f81bb0c75406e17a810d0c3a0b3a76fd01b1cfa18a476f501b8c4a18ac73f5019896a12ec59f50178236063280ac5a30c95160e31b858281af036c06b818ca027169c2d2895aa02310dc25149a389e213cc27689a2a007002c00980989feb06647fa5001834e14342954ff586b20be41c54b33966622dc20b88969667109420d8b329fd718dc2748ff29fd304ec0c64fa381624042451cb1b083e228a146c28d20013dae20c8b3295472a8c5b44f299e522da445d841f166d3ca6794842908422cca794c8b7083a225a30fc0b308250446088861e9def0f1c1104ee18dda1bda558c07f0b3208c2556c07f04612aa61b68ffe9547105c59b450f89fa16840ca84230762143c2c1476d8eb21db234dc69b07612a7e0168090952f10dc2534a8b8ac6184a53fc04303a51ce60cf84250e71053e072818f029d1d4631b86488e471c8c3a84135850a04d253ac0d1052128ae08d84a8939f3e9c12e490589662d5a43bc0b304b9187e30f82cc8ffb3d347c3849e8ff313640c484108f3f0c3c7f746818d6a0542299c5a304fa10a47b58f290a1f1d44330879e865700d478d41378d6a191a096c6850a6504a621b8f1c820f1a14382406f80de2ab47fa8a2b025221da037c10700de04b453f827f139e2a5c3408aa8825b01bc33e84231551041e083850f025a19e4554832b0ffa1fe454f81a314ea2a2c0548413077e0234047801d026e05bc07b8ef7120929d60378a7502592a7e037812d0cf23b84554412d955a143c083812d10ee068c54b852b15512a5e211806e8a1f041c0378a2b10ee143c5518fa3156219bc2888aa9152e105c54580a908260eec2558a9e9f4719ec1ae8a7e954728ac43b832b0a1e19ec08387fd0ff23e8c0548aa29f47068c061808d011e056c488801d031a044c18d8a611bc52a8e287806f151629d620b8ff48a1f01bc55684231552143c0834a2b80de109c2128ff5155925fe01c8fae880b00bc488801c83bf244403b4107865625fc0ef8a7f020e1014554866f15620d7c5154405820e077c53f897f065613cc1ad8e00820f041c2028fe88d5706240614405820e01bc2118fea820f041c5568ff5012e04a6202806e820f25fc0ef8a7f03262ac426486f90d560d7c26e809700de108c20c85a115522a2c7f981ab015218e431b8a751546051c27f818d152e041c061819300ba01d44e789050606039c0944a2b89fa380234bc3bf081d077e34b806f0cf6108c556412d884e01be19581df00de068c0968fa314fe09cc4e782631456029c12e80c303aa08541098a611cae090468a4fa3825a077c03781a3065619ec1c98aad04ee099c4e78a2b014e400c7aa4f4583423e8a096c1df00de068c19587fd0ff237f40968a7f068629d409d8339067602340478f450462029c061818d1222035400e4fed81a20402096c6710cf63fb2037c06f025a19c453f827b1fd1401603a8f669ea33d4470647fb8a6e1fde2a286168e3b15ac7ad412d80de25fc19586711bfa0d6c53f406f92fe077c19587fb0fee2ac438e83670b4e3a642d9867b14fe098c1398a2b139e029c12d807f0b3202642da801f00de15347b3812d15511c7638e832b1bfa0d7c53f867d0cf62aa48028aac8e3b06540c9871ca0230efc20946f3847a36e2265c6f30995403e29b8f4aa01b3bec805c15120131acc37e41df90ee0cac0ef8a7f04f237f41ae8ab10cda077c53f887704f20cac6fe835b12fe0d0c53a813b06763d1403f8aad012a169400f8037005a00e401a8e2919ee30a47068c710b6215842b18e271c56081c0d784791fcb3f941d34f458a6e16647bc86d19c52091c67b41df90ee19c433d8ab1155a09f47a2410b83be))) (q (q (ReplayFast.packedGroup 6 0x34b469e8d3307e6352a51dca3b13d6098c4dd4c1180b2078a601cc0303ee30428d2c0552349468604a913181564682361c57922621b0c2c451bd8472301280dc199203546ee44a8417116946e66a0823919c146de8db8953096e24f28dbc4bd09762d1a89ac5f1226946d68da885104c2219a8dac26504ea26ea8d9c83904ca23ca8d8c87504ca28a2197c32f052d46be53e8263145142c652e88f3097a2962443d0b1110e098c43351ad916a22ec8d5c4bd107128ee1398261147546668cc874b10a132d625e806e996317247574ca79952329a64fcc9f196232da654c5cd0b9632d2653cca90b92329a83ac00b20e946a61969116a34f0aac65e4d39806a34e2362c6c50e2a3ce28d2c2d503c9468e03e8159013146268c485cb234546268c48d4ea347172469f503b896a3ce280dd01b20760e2a1c0c683070105ae0b580fea34301fc12b519f8af216228cec16701fd466e7c48060a18700c403a81c49a73059c86180fa9a5f05b404b4d2d9a7234bc1fb8d2c9a730fd41ff8d38a33309e413a89eaa32f172c7695195814e095a557c5a7155d464e4f58a1f060e23828c8c0a7231f068c061518d842e0f4a8c5c07f012946262e68d40a30f0cec7ff8143013145260128043226245240305185805a02528c1c5a71441457e312858ea2b31b3c144496193de0d9c4b0403b807607127a4c0c722bd1a1e7b08f4887370e6c343410b837a042a2c0c02b0b013f962a98fe4a17b153c85e4f23857a3c8a868c2a921a1160e2718582820b009c082428d80aa0a323b9c2ab0ee525267ce89489f7715547dd50bf804e45627dec2ab1f790e0e2a790be82ff0e0c0bf478b88fa1e2a7eac35b1fa929fe0fd8a7ea0570d4c81544c9832613221d8c195076141062429040a30302a4209517f9b92093c6c24db9848208d46dc47c984c609843e4517d837a06ec8bdc37322f30dec09d833ca2ef00e47a74f1f88ca3c7a8bacc0b03fa082c608517388de0e9a8b8c55d074d45be26683e8a2db097411750a1807642828b2c50722c945ae30e82cca2d301fc8b3c07b04b51c8e1d987230811459621b8efea2c7069c295405380a60632812c209041e4092747c1a3014a0632658c47308f232c2742c0c70d4907462bc81d099073a1472a82bf19053a1615482a7196d1ec6054818c8f5f1ebc3d8854a9047207c25988229d033a041ff83f51d1d3a0674283f71d012316462916314f2039448e516381d6039c47d48c5918a25dc074898a92f70d041a2897a929325244aa8949095e2d72161c285058545862cd808b0a120fa2843d0630bad3f5613d8fd49fd7027c21085bd0811132e27486370ea23fac3cd81710995112684384489e3f009c15f8f1ea2bf176c143515d8bc6437a8adc5e30c251a9601386a5038503ce7ba80f2a2b30acc0e1515796322d1c20f88a09f7b031c2ed8fbd20f9455620c89f4a2a71c5435f507988a2448a101c2070aaa0acc83c8007040540c615b9030a2a311942fe474d8aaa080485a874d0385453e109903e9fcf08447b94fbb840e070a2c0c52d0a623eec1d385811fcd2a3e54984b3151d4536305837a9fcb00ac7f2514b842a3e428a4cf070d1d451e2a285390b69441e34a871691ff23fc883890091ff12c425e88fea16b155410090b4a28b15b47bc5143a26602628a0c75f0b0d44fe22b8b42a27b1d7c844c6831e7106ce0d9854f21111a1e06585df0d0d44ee0f48f72a27311b41d35137820e3e0289ac5f3169d44ce00b80fa9f2b15b47ca43b7880e0eda894c62522521c12898c579008607ec0e8512f8b3208ca865c5e30916432a896c03d1f5d44ae2638434a2531a142c3512781a20a5a778c2d11de13f1610b8fc4a24b00c478251238ad23b9a80cc4bd20310ede023857b076d3c7e2ec8fb31e3d448625e8b24a10f14e484350a38a6a428a88fc5651f9944762118932a2371dbc32251198b32445e03f82329f673ecc2ff511589d2255a889c56b1ef109460508250a2233dd4076510f8e7a1c12886c217038d442e069844ea2131d743b25107896a2a6a7b2c3a31ec944162b38fc4a2070afc0e151018ace3fda806c59707c51e7627e842703220d7c140879d201943fe0a3833aa1fb06e40db821aa1f7041c2c450f98c5607e42c55081a10222da837c55120dd43063538737218203c287bc04703a11bb63768328a1eb19e42d950f38c4a12fa878c5990b6943be2cc85b0a1db165c1f350eb846214fc0f150e98b360fa2873c513027a1462872c13d09b542ce2bb90b2a1c70b440f24a7f8af229fa870c5770b15437e1688294a1bb0f1402783d2a1b7005c04c50d98bc2435e2668f92a1ab1c24869c02b204543462af85db03860a1c36786b8a19f064c80650cd805a026221ac0cb0bbe10d2865c6570ac6186282ac5970b691e2e2b190548dab1bfc3c5468785121b5434350c98d9e0a1a149c2930a723de2863c00f002e0252862c0130129430e00b80929e4711942ec8f22a18312d42194fe59fca06ba859c045216542fe2bb90bd8b8e162285dc577216942e60308f890b1142de315858aa16b17342c450b3880e0eda858c26504f228ea857c5770b1142b62038894a15709c414088eca153059c04c50a7856a070a7b1c025074e3d8c03050a58aba0ad4848c02b2121428e29f85b4a14305ac07e509f8ac618442a285aca13b) (ReplayFast.packedGroup 6 0x4a2e02381d29fb313ec7ec46ed8dda1b7a944c34b069a2642943c50308591aa6354876882ab03940aa526984420b5410e525788362cc28f3c2b91955427684e8af704da293a430c8611101471673986251ced2186450826f10c1419e1dd8a2aa03f12d44314f8f81ba1132441c8831f1e2224180882e9f1f0be417d883a910701bc43783071055215e4418856946f419c14082711449220e43a826f10dd218e51b888310c5295652a901e946f28dc138826d160129567c7828124ad28de51b828114a9407e8e288b49107220c13788aa9f1f2c1c1368a589dd3407c7748b0d04da2972774cee91f1d407e80f88baa157479c855882f04de20a292bc2711471479e492883904da23ca478c8f112a609c441b51c590ca09bc442501f9dd22222585c0d3091d2b3e2b185ac931b050c8f34353931a2b3c1a98b0a9c9f393c1508d429897348c72382a91d352da65b48c4b24d2254a625c4bd096a2d6a622ce990b923a5a4c7c98f09b5310e62185cd0b923112621cc430b96312a805c5e305292c3e20c8998931f136421f851880b7029402d497d92fa263a568c43b094d263e587898f06a62b42574c5f3247a25024c4d24b203d0d061a0835706b226224c2c18324ad25ee4bd8adf130a0d94538415586ae4974804815494e74714211841915d1261e0c98357201649724bec98712fa0d14539498786ae0d044c349ad86ae0d644d64f7d8bc63df2942c07d00f60632426c425082e2132916d22d182504461428110a507029c51d5281810e063293fc2431b7949f60ab8098927312c449c47af89621eba93dc54908991aae0c086aaa4f3124424c85e10c2549de1d1839d091d49be18089c29b7336e4691823719c1489e25e926e91db489c132827911d928f693b886904f228f293bc26504c6222293acc4d0472316a939c4bd137149c625e8a4ca4df12ec57a526d896a2822935c01100320252934c4b1128d499e9338245046e36ba933cda90472396a932c23919b1498e121823518cd493e283924ea4c3196430c525f89e21c8a92ec19306ae0e2a92dc0e500dd05fe098817ea4b30b6c16c811703c5495e0c580c2887310e42535255894612041e7439b836a0e6a929c3bb094549460dc81bd05b1493e21e8efea49b3de410e524b87460e7c2515249878a0f3a91cc5e10c2d45d621c8f1c841345d41048c0aa37348e48dc522ba456099451c5247944a09944375245816a0632582c1a106ae2c12921c5a72041490617c806ea47f020c1184a3f947e098c13089ee947f28fc13989bea473090c91c523d8bde17c447e523b8bee01ba91ccdcb046a350291bc00b002648d60d18098a46348d41309230a46b28e413989b8a46748cc139826111d948ce466826311a948c613189e8a45f48bc1398261147948be4de826313d9333618083071385306e10081eb1835331e6638ccc9b0b01d41e94ccd9a7e07ac6c240519fba0142663c20103ee331a0fac20d03ea07fc666522d846a3082915c8852453098c43252279052098c4174f43833213c47a18ff4a44b099451252238a1210b235ac5a709fa054c35a864aa4430b84110485da442488c139826110b9488e910884904c6212a910c27504f209944d8521f82360b7a90ec4bd104d40862f89020a43709dc13388cc9e4f0d84793502189ea0ec41b290209e4f17c47935219a43648644be521b81ca039c54a521981d22682909d213097a21ea90bc26704fa215a90ad1bf1431225620b8894a423066c0cb884e990712f45a34c59990631649088d50a20f12cc506504f808a413c8838060a42722d41328a58908b21141328972a4230aac15f8d0aa41f099c13e886890b3099c13e8858a41b12f450c520b924a09e441c52058636086a607d205041a08046075209821a45aa903c9ed097a2352902cd3f03fe310a582c4f30e033d0c38044e589ca2c1262ccc8318b1480e2b283d2a40303940a951ffa3fe099c13d88eca3ff249413188f2a3fb15dc84151fb89662d028fcc045233642ba8fbcf0123eb0b6c8f9c0d903191e3e3c786f6a2ff45fc2e58d8f049e37428f8c1d5063543de08d82dc9b4f0a9c6d347878af643da197c0d9065d1d1e0c9835f07151abe3a386f682a7054c0b881548cbf17c435786b30f0e1e6c7c2864b0cbe47c2793c4f507623c9c80a51f18b9218b25b4cb6912b212cc5b051ef951221d420f8aa6a3db20b413e8ac8a3d709ec13e8880a3af475c13d827d111147a611c8cd6a3cf04fc30d51cf82da0dea12bc02d239e00b48c5825683e7082c0f98ccc90f7297413288ba90db0c04414482d90f621b441582e9105921b617a830110d921ee43d806f05ce20ea41fc83f1052039442b4ac9959201bc53282f512052b26564830105d2243a564cac905ce25628f2c851109a478e20e884e910f221c13d827d04ce217277acef51cea172473951e193ee105c50c51df861224928eec05503c9472e8e58d32a3b7297c13288bca3b3020404a51d7917609e458651d58f260b7a8e9c8e1143e12d450551b591c2280425c8a18a33346d413e826704ee21223a5d1990e9609ec13e884aa3a300b48d151cf815602528e6c2170f45472e11c8cdaa3932c1c25e8924947728ec8e3c27b04ce09dc4d851b7a36e25645a684b916d14716583841715d5470e4938b0909722be28e0c147067946fe25e8a1e9a5b)) (q (ReplayFast.packedGroup 6 0x2fb429b907117552f762a6802b17da14e47928bdd012e431c284851108993c9629b90711e963f2c04b4bf9970241c45c14bf782d23f425f9c0b917612f3e5e78710876b11fc7c940418a42147c020804f076a2f625f6c46117e52f3e236854d07f20fb45e78bed17e70e9c79d8bda97db14dc5f78be120e22fa25f2cbf117c641c45f54bdb8a3a147c2ec842e979f00ac5cb856707f62fd25dac0c10f612ece0168f4b081602042688f250319155e0b4816d16fa155c5df4b8b8bb2147428f8b8a973b2ed47af8b9c9737020400e4b8b88ae10ba5bcc07f00391cae2e58ba28e234abc5c5851d0a3e1c445e7802907f20fec1f68bf317f22f942cb907117da032423184310d121c1c1d3856120c62e6a388c71116f24abc5c5872b17da130628f851b0242116426092b50e7f1cc439d472b8e5614dc2b28bf907fa0fc45f9907117c91cae3888b7917ee0e749578b8b0a3e146c5d980391f92114423d8bf302420ff41f784c117f22f9439f859720ee3d4c040872b087e10dc958471197ee0e749578b8b00664af47e483c725762f6c5f6907308f61c445f9872b07fa0fbc5fc8be50102165c83b8f53087e10dc5d992b18a42147c28d842b016e024c8b1881925614af65fb92af171614dc2b28bf907fa0fc45f98be520e22fb495dc3c717b61164839908525694ae63a08712a56f01ec0408410a0e7148428f9072a17f081485f52b58a3a147c0648430976717345d952b381a60072958cfa300394abe95792b117c94abe9578bcf07e20fbc5fc911f17e54ac69578bcf01024ac40b4815717e60ff45fc912d20ee120c26b47638e561d8a958d2af179e00f404c52af87f20fb45f98be5006a05a47a752ad8bbe0a1a955c42908422a1a380c1a10e014a860d48fe0a13b09e484e50e9811643a281bd0370a5548ee77581e6a3d717bc91d51d589fa13a44d2419183220d9c0a8509d833a094e1ae8efa8143028412950198cc219127d9c3bb0f4b1e94759c18b082535ce140838e996f0eec1e84a378776187a4d8c01907d1092e0e0824a80cf12047e4406580ce000403248498aba0ee42ed8fb284db21244dd885104da27aa430ce3708ce3852194d09d10c107e61949019040a07e465d4857842e3dca425ca3710ad2126425828104de2122425c9b104e2212a64fd039003a3e9c026825c8dc71b8c7598c9e969307ac0fe8d729597067477d4881910209e45a44881996e2202536cacb06aa0d0c5364acb959629e265bc27b11412d268f58af68dc732dc75d447588ea383c71b847918e90ca66f88b4919d905c60b981710dc50b3637c86f50dc21bac19482cca2e7144432e470d823628ac78e8c1123a903d67768dfc81df1c341c4400381ea000c077497ba2aa106433a89f886a725ec1a9426984d24a82791c02122e53c7e2af8f1e8aaf155c791428d81aa0a32620c5611881040e0b48102a44f167c913520985ea48227ddc0231f7530462be8c10a1830db47794f13873e3c4a086c0c9218100260868008a033359c0f68cfc969307c46ae4b439be637ac1f88de8904718a43158e3a8f6f2d0c5a447af8f5e208c3db47af8f5e1ecc25a88188f5f12f43d74939a03224e2705c3f907de382a615cc2b08da11bc63d52a994e609cc8aa529598f238e46ef8fbd1c7947ee31291fa9db7331c94a4a099436282425a88de9257107458d84bd125509ae1358b469c6738cc71b8ddb1f7a31d265bcedb08c632da8fdc55d005211e47dc8600a3c347ec7015155a3c2108c8aa447588ea31ec2398c6e88eb11dc23a8e14a52b33dc71381f11ac947ee67781f11abd1dde3bb838e84d709ac49e8c178956251a135c4b923f509a6135826904fe29623bad295161117463ba85d083eb07d460b52a1a54227a2953c8e111aa09bc4665107a20e238c25888daa20f12f488352a58e1a0e3a951c4b314154a762578a08a29315540228f369cf31d246f94e6b985a081c67f47778eee173a731c70d1df532b622c846b1dad306e238846908ae32b2601c24f180107d60fa8c1b180532362ae8d5099131e9c3e684b30fa1311e6448c9108c23232620c5590aa6353a61fc1f1210530060fd914897ff2ffc23c84631cf12ffe73584651cc52ff661f8bfd17fe11846004c3f987e11e42318c46987f31042328c3ea1b707bc94e4f0b8bb617fa615ce1508e231ba081c03508fe040a60bcf0b1856305c6034f0ba1b63c2c65d50db840e07bc6b34d77985608146034c1d801e436a60bc20703e2305a60ccc1d187630340f88c18983b307469381fb198130760f782071aed26ce13189b2960f30b4603823d183928e6714823d1b3509ae583826b14714a8650c826f1371367e6cf8e03047633f294fc07d01314a760218f3780463cdc0e1529b805211e44844f8f8bca3e3a913c5591d7936866d09226a52733f46cf823d1c713b8e1f883fb1c15365e6cb823d19e13666679823d1b3136867718da1047633fa913cd951c0a08f467751c3a386489c94952998022006404c5297995a118464e529595fe12d44915293a526248a868c0c721a14a4e25b891c96872d0c259893ea523173c3bb8efa9f3b40647ce8939927224ea947c0dd0929263e0a0898e8f1f108c55146f186b21e3c92e46ed89e20eca371c6ed22d519a61bf861d05d20a1433486e30de24a368b5832982ee0ca23c7c4fd0f1d) (ReplayFast.packedGroup 6 0x2b9c33181750a5619e433784dd16562cbc2d0879d06be3fcc448826f04fe290c80289f2901f203c40f852b08f60f2240fc1830951203e33a866f09523acc067c5210a3a033c58a476388da2f2a3a2c5210a3a146c594851f0e833ecc5a94737828e136a397cbc507f22f7a2c0c3ed07de2f222b7cbe107da2f2a067c5210a3a033a2a6c8af0bde22b21dac08907d10eb6008801b01f9033e59685ef165d01e6388807907f6171c2a88041019e0fc41da83fd0a9a2e2c5e18bd108f60eb401983d08a9b15445c58bd4876b033c388807907f616042b7854d076915be2348b70819f1c4403c83fb019e16042b783fd0769160628f851b178e189422b8745097d15be067854d80821c442a6847108ae3f345c1454d8e22189403c85c70aa201045d7873b0e821cf439887650ef62f6c2c3858f0a6207a47e685fd17060afc7b98b92876b2f9c22b872e819f01e42e383f10e2218941fd855100820ff40678bc5179213348388545179e0ed43a08b7d0eca15342c78b8d03d23d6a067c07907fa1c4431285c70aa2010401c8fc9078e11ec39b8763175901e603c858112fe1c440208451019e13747e6847b16e22ebc1e3873720c615ba067c71108a2033c1e38b3100660e743128baf0e761cf43418b6f0ef641cc2418b7f20fa2edc0de80dd101e2ddc21b907707de2f42407c40d082602043bfc0b10039033e228839d00821c443128baf0e76203c2498b6f007a2dcc3bf8b81077e0eec1de881f0a963d1c26a80cf011200725c0cf5309a9203e3888625073a00e41e8880f16e610fc21b8b77077e4adc00e4b778a42147c28d8b250cea2c825b9c5210a3a41dc56a8675206e2cb2407c5210a3a207c1dd8437101d207e28f851b103219d440f4b71972e2dbe341873120e62f6c5e94b3197aa41cc95c8bae8eff165c26a472f8e5e2f9a3a2c73f17b515be228873b0e8a1cc43608bdb0efe11ec5c2856f17291dfe5c1856f17251cde2288b73175e11ec39d8bab16e11cb62388b848e53165c2a545818e522fc403c87110a3e146c3128469097e1cec341907317b216041e38b768b031c4428f851b0e522fc42348625097e01e439d873117b62fac02087450d821a0c8398bd90b02120c5c48695024215bc5cc913b17e601922c0cfc91f2a0f1c00f803d17322ddc2c08b888e5301e402087110a3e146c7e68b890c4a11c425f873b0e8a1a0c39886c120e61cb45ec8fc91f2a0f1c00f8b9916ee160610382bf035d01e603c87290e2216042308bdb0e661cf45d945818b020fb45f1458187f20f545f5855117e22f942668545076a2e2401485808e5f2f6c399873d175d1ca6388804107da1c6c2a88581005600a45c88ff717011c6e2cb842a8b231cdc3bf4079979a01043938079085716c41ccc66d0b6901e6290851d0a3616442cb8599178a2e8403c83990e361c3c3949073178610ac04b80b70e5d10ae56a8bc5244610aa56ac5210a3a147c28d8b5307762ca2215c5210a3616cc2e1842b07de02dc5e48d2f177e3ffc59883bb166a0d4456a4b318a3e146c56d835116bd1c9e33790f48aaf19bc2d9454d8aa211c401382bf175e1cec3a2873d0d061b043bd9073217e070c83e8bc3177607a40f88b9c8a7714fc2d84041808215942eb85570e2218940208bb10b8e148428f851b0a7615345ad8cb71661153633a85210a3e2cdc65b8b608a771c442a68537008215b42ab8bb10aca1c9c2e3853d0a760ff41f88ba5175a3d2c040803920e22dbc2818f6896df147c28d8b5b078e2f72393c5d70486171c01c85210a3618943b18b6f0e4e10ac1fe83f1016e2e545c880811e9641c404985071726140c22b8b468e4f1c9c3419073078e2e3a3b1c5210a3602e4106842b0ec6163a5d8c5650ada15345cc8bb10b9a08043128bb30b1e2fe63a0876497672ebc234845708e22fc45f5810317112ebe28f851b21e52e8e2e68bb0972f147c28d873b21e52e2e2bb90730c4a1a0c8a0472d88a211ec5ed8bea8e57140c8b14557808215b45cb856517ea090c5d740418a6e1c44290851b00822ecc3968bcd07e22f148388bc717161ccc39887290ef2155c395842a8e5b159c5c68bcb0a9a148428d8bf9177e196c69785b3016e170c215872d0ece2e8c100915e97f3159c5c6824117451cbe397842a97db08148534557816e14dc8388bc70aae025a5eec5b709492f3e28f851b0c4a12fc228847108ae2df486b8bc6976701045e5804117921c441fe8bcd0ace2e342a6851f0a36189423484bf0e821d945d185cd0402163a397c5cd174501063888bcf00821cbc1fc8b7a97571cc45ed4b7b87f62fc2397c54d0ace0fe45ca802b0b03147c28d846d0c4a16041d3456f857e3eea020c56f179e1c4429e853b0a6e1534397846117da2f6c00f802500521ccc387907307f60fb45bd856717122f645bb8be302d201045d54b7b8a7a14ec29b8b6f16f62e3c5c8804f02d22eae0408f53003a03345d9472f8ade14dc3978567172641c41f68b908e5f137429b83fb07da2f922c0d10f097d15be5e78711037e15bc1f6854d00562fb429b872f0b66170c5d5809702d22fe415f802b08f20e9c2c091289757170c2a6802b0a42146c05b842b0e521c1489c472f87da00ac2a685210a362f7405b8bab0b9a0804215872f0e521cb436087050ece06bc1d385f30b1d2eae5d2854d0056)))) (q (q (q (ReplayFast.packedGroup 6 0x14aa340c681060e0bbc486468192420bd455b43658d0219bc33a83650e1e1c42394c6470ede0e2a388c51f0a3a2d5c4a1851f0a3a12ec40746818a360d9428e80410bc2147c9298b5286cb01042f0851f0a361a0481784d71dfe06040c383650e22129c59f89a709f22f9c22c8455170a1d845e4471180821784340837589ae060429543658a56010430385e30a3e146c21c8b5f134e2a6c56d84fd06ca2ee45e0828506ea2b141c882da8d03010426e864f0e2213fc28386051f66198c0bd81750a3e146c5af89a715362d741b286811f091c46020864f0e1e1ca438886730c2917de20685f708211c4628f851b16b62d7c59f85e10a72151487385ad0b421c4426d47298082193c33a86148e2309fc5f5876108b22e22387c0410bc2494a36ac51b0a3e109c45483bd2301199e2a583db09b117ce28e851f15fa0c1c4a145ef81ce13ea2f3cba317e915be2f08efe8a9b185402044fb80822e241fd906d16f9055617c815489a70d7c09b4441879241141e843dd871e1b5431643a38a7a152430843a187420e8a1d6c84f084e28621d1cb7b179104de27d81371fb10e861fc83fd17990e5e1d085630e5109fe5e6845508ce2fac2668bf0819f01042b1856900f315bc5f183ed179901061d18397019e01e402087110a4219e492583dd087a09fc8b1852b0302060c0d584d909ae3e6425483c309a627cc22083ad140d134e58c84c1884e223213fc0cf072e0e8c21e83dd0cde19e433a867d00f2199c29081750a0609fc5718b1d16362c644c985a10982109c1af89f1111a4a44802826f148109fe1cb83dd0cde19e433a87110a42179c13f85a1167617cc546427f8a421c441cb86750cde0f7406786790bce140c33e807904fe2bbc59d84c10a9a27ea260c66702ea0c144d8427f8a421c441cb86750cde0f7406786790bce109c26085030cfa01e433381750bde134c576899d200a0d7c4bd827f2521179e59c85ef166d15361ee83970cde19d433e80790e22199c2908175084e130480284d315de2cec524854d04de1dda2b7c3f107f62f122a6c307126d134e333852102ea17bc2d08aed148e2674137835f2521130644c85ef112d10f627f8a97030614aa1eecfb307470e5c06780410e22148428f83a30cea19e43378b2516ca2d8421385a1115a06ac7b8852b099a41ac27f913f17d50e8e38883dd0bde0e5c06780410a42147c33c866f164e0e8c7b8872d13e50f761cb80cf0a42147c1ee8b1309fe14ac33c81ab1646109c44743dd872e033c02083dd09fe19bc93b91630a561fe433c8181030a06ac1ed906b1e8e104c28f843d084e20747ef443d8a3e22bc45588410b4213f45f843dd872e01e4020851f0cf219bc5a08b45084e168444d8f7120d62fd21d1c6210bde15342138b62872f01e438883970ec60e5c40f80cf0082147c28d83a3087a0e7c1dd83bf077a206459f84950bee10441ed83dd0a96179c28d851f1032034400e802f07a510f61cb83c887470e5c40f80cf0a3e146c1d1843d07961e9440c8b3f087e103420983dd09a613340c28405093110f61d18397103e033c03c80410a3e146c1dd83bd10322cfc21e854b07b615ba1cbc81f019e147c28d839d14860e5c26083bb077e206459f843f075600741ee80ad082113061ce851f0a361e9440c8b3f087e0eac206841307ba1dfa1cbc81f00f2033c5218711072e0e7428f851b07a22dd45f484c107760efc5c38819167e122401e84d509ae0f7454243978a42147c28d83c70c3e2f5c5f48bdb0e661c3c39e83971e7212fc2b88b9f0c523f7410a8bbc94871c4402080791629281e2388b868e5b11447e4803d08d21cb4266847108ae2e0a40fc5210a36010403c80cf0a3e2c8440f8a0714862b5458b8711162b11a42388bef1f9a2e1a56ac43716ea2fa426a84c109122e1a521ca07103e148428d88131022147c59080cf00f201045218b17086e0eac80883c316ea2fa42608b871f9a135c0448a8582820072521ca07103e148428d88131022147c59080cf00f2010438883d108ae0f0c1e08be90883110c22084cd0a960f8400e803d08d21cb2503c81f07a527ce236846908ae2f242668bc6936309fc3bb49a5801a44ca40fc0cf00f2010440f8bcb0ade0fec84d8bf4903f148428d851f16420f1c01990111f9117de0c4840b09b5033e28e851f0a3617dc0678b5315aa128a067c51d0a3e033c40f88a78cea2d5a40fc51f0a3a19bc0678b590e2217bc407cb3d0a53147c28e8b590cf22d5433e8afd084e229c80081ab23aa14a429540cf8cde19f42fb87110cc6148428e8175094e128c0c1852b0cea137433c80cf0a1a203c5738997125e2cb45978b2b060e0d7c2d08ff10715203e2fb9252819f0eec0674745a0120e2a320c9b10a9517de28e851f0e8a17dc320866f16b119063a2867d0a3e14742fb8afd00f21c4433381750cea19e45ab8b550bde2cf480089a506be203c26e86410a564a440d58281114d203e28f85f70a3a1c443a2867516ae17bc59e867916aa19f457e85290a5606ac4538281175914a628f851d200226941af867916aa148458f866302ea14a421385a1114e3fcc13f8fe1140d17de3a287110a42147440783bb103e2c544f98b2f0bee2a124f9c66f0e89207e29087110e8a203c1dd851d103e06ac44884270cf22caa40fc5210776147480089970cfa) (ReplayFast.packedGroup 6 0x244408444fb81b649ec09c44d3a496129c0c680d320590e862a98c8c871719e433785b322c6143433c86750cde0e841c544cb860a477a220c95906062c321c5c72b07160f1c26584d3015243a403a844104b63042220c72b22c60e2c265839f00e2069c33e86790cea1102269d0dd0a7e0f8a220d0e900ea02fc046815b1e96063412f85470881132e8b1850d034e19d41c583c7073e01d4038867d0cf219bc7b890dd1f5202fc046815b0a860e840c6825d08833c0451d831f1cf10e2e03881a722c6143433e86790e5619d48c083c908820e7429a85370a7a0f8c1c5447d88fa12b425d894a88fb2d1425a894088730f5c26543a187ba0e841f0c5a50b4e2d3a1eec5a50b4e2db21d0c4ad0976169c4a5438b80d604e403a80bf011a0634780831f0e923e445a1837584ba28ea1b2c5470a7a16b2193cf1d1df90b365158c1121ed0b2e08991f4858300bc080427f8332067441b417d85d607346ae417b80fe05d601a90a882e3108c1d940ef84f6168c80c80ee821f23844b580e5139903b617482850c7217c40ba86d70f220b0432280ed0dde08f419340ed8be218e414282e902ea1e4432286470c3a1e14316854f0dae0b0c1608027059a05c41c582c70c421b84165920922d607c42bc817d021e19a42e280ed02f609fc491867b12a509fe0e581bf0cfa48120bdc17b0cfa2352076c46b09ea03b4354858882f7286433d89e882e30ba4142817082eb1b74375928c826f04f40d3850302dd03f6860813b02de00d47f640cf8c1a18142a5407983523e5a020c0fd008201e406781370cde15a429581810cea135c2f084810c2104de2a68078819f010403c906d026d01e607e827f0082198c290851d02ea147c0678b1f026e05ec59786750cf22cb41ba8041213e0d9403c437589ba19f457385e9200211f478e89970d0217ca1b2c27f1eb105ee13f80410cae3d6403c41378a4209fc28e80fd0cfa2b9c02085e90cc605d42959163035624bc4cb86750cf219bc4488b2d16562cbc140830706be0d941c740cf819e03f4395827f0082148428f817b0a8204dc0c183751f3226521bacf9901fa19bc33e827f008217a4331852102ea147c5728b27125a0d7c5bb8679060e1994591436587ba446a0bdc0fd0e5619bc33e827f0082198c290817b02ea147c1b285e107422b944ca83e109fe0dd21f0cb27162617a427d43a1808217842a2827f094e061c7a984da86cb03f4337867d04fe01042f486630a4205ec0ba851f026e069c1f08365101a20543df87ad100e10dc269880a86cb010407e8137030219bc21c84ff06ca0e8221cc041087203f227dc4d312590f8609b818107c2135c27f84398cea18421f0c50109ad04de29586750c9e13fc30840fd84fe148428e851b1652204428f8b210ade0f042948999008203f409b84370c0a2a5c54381871262039426d84d7072e122c27d41378a42146c13f8b1701fa14a44cc80410bd2198c0bd8175126204dc3358b34826f0d9c09b40fd8a3e146c290827f1642033c020843901fa061c30b85e1094d03f6067827f0a42147428d8b2907c2136c07e800d087201043fb83e687c3010421c80cf247103f6290851b04fe10e458b80cf0a3a2ca440988110a3e2c842b783c1078614a44cc80410daa1784221854b003a0f8426c893101fa42642f746d5808209fc290851d0a362ca421c852909ae193c28c443984fe148428e851b1652204c408851f164215bc1e18041086e10e424383ab09ae17de0a28a848873147c28d852104fe2c8428e8b290ade0f0c409881107a610e40a28141005a007221cc51f0a36148413f8b210a3a2ca42fb8439086e033c02084d70a0a184a2fbc51b0a4209fc28f8b210a3a2ca421b8813102215bc1e18041030e045426b84db090e0f4c2c0c02d173515be13f80cf0a36148428f8b210a3a2ca480884408a5314a42a0856e8a5314a4290851b04fe147459480cf10262044020854b0bc23d4c87245298a3609fc290851d165214a42848507019e01042a286188adf148428d827f0082147459485290a12033c28386188a9b41b402045298a52033c290851b04fe147c590851d165200e48b28fc88a53010413f85210a3a146c594856f027a148428d827f102214745948041074216041b2853f1ea61cba1b2c39709b1033e06785371ea609fe7d9827f0a3e153428d8819103614a41b280410bee1b545ad8427115202a481946d58ce619b430845f78a3e146c2a6827f1032206c29483650bee1fe41ed854b0daa2d6c336854d0a3e146c2fb827f06ca206440d85290ff20f6c2a586d516b619cc30980408bef09fc28f854d0a36206440d852906ca0104243847d0bee0f6c2a583bd079109fe2a685290082147c28d85690ac60e8413f848b0a0e2a6c27d89a701ca251213fc54d0a3e146c02085630ad214a41d0864f16be033c59f827f0b422d6c33989488ccb0f7488d838a8a9b14a433786790082153427f87f90a560f6c0c08acf09ae12041d0454d8cde19d42a645f386be1ca2294c6650cfa14a43888fb30be5199628d851d0e2214a44a6851b0a3a0c0455045e783520e4a294c51d0a3e146c3a087110a3e19e428e8fb316aa19f457e83dd008214a42b185e68a5319bc388862106ca0104294861087bb01042f4866502ea171c2e583dc8e233ecc28e851f0a36229c5a9470f8356)) (q (ReplayFast.packedGroup 6 0x1d062e4872f237117263a0873507f617223adc6752369172638887630b9218ac3128d710e5236222e4c7630e221d042e487350aa610d42bc85890eb608e4315862508de1cbc6328dcd221a36b23b1d1130e6a1c443a085c9086a154c2c7875b08da119c23784511d9e32ac85082451d351d6e3b387090ebe3c1c3a087110e6a154c21a83a707ea0e7c02781b7006200742c0807f1afe371412780048e830e7c02781b70062007438887350aa610d43a08d870af21d6c3b1858b0ebe1d9c783870900fe372c127800522260e9c2368ed48ec718ac3128ef50e523b523adc7110e82361c1cf804f036e00c400e85d7086a01fc898875b1b9618ac1278e75042e26ea3adc4350e82361c1cf804f036e00c400e85d700fe44c46e5824f1376297488982170c611d061cf804f036e1cd43a0858107da360a3a0c711073e013c0db8031003a1cd421a858100fe17342a985790b121d9c384875f1e0e0fb41fc8dc71d8e093c00283a708aa11bc762810319491cd61e387410e6a1cbc6e04735878e1d0439a82351a651cd61e387411afa093c3888eaf0b9a10d41cf804f036e00c400e83c70bae44c44dd821711e639a4091862b19421cd452e47418e22175c21a83c7009e0e7c2e4824304721cbc8e581b70062444c8e6801d0c6236ac8988a1f00ea21ea0e4c1c90c611cbe0dd804f073e00b45bc4729842e40fa388c3c70e22013c1cf802d0e5200740dd823504863742394c0810e521cbc75647298e821ca41f68ec88e833b441fa8ec08e5f1ca475c4711873e1c440db8031139e0e7c02781b70062007403f872f22fe430c2eb827d2332221c10b867d10523bd44328123097a329c4348735a0be18c2397c39f009e06dc018801d2186175c03f9131010201ec443867d0e5e1ccc45a841111291cce1328a59083e1044522472f9da208e46e4472987f61ca2388c3c71a6234fc1fd8d4e886b0f1c21a872f198e1c441fd81ea8583034c16041eb83d607dc1008cce83d7353c0f58d8e8bff3ee42ff472f83d21e8a394c3f11d5510d61e384350e521c4422a846708da1cbc0fb81eb1a8a35243c58d508e5f1cbc1008d8b1b1a1e2c6c8472f99a233243c58cca8e5307a4882443583d2441421a46ef94ae296c25988f48dbb263c28a44d1891605aa21ac3c70e22331c0f4804f073e0fe41f686ef0dba165c3948561005608040f583a71b1a1c0c838802d01023d2c3988d8b098a134421a8d6d037a007406a8bb500ed1ca666383c70e220fb436e86ef081609741fc802d01022ac43948ccb1e5632e411b8cc08e5b030403b4729998e0f1c38883ed0dba1bbc205825d1562020401683f903ee33946a48237013205b469347118e22330c0fb8d308e2308040f58d7a8ddf331c1f6909b0dbb1b7410081eb1b011b7669d81f719891b5e8b480948dab106c4fa46a9a35622d2340c0a901460f9a222c39f0782045425384450a9519a690e884e8ccb198c65f81f71a2d0e661cc85d68cc708045a4465fa2d20262325c1511239043622c810c87bf0f7c2084647a2d2327a316c5612121070e2e585cd23123b7c6208c350056070c1fc83ed0d7e3b747648709074e114422a846f1db243646544623a50a007230ecf3f1bb11836715846d1c19181603784bd11f5000e7e080028be737841538c7a8bdf0eec8c045d38af243e2193c3271f51173e874849f07c9171615482bb057e31fa2d6c5ad054e0ae472645ad99320a84642456f905601d4467454d891a03fa294d06d02dd148682983412512260a266c4cd2081147e13e883a8a3b121c28dc5691f91140e0d1816e8a0300bc959437f86fe254c20c893086ff105c88e42dd86420b721b5c3f50e6905ce04f85d282a305441bf809682a305441118fa502e50b3e1558d0082e719c41bf88c711fa0d8447781730cf624f41338677127e18545748e0682e705444778225122a0dac4a0867702e623f20bbc5b31c7905ce49f837f118e19f433d893b127a3c9c49c8fb31255054633b8671127e18543388941247a0544477867b127a168c1338e3d1562368a0a8c671128205443cf8677127e185491e88d911fa07044a0850306fe3dec6a6867d0a3105460a8867112810546281867b127a242c1bf88c706ce168c280826711de19dc053893f11fa187417485f104ba072c32f864b0f2e1b84167817302ee0542281c37f09fa231a280c90b0cf624f41bf88c706ce18f433b893f0a0203fc47e8615247a03b47038c7b1b462454153832d1bc1140649f88fd0b4618f42f886151c7a418c680437f86fe19dc49f43938a6a150430c437f8c4219c44a088fd0c2a48f41b1837f121603b448a83690cf624f42d185b31d510dfe2808671128223f41b1923d0c4218540d283930cfa0da433d893b122a24f428d837f0c72168c32287990ed61dc428188d90f3e23bc2df82670eb6173c3118df48a070bfc13b8df48a0319c44a088fd247a188430a830f11b20704280867b1279140613b85a31a023ed471e40ed869a03b227dc22f01064a021d1cbff188d032e06592ac8717165c1f441a78a8e14f42da417d8e56458c28681a700e20e2c925867d0cf219d4337850309f6046c08a808d02da140464f81b9037a0e8c18d8e3f21fa1fbc3e287db0fe628ec0be44fba496129c254804f09f602fc0c64503834e458c1c5924b036e140605f808d02b6) (ReplayFast.packedGroup 6 0x10d405d88e1254600640e184350bae02ec2488005022a102450f8ad10eb51026310831c8177175c1d7805d00ea180c304894711e642ac41c83bb013a19f449988f10b82107c0cf84090e4a1a7c05d40b5873e0eec05a8f568c13006430483150cfa175c03a92128c13175c03a86030032070c00288630c12295408a84b915a20ca2304c019092219d418d460380ea00642eb8603062a221a301c49b00ea175c30486032155182624d84b51dd2180e33e8b68892300640e180050bae17242488075061e0c4c3fb44918032070c00284350bae12422e4d21f0b3b037478e449191c2044c16f80dd1e3a282c8e9840b89660f0633a8a188387085460840198bae070c00c8075110e0f0400c8075218d0f0600c80730106013c0a0c39f22d2007200cc019077605041938efd1e42037460881c30bae1e4c3a58083009e0e7c038801d044e3e9200cc0190386020c0e4839f078210d4002821b001e005c7b785d70e923bd48e943c19f52102c7a683c11821102e7d4840b1822127c04583c7039212442ce85c91a32344c1fd8d148b9308047338e7307f639f22cec1c9078e30d410581fd1a620fec69f44919dfa013c00c80830392175c1e3839f23a6462477a85c90a3e0074780822b194e034416d440b839600640e185d700ea0f040ea840b1dea2da48eb920b096a2a7425a84bb158e2c045a0901b200219bc4d6440b8032070c53043c180ea00640e185d70fed0dd625a8b408033006403980750386175c36b888685db1d043df82ed05ce29f2136c4b3168d09a625c8b5a84570acc049c46f0c5900660e185d7012608ac77e8c11009e01dc0538fa50032068c165872e803308ac608804f00ee029c33a8083003108ae0e4821b0283070c2eb83750392070c10d8005001e013c03b85d72505033e21d81ac810706e400d8004803318c40418019019e050404181c30bae0dd20d6c115094d05060e185d7073e304477e825b0b361d2c119807102163c0416d40cf8c62020c00c81c3019e175c1e0857d086a0974134878509664a9a067c1c30bae033c12d8a3a819f013c20883c50386175c0678435000a097408a826d094e03043cb40cf809e0f141cf8efd064e3c8406e801d012701c43a54019873e003400b8019000a15f4608875504b6089c045808704561ff433586871fa6033c19385e10899020e31881c303920e7c03a90fd043606b42be8093019e05041ef8fa90106102c12d859d20f6022480b440b810e08ac354818c8107020c042859c8283072410d857d0c6243f41cf8093019e070c03a8073078e013c00e86310c1606b40a08f170596035c83d849104b6166c36e4141831605045688fa88283175c2054093839201d403981c3009e0504301809288170eec20586228c07086c30480ad1f510506318821b035a43f42eb87630f3e1ccc2be839f003a0b2c06b907b04b6173c2cd814109ae180c28c479f8ec6086c0d690fd073e3ea46e1860904b60074165907a8ec7086c2088fa9012618260d686088e67022c24f8881215612e452a46098e66086a1efc0ad07bd180e30186090a951cce8b492850d53046c83d46239e9a1e920e1c677038515be553842510e9147e3cf85cd1961070e2b7867d0392175c0e18f830a3e188c3d688ba8c471ccc354451fa31209043c841c383921d8c10d856f0bae0f1c31191891dea147c315879f04ce09f412191ed1da2075443681c28f3f3ab42e58eb88a3f34e428f46238ec615bc33e81c90bae1fbc311887b0f3e1ff45648f290ff334541218e748c47013c0e4876321fa01cc2b7867d0bae0f1c1cf86a90e6606948db8b691a7205b424884a10876188a354c5d70d511fbe2b7867d0bae0da48d687ad8ade19f40e487338bae2a7c03f807b010245a439991b88ec715bc377c02d0ec5172601781c923123bd465381fd0566048c467456f8cfa0e7c0388075035219dc2b781b918223bf40538fa522d247dc397456f80ea02dc0e485d7086a00142e491891dea1dfc08a84a701a6329c15981230add172603a92150b91072686191cd006206dc3d68213000a1bbc3f78ef50ff2072453047f9802e0e7c7b747ef8f5a084c0028017239a00c40db839f1ede1fba3fbcee9203e42aa3f7c7ad0bae1fbc3778213000a005c018888723ae3c1412c825d0a6a14dc0c4818503163d8411987f70a5619bc2538f3f239e0ce23fbc6a904f247223f7d1cd006207223dfc90305c624923d2ca55215612cc43146efa39a00c40e48031239a1eb410986ef0cfa175c5b483c7006247343d68213000a1bbc33e80170bae3c142b591b7087612545fb848e8ddf072477a867d0bae3c142b587a50dde1e7c8f646ef8f7e43dc3778271116d1efe037882d04e223d41738a2e8f5b00c43b147a59dea18ac76f8629232d147e6538ef50246147a3ccc96912da12f4460479781ae1cba3c8ceed18891e1650589b704de27923bfd10714111dde4de827110a51d8e02780768e83299448782f915711cd6651846919391c4619c822e8b9301d447040058e6a1d041fd87110e8217342e487350aa610d4027839f0ec6333c2bc85890ebe1d9c78387090e5e339c127800507da0fe41d38d3d1a9611542c080811a8e151c8b747638e221d042e687350aa610d40158763074e0fe4228846f046a1cbc6e78ee518cd1d8e3828685046a16242bc872f1ab1))) (q (q (ReplayFast.packedGroup 6 0x1045d441b5873a09340fb8fa6801306d40044155833205522dfc207229115ee2388cac8a4f28e467b43118f5219040dd81f7062208940db8cd90a7a151c2d8857a862306f40dd8311066e1ea4293866f0dbd149e0de81bb06220cdc293866f1001149e0fb81bd03760cdc3d488030a4e1ffc13785bf0c8206843dac5a51cc51ea633683108dbf200c21188008c830c443388641037a06ec19b86df06aa1fc236fc3430c8306f40dd83370ffe0d243f945278ce20c460fb8527044a0c440dd81a70dbe36f2293c5270c8207dc0db81bb0ffe098c0d38da08dbf06ec0db831103ee089466c82430b3e36822bdcdbd04863682188c6df0c8206f40dd835d06ce0c442bd87bc8dbf19040de81bb10121b7c1a1835b100a15ec3e046df83ee190440482630376149c7fc88048c8314f42a3867b0b5e19dc33e86410f6a209425e88208c8307dc0db81bb04ce3682293c1bd03760cda192cdd9064a366a1a6c33d06e10c4640483510ffd0b6633a832083ef40e40fb82d90fd216943f0827b0a8e14f42d8834d037a06dc94c816718f233fc6ef82a70fb50b66188852703ee1f8433c87e70c820b6438046418cf21f9c278866d0fd90c461ce834d0a4e07dc3f08549036e14f42a3854303764a64935816d0cf21f9c0d084170fc63dc433686410fda069c40a85a709e2373c6a587df046a0c4236cc12102090d3629381b703760d346d086d9046a49fa36cc1b703764994694434d8a7a151c1a685b08a4f07dc3f083550fb50d3633681a6862318e47f942e59d4634941548e4885b31f6c0fb87e105f21ea2161c42309e63d120fbc7db05ca0c443ee87a903ee1fac17a834d05b2201c3ef828501da48243f686df06de1b643dc80e505850b9618887dd069a201c3ef81bd036e06ec3ed82851a0a369411a8dd483ef07dc3e181b70372149a0fbc3110fba201c3ef81f705ca1f6a0fbc7e503d207dc3ed47e583d20c443ee88070fbe1f6c18e82e486231ea40de81b9243e1f949288311096a1faa438c5a30c890b9614282e4869b201c3ef87db069a19c43f642d98fb619c43f685f10fd60b6418a81f685b31f6c33887ed100e1f7c0de81b70a7a151c0dc82d90fba0a1433d87e90b5e168c72182b51a190b960de81b705ca070468141f78f86070440387df037a06dc0dc83110fba0a1465e8ceb03ee342a403c1bd0376201c94c4815828e2052436c36921fd21a6145833c90cb0e74047813890c715e42aa81f10b1521062b0855319f9207e014881e90632a4c2148870905b07c4082481fa2220e9a40ec81d1c16387c1f68e0e903b387471283f31c19206e23684571d612066234846708a63ad240ac1bd03760cf2409c427083220c21b5ce3506d6387a408c13309d60d6c867480f9d023a4474483f31d412036288849690170d84900480786d215ea3fbcd9319da08f46f947ef85fa0c2403747bf860e1d1a39fc73f0865149e18a821a87af0f5c29347ad9dc240aa3cfcf090bf91e5e783839e8eb718c4037457b82760cd21a0c75b06810e7e2bd928a83f307cc0fc439d873a0e7c1e445c586d23bca2d6c5c50b591e166ed8e37055233ea3bbc7771e2a352a3bbc23b048e373a3b1cefd10ed1aa6354884e8eb70d7c29043418a420d0483047559cee350c1568e9a8e83325c69482bf1d510a8e15182bb0b590a8e1518c5d054a3142151c2a3057a343a399cfbd18a91c962b186088ddf349c0fb8cc08ccb19b485146639fa614520f9c66303e619920a0c4f109da2812002c1410ce6050433580048dbb0be417389d28d3f1a7c51d46a984f227a2138d285248905063778141017e09741388435947619e4918922f097a48ca138c271028210d433e867b0d0d19a633884918cf616ca138c14104e23e842e18141086a486c1338491097a26f2138c6dd028210d43bb86a90cfa050421a87250cd209c49394725919a09c441346dd8d5219c40a086a90cfa10d436e8a23143a12f447246dd828221dc354867d0b8610d41d786dd10a63ca44fc8a1b0b7a027c0cf925e8dbb0504354867d086a09f433446a98282170c8e3869f9f421d2a343d21511c1050602781411f8d00162d980048c33178430c462384aa401c89746098a96166412d4603911209cc42941c9896e0722075d219119603ac4814141873e013c0dc807100ea3bf460880a70282179609c81a3031a02347804141809e01c403a81411dfa30440dc839f1f4a180c7908f1d0bca037400e8227052d180e2be8f4f0d0d050600280751822029c2be8f5f234a050400b8fa5225e04fc0c681a90346070c1bd8338881319ac2d943d98b323e92193c8df143612ec4ff41c991b212f450141c38cd60c820a0c075182201c402781b9028102d60b49162810714dc84a40198ffa0c9a002c005016a0064041804f073e070c03880a7039215f48d283d90ffa104424f808b003a04fc5da43d9816a070c1ec872f1f490f6600280b50386029c0e483270182035a0e4c25d0169070e00286ee817727dc20f8a18800b006403a8215218e001205ac019010607242eb804f038610d4002800f002e02ec8c4826704fa09043c883d9081201d44438829153e19f418a80b5210110262eb84090923099c51d867d13711026133921b096612e44db80cf136902ee00c81c3086a175c24880bb0812286433e8675063d10262eb80190386) (ReplayFast.packedGroup 6 0xacc67b422d851608b400e497b8bee135a4a5c0d5023917ce15f85f29293366470d423d99f6367411e8e34928b157c01391029287322c2468e76927316dc252459384e609845194527a372149a1a9c2bf19290d062908353068213d4540439b8b260e6a49ac2b9057631ea496c92d05660a6c640492d99160a9c720492b9256378c15c8c6a92570ab414d8dd488e70fcc1fc84731d852496747900291e73d447718e2107da384a3f5d179066d1ca6187821e8b5b16b43f58c548c2f12c425e8942873b15941ce439f9dda16220e7c045041e073a0f8c5511e05073e08f802100c5019e1e380671d123aa42368e05000a07a410b81cf1a5243543b341cf9a523a940e78e8d1d32019c75486251dda14b2033ce99078e3a243978ea5005a019c64b905d019a23cc7508f1b08ce149405a80f71dda175c5a341cf9d4a15540e790ae80cf1ca4694856108de07c46bc80cb00ce3a720f8c46f0e5234a42b08029074e1c1434281f10af216240e7ceed1d31032e69480cb054e392c1688924819700a41d387030d9e249416382d10196392a033c0672092325a033c39f1d4a18bc18e8617058e073c0338e88839f03742f090df1af215e43948d2903e21554013846f074e1c0c3828f070d0a073a199c3330319185e3948ea5063a0c846948e4b054e01bc33e8d291c960a9c47f8a2b078e24ac7444067806615a4033439f842e34a40f486171d120e7c06e8e4b054e024a30bc5e1042e34a47528555004e07a42b48481078e185c7468621062624b21cfc2171a52009c75282151af238140f4846f1fca408c1538703046a392c7838dbd1e7e1cbc163839f1d1924be754874108f218b20e7c1cf0b12099c702492d8aee34a4841858b054e0acc3af8e4b1cb61a0c79f89251d3a22ac6bc492581c2085449287410c5e0c72492cd29004e3a948a58571124a3a62495cd2908de18b41008e04924b1d3470249218aba3f0a1dcc47907723dd48b8491d894e04540804915805e3c6222dc91508b632bc2398c9a88b7116c22e8ca2922b4a5c659490d982241ec1898f2091e7030405f88f303191c3608d870d0b9200743ee814303191d1677c89c100de0bbc4e1420985c240941048d76868b064c1a287451f3d12ae49184ab123d242e485890d13fe12cc4fe490d89724a72485c8d911b612ac46f48f382ae3c622fec5510bfa44242c5408b9f0e1fb42cd808b037600e47a591772316370c340902f028e068c789861e81e703cc811478f8f1e3daa478c42913e9233678683b688c3176423043478c9625041a38914916b157445a48cb8aba2aea463c6950f0d22de55685371ef116be2b185ae83df008c02181ef00c503a685580e9065120d641b8835096220ea114c229067522d61558fb6915f048c55d48ad893a22ac842904a800700a400148ab893a3ce22d7c5990cb216ba454c55f05523c2a424c2ab109121d643a8b16914f009c61f489d913a13bc459489b8b7a1fc60d087f08a8b151429c85b0912b15942d84891943a17c450d488f8016431243dc4f106f905c6270817090eb107c2108b4690d3118c2328e8920da3aa20efc02d03bd1e3e291878e904b014491b81e28de30bec2f885a10de1208627e81548e0313c43804327864e23bc25e8a50864f12dc25c88f483930c9c0e48a030972238a40dc67b0e9117fe2ff8935096224b22ffc4b3224115b62b68ff688c3158401584610bfd2056241912c901313c42748aa0900f10943ff4805857e31f22eec5dd0da5200e6ec8e2b055233da400cc7b18d20aa462741918d5a06423ffc4f11e891ede2b1926080af3e744a487b680a7015c02947f38be20bec322876f07111fc613d8e628fdb022c2cd82308f6b16f413d87b48fd734ac1558d048fd302c400e47e788462c123f2c42123c51f8e10085550046011405c919b21751c6e2b2871a8003000400380f08e6f01f493e46c59ea61cda2c7c5a10ea111fe23f8f8c8b1b1b141cf452d8b1e14b42c64787804241fa304cf110f0d0e761ce86088bcb0e742f24725873a1c92280c39d0a0116061ce85808ccf0e7433345f7873a17da3f0c39d193d04261ce810882730e7409c47df873a26323eec39d205918ee1ce863a82170e740854405873a10123d7c39d1f591e7e1ce8f008b6f0e742db461b873a186a00ec39d0039152e1ce854a8ef3483c43d45cfa2ce173a3b9c1c10e2b23fc0374647873a01c432341cd839a1b4e0db8311003600443698f2d0fb91b4e0dc8311003600443f041cd8bba151c0db81b903ea07dc0de8779039a1e7c01381f10ee6377471d8f490abe1b4c38a87091e720e9c70c83c71c211e7e0de81b719fa33ac7de8d008ee7009c0f88ddd1c76176c3b98f490abe12d43cf477983ee06f40dc81bb1ace356c6aa8d6b0bb6031c83e8779044a45622eec0e10a8e06f40db85dd18b207c4167c2cf19d5151e18886510fbd150e2a4853d0a8e150c3d747df8a9214f43ef86128fc33cb462f47df8cee1ef23eecc4f03e231da2eec1bd036e06e42ee8cd1054e35ba2eec1bd036e06e415f91a68013177400447db83ee09340de854324b11f266268fbd19d11ad61b386b48f8711a440d43d789d20f5a1a0c38506810a8e19f82a28f8315545f647bda2fa0c423dcc13f10d10e862b083a08f53155485f427f834209fa36fc19d1ae519063e481f68083)) (q (ReplayFast.packedGroup 6 0x1403380472312175c6948d23047233643f682190b8a1bbc4fb441580ce011c0168415046e09148c58ce6882b019c0238d290472462c66c4263910e01d451d40478cd217cc558804700ce002c20a823719ca098c345821d0e2e159433983990b2e16a47b883d120f63ea416382d11e3a020c66a88150f911c5e2f983d28d17098c5588067082a08dc67285f3180a08346dc85cd008e1aac30488251972093c66d8565073216a419d8a3f06a20d744ec46098a6a14fc1cc4263956236e40338415046e33942e680470be61aac2d9833b134e336c2b285b10cde165c7b88a7304c60d0c51844158be6011c033800b1a4e182420a821d134e34742b286730732165c2d48f7107a241ec7d482c705a23c740418d05102a1ccc69544158c12019c69385f3181a2ac46dc8047082a34742b283990b2e19e47b89231082e0e7a20acab119b202dc601841518223302304cab11b72019c69385cd0be6011c2d989a71a3a15942d8866f0b2e3dc45398263148a105c52c45f39562011c03a80bf000a36e43348ab100ce104c84d839f0b8a08dc66e840719bd171669084071a3d164e3f68d20873f164c4c9424f808615e410680250aa60e7a023c66910ba093c11b8067008e08745588ce1134e336c01c897f23b2025404b8cdf00fa0fbc671851102c6428c94292692475011e44385c310ba07a4127823700ce002c039821511da2ac48ec8ce519c232e466f83ed19b60f1c66e80950cf2011c20383b700f61c5c341840f0d161d7c0e8852d04ca12f4449424f80ce002c6938ab119b2171469185cd1332093c606867b0172219c112887d012e2aa42d945c590ba019c5588cd90016348c1278c0d043a02e42f98d1d0072476404b80951a4201ec1f785c51a4a41ec0b182d5250917ce0338d2300162ac466c885d134e093e0f4802d042a47646608d21049e0fb468e83c71a3e18241db45c580ce348c6908d1f081e101c43f826310bd0e7e361858904ca466a033c5f304860904005839f061e019c10e907b0b8a2ac461e8e991d4a1f8c74645c5846a09046dc8dbb183e1f8c6da4067801617cc1cf824304820c440168075042a01b43ef87ed156201fc78d8067045e00742e281a50272103406a82708fbf00b411a82411b7236ec6ab91d90af236dc3ef90b4873f17cc1218241132e266405b89850d5606a433d8671250a063405289ad156243ac61e8e991d4a40a46bc80230aaa15e4021919b073d26b61218235048216cc6de49978486090400289990cf602fc20989970fda2ac410c8e911d323a340f584071dda27da4cbc243046a09046de8db91b7636d484d85cd040236dc3a6c40713ed17ce12182350482002c2f98997043a26b405b86ab0e9a36f461e8e991d4a01fc3f1822f1d1a0ce44d8c2d120f51d3610e81e9046a09040058ab11b7236ec60f855500461f8c6da907b058e0b446d289b1035e1d3479b86b90a62001c86449b185520a9c6df8c630ec20f4a4d6c5f3132e087411a82410016221c2eb8ab11b7236ec60f87e31b6a41ec1898a3d0cda269c6d985650732020c3128dbe934f0e941e94997846a090442e8a3b016e170c2eb8ab11b7236ec60f82010aaa008c3f18db51822355c4c7c0430af242e22f9c2350482002c01685f303d201d410a88870b86175c55891d91b7236ec6ab8db70aaa15e42c487df8ebe1a0c1db8db5078e0fb46d945f3846a090442e8a3b000a175c8c08ab1213636e46dd8db51b6e08044d3430b805a462a10cc02d009a17ca005c21904420c2c3f6800b132e34843ef85e7131e01d40028f711a3e348c4d3c4071325265e3ef85e70616002c4c78997044208624cbc2430fda01d40028f7113262ac47488e8d080e3a624c9c9b313c1246e15b8d2a8fbf2674110899d00da01cc185821b0be72ab403f853f0fbe08ba20ad18107da426c690430b843208b4185800b0be6349c20a862b0cf619dc3bc4415882a221a185c219044201d41858219044201d44438235001636ec20ac5f30ce618ac51e438785f20c048344219933a179c51d8673133a002c4c789968017002c11683868017002c1c385e70431002e11b8241001633941c385f30416264a1c3c4150ce617cc1c384150cf641a411b8241001618ac672482ba50a025220ac88706173e0c04b422d80ea0882005cab1048a17cc61a800b133a179c4cb82198ce628ea005c07f045e2ab429f85f30482091461a87ed070e269c41580b70bce08b410c8c13082a002c01a81e718b60b1c157811f06161ba43498064882b09141208d3d070e1f7c05281db00b2105469b8d41080e2bb455982f512351f7e188801d03ce04fc1458338845b01fc1178aad062200b403487df045a0ce2415c07f230a20aa116c22d14c120ae415807f045e2ab429f8245048217cc1888219182626b4476811f18b63f4401a815706723bac116923a935b01fc1228241070e060c0c2878d18b60abc923482b80fe091412085f31f063f4454f8c5b18260abc08f882b04ca239a4d3c673134e19dc44349a78ce609042f985e70622088406080bf0c36462416582ec933b21744ccc67b2331265e4c985f38be6090411b824519ae2ac468c49938bce264a4cac0d10039264e9178ccd2465263e2f981fd0416349a2f9cd11046a090c6d48ab11cb50b3e2f982ce8c3315a42408618931b0acc15b8d009307) (ReplayFast.packedGroup 6 0x29c0058159031a01fc12681f7011e1bbc002861f0f3e021c34f831f0e9214a43fc817d255120be2d291828ddf09043a591910d5301fc04c802d00720f4a127cfa90876093a043c00b0ca6021a301cc1d1e6509ce377827304ee29f2043c491010d09d646789cb096627220f2c8cf196a272a043c00b010e1664120837306f6089c2d985b52146159c2b181e50c0609cc13a886f11160704437882f05fa19cc19088890be2346a301c2410016021c1bd8373044e428c0f285b30cf2090435486730c05079612681f7014e068c7d0818d1dd60794047879e8c07481c13c921d0c05217e00283c8906b3cfc251483195e6138457a445b88b611e47cd44ab89562bc457a84b30c9512ae25584b9095e2bfa40fc56521e11f8e3fe8fa889bf227426f84e311491f860cd882e847336c411c8e7e8fbf00dc04a47c9897e2fe4296478d911a107444f474d806e462a1d1c45b17fa047c1d1437782da3c6a198c33102b20dda3a0c46f08e211ac75b46e387461b8c3138f9a8e672da413e872da10220d238bc41507a51b5e2fb84d88d8b498c93a46c3884610948dd4241870e0904345c075070d19a628e86308c4701bc2e2c8fd097a2a4a1c3c30b07a5093e8db827b2385047600b811c848b345411a8dac846f108c43940878662021c89741ff84ce289205cc1ff0c5618a4753400b80163dec12780b91f060e1c0059063043e01d411b85d7110d08de1c380b90016087c03a8037234107fe72e86251cb102e60059145042e0e1c01b8f7920c614dc05c81ff155902e61c382370b8a19a431180b91b7608e47524237846e09146ac8dd1184202e46e04669987a08e460f46239b6608e4744424f8c46025a05cc0b904ce093a2e2cd57047235e22cdc07f0e21022604490ec870f002c7bd800b0b8a08442cd86691ef214dc55692670d163e0c4438673147a23b44418307070e4892345c5c5012d19a600580370dae17162e2800b0c463dcc7ad8c110a6a3f741e64623801645146c245c580163dec01b80752322197a2cdd0630015164e0c6879f247514a601b80a71eb614d429b91691f4a026411981d900aa3fa2215cc43023e329a203d14507a50fae263843083b3079409c879f0319011e0c4818502dd002e023800b03b20c2e01c9169012a464404c428f882a0f6444a410b814e023c09d90c11fd2042c77585b71295096623781211e46207c3858007118d095e4188a9483b30f4c023c00b005a011c0ec825903ff3e848c541d984823e9406085d700cf45a401687e10cd24462023c00b008e3e840058257008f011c122802d00ce002c188804d03b2029c0608075000a187c0ff807f0d1600746a08d3701ae0a3c69e8407231227dc1398aeb0ce22a241b18b3883ff002c7d281d9805a1b5c005404783b2175c00581ff1f42019c0ec804683ff00b4188806703b234a411c8cd900fe013400e800b04aa348c0ff80c100ea035c002861f0b8a0a3e03f859b1f0e1b141f541ff80ce0764694823919b201fc026800b1a46172c54f8fc703aa08546888f8305d90766033800b005a0c440ff91690fc209047d280c100ea076431185350f3e4772120d169230907fe69188772262426c69083ed1a3a159420a83d90855032e4b0835b06ba25ba049c2b32099019e00580671f42024a05cc24f04fa3002049c243048202e4005824d00ce35e412082431d4a155410082351b7a3a642e686c3061630f2033c0670486090411a80b91b7a002c12a807f0126032c7448039246a030a065c093187a0954752820100fe3a6435580c303460fb41fc8099183a3a4475080350b363e1c8388c970b260ce474e85e308c6080c86f8e5a812709547528555040201fc188802d009a1f8406080c50c76035c64b8e9d01263a2404c8149027214a40b7874110d21a92049c4630c5a032c1598e5a80cf090c12080b9046a36f40338e89001609547528201012e431c1478c970b2607fc0494593925e325a147c07f0f1a057c02a863a83ff0acc1538e5b22ba392a05cc0b92232002c0ff85990cda19ec339828f1f4209740c4818b067216d48c58539005a087486382dd05290a3e0ff800b0cda02e488c859904aa16d42b2828f07a50e7672e82bf190d0a3e03f8311005a01348c58099018204242f28ef312963fa20ecc07f22321664188802d009a007409f8339051e03542a5862303b21cb20ffc00b0b26029c12e800b0b2607fc0ec8075014e0c442a2839d07a507fe05c800b0b2609040ff46ef938609ec4e641ff80fe029c2cc868b0186068c0ff89a70b6202642b280351d0e3a0c64985cd021d0d4e1a98e9a83ff08040ff8c3a8d1701fc88c80c10c8e19a609f862301aa0ce22f9d0df0439164e05c807f082a0f4c18580b98482002c24f909b046a3e948b484151b6608d412080b91b71105601c809481730fb46db40678072462a023cd2904720c2c66c400b882a019c023800b0bae02e43558593046e09146738c131a9e35043f68aad00fe08bc1068f710a7e0ce42f9821d147619f48aa45f385a248ec0f381a3203917161f88d208173019c02391890bae002c4439199043a0c3c83d8593046e09146738c131a8234dc3f680b91a7a10348564593808e019c6948d23047233641f88592882b019c02385d72312105403a80052302171411b824519ce350469b87ed043234f40f5874c8b8b))))) (q (q (q (ReplayFast.packedGroup 6 0xd9c1a78ad2849f144424c422da10e19cc03a824f000a08b410e85d706e21aac6c2830b12fe2ac419d83d1136241ec1c382c70cf215f433d83111f5245d478e87af151611ec40a8e330546140c1a043718bae01d410e822d049e02dc2e181e9000a380c13c80590afa26146c2830b12fe26c40f38dd506e20e1e38d8f7086e30b1c2be83111f5245d425387af151620547038fbd18d90cc663682bf1c0d09e66778e03184a37e42aa802323f108666fe8df707da37ea033c067043109de0028ced0476364a132c35506c20d8c4c8424fa10e01d41278fa50442087435589850bae19b449290a303ce0994168917a84e700146cb4267800a1fda132c1a9061e48ea131c5e506f509862d38438849f175c3458ab0848b00a462742438abe1a92120c8cd215d076e06081da847310ec252423591aa12cc4f241f380d61e520f5c9db0c7228720f0d1d10d5507760b3860283b702fc78b861a82a315742b092271aa5050e3a08cb2821f00d439b41098b46160a043c59d1e4101c6046810880ab141426b400b805a02042c085b701ae129a002c10f0bae01541b88005010e2674005866d001601c402a400b801619ec33c81e080170154039810f000a021c131824f03ba1de40a181db0be20c0400581510472444c0f58daf046a34620f5c24323d1054678d807f06d208ba0a1c055010e098c0028779049e01cc087800b239a0c3c0a881db01da09941b48143001634e478d86c4821f002c32985b30ce6043a0f0c005010e09da087c005010e16cc33d8a3d0cf209e207dc563212d001602a82450bae0014038c0870ce2098a002c055010e098c33b8055010e098c0d4807504ce0914002807100d6002c05f918101f619f43d1810f011a0da42f2822f066207840f9410f80aa1e8c043800b0132090403f915504e607ca07dc055017e06a400591a3031a099c04391cd063a1e7c08985e505aa01fc07d86c507ca043c13081eb0b4e297a122c2450ce6091402a8371810e19dc13143198ce616ca122c00b0ca6091213ed2850131099e0fb826704c21f52122c491048909ee09f818d01aa0cf2122c05500ea021c21a405580aa09142eb427784fa09da13cc27b04ed091602a8087048a09e433d885c823b004c08e427182b24a14846827084f3015433d8278851b3eac0f3427d947a09ee25e88ec84f301543368087048a002c1bd837302c2418c10e822115621fac14689b1250a10541e64277a45609e4914424580aa175c02a867b00aa09dc0d1857f001605644c28925018609ec33c808f010e2ac48318641073e48c430487dd03c607d4336800b06e619cc3dc83190e8a105c122427b801609dc0ac808f010e2ac4831808d0346015410e822103723bac00e80870016182491d830f04f61ee41b9427786e2002c02a866d06f5099613b887d04ca28c213bc27d04ce216a0a8c85902a1093e8ed827d04ce21aa120c24f04ee098452c8a5f12e629749218a2881d74864075893c83ff3fdc29c912683bb46cc13e82671051076e90b91b08287050c8d891b301ca21120a8c87904ca28b20a1c27d04ce20fa02ac055010e09040a19199085619f401b8677012e02540d2928502361cca0a1c24100aa021c00581a90cee0e1c0db8037222645147bd8f7920c6468c187872903ba14dc33e867103b62ab41398369011a05b40b3879f0b261e243408793092e07fc1d1815112a6050c4ac43a3892e0e8c6418b4c83ff125c043826703fe147c477847308b509ce8d1809906f24a14146833c849f09cc127438780aa090421586770352021c00589850d564a143d8838706d219c411785b30cfa0f941988261216110ae187822084830154043800b07a609048cc914507220882198c67d22aa149a120c0550cee002c1e99145070e059c043808d00aa0da411786710b661b1412081210662099c4ad8959122e240c076890e86630cc447343e58a4e46242e585cd046a37421c3c05506e306a41e98039253230743ee80c2866323d447488f701da23aa139c27312d6287c5108a1923064082139c267137a257c4dc8f27137d093e4d78267139907fe2158ef4828713b43714055880e0154043800b04e609ec120814302ce093a0a1c0871476221c10e822104e609ec02a800b06620b440ff83710caa0cf43dc81810286051c94f8f331fc20f9401c86c51a5a08d41218da68663021c51d822104e619ac18d427b8ca6002a139c08700aa002c1bd81670b660904127c6c5024247fa120d22d048646f2057c185015d015602a80870fda06ec4438a3b00fe2ab429b8f79043a077c33581db0cde3dc41e883d31f5200e478e824f003907fe8d7827b03fd077e83d83d080ab021c4438a3b0016015455685371ef20884189837b02da1c3c33f40afa47e14fc91d4055810e28ec5568537249a021c556853f00160cc444381e700aa2492043c087070e3e94120802d00ee013405740878016090404382730d5206941b4824d03ee01fc0ac911703be244429f80a70a520972354c27300fe433234fcd1b1a060aac629427384e601fc38b4529811e0762139cf55010d05f60c582dc810f05f404385d682fb09043a580a704ba0904377800500fe187c3a586a90346002c0ac8911011e05f433a92a9049a07dc053818d0f3e16dc4a58167010e14a41398317125a1fe48c482ec82fb09043a586a90346) (q (ReplayFast.packedGroup 6 0x19c41b2485d8642190405f806b005a17943388859108b307442247c786ca1f1a412c00b0b0216cc479463b817e030431d88248f8f1f643d387c705ea099a06ac0d523e5216e25083c890b3002c2d948498c9a16ca422c58111e51f360dc82d504811b7687b85e50fb21e9c25a87cc83b306e40ec85e50a7e08cc37146879db61a1a184c1f90c5a33b2176cf1702010bae13582ed05d60bf646882e311a90bce18482f284d70bf436e426984d209aa41fcaa7120612cc54e482988a2073464448258dc646523f7c451092a035c00e81b7037a073413c87c48f5f1ebc6768c6b057e37d2394c7290b4a2732173c7ef05ce275a40fc2790e29206e233846f18e920468df88e090030f1c8c087368ff3186426b47f78b2e22523f2c67d0cea07823e5cced18d60a9c6e947b9884a2d1a3dac0330a3917e627185f8875b0eb4212842310a11ebe4c68c4f056a31ea3d1c2bd1a01082e8f792ab046d07f610581fd1a7d1e5615282bb1a0d1e264e589c5083a27323bccaa7082e2a223a5c98318e10e8e3a58cfc83c307841d182cf24de27b23b7c60b0c610cc61988cee8b630d9c1ad8a8089b7136c68a43d98aca0f642d8476381a24a3a386c70d037a487a179c2f311f11d2e63b82bf1c75195e32b80fa84f309e440047458e5a109c5b443d98a7e0f647ee42f18cc23fca175cc350b420bc418182eb12251d068a98f388e6b1d8c30f44cb9be637ac6f887351bc511068c984cb08811cde1bf8a7306064552134c269182e254a134c4af04d11cd62e3897c8e6731c423b8e2a8e5338e463c8cff0cc635a2231cde518d6118c6f6472590c211b42348e0e8e2f359470b8dd9115a388a2ffc41d0bfd1bbe4118df10c4a37d205dd1e5017647943f288f087730ee4675453b8a6a14ea371c04d207a029c3be46c598ee33f41538ddc847b001411e46a9800a2522352c4190f69092e002824a899f0014949425586aa133a057c255015d0ee601483b88b1f13a42c7468b800a2042340c4791091199e0028da08ccb00147b64249800a09221c6c005071903be1ae80ee81fb0db407e46638af2229a32ac41b084a2ccc49884b5164112964d184a5133d191615c82bb1921190601690c500ed050e23381428b131d0439a457f8b1215fa0a1c46d0285141e24a84990a0e113a0a7ce1519e20afc63741318262053a30dc2bb054a3422308c3ff1c49182616d92510f3d16262c483f907fa39a226dc2011ce511fe26d847f09b111ee26d847b09b117de1808af88b330bec17c893e8b1339d473083ff1ce10fd61fa8e6c8aff39ec73283fb1ce10bc61788928894b13e427e8b4a888b275450e89cb143603b44ed43cda0f608721dbc5b7094d0bde17b866309310d0600d844485ff13c42768b1c859f0c1c920427981c20b3a120c5e504f908b677581e284330234047801c8233046403841a7877a199a065d11b1df5019e322876f1fe9002e2eb800b045a3ed2005c66d0016069c33d83110bae08b400286ab00ce166455891170ce6029c7d0919106160ce41e6857d1ebe451c39282190412032a10cccef1bee378c1208e0680cf002c4c286ab034e19ec18885d7045a00142e180b71f4a367c19d80670682068c046808f1d1e428c2bf801d07a20f141e9856515a23f22033ccef184a09e42aa8023182212446af400b801603040d385d71562019c7d0400b9f4a0bfc005802d034e19ec10c918706810866005806b017e030401681a70cf60c44116808d0b2604e40c68673094a1d2413b400b834e00146cf8fa505fe069c0028cef0aaa37f42eb85c31abe47842bc85890ebe1a0c00591811bf2426c1db8dfa8017069c0028cef0aaa170c2c487670e1201ac05f80c1062208b41e38df7043219e4005802b2046114448545cd84ca25dc1ae89808b97138427989668b3b0c44432816e869f0d3c4bb4593811a023c06c4583a56e0f12131c4f104c514562b186108a0b29bc5388ebf14d5133e1a1835b12e903663cf801d031a036416f43b58bee0ed221ac1cd0f950bc64f782f115790e7e2c189e6846b08d44f44305941e23942598a1c85ef126424a815d099e14520d3c673034d08e650884eb12d108261048c0a834f08e40d382f7045a261418582ff0cf60b7217fc5d7045a199441242f7834e0f4a009c013078908e633d823884c713f44b44239845a0c7c40d81a7000a170c05b8c231be233b42aa802308e612446f38efd1ab907863f781e105ee0bfc49341e183c201ba08ac1150471090615a806f03c20e7c8f590a483c30c2418288fa834f078405f80c1005a175c11680050b8601ac21a83c72302426c33681a72146207c7d288250cf606341318505103607e46f58d5d1be233b46f48de70aaa09022aec65b103910d603580bf005a175c11680050cf619b40d3826310360c7c6f58de507da0fe46f484351bdd07b667b8e0d18e237ac1158cf71aca07b46f5452187de37a228fc0051f6232ea239c55508e514161bd808d011e1292239c02308e512963cf831e892307ec4c74473840e47e222dcdcb04763a6221ccce1047e348a21ac16d1e9d10ae1e1801c84e7001413943e59bc633b41238df28747233c46a82fb11c50e7e4e888e50602288a199c11b06663c821c3c0051b2637cc11f8de286830d04290427384e6384a1b8c005160d09e66778e03184a081c13c434186b6) (ReplayFast.packedGroup 6 0x4940f282350ce207aa17ac8e312da066c279842307661c6440541eb9022051e2d981eb1446168c0a342358ce216cc11a42f394360c0446f42e785ce238c17488d085cf0c04173426b91be28644f489f506aa066435241eb897a238447285f103d508d650c8891143a07ae2d18e7e80cf019c46f41258c620bd4335812513a2272c46784b90966271c4e48673139a19dc92a85a313860eec1ae878911362712092c67305ea18c433585e903d619dc09288df11c223544728355071a1bdc37d876b0ee2405429282f2824b09ac09282f9046a27ac4f489ef20ce12e41b185a313c2278c20e8129073d07ae17a8409105e051e0028df280cf00142f48a1913d228742d1835503320e3c03386f703d618dc3b58a11202a051c26e87f907a509ae13582fc81df235407788e485eb0bd431840ef800a3d0437b876b06ba03bc292901485eb1c7410442f386c61994330887085d7029c91f42d7873a3442165c2b519dd0a8e00283e4851f3bbc6f14237884e08da0a1c1430b1109ee15d91e684eb0d4c6914241884e495a0fcc6550e5907b61ba8b4c830f106426041659a46198c6ba415d883e057445c84211669057620e8429113104fe20c8b1681e712ec46d40e78846106454340db8c4a198a06cc2a30b59035e5a58f5d1689033625a8b4c8183247c2588926811705940ae818c80d7147c6b44019819a19dc00280cd0c8219d4035800b0032188404583c7018246047b981f922aa389c6b28deb01ae33dc638874b0cc50306320806b01ae022c0668641017e03040358019005a19d418b80db01b214f44148fc881b30c5c005840901b60b1c7b985e504821e7c169807f01b215a47e4914d0ccd036613c92950b4a20fa045c64100d6022c06bc0bf01821772045c08b0032035c7bd81f9019a190433a800b005a07b404c92b722a9022e00c80d7019a190405f80c100d600b47bd81f90cea002c1e481ed22aa0eec4858631011a3dec0fc800b0c42022c30587bd0b661ca400e82eb01aa1f2a06bc641017e03040358019062e035c48a859302ce0c4206bc0cd0c8202fc060806b003200b406b83170016036404c8409010223ca06dd21f0e1a17240de9131003903662c984350a8e30aa06bcf7b062e002c335808b06f60c4406c807f0812199a045c08d0b26151c3f7407782c205640c64019819a19dc00280cd005a013403b8675017e030400580190792036c318906d0ad219ac073903d0dc6191c045903501ae06b47b9800b01e6389c6f58cf705d6081413a40f3801620042908dee81cf033402680db0cd600b403b80bf00320f247b980c1037217941658859003a01fc1bd866681b700b40268077017e03043e68316803302fc060804d005a3bf460880190226191a00ccc1103724a140c6801d027e036c00c40cd819a0f1c32080bf01ce19f407981870ce2104c00580051ee607e42d991551c5216943434187863a001406683c71456039c33e8641017e01ac01681870a8617920c3c0cd01e6039c33e8641017e030400583c722ee24542078f730efe3b6c3b9837f16d21c5462780e50bfe2c3a079c005019a3dcc0dc80e70cfa190403580f30ce2061c81e8f910c7614d42a0861303b31ebc0e6c6ef00dd061e05f83c71ee603040168a2b10b2061c00e80d50c11061e005807f0efe2da4267852704ce171c61a40f38c8202fc060806b005a1f3418e40e7800a190405f806b019a0f1c016832101ce002c7b981f901e61d246f88deb1bce35740e681871be507362e3838323a61d7c24d9088830f1c6c2d9840f0cde4552079ca2b1ee607e400580f3030e01f403f808d0efe002c337837b0676078426541878dba0262079c5b30cde1dfa073c1b90642190405f80c100d6002c066802d1ee6039c3a4903d0dc63e446f88ced0e6a18ec03f853f0ae2155400e828f04663d4c06b80d51be60c8c6f48ded1ba61f2c1cd40e78c8202fc06683c7037201ac01683210bca45dc2078f730016026403f80e701e6033432080e7037201ac01680bf0642179404c807f0182090416b8187001619bc19e837b0fca132a079c5270e6e099a073c00b07b10336320836500d60334002831d0bce3dec33880bf018203cc0ec891506f2039c0e687af01060bcc7c88fa1104a2ab413d42f38a6a3efa0e6c06f05e607320ecc00b15920c742f38f7b0ce202fc060802d011a0da40b385b303b245b40fc87c7104a03540e6874b0d8a171c729829d18f1073603789c105ea233a079c31d1ef619c405f80c11bca03cc48a80e7039a209406b80d508c61f2c18441cd805a197c81e40f38ce2179c005816d0b6615fa066c85f03c219041b2831d1bd602fc060806b005a3dec67681cd07da0c446f2802b029204e410c818d018a033406b80d518d6118c49580f2839b00b40e6837b013202042ae88f2839b07841b2831d1bd637940b683f91bdd039e29e81bd0a92184c13c87c50f561eec36980e70399107e45e8b6b083e2ce23d1c7a3189d0d9642f8365005a190403580bf0f4e19c492888590bca21123d3c7db03c237ac05f802d0bca0fb61f68f4f1bd10fb61f68de48abb00b47a7855c86cb0014320806b018202fc1b285dd9e2e24540b38585862208621b2c3210c82002c7bd885d0a7a06f42a483650b0a177413c87d90f4e184c33784bd0fa116160dd806f0f8a1fd42c284ce86cb))) (q (q (ReplayFast.packedGroup 6 0x1cc0f344e593620872048c0910c450c961928dfc85af13844a842b385ae0acc272891b18a9139615882af18b90b5e16b86451a360af462944e383d61094441410982121d5415882b51a45137e26f91c482131d540848d1489bf18a43158ed28997137c26542b385660ab415a8c98854b378c6fa82a51ba5137e26f8c7b055e381a26fc2b1056e31b226cc977060e230a265cde31bea0af463540f381e6283425788e281e712b407942cb85963062260c42708362ce225bcf1f1c45122e74b86251d3511963998e2488c73d34608840c88c302b4208445988b2109c20d8b3688b322ec20c8896888b11642388e9e886b317c15f8cba81b731c47158cf71c4e359415f80da883f0084868440f9c5a31d42328e368737137c1cd44019bf2357c6ff88ad1ba90e8670186251c0d0bd617a83a11a6a1544698437786ee108c21288bc87ef02b420943f5a1a609141d343ed815a1604207407580ea00621f2c21500310f661c8867e873f123c1cf844e879b2db42108b3a876738ac70684611c45061e0c388a108362c6211ac15f046905ae392816b18550e7e5858498857737f471582bb19ed0e6e1cd889e873b288c50d84f512d90e6e45c84e711610e3618783cc871724f441982810c950e2610e831320f50e1e168908e84831b0c12041e783aa08720f1c1e70626078a1c1c21d062648ea1bcc21d06410bce6078cf71c4e081c61441b5836a096a16fc08521d90b361a981010f3e034416f42cb859a0bcc15282cb197a07ec68542418482224c20c91ba86ef22e42138b6a815b02b43f44365882602b41c542398b9608e2166cc1905e60b32147c28f18950d4e006905886673ffc53a430989da139217ec79f05bd0bd61d0855f0aaa3aea179c2a1057630c41038e54802b005487142ef89f213dc4b742e390320b8a173c5bd16390b9678e805685c71f0c75b84551dad0b764048aaa84f709ec17242cd982a35440fd8cd0859730541528c08851f1e54727427b8c3635341508e5084eb09ec13a4237846e15ba13dc27b1a860af462b408b81161462142c15f105509ae142826b05f60b8c561428584d62ad41748af884ef067c34d426b80de29e41778a6284b324fc32582fb11f9004e1ef801284a727a41ac8a1c83cb07944f7835513a107ae129825903d6248a12cc30105f22c22129c06f14f60c1c48041eb85f625520f0c1eb03c20ffc1fa423581ee055c029801c83d739a473d83f31cdd07961b1835d1385078673283f71cbd07064fe88d9096a280a0b8c4830945049e42686d5109d024603784b709762402033c0670cea05c40488067038234bc8b18096812302447bd8209099e0dc4093826683930fcc7104091800a019c33e8171037601fc1e983d11ee600e410481c90e921e7c0488f6718220b72048c07f012107262eb8df11be637ac2e38a1f11c21bbc25d8a67091a2802048c37722c6024209aca67026905ce13b8de282e3019c0b881730383002c2ab417380ce19f40f08f7b054505c603380970cfa05c47da81e1041205240028de31be2308c67682770aaa01fc20a8de504b231ac01a918a82e3019c33e81e105461d341c341278c56049c47141479dde0a3c1658e0682731a142e3852c826b31ac6f28df5116a374a092c6010a5e17ea08ac0050ddd03b60028252817706641c7406780ce049407680ba81df070412c40bb8176019c005812501de0f4c1e88f73041249ac3bf81c911be0f0c1dd83ab11ae21347398625012e105473b81390102147426c8ebf11b903be05d8125022a238a05dc067024a02ec076c67b03c102ee00280ed017608240768067024a12f4005884f03921dfc1e980ef13ea106c7398c330c4a04844a140ed81da04563d0820881db0f4c7b9812500ce002c0e4806f07a603b46198d150242322c4a18d3902130aec72b40ef801649ac7d183bb082604541e580ad07560072076c853084a286a05dc71d0ddd019e3d08209000a04943bf81c903ca019c0f082e705e6419c1668f21010e28ac094917510220a5c1d780ef017604d447188d7104e18ac0b94067824a07940e4877f00ce419c1668f21010e28ac0949175052e0ebc076826b1022042446a88d706aa06843524109800a066c25e814713da27e450a8a2306aa107408440ed8efe03bc05d80ed102204d446b88dd104e16f40cf809f0e46138c33888e4826b066c25e89f9142a214c2de809f0e46138c3388a2281db03b446f40ef8352029c1998fa481db28644fa8005109e484405d8feb013e1002033c12503ca07243bf8005026a03b4033881101de051c46a83550712068437e87530fce05c44608fcf11b9051e0e4877f033612f44f68f410dfa1d4c3f3817112da3f3c50a40ef902217a407d81eb01dd019e0f281c90efe001450d88df13d227541aa83890df21bf437086b324120a0c14289db00ce43044b4868b1016284426e8437205d03b63388125028e204409a81e50392001407d81eb11c6239446883630b4603b472d88d306d2143c46041eb897a288c2d18c370242323c24584f11cf5051e09a81250ce2286446f85e903ca287422280fb06c6168c72d8c3706d2048435a8968826b00143778147024a07ac11a881103ca07243bf800513ae27b417a83551e823f3c37a8a150dd604d44ef836d1bc5051e09282351022051c0f24235824a00143778a1a83d7) (ReplayFast.packedGroup 6 0x10743f844fba50a01fc1698332892b17648a8436586ca403223cc47912411196318903080cb081c3d4811f1e6a0192215c0051bc1000e090846f00050fd610b810e86630cc449a87a284b309641fa85990bed0fd6037830714f10f660568fda8787138430b8905129d0ee62ee842a81d303a4425423b8476203a14bd0c7052d0ece23a83b8847734b41fa87770476091c1f98dc68723086c00c4119862204621c3c075066d0d3e33d837283b318c40ec40158a7214d400a90de866f088403342f5803230a216fc01900cd0a4603480188037006406140118022006c08042558f5a13220efc18905e9043e1e981df021e09542b69191066d09561e981df007a450a121c0611f1243820dec3b300ad043e121831103be00d400581bd20c6180c08785b3034602340b4863d0cde26148c8821d0ce2030c2a187b11562391416f87dd07660cd491180d312fe095407380050f0a2b342a44255851e00141a741bd8486077c01a8603021e068c04689852322150c0de84fb0cce15b48c6424383ba077e12a81df0cde023c0d1858303d2002c10e86ab130a4644061867103721ec43ee80c50486140c2888337000a08742e48090848719bc0a4816d06da0e1c002827901ce38ac2328c71048633da0efc2550b0608748c881df052209540d180c323221aac2c1800b0b66023c2ab429184aa46442c18291066f0e241e8429184aa05b4005870f07b109562c18255062619dc1c883d3183a2614355821d001602dc01c809904fa01fc0d5833b0522036419b841f20f646041e1441f8072197a12ac391083e160c12a43c381ce125212ac21d0d5619c4722831b0672036412a83c28723107c335841f0ca6160c10e86ab07220c3c16881d5069a01fc3f68099000a00e4479439187220c6a2dbc00b107d107e2c1841f07a6002c2d980390b63026403f8666883f160c1bd8f55071a0f421e1c2c703d200146ea8c2518da381c20f8cee80b70f0c02d459b8016404a02dc5b700b5160e8a2918c83a715e40e9445388a611a476645819632105c5a344fb867213ea2bfc79101e915be3c78aa2892b09d424a45578622199c3ee859b051641422a4ce011bee0fcc6fd415182a23af219bc0d9066d141e0dc805900390cde19b8254892b348c74b8c390b7e3a2a204cb0f13510fd611d82471b81099613285b0868330d46f98e7d0402346206ac18901aa402a073c0e70ef109fe8178f8709a9065e13f85c481f709fc07d819711090c96709862d19fd0c6650c85a114390bd60c580df015905ae7008e35047e367207dc27f0b8a248a06dc3f91c2501b603680db0c5e193407d40db80da1024002806d063215fc1e9821700e608540f4926b049e0bd40b585e5092a0eec2ab84ed01b50bd62bf83d300da093c0028319042e08540f484510bca0f242ab83bb0482036e06d81299e62200a036c57f03d20f4c10a8217000a04a418c926b00e6152417a806d0ce6158c1e4861520ae16a41a0858110390bd626d85c30ce630ac17a814f064a1d9c38483f489b7210467885551c210bd617a849b0b9615bc28384db0776189445187c889b715bc2c18e0909b63582094c57f07a60c6400283c9077619ec03986730636046c094900d02c620722f2c06f0ade189428345dd802e10ec1db45cb9c4e35947068cf70af2210487d90d28b0721043168cf309b632ea2b7ccfd0c5a3842283ce150c5a340226dd13d215d12561d1827906a6411c49c43a3945620d218cc319081219cc18cc3a30aae0c6402b43a38ade0c6618c866b063215fc1e9807300da0f2433683a30c0e49ac29d83c5072e431c23043a3863219b426d8d39049d0c6618c90f50b6616b42bf83d30cf6085c1d1837b228e1c540028d3904f21d8c28343a38afe0f4c1e482170e2a001485191470b06125413c87931eca172c87f4325864a467c1d14163812e058c41545cd951e23f22e4c2110b910ee613c83b88b97025c863918b01f2141a2d8c5b10b99172672282788b0749ac04b888f0b060eca2e2c19f0fc1164e8638592850b025c01a828487730ee46788c6f1d0a375a1dcc62d0772340226dc4db093116b62b191470c2515fe00c83d289b7196c12743b98c5a0ee462742dd9c1a11bc63841c18afe0b72079c0f3038107f62d681fd09b516b67138cf7040a37aa2cec84309e2211a2c9c0350201162667b8dfd057231c22bfc80909c22a92129c2531395098e131858912dd137e2bf88b109d222e2084c4df021201ba2c4c4f31439136626c806e8aff13c427088b28adf19e402b455d81b202422a4c353208e0eda042c0850825151e0d785552115018e349800700c5150e492888e84ef001413b40b181621a5a057c189015d06f60de89948a8349ac00587d48a53068c294453d8346164a085c08d021514860d1859c8a3f11bc457450586b21fca184c309106113b68ab878d085221d221ac35506920d8c56943b381f203dc00e434f876633da192c4351ad5095612a834f14d1093e04b85b3049e00d4863866f0a8a462c554912723b2488c0b4906324d61184120828f0a0a0014192424f8b66093c3388019052b0c84033424f8b6619bc2d982952182446483180d9218e15149358237000a093c38d803912fe488c288832508c21412127c0d900de093c2e284751e7a14242264295a18e418c2a285b3052a0a5c5548ab12316)) (q (ReplayFast.packedGroup 6 0x2c527805b11de06643528a41096617bc52541c580b60d54513409b91de29440058a4f03d20c9c52681c50832026a0e2c327149a23bc02d8a51060e002c527819903d200142d292a50b7a026e25a81c480b7026c32581d714a2016c33e927083af19dc02d409b80b606a403a809a82ef2a5489a8b4c80b707dc51a805b2386001457c800b15ee29e4337861515f617c42d1817680b729e402d898b01fe23141b080af00e319ac1bd405b80b619d457a405b814e01d410c81f5011e023403881d700b5086629184aa83eb002c57b80a70b4a108c03a864b0336148c0d18005146e019c57183170b7a046c2e8818d027a0c22098c34b0261076e03a8f66838b07147d989f1200a29020e2c9fd200a292a0d8c40f036231cc22e8348837715ec60d8348836f1a7c0db8349054e10aa0dbc2a9100906c6207845f08ee38c20bac19d0502027c34e86de81bf076c00c400f801e0a2c30440d38bae0902062c1e9003207d401b81e9038a07d200ac211002a3c3a05bd07b1e3a3ea2057c00518d9028e03a83c700d9026603a863480d72bec2d08af6808b22942d088a08077444c05f810f0f41007e05f801f008a043c01d4045803e071c3b0918c803f011482f801e808b029c0db80370fba034405280bf015206140c4804480c30a641cf4045a28a3de429a923b1e424922012ce271bd638ac8188c708047389c2bb8e168037006c05f8406803f02fc7bd83f5043d006e00f80a70fda001400d8cf719fe0fc467a401b800a008c05380bf003e1fb400d8c2d18520fc461340238ab6155471c401b803e0bac29f8005017e029c0518185031202640128023008a010c70d8d69003603141108383071a39143884023800a007c04c80251c52008c05180a7017e029405780b700c201ac3474025814e028c1178005017e02dc12380d31bfa0cb40628dd91aca436c01282a71006383463881670a99034e123802305d614fc00280a7014606140c480b70b8e124423980d30e2237e46af801b13620882069c0a70fda001406283f11ac50316175853f014e06140c4801b0b060e0c06240998146029c05f80a5003e02bc175853f045e001405481851c72389c1238e03065a026402280431c32359c1e2801b121a160c062c651010502be0f490eb03e902666ee80b71e6e0fec36282a91c22059c07f848d1c7501ae39886830046007c17585370a7e029c3f681bb000a029405f80a9030a062405b820700c21a543b488f300721f74062806b1c4242cc70d83c5093602644318d69003602bc2c1838309ce3c7204cc5370c42189471e906d09ce1fec71a8e2f08a20faa035c0a70fda0014051824707fa0fc404c8e1f02da37ea00fc005017e02a40538185016e149c1b8801f099e01ac00d8c110a7e1aa402280d30046081c23980610b8e1a3c34190b31ea63882069c01f00d6061400d853f0a4e001405480a319fe0fc41f38cf480d702fc1b88527099e007c3338005001602dc0fa806b036215e406f8cff19a60fec2e3854f217a165413987d70a8212443af80390d6e1f740108c4f1e62034c67585df19f1037e0218579016e008c2aa806121b61a3c34a8f070ed229fc2c582c70c420ba418e826680d70014035401f8cce028c0ba80a5017e02a4053818b0312087411085830372007c047821907a23ea44d880df0876146c1e9401f8cce02fc1b884cf03d20014053818b030a062405b827d069a007c01c86a9209e136c13980451ec612b4121434d844208741c689b1069913be043850680c70afc03144af895e2d921f1c11f07c5139e24092388943123430a448f80861e1c3128f89091d125600588e0891f07ec0f8445b8c8647ea216c0051c0510860908c2484870114121441798da08fc6304025804a1694248435788b63502162c0e506ae0b12031c027128a413403186be821b14442848f8e82171af43ae86bf004e0afc2ec810d092901460d1810a8037006c0284197801e17720c0c313003103560c080d481f703ec291819687ff462c00583fe87db0e944794383870608821f4c1b90a510e361c68220859b00b41f64235806a08d2008c01105990e261c4822080e3068c038410b8372042a1f1c2b7119502161f4808507c504fe2c08423027d10262048423082e266a1ffc075240643ba1cdc56520a90576276815d09de139c1cd8b2908422d9a1e7d0010e56403c7e44349800a31ea199c1e900310b5e01691d883c315e42a341c987fe07220b5c74d012e00d404a8081050a417c83181691fee14e48a28593091e05ac33e8675250e442c08d831b14c207820b5c169228a417c2c9848f006a0254040828520c6059c7fb85391ef605ac318842d042e442c25083ce82d7451482f848f0cba3fdc29c82d7023610dc199834902d50e7e6ea8e07053e378a1a4c349101d05ae32e81c1000a05aa1a4c36306922b7c48c84bd15c10b5e32e8715073e203c1b190ff0692246457084b515b90ac627882d6854b05a432e4299854a0a64158842a83df218c7c481ee8b8b25fc03644358a6214bc10790b686a30e8c225401b814e006a1a1c43506a22a041a18a7686a30d441ae8a6889c300e48ec433589c213a450e433382760ccc19a45bf821e0c822ccc07507a5160e0878220870f01d41c3810f0aaf19c40e14387a0c60e1a2a4c07500cd150e159806e82ff063c0bf45038b7a) (ReplayFast.packedGroup 6 0x154c28f4147800a31aa06bc1a501ad04ee00c83d0821b176c155929a818319f41204061801a19ec33981cd01820b841b98343000a381c70190310c4e02bc037806103fe051a060c13b03aa073433981a105c219ec00685d71fde0014558833b067a03048a2856720aa081a060c33f0016175c8a3800505c2017c103810d074619e40ec81eb09c611fc0604207a39e20720eac67b0ce629820e6c673001a175c07a8a8a818303041e18f448387068c7fe8584834f3d1c1e983d10752069a0ddc6c71c25018e2a8820700c506c60fd848e832f189401382bf128a420c35e85310eba41ba0b9c77d0189012e2788a10809341d4025804881fb206c2358c6e81ef0bf418b40f58cda451a03bc4df1dfe167427984fd117101260248076812339141bc400d8ce2003400c81c300cd011e062890a8037313c63c8247015d0036048864d012219c4337800d0c1619b4002865100361c545b480c106aa03d200dc0fd01221944333800d0c16006c9358671032e011c1518a6114561cbc19b4047801a006c93581971f9e03f404886510cce182c30380f70ce20c6c78e8a2b20821cbc02381730be643020b9c07f20a207548b640c18eea030425984bd160505466ef8cff054e31e207ed11301210106020876c818701043ac400d8122444c07b80c300fe00340028091047a020428d81c904e5030e04880c30ca2199a061c0c3012208cc33587fa818703dc048867115520db407e807f0cd61fec11880c31fde2984151414f82ce199a089c0050da103de327809081b7036c1228cf081b700ac0138c6e814b029471480db1c6902960528e0d07fa383a052c3fb0c21024607b8169012205b407b40918cda006c04880a50ce2221c265866b039903de336811301ee024400d80a50ce2221c0ec411381ee0294048801b0ce218f40a4811320c61974335914506da19b4149888708ea053c24c826a829f37946fa8c6b0d02374a089d06301ee0294048801b0ce21974335914506da19b444384751ef200dc29c81131bca37bc8ec83f31bd1044e01b814f1e420b6c30482590226020424b9223089d053e3c9880d04b103de04781670cda006c07b40a58cda0292086d1451ded029633580a502ce02941b68091003619bc3fe8241000a0092052c0a50036197407bc66b049d029633680f71e9a05b42888509003619bc31e81490482029401b90c70e9a06d2052c0051bfa33dc123905b218e38a40528545089903de28491610b9d030e0c291f104b9024607b801b0ce219b4048836d02da054403d80c30f2604340a781bb1101053e20a8496821b02441b680c30f26054413e816d0cda05cc07b801b0cde18f40a4810d101a1e4c0d880a504ae13b40a780b320a20fe411e410d80f61052061c15100f6006c20a817301ee0014048816d04fa030c0f481490219054604881730cd603dc338866f00ee0c6c08d82d3000a207a086c1510765024613e865d22e605cc33580f70ce219bc18d809101b20434172427d8cda19ac00d82618ca6093a0b9d145231a030a07bc08f003601b42b68565223e00f400d926b0cde18f4896881508a219b407b85450fee43bc2308aa9000a09048938e2b19ee38746ec8e251c4622a42c8912a8187155c16f40bf800a05ca052ccf718e212dc715408f82ce0a9200dc0c3011e0e1c00d408f817e030c052808f0a3a1d842908659003502fe06180bf07a500ee05f821d0076087a061c1a300ea030a00fc01f02d5017e02f800b05ad097e1e480b70721092e336917a845f084c67b42058c5608147c041f7890a17843db41f58aa60e9a020c0050081076e2d28aae83430064170806682df111405740ed8892111a06bc13b06d205ba05dca9915222a0c53c800504c1017e1cd83d280b70f4460880c480a3014402d805f136a02ec06b8355138d035e46c81990016280435289f1146e242a05dc05100be076c4da405f80b6014407681ab034207dc06b8a4d16960d740fa893b0606001405d86f70d922d2c2d1835d014e01d451b861f1e9a2cfc1de83bf07aa12d402f899f011a0fa4124822304bd017e49d830301761bdc3b586fd0e3e1acc5a585a306ba068400581490b66129428c8c491fe64054405805f0c66242420140d780b603b400280d706b60b0a06bc1f700b603b40d5822f01ae294c520835d0b46140a117c1f701da01d402d80a9045e463c4b8422f8356035e21185a5034200141178a3701ae090e1ae87fe845f090c1ae82e7045d090e0028f450a060bfa117c00506ba250418185a52549086603a917707a507de335805b00a201d41c28294835719bc03a81ab001616cc0ebc01b018503b602d81d7001619bc5a7835d127a066407686f70d920f841258a9483af002c02d893d060600145a381d7236e21ec3358b4e83af002c134800b149e28dc09f41a18342066449d40ed81da19bc5a74051826a01420e2d145044104d603a912307a5026e889821c80a3016c04d8075000a071407f8051200a043c0e28fa103aa08640058135027e043c51b849f1e9a1ff42259177065a02bc6f18e071bee37fc61280c907c504d6802810f038a3e840ea821903ee3d348bb81d7026908660eb8dea83ef002c09f41f58d4a2c5a0ebc3850c6209aa0e2c075232101467d0838514da0714028835506ba2a620e2c35b06aa25e204dc09b038a075c33a8a4c83af)))) (q (q (q (ReplayFast.packedGroup 6 0xcc0578faf0afe175c075401187ca215c00680110cea0f1c03a80331f5e15fc2eb8019062a010401182c10079010630c803d894609a2011c0af0bae15fc33a802301d209740c584a904d1004642b83c70066004401e83a300ad00f601983c710ae0044188803d0582424c1a980ff127206f201ec033078e215c008803d0ad2139c2518056807b00cc1e388570aba004603a87270cfa0c8418d857f0bae0f945158041002202bc075800d0c2a00f406c4041840e01ba01ecfed06a2008c0b781ed071500c605c86310a8500be0b28e96804707a4057833119de380c6af802703c1005601780311ee600c410b80151c5600bc2b480410046018c2c4865122b6188401e84811c4611447138cf70aaa01640418c29078e385c7bf8bf921c1020e00a8e2b005e15a4020802300c61624328915b0c421d2c6f58e2719ee1554638802700b200c47c58e171ebe07bc6b24063804631c400a8e2b005e00f42408e23019211447138cf70aaa016410f904c80b300c40118c7102420bd2020c0151c5600bc2b48dd91dce00c4228801919ee389c0118c7118520bcc36c4031806200f600a8e2b224600ba018c03d0062005404d8e2a807b00c41e8802318e230a409080151c5600bc2408e23019211440f48e270ad206e42be803d1fce33dc2aa8105209a37642c485e313620b44197854b0c5e08a201ec03107a201640dc802f0756008c6388c290242005471584871c4a12046f58221018e052c305867512f60ac488a894c8063008c63880151c5600bc2408e23019211440f48e27078e00f411782150aaa00c46f5403d802a38ac01784811c46385c24e802318e203242438e2508a2389c6b28717115616343898683058e1a243af8433086214bc26284c721c2387431090e9010a035404190650ca20cea018c123012500be1e9802318e2383401482dd002a38ac7138553005e15ac7e28deb020e453c6b2402f87a6008c16e8e0d18e233dc0178dd9054e0ccc316402f8046038467b8e0d05ba31c40148e2703ea1c14342870b0d820f4c00a8e2b0bc60f946b280c510c606bc31085891eee1944293808323510056018802f1c4e189400c802318e2005467b82bf00de157c23881e90626251435e810b0eba388c821861c806330a40118c71002a33dc7138025824211c403140158bd2008c63880151ee60094614802f0422389c0d88d64805f008c63885e91bd618a415b875a804b008c42b8024802b008c63884711c1a00a41e980311c4e18940fa810d0e0a376434281cf002a359406281f08047008c2b683d30046417c01191cd1c4e074c71540239c4e00bc01186210c4a38ac24681ff0941008e0178041223e38942cf821f007a33dc7138555174e1d84715897f0906388c08985d901a23eec2fe8c29078e008a068c02f020637643b080d11e5e0aea089c6bd0d761d7434287830a5a162c31f81fc820700bc10f803d19ee389c08185550552410c3c0877b0d821a147dd90e118520f1c70b402f805e0106089852702f637f2017c1291c4a383401e8cf721a61c1434287070eba00ac10f8e27174e167c0178e2b034218942b985750f0614b431f8040805f00f47068cf7043e18b401781f71bb20a846fe8659046507de017803d19ee383410f8e2721a61c1434285551de235948cf85c3109100be01e8cf71c1a087c31690d30e0a1a140158e270aaa37ac19b81070c56081414d82ad03ee00bc6b2852d0ae2008c6ec8dfd0372170c06885e30b5e0e5c11e4129807a383467b821f0c5a434c38586c10056389c09482451bd61f0414d8e2b21963762122ccf71c4e087c706803d21a61c143428129048a35941f283d2848b383401585550af2218c8cf81a10c42170c32b8e2a843f07a410bc01905e504a6706803d19ee18b40898dfd09a204a201ec03d1c1a183423384551c4a388c10b803d0c1a383422a8e2308ce1e2c71241038ec238aa01ec03d1c5611a422b8e250206388a01ec451007a146a0fbd0a50c5a38ac15681f71bf9085e26683ec83fb15cc2ba804081c307f40708c7083a7073c638807502d5073e6f585e908c906862f48e0d0c1a03c60fa8625226d03866f58cf704563832063d2211852047c6ec829d018e07a471380e10c560c3437286e70d9e1d9421a828681c303846b281a11c4e30a408f80211bb20a7406382c71f2a114407886a30d22073c70b907b01c235940108dd9018e047c14e845101e21a8c34881cf1c2e1cf434286a10d9e18ac21a84c30512126c19187e28343389c6ec829d018e068470640e19c4e0b840e5821b043e3764164829d03d20384091862b061a1b943748f070d4e00040e940e18426359410b8deb1bb2389c0f482c9053a038416e81230c560f1c1868e170f2e1b92012c6310049052e07080251efa003432886711bfa0abc0a584d8820f174c08381f4847b11840da80b684672164036803d0aca34e42e283ff082a025c2288483228e16cc85185b5111e0a147ff91270ce60f7c33d831b06860b5478e83c5000a1002118c24d116d08a68ad90650ca208a2103c903096a2a720c4c7f7081902262eb84d509ae0624209808883830d0c00281c11c01012e19a804b142d05060a08a1d09ee27fa0ffc00d01fd078e0f1864d04c107ae00685b283b31cfc25f41d58cfa0c6a0e6c4531d96115c76741a5902624cc20d88388343) (ReplayFast.packedGroup 6 0x141406585d50bda17d4096408da00201a202bc0692002020c42a80571439020e03480830282012c046916506090236041804b028201a426e84f111be04f40468677007a024c26b408d8016286446f87d1027a27a40f2819901721a944fa408389ba458c034c08f011a098c034896f09d2020c4b34069811e023427e84eb00d2285a047c08d05de258c27e8a0480d3023413180690107230433a808280d3023413184fd11ca131403484b50cea00f2046c08f011a19bc26e823909f227fc04b88df139603941b0809f0cd6237c049803c813f002c50c85a511be063c13f902f09ae276c095814d0d621b2c12482251f4a26e2049c43724d9023e046866f12d1020e2628083096a00f2046c52309e619ac3cc408392ca10f44b34069942e10f45074057884a0102029c1e902e5011e735820d0402304a009c53f0025007e33e82d88023010400880470022007c02983210ce6057c00c816702d23ff405a8311006a0f4411a824101021182029c16702be05a40088ffd0622055c029816b00d2101400680570466175a034c03502be055c0b48167016a004400f80531ffa0c441e883d3046a120c03d80c7010201fc230824104b619cc05b831b243e07e2029c1c300d2014c1e84057801a01fc2d9814e808f059c0b4815f03e6070a00fc01f061e059c33d815f02d200447fe8311006a011c11a808d010201fc942811d02d60c440f583d90182020a023c01f061e059c0af816900223ff4188815707a21014942811d02e20f2200fc16700220c4400c801f00f608d41e8401f803e057c0ab8019016a059c188818d0cee0c7408d82d5022e0b4c29e816b0e2a0b2c3bf401f82be055c0b38169002200d40e3848d003e063433b8311063a1e7c040807f012608ea00fc011091a00640b3831100f608d41e5401180ae19dc00880351fda059c188815f003e011c942813b0afa03da023c18b05d9007e00880f3016a059c0ab815f006a011c047801f208e129a00fc18b234a007c44380c501d1023e188809f09a5011e0af8157002202d4047822d008d023e0af81570022006400f8f6107a1007e0c691a504b9004602b80f3016a05a40af8035208e0bb41a98101003e06b4008800d0726023c2e2876107923d843d280a4811f059c188815702be037c053838280230d4c0b383110022037c087401180ae00d48238101035a059c0af82ed003e0c4c0798fed016a05a40ab82e101f603fc008825709da09ec05984ab0a4a0ca41c78abf167e1be4370811106722b5a008c0ff00ae00d4823816702be0bb400f80f31fda02d40b4815705c625fc04780111dfe03ac059838907a100460088339068503fe01a9047020206b40b3815f05da007c7f680b502d20a3c0e685cc80af00d482380b500ae00d448e40f38016164a075c15d04f6082a074c3ad0029038620c8174813f060c04f404985220122007c017001d03560b0827081a318c408440c980720f3a063c15f09f5027e0c58118813b0a7c15b8c5081330d24215829d036d00f604e8a1b0cfa00144f6809d1436031c04f80c911c606645118099143e4004501803d0b4213dc1788e628133027450d80c7143e109c20c8853013227e2063c09d0cf2286a04fc09d0cde286a04ec0d10a4602741ce8a2312da027c50f800b10a6038405ec277076205e40c8874e813f027451180d112da0d9c002850e813b03444b684f3013a287c068896d013e214c06a868c813f148c04e8a1f01a225b404f87571fae10743bf80a913f1027e37f8fd50ce227b204ec0d112da03540058853084a03444b684f3000a065404e80bd0d321ab40638152813b002c4298523013e02744fc89bd146e1dfa06ac36100dd034606889ed000a0354429800d14460d7440340d581a227b400280d5001a090c51140d181a203a41b1806e81d313c433d8a1f01d214cc42940e98b4e18f4074800500163fea074c33f06d20dbc4ef8a230c72169c27886490f361d4c39c885301aa238c0cd86ec81c30354212885281ab002c2118a1e81a3003451140c9944625b407080d1143e27b403a80c904de3d9c4de40c981a2287c51189ed12da0d7c0c980d509fa168406440e1943e03844f640d593da0354070c79d10a503564f6835f09921bdc3b5870f0b1e106450a89f909fe3ecc07940d1943e25b44f68a231436238c1af8423059e1c02064c2f10e41031e471925b12d902a6054807507763f6c8bb83ca817301d40d3409b8e4e175a049c00d0b5902261e38066810b16cc326838680c3003403085b281070d5c21c82470de5018e167895d05f6241a02cc553020d015687b84ef131101362ac8f070ebe16948cf403d86b201ba018c12118f100be0c284128047008c01784810f6a0c4401983c700aa00f4044900d000a00546fd83ef1c0100be188803300460f1c03a803d0e4e00bc002803107422cca018c67300a900be02a85c3078e008c2b284511d2e3a2c2458e9b0aee15442c3875f0ece1da43b287310e861b043ae8059015e41f472391251a4600c413a8945024a00bc0f4863d009a428c871405988a2120c2448e931d2a12742ec842f0bf212fa02ac72700ea0f1c0c482410083001400a403d9f4610341fb839b0b2e0d941da843f00a9008e011912d0046004403a90450ad218c42bf85d7012e02d48db40239f2a0044019851b0061004600880ff0022)) (q (ReplayFast.packedGroup 6 0x19e00588a480c3002c44f405b801620da02ac00b1075013e00588be807749ac005c06d00d2002c10c8f708017002c0d58041007629cc030807500b6013c2048067021e17a4170805501ce497437c86db058a16640df848103ce02dc10e405580ea013c02a907b083e0f4a02ac07500b6015410e403b80c201d402d804f1eaa0c3c03c907b0075019e030807500b6043c09a80670356002c020837f00b6254c950892300ea01841e883bd11921ecc087806f12aa021403980711ee2152c27583db129901ce03381ab00ea018402d810f001601041bf895300de255495089231192183c03940858c0e01ce48086f112ad01c60d58067001601041bf807500b60f441dd92a112460ef446487b31ee2152c1ed894d0266021447f406f8c5e0182033c07500c2016c08780410016019c03784230bde251c258862f12b101be033805b008212f425992a10bde01bc038852502aa108c0d585b680e301040058423160101be03a806100b6043c020800b084618bc4d540678356002c020837f00ce12f42b740678356002c020837f0812018402d831514e6039c033815480d3018403a805b026a043a02dc06100d20c84037807500c201a400280230c0619ac132805a80df01c4034c07503520232033c1ab0082002c279840880c301d416f80550441017e23e895d095e2d42025c01700950076034801c80af015404b9063228a00140b680570102023a02bc7df00ab45142cc404f80ea0f42019c1390e0900760078032800715840778002802f003c2eb40138b66003e00780410016008c39386731666001404e86ee801f003c206866d07360f22007c0b3001a002c0078013256e4612009c0170016480c1e985b50026105200bc0170b5616a41cc40178776003e01186730e4e003c0058017220216b406880a11665005e0058097004619cc00780170ace158c15980a100dd005e878800f0046421c03080be801f019c336800f0046421c10d400fa146017c0448073078e013c005926b0046005c33d83c51e9a104414680ad001e0dca00bc089042619cc02f8073001649ac00b80cf077200740da8227069d00761dd9147078e1c9c011825f10b63ddc06a89a505ed005e1dd80230112084c33990a3228e017c03983c70e4e013c005926b0a2a005c12f828d10b6021c02a844d028a03547e94017867e002c935867b013e216c00b801d0a02110c06e851300ae050c05d4017802e02ac226808b0dad027e8b483b681130f4c01181c480cf00640118066806716cc39380230066027c3b7874480671c9c2b2802304823f247ca81890066088404440a18046045204ec67301ea19b454540918022180a03eccff1c7a38e40cb8c7880b7381405784210b35011e0239026806300c461640518d0640ea017c02f0a5500260288009012d014649e8051168e19d403e800911020242028c52300a22bdc54a805b001222843dc8009127a19d45a683751f66061a048c009127a2d3425a8b411f66061c00a407d800a00341f085b3001a19dc0bb86151c79016e7a1805a80130024036c1a300d201d40eb4009927a002403e806d15ed01f60048a95127a0c0403e400980122bdc33e800915ee014633b91b6801324f40048b4104da24f433a80cc801326840048b47015204fc5828a948013268438786751f6619bc26e8517163200145a7835f127a063c5a687bf0dfa1acc09786f50d9a1be437080510b820e1440b82510142088c0e5809115b20d14098825502fe030c071800881232d3403a893d23820a0c9048ac121ee18542df407d8cee2d32036c2f91529016e0068b4e804702d40068023013a43c2011c0b100b602d4006914700da19ec005839b0b8a105403e847b0cf2431c00880390ce602e405e831b0122028c515844f092634bc7ff83430045024618d800b012249a412587eb02c603640e040bda28a01b205cc62f151502d605880b38016025a058c04100da01a48a287f70e4e016c12085b30a7606240588f4d0146078c10e409f84820eec0c4409d8aca01b202dc7270082016c053809f00da01a4093800d0ce619ec1cd841108c605f418f405b813a006402d40a783d6027e0348096813b0064185806c81333d4c0474093903603f4707408f86d607240dd404b8096280447084bb09720f0401e408585f6261a025c08f1432024c510808510a2067c1d6882f00961bb404e874f0eae25ac364876b0dfe02641248751213a19241118a1313d621b44ee409d89ea02f204cca2106c62732049c66b11c200f4906808f811e40044b5408f8cde28844e6867d13d620844704085810a27ac0d48019011b01a40eb408581261c3c047896b011a28041c280190126021431a850b09fe11044fb8a2114261d1c35783d68127286424a84bd0125023e0478093810a00f2047c495011a280425e90011431023624a8085097600f2042c549000a021450582e10cea2864025837d1f664552042c40b092901b6034806c81073b7c318803c80d3002c0424057836e026415a809c809701a400680690096050426e91628097023433e8069011a015c278808309ba012c4e5924f011e035c7bd8005052e169c13c81510b6619cc2d6408f802234e47c1408d811a015c27880690106012c047867322ca1dfa047c9e9109e06743e987cf075a0c6450c82811396094c5658e630df619842dc85bb0ee2) (ReplayFast.packedGroup 5 0x9471e801108aa41247174011802237cc0108cff000238e41a08fe5055a0774702401180220002012c02119fe00ac0018c2d08da00946b4801903d238e42bc80f0804b11b40108cff000630b41f28df306824292010c0ad0001000e0018037228a000a00fc7610001000e02e80470002000c3b080910442020a008c011006a02b40ee85b0800300040138003185900068a28cff18f2000415c8e05003e00a2000c031004e33fc0238e3918f230b401081af0d7e1a9c34980251c7a1e1c000846b20da38d2012ccff004e30b463c80251c7100c601380308053009c6168003004e31e46168df3023e38e4107862b002a00a47ca8cff0442012c032803d085219d446f4029802e00546f98e390c56009c63c8c2d023e11441018cff0052015421389588053005c00a863100a600fc2408e350cea149403b842712a5009e63c8e3900520f1c70d8577004e37cc02c914519fd009e63c80191c7200a41e38e1b03d247341f28cff1ad2009c02d815100a206bc8fe84ad0e81016e01483c7003207a48e6807d0746005402d818100f2402a02dc0170ad2456c33780b480a331e48e68cff004e0f946b480191c7200a41e38e1b03d205446ef81af23fa20b402886b8805331e4709846f00510166013862b1fc500a663c8029003207a402d8df3045633fc1098d6900b238e202dc01903d231e41d291cd19fe0c9415c80491c09000e709803719fe016c63c8003029201c202dc8f3006a021a01bc0ad002e31e4709846f024200541f680a5006e02247a78075001a056c702833b00da0d1c03790010846016a036c017002a0fb42138425006e3d3c004900112a5012e11082090095010602086730136181453d404180da29f4213804081170f34027404d83f6013203bc4dd00ed006e002801a807f00fc334407b819245da007c00f014d014e00680708093001400f807102da008c052401fa28a007c00b807102c205b42958015078e012404a80790145007e00f807102c200e404e926900a619d40ea4053803e01c40b08039013a49a4042821d00460f4483d8015093e02ca00fc017003e014c046801480a701c40ac8161018a3bac06280390116021404e807b05aa014a005c00b230902de00584e080ef002c03b40b580161d12059c00b01a502c600581a4808b002c02240ad801605aa01dc03b03bd02ae00584588153002c0c340a380760b32050c00b06ed027e0058236813b002c415409780160caa04ac00b0481023600583ac8117002c20a408980161d32043c00b23b10216005918a80f3002c8634075801634ba039c00b012901c6005809680df002c41c406d801621ba034c00b1079))) (q (q (ReplayFast.packedGroup 4 0x36007800500020b8488988230c62007a003c005000d00260068009002e0052004c005000e19d400680091f66400402f4009801a004c00280090a1a023c04c80810a6e007407c8072803b0034286867524f100260068013003a19d433e800d001200844948069004e24da004c005000219f4006802909760022014c67d06020c1c020401d8cea19f4006804f003a2c4459d802780c60382012c5a50041005e00b80a08047005c0ed4021802e256a00ec01716d9001e003801d20da004200ec01507fa0fc405b8e1e8013005c0048b1d00d603840334011802e00840118001002a0044024809500e219d4800800d01620094013801d1dda190c71d4027802e02ac25d8008804b005c000808b098212ec0224011802e005401091450022027c8a2804900e2024401c807b0cfa19d48008fb3026e3d340768411081a00ec1e384e5064100863778631001e007c000401d803a171c000401f802e014c1ee4011809202441984007801e0002001c421015d00060018c2d0022384c00083c71c3500060088e131c72007c71e8625000215dc01084510912120c71a8e2f0bb2001c2928014800f12740ec84bf000e0e0439d4021802e0ebc00f8e3d002a008471a84690a4a002421380a9005e0182010d05b0001007e008801f1c2500460018c2d0002) (ReplayFast.packedGroup 3 0x1c228919d000a01d40494007801a001c0248336800f07740038049003207a40168005002a003406d8085000a000400684cf04ce09cc0fa862b0065003e00680970ccd0036056800f00920032007c00520c60004889914500a6003c6378e151bee0af4011400f9ef6003410891cd1ef214dc0f4800520c600048898017001e2fec63b8c5f082e010c026823103a1005e0028c2f1c7635ac7038043009a074411f824d155a368a007c4790e0a1a1438183951ef6003410881e9000a418c00080530112008c15e842d1abe36542bc81f10bd606ca006c00520c600048899145001a051c6fa8de500ae37c46f184cb08b5)) (q (ReplayFast.packedGroup 1 0x2c0018007000a00240074003800a00040298007001a006c0018c0702420092001c007000a0004029824700060092003c005002a004483c8006802b) (ReplayFast.packedGroup 0 0xa6004c00280010b4e001c006866700fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25968 : (runProg 6 (evenMask 217) (s25968,get4 s25968 0) p25968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h38 h44 h70 h76 h86 h88 h90 h100 h102 h104 h108 h116 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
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
  have good : Claims4 f s25968 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4498,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z983,Z5295,Z983,Z983⟩,⟨(R u38 (R Z1948 u6 6) 38),Z6747,(R u38 (R Z1948 u6 6) 38),(R u38 (R Z1948 u6 6) 38)⟩,⟨Z2991,(R Z7518 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4852,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1202,(R Z5541 u90 90),Z1202,Z1202⟩,⟨Z2170,(R Z7100 u104 104),Z2170,Z2170⟩,⟨Z3317,Z7689,Z3317,Z3317⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4975 u76 76) u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1410,Z5740,Z1410,Z1410⟩,⟨Z2377,(R Z7214 u88 88),Z2377,Z2377⟩,Z3620⟩,⟨⟨(R u79 Z742 79),(R Z5114 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6139,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2656,(R Z7374 u116 116),Z2656,Z2656⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4710,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1022 u88 88) u116 116),Z5311,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2040,Z6791,Z2040,Z2040⟩,⟨Z3071,(R Z7544 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z320 15),Z4886,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1293,(R Z5577 u90 90),Z1293,Z1293⟩,⟨Z2230,Z7135,Z2230,Z2230⟩,⟨Z3412,Z7728,Z3412,Z3412⟩⟩,⟨⟨(R u44 Z580 44),(R Z5007 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5824,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7240,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3680⟩,⟨⟨(R u15 Z768 15),Z5175,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6311,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u38 Z2767 38),(R Z7409 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3881⟩⟩,⟨⟨⟨Z88,Z4762,Z88,Z88⟩,⟨(R u22 Z1087 22),Z5481,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2121,Z6847,Z2121,Z2121⟩,⟨Z3194,(R Z7571 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u70 Z390 70),(R Z4904 u76 76),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1310,Z5635,Z1310,Z1310⟩,⟨(R u44 (R Z2264 u36 36) 44),Z7177,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3496,(R (R Z7800 u104 104) u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z657 79),(R Z5041 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1501,Z5840,Z1501,Z1501⟩,⟨(R u113 Z2531 113),(R Z7276 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3729⟩,⟨⟨(R u22 Z875 22),(R Z5222 u90 90),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u100 Z1799 100),Z6519,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2826 63),Z7451,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z4186⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4806,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u22 Z1183 22),(R Z5510 u90 90),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2144,(R Z7068 u88 88),Z2144,Z2144⟩,⟨(R u63 Z3238 63),(R Z7645 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z459,(R Z4934 u76 76),Z459,Z459⟩,⟨Z1394,Z5707,Z1394,Z1394⟩,⟨(R u38 Z2350 38),(R Z7195 u104 104),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3575⟩,⟨⟨(R u70 Z711 70),Z5062,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u22 Z1517 22),Z5860,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2551 49),(R Z7310 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3794⟩,⟨⟨Z964,Z5260,Z964,Z964⟩,⟨Z1917,(R Z6619 u116 116),Z1917,Z1917⟩,⟨(R u113 Z2946 113),(R Z7500 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4550,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z987,Z5299,Z987,Z987⟩,⟨Z2002,Z6751,Z2002,Z2002⟩,⟨Z3002,(R Z7522 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z238 65),Z4857,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1260,(R Z5563 u90 90),Z1260,Z1260⟩,⟨Z2180,Z7108,Z2180,Z2180⟩,⟨Z3324,Z7695,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z513 15),(R Z4980 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1414,Z5748,Z1414,Z1414⟩,⟨Z2384,Z7223,Z2384,Z2384⟩,Z3639⟩,⟨⟨(R u79 Z748 79),Z5137,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1628 u64 64),Z6163,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R Z2670 u36 36),(R Z7382 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4736 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1064,(R Z5428 u90 90),Z1064,Z1064⟩,⟨Z2050,(R (R Z6799 u88 88) u104 104),Z2050,Z2050⟩,⟨(R u44 Z3087 44),(R (R Z7550 u88 88) u104 104),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z335 79),Z4890,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1297,(R Z5582 u90 90),Z1297,Z1297⟩,⟨(R (R (R Z2240 u108 108) u111 111) u123 123),(R Z7156 u104 104),(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R (R Z2240 u108 108) u111 111) u123 123)⟩,⟨Z3420,Z7732,Z3420,Z3420⟩⟩,⟨⟨Z586,(R Z5011 u76 76),Z586,Z586⟩,⟨Z1470,Z5828,Z1470,Z1470⟩,⟨(R u128 Z2496 128),Z7246,(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3690⟩,⟨⟨(R u79 Z792 79),Z5187,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z1752 100),(R (R Z6375 u88 88) u104 104),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2781,Z7423,Z2781,Z2781⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4769,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 (R Z1100 u6 6) 22),Z5487,(R u22 (R Z1100 u6 6) 22),(R u22 (R Z1100 u6 6) 22)⟩,⟨Z2131,Z6879,Z2131,Z2131⟩,⟨(R Z3201 u64 64),Z7584,(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4917 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1343,Z5650,Z1343,Z1343⟩,⟨Z2316,Z7182,Z2316,Z2316⟩,⟨Z3528,(R Z7815 u116 116),Z3528,Z3528⟩⟩,⟨⟨Z671,(R Z5045 u76 76),Z671,Z671⟩,⟨(R u22 Z1505 22),Z5848,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2538 113),(R Z7287 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3739⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5229 u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),Z6555,(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨Z2872,(R (R Z7471 u104 104) u116 116),Z2872,Z2872⟩,Z4210⟩⟩,⟨⟨⟨Z173,Z4811,Z173,Z173⟩,⟨Z1187,(R Z5521 u90 90),Z1187,Z1187⟩,⟨(R u44 Z2148 44),(R Z7082 u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R (R u63 Z3247 63) u64 64),Z7650,(R (R u63 Z3247 63) u64 64),(R (R u63 Z3247 63) u64 64)⟩⟩,⟨⟨Z475,(R Z4953 u76 76),Z475,Z475⟩,⟨Z1398,Z5728,Z1398,Z1398⟩,⟨(R u38 Z2356 38),Z7201,(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3586⟩,⟨⟨(R u70 Z715 70),Z5069,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1529,Z5869,Z1529,Z1529⟩,⟨(R u113 Z2575 113),(R Z7318 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3800⟩,⟨⟨Z970,Z5264,Z970,Z970⟩,⟨(R Z1922 u102 102),(R Z6663 u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2965,(R Z7504 u88 88),Z2965,Z2965⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4634,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z998,Z5303,Z998,Z998⟩,⟨(R (R (R Z2027 u104 104) u111 111) u119 119),(R Z6761 u116 116),(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R (R Z2027 u104 104) u111 111) u119 119)⟩,⟨Z3012,(R (R Z7528 u88 88) u116 116),Z3012,Z3012⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z4878,(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨(R Z1282 u90 90),(R Z5567 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2184 u108 108),Z7117,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3352,Z7710,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z531 15),(R Z4989 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1427,Z5752,Z1427,Z1427⟩,⟨Z2393,Z7227,Z2393,Z2393⟩,Z3645⟩,⟨⟨(R u15 Z760 15),Z5147,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u128 Z1645 128),Z6203,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2700,(R Z7396 u116 116),Z2700,Z2700⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4743 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1072 u86 86),Z5451,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2105,Z6817,Z2105,Z2105⟩,⟨(R (R (R Z3121 u108 108) u116 116) u123 123),(R Z7556 u88 88),(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R (R Z3121 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R u79 Z344 79),Z4894,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1301,(R Z5586 u90 90),Z1301,Z1301⟩,⟨(R u44 Z2248 44),(R Z7167 u116 116),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3455,Z7755,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z621 15),(R Z5032 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1481,Z5832,Z1481,Z1481⟩,⟨(R u49 Z2515 49),(R Z7254 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3697⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5211,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1784,(R Z6395 u88 88),Z1784,Z1784⟩,⟨(R (R Z2802 u86 86) u102 102),Z7433,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4781,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1153,Z5492,Z1153,Z1153⟩,⟨Z2136,Z7040,Z2136,Z2136⟩,⟨(R u128 Z3216 128),Z7629,(R u128 Z3216 128),(R u128 Z3216 128)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4924 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,Z5660,Z1369,Z1369⟩,⟨Z2330,Z7187,Z2330,Z2330⟩,⟨Z3559,(R (R Z7830 u104 104) u116 116),Z3559,Z3559⟩⟩,⟨⟨(R Z695 u6 6),(R Z5050 u76 76),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u22 Z1509 22),Z5852,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2543 49),(R Z7291 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3761⟩,⟨⟨Z940,(R Z5234 u90 90),Z940,Z940⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),Z6571,(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R Z2883 u64 64),(R Z7486 u116 116),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z4238⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4819 u90 90),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1192,(R Z5528 u90 90),Z1192,Z1192⟩,⟨(R u44 Z2152 44),(R (R Z7088 u88 88) u104 104),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u128 (R u127 Z3294 127) 128),(R Z7669 u104 104),(R u128 (R u127 Z3294 127) 128),(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨Z483,(R Z4962 u76 76),Z483,Z483⟩,⟨Z1402,Z5732,Z1402,Z1402⟩,⟨(R u38 Z2362 38),(R Z7205 u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3596⟩,⟨⟨(R u15 Z726 15),Z5095,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6007,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2594,(R Z7336 u104 104),Z2594,Z2594⟩,Z3829⟩,⟨⟨Z974,Z5285,Z974,Z974⟩,⟨(R u38 Z1927 38),Z6695,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2978,(R (R Z7509 u88 88) u116 116),Z2978,Z2978⟩,(R Z4374 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4678,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1017 u88 88),Z5307,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u38 Z2033 38),Z6768,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z3016 u90 90),(R (R Z7536 u88 88) u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R (R (R u70 Z298 70) u86 86) u102 102),Z4882,(R (R (R u70 Z298 70) u86 86) u102 102),(R (R (R u70 Z298 70) u86 86) u102 102)⟩,⟨Z1289,(R Z5571 u90 90),Z1289,Z1289⟩,⟨(R Z2188 u108 108),Z7127,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3393,(R Z7716 u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z556 79),(R Z5001 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1442 u90 90),Z5820,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R Z2400 u102 102),Z7236,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3661⟩,⟨⟨(R u15 Z764 15),Z5168,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6227,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2733 113),(R Z7402 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4748 u76 76),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u22 Z1080 22),Z5460,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2112,(R Z6832 u104 104),Z2112,Z2112⟩,⟨(R u63 Z3128 63),(R (R Z7564 u88 88) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z372,Z4900,Z372,Z372⟩,⟨Z1305,Z5605,Z1305,Z1305⟩,⟨(R u44 Z2255 44),Z7173,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3488,(R Z7766 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z646 79),(R Z5036 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1496 u95 95) u125 125),Z5836,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u113 Z2527 113),Z7268,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5218,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1789 u36 36),Z6435,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2808 63),(R Z7437 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4800,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z5503,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨(R u44 Z2140 44),(R Z7050 u116 116),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3221,(R Z7640 u116 116),Z3221,Z3221⟩⟩,⟨⟨(R u65 Z449 65),(R Z4930 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1389 u95 95) u123 123),Z5690,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R (R Z2345 u111 111) u125 125),Z7191,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3564,(R Z7840 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u70 Z705 70),(R Z5054 u76 76),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1513,Z5856,Z1513,Z1513⟩,⟨(R u49 Z2547 49),Z7305,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3765⟩,⟨⟨Z950,Z5247,Z950,Z950⟩,⟨Z1897,Z6595,Z1897,Z1897⟩,⟨(R u49 Z2920 49),(R (R Z7494 u88 88) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4246⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4835,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u22 Z1196 22),(R Z5535 u90 90),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2156,(R Z7093 u88 88),Z2156,Z2156⟩,⟨(R u128 (R u127 Z3298 127) 128),Z7677,(R u128 (R u127 Z3298 127) 128),(R u128 (R u127 Z3298 127) 128)⟩⟩,⟨⟨Z503,(R (R Z4966 u76 76) u90 90),Z503,Z503⟩,⟨Z1406,Z5736,Z1406,Z1406⟩,⟨(R u38 Z2366 38),(R Z7209 u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3616⟩,⟨⟨(R u15 Z732 15),(R Z5108 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6027,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2598 49),Z7351,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3842⟩,⟨⟨Z979,Z5290,Z979,Z979⟩,⟨(R u38 Z1935 38),Z6711,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2986,(R Z7513 u88 88),Z2986,Z2986⟩,(R Z4414 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4502,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z984,Z5296,Z984,Z984⟩,⟨(R u38 (R Z1949 u6 6) 38),Z6748,(R u38 (R Z1949 u6 6) 38),(R u38 (R Z1949 u6 6) 38)⟩,⟨Z2992,(R (R Z7519 u88 88) u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z232 65),Z4853,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1235,(R Z5559 u90 90),Z1235,Z1235⟩,⟨Z2171,(R Z7104 u116 116),Z2171,Z2171⟩,⟨Z3318,(R Z7690 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4976 u76 76) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1411,Z5741,Z1411,Z1411⟩,⟨Z2378,Z7215,Z2378,Z2378⟩,Z3632⟩,⟨⟨(R u79 Z743 79),Z5127,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6147,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2660,Z7375,Z2660,Z2660⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4714,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,Z5312,Z1023,Z1023⟩,⟨(R u38 Z2044 38),(R Z6794 u88 88),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z3080,(R (R Z7546 u88 88) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z328 79),Z4887,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1294,(R Z5579 u90 90),Z1294,Z1294⟩,⟨(R (R (R Z2236 u108 108) u111 111) u123 123),Z7136,(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R (R Z2236 u108 108) u111 111) u123 123)⟩,⟨Z3413,Z7729,Z3413,Z3413⟩⟩,⟨⟨(R u44 Z581 44),(R Z5008 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1447,Z5825,Z1447,Z1447⟩,⟨Z2454,(R Z7241 u104 104),Z2454,Z2454⟩,Z3684⟩,⟨⟨(R u79 Z786 79),Z5177,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6363 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u22 Z2768 22),(R Z7410 u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4764,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1089 22),Z5483,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2122,(R (R Z6866 u104 104) u116 116),Z2122,Z2122⟩,⟨Z3195,Z7576,Z3195,Z3195⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4907 u76 76) u90 90),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1311,Z5636,Z1311,Z1311⟩,⟨(R u44 (R Z2266 u36 36) 44),Z7178,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3498,(R Z7802 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z658 79),(R Z5042 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u22 Z1502 22),Z5841,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2533 113),(R Z7277 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3730⟩,⟨⟨Z888,(R Z5224 u90 90),Z888,Z888⟩,⟨(R u100 Z1800 100),Z6535,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2859,Z7452,Z2859,Z2859⟩,Z4194⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4807,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u22 Z1184 22),(R Z5514 u90 90),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2145,Z7071,Z2145,Z2145⟩,⟨(R u63 Z3239 63),Z7646,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z470,(R Z4935 u76 76),Z470,Z470⟩,⟨Z1395,Z5725,Z1395,Z1395⟩,⟨Z2351,Z7198,Z2351,Z2351⟩,Z3579⟩,⟨⟨(R u70 Z712 70),Z5066,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u22 Z1518 22),Z5861,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2572 113),(R Z7312 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3795⟩,⟨⟨Z966,Z5261,Z966,Z966⟩,⟨(R Z1918 u102 102),Z6623,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2947 113),(R Z7501 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4622,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z988,Z5300,Z988,Z988⟩,⟨Z2016,Z6752,Z2016,Z2016⟩,⟨Z3003,(R Z7523 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z239 65),Z4858,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1273,(R Z5564 u90 90),Z1273,Z1273⟩,⟨Z2181,(R Z7111 u104 104),Z2181,Z2181⟩,⟨Z3328,(R Z7698 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z517 15),(R Z4984 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1415,Z5749,Z1415,Z1415⟩,⟨Z2386,(R Z7224 u116 116),Z2386,Z2386⟩,Z3641⟩,⟨⟨(R u79 Z751 79),Z5141,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1629 u64 64),Z6167,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R Z2671 u36 36),(R Z7385 u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4737 u76 76) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1065,(R Z5429 u90 90),Z1065,Z1065⟩,⟨(R Z2055 u36 36),(R (R Z6803 u88 88) u116 116),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u44 Z3091 44),(R (R Z7551 u88 88) u104 104),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z340 79),Z4891,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1298,(R Z5583 u90 90),Z1298,Z1298⟩,⟨(R u44 Z2243 44),(R Z7157 u104 104),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3434,(R Z7745 u116 116),Z3434,Z3434⟩⟩,⟨⟨Z618,(R Z5029 u76 76),Z618,Z618⟩,⟨Z1471,Z5829,Z1471,Z1471⟩,⟨(R (R (R Z2502 u104 104) u108 108) u111 111),Z7247,(R (R (R Z2502 u104 104) u108 108) u111 111),(R (R (R Z2502 u104 104) u108 108) u111 111)⟩,Z3691⟩,⟨⟨(R u79 Z793 79),Z5190,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u100 Z1753 100),(R Z6379 u88 88),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2790,Z7424,Z2790,Z2790⟩,(R (R Z4066 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4773,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 (R Z1102 u6 6) 22),Z5488,(R u22 (R Z1102 u6 6) 22),(R u22 (R Z1102 u6 6) 22)⟩,⟨Z2133,(R Z6881 u116 116),Z2133,Z2133⟩,⟨(R Z3203 u64 64),Z7586,(R Z3203 u64 64),(R Z3203 u64 64)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4918 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1363,Z5656,Z1363,Z1363⟩,⟨Z2319,Z7184,Z2319,Z2319⟩,⟨Z3531,(R Z7819 u104 104),Z3531,Z3531⟩⟩,⟨⟨Z690,(R Z5046 u76 76),Z690,Z690⟩,⟨Z1506,Z5849,Z1506,Z1506⟩,⟨(R u113 Z2540 113),Z7288,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3756⟩,⟨⟨Z917,(R Z5231 u90 90),Z917,Z917⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z6559 u116 116),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z2875,(R Z7472 u104 104),Z2875,Z2875⟩,Z4226⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4812,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1189,(R Z5524 u90 90),Z1189,Z1189⟩,⟨(R u44 Z2149 44),(R Z7083 u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u128 (R u127 Z3291 127) 128),Z7651,(R u128 (R u127 Z3291 127) 128),(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨Z478,(R Z4954 u76 76),Z478,Z478⟩,⟨Z1399,Z5729,Z1399,Z1399⟩,⟨(R u38 Z2357 38),(R Z7202 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3589⟩,⟨⟨Z716,Z5070,Z716,Z716⟩,⟨Z1530,Z5870,Z1530,Z1530⟩,⟨(R u113 Z2576 113),(R Z7319 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3823⟩,⟨⟨Z971,Z5265,Z971,Z971⟩,⟨Z1923,Z6667,Z1923,Z1923⟩,⟨Z2969,(R (R Z7505 u88 88) u104 104),Z2969,Z2969⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4636,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z999,Z5304,Z999,Z999⟩,⟨(R (R (R Z2028 u104 104) u111 111) u119 119),Z6762,(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R (R Z2028 u104 104) u111 111) u119 119)⟩,⟨(R Z3013 u90 90),(R Z7529 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),Z4879,(R (R u70 Z295 70) u102 102),(R (R u70 Z295 70) u102 102)⟩,⟨(R Z1283 u90 90),(R Z5568 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2185 u108 108),Z7118,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3357,(R Z7712 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z550 79),(R Z4990 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1429,Z5817,Z1429,Z1429⟩,⟨(R Z2395 u102 102),Z7228,(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3647⟩,⟨⟨(R u15 Z761 15),Z5165,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1653 u88 88) u95 95),Z6211,(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R u49 Z2706 49),(R Z7399 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4744 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1074 u86 86),Z5456,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2107,(R Z6822 u104 104),Z2107,Z2107⟩,⟨(R u63 Z3125 63),(R (R Z7561 u88 88) u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4897,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1302,Z5600,Z1302,Z1302⟩,⟨(R u44 Z2249 44),Z7169,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3456,(R Z7756 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z622 15),(R Z5033 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1490,Z5833,Z1490,Z1490⟩,⟨(R u49 Z2524 49),Z7255,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3699⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5214,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1786 u36 36),(R Z6399 u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2803 u86 86) u102 102),Z7434,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4782,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1154,Z5493,Z1154,Z1154⟩,⟨(R u44 Z2137 44),Z7041,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u128 Z3218 128),(R Z7630 u116 116),(R u128 Z3218 128),(R u128 Z3218 128)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4925 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,Z5662,Z1370,Z1370⟩,⟨Z2339,(R Z7188 u88 88),Z2339,Z2339⟩,⟨Z3560,(R (R Z7831 u104 104) u116 116),Z3560,Z3560⟩⟩,⟨⟨(R Z696 u6 6),(R Z5051 u76 76),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1510,Z5853,Z1510,Z1510⟩,⟨(R u49 Z2544 49),Z7292,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3762⟩,⟨⟨Z941,Z5236,Z941,Z941⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),Z6579,(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R Z2884 u64 64),(R Z7489 u88 88),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z4239⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4822 u90 90),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u22 Z1193 22),(R Z5529 u90 90),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2153,(R Z7089 u88 88),Z2153,Z2153⟩,⟨(R u128 (R u127 Z3295 127) 128),(R (R Z7670 u104 104) u116 116),(R u128 (R u127 Z3295 127) 128),(R u128 (R u127 Z3295 127) 128)⟩⟩,⟨⟨Z484,(R Z4963 u76 76),Z484,Z484⟩,⟨Z1403,Z5733,Z1403,Z1403⟩,⟨(R u38 Z2363 38),(R Z7206 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3613⟩,⟨⟨(R u15 Z727 15),Z5099,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1548 u86 86) u90 90),Z6015,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2595 49),(R Z7340 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3830⟩,⟨⟨Z975,Z5287,Z975,Z975⟩,⟨(R u38 Z1929 38),Z6699,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2981,(R Z7510 u88 88),Z2981,Z2981⟩,(R Z4378 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4680,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5308,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u38 Z2034 38),(R Z6776 u116 116),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z3017 u90 90),(R Z7537 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R (R (R u70 Z299 70) u86 86) u102 102),Z4883,(R (R (R u70 Z299 70) u86 86) u102 102),(R (R (R u70 Z299 70) u86 86) u102 102)⟩,⟨Z1290,(R Z5573 u90 90),Z1290,Z1290⟩,⟨Z2189,Z7131,Z2189,Z2189⟩,⟨Z3395,(R Z7717 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z557 79),(R Z5004 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5821,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7237,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3663⟩,⟨⟨(R u15 Z765 15),Z5169,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6231,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),(R (R Z7404 u88 88) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4749 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1081 22),Z5461,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2113,(R Z6836 u116 116),Z2113,Z2113⟩,⟨(R u63 Z3140 63),(R (R Z7565 u88 88) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z375 u6 6),Z4901,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨Z1306,Z5606,Z1306,Z1306⟩,⟨(R u44 Z2258 44),(R Z7174 u88 88),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3489,(R Z7767 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z647 79),(R Z5038 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1497 u95 95) u125 125),Z5837,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u113 Z2528 113),(R Z7269 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3725⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5219,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1796 100),Z6455,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z2811 63),(R Z7441 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,(R Z4134 u90 90)⟩⟩,⟨⟨⟨Z139,Z4801,Z139,Z139⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z5504,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨Z2141,Z7051,Z2141,Z2141⟩,⟨Z3223,Z7641,Z3223,Z3223⟩⟩,⟨⟨(R u65 Z450 65),(R Z4931 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1390 u95 95) u123 123),Z5694,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R Z2347 u111 111) u125 125),Z7192,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3566,(R Z7841 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u70 Z706 70),(R Z5055 u76 76),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u22 Z1514 22),Z5857,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2548 49),(R Z7307 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3767⟩,⟨⟨Z951,Z5254,Z951,Z951⟩,⟨Z1911,Z6599,Z1911,Z1911⟩,⟨(R u49 Z2921 49),(R Z7497 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4314 u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4836,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u22 Z1197 22),(R Z5538 u90 90),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2167,(R Z7094 u88 88),Z2167,Z2167⟩,⟨(R u128 (R u127 Z3299 127) 128),Z7683,(R u128 (R u127 Z3299 127) 128),(R u128 (R u127 Z3299 127) 128)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4968 u76 76) u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1407,Z5737,Z1407,Z1407⟩,⟨Z2367,(R Z7211 u88 88),Z2367,Z2367⟩,Z3617⟩,⟨⟨(R u15 Z734 15),(R Z5111 u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6103,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2610 49),(R Z7359 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3843⟩,⟨⟨Z980,Z5291,Z980,Z980⟩,⟨(R u38 Z1936 38),(R Z6734 u88 88),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2988,(R Z7514 u88 88),Z2988,Z2988⟩,(R Z4415 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4510,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z985,Z5297,Z985,Z985⟩,⟨(R u38 (R Z1950 u6 6) 38),Z6749,(R u38 (R Z1950 u6 6) 38),(R u38 (R Z1950 u6 6) 38)⟩,⟨Z2994,(R Z7520 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z233 65),Z4855,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1236,(R Z5561 u90 90),Z1236,Z1236⟩,⟨Z2172,Z7106,Z2172,Z2172⟩,⟨Z3320,Z7693,Z3320,Z3320⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4977 u76 76) u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1412,Z5743,Z1412,Z1412⟩,⟨Z2380,Z7216,Z2380,Z2380⟩,Z3633⟩,⟨⟨(R u79 Z744 79),Z5134,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1606,Z6155,Z1606,Z1606⟩,⟨Z2665,(R (R Z7380 u104 104) u116 116),Z2665,Z2665⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4722,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1025 22),(R Z5420 u90 90),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u38 Z2045 38),(R Z6795 u88 88),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u44 Z3085 44),(R (R Z7548 u88 88) u104 104),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z331 79),Z4888,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1295,(R Z5580 u90 90),Z1295,Z1295⟩,⟨(R (R Z2237 u108 108) u111 111),Z7150,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3417,(R Z7730 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u44 Z584 44),(R Z5009 u76 76),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1452,Z5826,Z1452,Z1452⟩,⟨(R u44 Z2465 44),Z7244,(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3688⟩,⟨⟨(R u79 Z787 79),Z5178,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1712,(R Z6371 u88 88),Z1712,Z1712⟩,⟨(R u38 (R u22 Z2769 22) 38),Z7412,(R u38 (R u22 Z2769 22) 38),(R u38 (R u22 Z2769 22) 38)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4765,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1091 22),Z5485,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2125,(R Z6867 u104 104),Z2125,Z2125⟩,⟨(R Z3199 u64 64),Z7577,(R Z3199 u64 64),(R Z3199 u64 64)⟩⟩,⟨⟨Z406,(R Z4910 u76 76),Z406,Z406⟩,⟨Z1314,Z5639,Z1314,Z1314⟩,⟨Z2295,Z7180,Z2295,Z2295⟩,⟨Z3505,Z7806,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z659 79),(R Z5043 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1503,Z5842,Z1503,Z1503⟩,⟨(R u113 Z2534 113),(R Z7280 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3732⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z5227 u90 90),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1817,Z6539,Z1817,Z1817⟩,⟨Z2860,(R Z7461 u104 104),Z2860,Z2860⟩,(R Z4198 u90 90)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4809,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u22 Z1185 22),(R Z5518 u90 90),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2146,(R Z7075 u104 104),Z2146,Z2146⟩,⟨(R u63 Z3242 63),Z7648,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z471,(R Z4936 u76 76),Z471,Z471⟩,⟨Z1396,Z5726,Z1396,Z1396⟩,⟨(R u38 Z2353 38),(R Z7199 u116 116),(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3581⟩,⟨⟨Z713,Z5067,Z713,Z713⟩,⟨Z1519,Z5862,Z1519,Z1519⟩,⟨(R u113 Z2573 113),(R (R Z7313 u88 88) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3797⟩,⟨⟨Z967,Z5262,Z967,Z967⟩,⟨(R Z1919 u102 102),Z6627,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2958 113),(R Z7502 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4626,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z989,Z5301,Z989,Z989⟩,⟨(R (R (R Z2024 u104 104) u111 111) u119 119),Z6753,(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R (R Z2024 u104 104) u111 111) u119 119)⟩,⟨Z3005,(R (R Z7524 u88 88) u104 104),Z3005,Z3005⟩⟩,⟨⟨(R u70 Z275 70),Z4876,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1274,(R Z5565 u90 90),Z1274,Z1274⟩,⟨Z2182,Z7112,Z2182,Z2182⟩,⟨Z3335,Z7703,Z3335,Z3335⟩⟩,⟨⟨(R u15 Z518 15),(R Z4986 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1418,Z5750,Z1418,Z1418⟩,⟨Z2387,Z7225,Z2387,Z2387⟩,Z3642⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z5144,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R Z1630 u64 64),Z6195,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2672 u36 36),(R Z7392 u116 116),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3866⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4738 u76 76),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1069,Z5440,Z1069,Z1069⟩,⟨Z2084,(R Z6804 u88 88),Z2084,Z2084⟩,⟨(R Z3093 u64 64),(R Z7553 u88 88),(R Z3093 u64 64),(R Z3093 u64 64)⟩⟩,⟨⟨(R u79 Z341 79),Z4892,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1299,(R Z5584 u90 90),Z1299,Z1299⟩,⟨(R u44 Z2245 44),Z7159,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3452,(R (R Z7751 u104 104) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z619 15),(R Z5030 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1478,Z5830,Z1478,Z1478⟩,⟨(R u49 Z2509 49),Z7249,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3694⟩,⟨⟨(R Z810 u76 76),Z5191,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1763 u102 102),(R Z6387 u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2800 u102 102),(R Z7427 u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩,(R Z4090 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4776,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1129,Z5490,Z1129,Z1129⟩,⟨Z2134,Z7038,Z2134,Z2134⟩,⟨(R u128 Z3214 128),Z7587,(R u128 Z3214 128),(R u128 Z3214 128)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4922 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1364,Z5658,Z1364,Z1364⟩,⟨Z2326,(R Z7185 u116 116),Z2326,Z2326⟩,⟨Z3536,(R Z7822 u104 104),Z3536,Z3536⟩⟩,⟨⟨(R Z692 u6 6),(R Z5047 u76 76),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1507,Z5850,Z1507,Z1507⟩,⟨Z2541,Z7289,Z2541,Z2541⟩,Z3758⟩,⟨⟨Z922,(R Z5232 u90 90),Z922,Z922⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6563,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z2878,(R Z7473 u104 104),Z2878,Z2878⟩,Z4230⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4813 u90 90),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1190,(R Z5525 u90 90),Z1190,Z1190⟩,⟨(R u44 Z2150 44),(R Z7084 u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u128 (R u127 Z3292 127) 128),Z7663,(R u128 (R u127 Z3292 127) 128),(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨Z481,(R Z4955 u76 76),Z481,Z481⟩,⟨Z1400,Z5730,Z1400,Z1400⟩,⟨(R u38 Z2359 38),(R Z7203 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3591⟩,⟨⟨(R u70 Z717 70),Z5071,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1536,Z5872,Z1536,Z1536⟩,⟨(R u113 Z2577 113),(R Z7329 u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3826⟩,⟨⟨Z972,Z5266,Z972,Z972⟩,⟨(R u38 Z1925 38),Z6671,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2972,(R Z7506 u88 88),Z2972,Z2972⟩,Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4646,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,Z5305,Z1004,Z1004⟩,⟨(R (R Z2029 u111 111) u119 119),Z6763,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R Z3014 u90 90),(R Z7530 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u86 86) u102 102),Z4880,(R (R (R u70 Z296 70) u86 86) u102 102),(R (R (R u70 Z296 70) u86 86) u102 102)⟩,⟨(R Z1285 u90 90),(R Z5569 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2186 u108 108),(R Z7121 u104 104),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3359,(R Z7714 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z551 79),(R Z4995 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1438,Z5818,Z1438,Z1438⟩,⟨(R Z2398 u102 102),(R Z7231 u104 104),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3649⟩,⟨⟨(R u15 Z762 15),Z5166,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6219,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),(R Z7400 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4745 u76 76),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u22 Z1077 22),Z5457,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2108,(R Z6826 u116 116),Z2108,Z2108⟩,⟨(R u63 Z3126 63),(R Z7562 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z349,Z4898,Z349,Z349⟩,⟨Z1303,Z5601,Z1303,Z1303⟩,⟨(R u44 Z2252 44),(R Z7170 u116 116),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3458,Z7758,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z634 15),(R Z5034 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1494 u95 95),Z5834,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2525 113),Z7256,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3703⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5215,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1787 u36 36),Z6411,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7435,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4783,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,Z5496,Z1167,Z1167⟩,⟨(R u44 Z2138 44),Z7042,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u128 Z3219 128),(R Z7631 u116 116),(R u128 Z3219 128),(R u128 Z3219 128)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4926 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,Z5683,Z1375,Z1375⟩,⟨(R (R Z2342 u111 111) u125 125),Z7189,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3561,(R Z7832 u104 104),Z3561,Z3561⟩⟩,⟨⟨(R Z697 u6 6),(R Z5052 u76 76),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u22 Z1511 22),Z5854,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2545 49),(R Z7293 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3763⟩,⟨⟨Z948,Z5243,Z948,Z948⟩,⟨Z1871,Z6587,Z1871,Z1871⟩,⟨(R Z2885 u64 64),(R Z7490 u88 88),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z4242⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4823 u90 90),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u22 Z1194 22),(R Z5530 u90 90),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2154,(R Z7091 u88 88),Z2154,Z2154⟩,⟨(R u128 (R u127 Z3296 127) 128),(R Z7671 u104 104),(R u128 (R u127 Z3296 127) 128),(R u128 (R u127 Z3296 127) 128)⟩⟩,⟨⟨Z485,(R Z4964 u76 76),Z485,Z485⟩,⟨Z1404,Z5734,Z1404,Z1404⟩,⟨Z2364,(R Z7207 u88 88),Z2364,Z2364⟩,Z3614⟩,⟨⟨(R u15 Z730 15),(R Z5103 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1549 u90 90),(R Z6019 u116 116),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2596 49),(R Z7346 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3831⟩,⟨⟨Z976,Z5288,Z976,Z976⟩,⟨(R u38 Z1930 38),(R Z6703 u116 116),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2983,(R Z7511 u88 88),Z2983,Z2983⟩,(R Z4410 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4682,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5309,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2038,(R Z6779 u88 88),Z2038,Z2038⟩,⟨(R u63 Z3025 63),(R (R Z7539 u88 88) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4884,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1291,(R Z5574 u90 90),Z1291,Z1291⟩,⟨(R u44 Z2191 44),Z7133,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3397,Z7721,Z3397,Z3397⟩⟩,⟨⟨(R Z562 u76 76),(R Z5005 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5822,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7238,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3672⟩,⟨⟨(R u15 Z766 15),Z5170,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6255,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2750 u119 119) u125 125),(R Z7407 u88 88),(R (R Z2750 u119 119) u125 125),(R (R Z2750 u119 119) u125 125)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4750 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1083 22),Z5462,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2115,Z6837,Z2115,Z2115⟩,⟨Z3177,(R Z7566 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R Z377 u6 6),Z4902,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1307,Z5607,Z1307,Z1307⟩,⟨(R u44 Z2261 44),Z7175,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3493,Z7768,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z648 79),(R Z5039 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1499 u95 95) u125 125),Z5838,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u113 Z2529 113),Z7270,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3726⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5220,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1797 100),(R Z6483 u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z2814 63),Z7442,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z4146⟩⟩,⟨⟨⟨Z141,Z4802,Z141,Z141⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z5506,(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨Z2142,Z7052,Z2142,Z2142⟩,⟨(R Z3228 u125 125),Z7642,(R Z3228 u125 125),(R Z3228 u125 125)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4932 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1392 u95 95) u123 123),Z5697,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z2348,Z7193,Z2348,Z2348⟩,⟨Z3572,(R Z7849 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z707,(R Z5056 u76 76),Z707,Z707⟩,⟨(R u22 Z1515 22),Z5858,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2549 49),(R Z7308 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3774⟩,⟨⟨Z952,Z5255,Z952,Z952⟩,⟨Z1912,Z6607,Z1912,Z1912⟩,⟨(R u49 Z2927 49),(R (R Z7498 u88 88) u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z4318⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4846,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u22 Z1198 22),(R Z5539 u90 90),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2168,Z7095,Z2168,Z2168⟩,⟨(R u128 (R u127 Z3300 127) 128),(R Z7685 u116 116),(R u128 (R u127 Z3300 127) 128),(R u128 (R u127 Z3300 127) 128)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4972 u76 76) u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1408,Z5738,Z1408,Z1408⟩,⟨(R u38 Z2368 38),(R (R Z7212 u88 88) u116 116),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3618⟩,⟨⟨(R u15 Z737 15),(R Z5112 u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6131,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2636 113),Z7360,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3847⟩,⟨⟨Z981,Z5292,Z981,Z981⟩,⟨(R u38 Z1938 38),Z6738,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2989,(R (R Z7515 u88 88) u104 104),Z2989,Z2989⟩,(R Z4416 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4522,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z986,Z5298,Z986,Z986⟩,⟨Z1978,(R Z6750 u88 88),Z1978,Z1978⟩,⟨Z2997,(R Z7521 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z237 65),Z4856,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1259,(R Z5562 u90 90),Z1259,Z1259⟩,⟨Z2179,Z7107,Z2179,Z2179⟩,⟨Z3323,(R Z7694 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z512,(R (R Z4978 u76 76) u90 90),Z512,Z512⟩,⟨Z1413,Z5747,Z1413,Z1413⟩,⟨Z2381,(R Z7220 u104 104),Z2381,Z2381⟩,Z3637⟩,⟨⟨(R u79 Z747 79),Z5135,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1617,(R Z6159 u116 116),Z1617,Z1617⟩,⟨(R Z2668 u36 36),(R Z7381 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4734 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1063,(R Z5424 u90 90),Z1063,Z1063⟩,⟨(R u38 Z2046 38),(R Z6798 u88 88),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3086,(R (R (R Z7549 u88 88) u104 104) u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z334 79),Z4889,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1296,(R Z5581 u90 90),Z1296,Z1296⟩,⟨(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R Z7155 u104 104) u116 116),(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R (R Z2238 u108 108) u111 111) u123 123)⟩,⟨Z3418,(R Z7731 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u44 Z585 44),(R Z5010 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1469,Z5827,Z1469,Z1469⟩,⟨(R Z2478 u64 64),(R Z7245 u116 116),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3689⟩,⟨⟨(R u79 Z788 79),Z5179,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1736 u36 36),(R (R Z6373 u88 88) u104 104),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u38 (R u22 Z2773 22) 38),Z7421,(R u38 (R u22 Z2773 22) 38),(R u38 (R u22 Z2773 22) 38)⟩,(R Z4054 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4767,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1094 22),Z5486,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2130,Z6873,Z2130,Z2130⟩,⟨(R Z3200 u64 64),(R Z7581 u104 104),(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4914 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,Z5640,Z1341,Z1341⟩,⟨Z2300,(R Z7181 u104 104),Z2300,Z2300⟩,⟨Z3506,Z7813,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z660 79),(R Z5044 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1504,Z5847,Z1504,Z1504⟩,⟨(R u113 Z2536 113),Z7281,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3735⟩,⟨⟨(R Z914 u90 90),(R Z5228 u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u100 Z1848 100),Z6547,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2871,Z7466,Z2871,Z2871⟩,Z4202⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4810,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u22 Z1186 22),(R Z5519 u90 90),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u44 Z2147 44),Z7080,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3244 63),(R Z7649 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z472,(R (R Z4952 u76 76) u90 90),Z472,Z472⟩,⟨Z1397,Z5727,Z1397,Z1397⟩,⟨Z2354,Z7200,Z2354,Z2354⟩,Z3585⟩,⟨⟨(R u70 Z714 70),Z5068,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u22 Z1520 22),Z5863,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2574 113),(R (R Z7317 u88 88) u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3799⟩,⟨⟨Z969,Z5263,Z969,Z969⟩,⟨(R Z1920 u102 102),Z6659,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2961 u123 123) u125 125),(R Z7503 u88 88),(R (R Z2961 u123 123) u125 125),(R (R Z2961 u123 123) u125 125)⟩,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4630,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z990,Z5302,Z990,Z990⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z6757 u104 104),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z3008,(R Z7527 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u70 Z284 70),Z4877,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1280,(R Z5566 u90 90),Z1280,Z1280⟩,⟨(R Z2183 u108 108),Z7116,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3351,Z7708,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z524 15),(R Z4988 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1425,Z5751,Z1425,Z1425⟩,⟨Z2390,Z7226,Z2390,Z2390⟩,Z3644⟩,⟨⟨(R u15 Z759 15),Z5145,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1631 u64 64),Z6199,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R Z2673 u36 36),(R Z7395 u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4740 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1070 u86 86),Z5441,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2104,(R Z6805 u88 88),Z2104,Z2104⟩,⟨(R u128 Z3110 128),(R Z7555 u88 88),(R u128 Z3110 128),(R u128 Z3110 128)⟩⟩,⟨⟨(R u79 Z343 79),Z4893,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1300,(R Z5585 u90 90),Z1300,Z1300⟩,⟨(R u44 Z2246 44),Z7162,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3454,(R Z7752 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z620 15),(R Z5031 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1479,Z5831,Z1479,Z1479⟩,⟨(R u49 Z2511 49),Z7253,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3696⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5208 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1765,(R (R Z6391 u88 88) u116 116),Z1765,Z1765⟩,⟨(R Z2801 u86 86),Z7432,(R Z2801 u86 86),(R Z2801 u86 86)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4780,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1130,Z5491,Z1130,Z1130⟩,⟨Z2135,(R Z7039 u88 88),Z2135,Z2135⟩,⟨(R u128 Z3215 128),(R Z7617 u104 104),(R u128 Z3215 128),(R u128 Z3215 128)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4923 u76 76) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1366,Z5659,Z1366,Z1366⟩,⟨Z2328,Z7186,Z2328,Z2328⟩,⟨Z3553,(R Z7829 u104 104),Z3553,Z3553⟩⟩,⟨⟨Z694,(R Z5049 u76 76),Z694,Z694⟩,⟨(R u22 Z1508 22),Z5851,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2542 49),(R Z7290 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3759⟩,⟨⟨Z939,(R Z5233 u90 90),Z939,Z939⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z6567,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R Z2881 u64 64),Z7484,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4237⟩⟩,⟨⟨⟨Z179,(R Z4815 u90 90),Z179,Z179⟩,⟨Z1191,(R Z5527 u90 90),Z1191,Z1191⟩,⟨(R u44 Z2151 44),(R Z7085 u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u128 (R u127 Z3293 127) 128),Z7665,(R u128 (R u127 Z3293 127) 128),(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨Z482,(R Z4959 u76 76),Z482,Z482⟩,⟨Z1401,Z5731,Z1401,Z1401⟩,⟨Z2360,(R Z7204 u88 88),Z2360,Z2360⟩,Z3593⟩,⟨⟨Z720,Z5072,Z720,Z720⟩,⟨Z1542,Z5963,Z1542,Z1542⟩,⟨(R Z2593 u116 116),Z7331,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3827⟩,⟨⟨Z973,Z5267,Z973,Z973⟩,⟨(R u38 Z1926 38),(R Z6691 u116 116),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2977,(R Z7508 u88 88),Z2977,Z2977⟩,(R Z4370 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4663,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1010,Z5306,Z1010,Z1010⟩,⟨(R u38 Z2032 38),(R Z6765 u88 88),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R Z3015 u90 90),(R (R Z7532 u88 88) u104 104),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R (R u70 Z297 70) u86 86) u102 102),Z4881,(R (R (R u70 Z297 70) u86 86) u102 102),(R (R (R u70 Z297 70) u86 86) u102 102)⟩,⟨(R Z1286 u90 90),(R Z5570 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2187,Z7126,Z2187,Z2187⟩,⟨Z3392,(R (R Z7715 u104 104) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z555 79),(R Z4999 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5819,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R Z2399 u102 102),(R Z7235 u116 116),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3651⟩,⟨⟨(R u15 Z763 15),Z5167,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6223 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2732 113),(R Z7401 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4747 u76 76),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u22 Z1078 22),Z5458,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2110,Z6827,Z2110,Z2110⟩,⟨(R u63 Z3127 63),(R Z7563 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z353,Z4899,Z353,Z353⟩,⟨Z1304,Z5603,Z1304,Z1304⟩,⟨(R u44 Z2254 44),(R Z7171 u116 116),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3465,Z7765,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z645 79),(R Z5035 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1495 u95 95) u125 125),Z5835,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u113 Z2526 113),Z7263,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3704⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5216,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1788 u36 36),Z6415,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7436,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,(R Z4114 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4799 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5497,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u44 Z2139 44),(R Z7046 u104 104),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3220,(R Z7636 u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u65 Z447 65),(R Z4929 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,Z5689,Z1381,Z1381⟩,⟨(R (R Z2344 u111 111) u125 125),Z7190,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3563,Z7839,Z3563,Z3563⟩⟩,⟨⟨(R u70 Z702 70),(R Z5053 u76 76),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1512,Z5855,Z1512,Z1512⟩,⟨(R u49 Z2546 49),Z7296,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3764⟩,⟨⟨Z949,Z5245,Z949,Z949⟩,⟨(R u38 Z1873 38),(R Z6591 u116 116),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R (R (R Z2908 u88 88) u104 104) u116 116) u119 119),(R Z7491 u88 88),(R (R (R (R Z2908 u88 88) u104 104) u116 116) u119 119),(R (R (R (R Z2908 u88 88) u104 104) u116 116) u119 119)⟩,Z4243⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4824 u90 90),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u22 Z1195 22),(R Z5531 u90 90),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2155,(R (R Z7092 u88 88) u116 116),Z2155,Z2155⟩,⟨(R u128 (R u127 Z3297 127) 128),(R Z7672 u104 104),(R u128 (R u127 Z3297 127) 128),(R u128 (R u127 Z3297 127) 128)⟩⟩,⟨⟨Z492,(R Z4965 u76 76),Z492,Z492⟩,⟨Z1405,Z5735,Z1405,Z1405⟩,⟨(R u38 Z2365 38),(R (R Z7208 u88 88) u104 104),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3615⟩,⟨⟨(R u15 Z731 15),(R Z5104 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1550 u86 86),Z6023,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2597 49),(R Z7350 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3832⟩,⟨⟨Z977,Z5289,Z977,Z977⟩,⟨(R u38 Z1932 38),(R Z6707 u116 116),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2984,(R Z7512 u88 88),Z2984,Z2984⟩,(R Z4413 u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4686,Z35,Z35⟩,⟨(R (R Z1021 u88 88) u116 116),Z5310,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2039,Z6782,Z2039,Z2039⟩,⟨(R u63 Z3037 63),(R Z7542 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4885,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1292,(R Z5575 u90 90),Z1292,Z1292⟩,⟨Z2215,(R Z7134 u116 116),Z2215,Z2215⟩,⟨Z3399,Z7722,Z3399,Z3399⟩⟩,⟨⟨Z579,(R Z5006 u76 76),Z579,Z579⟩,⟨(R Z1445 u76 76),Z5823,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7239,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3677⟩,⟨⟨(R u15 Z767 15),Z5174,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6283 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2753,(R (R Z7408 u88 88) u116 116),Z2753,Z2753⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4753,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1085 22),Z5463,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2116,Z6842,Z2116,Z2116⟩,⟨Z3183,Z7567,Z3183,Z3183⟩⟩,⟨⟨(R u70 Z380 70),Z4903,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1308,Z5634,Z1308,Z1308⟩,⟨(R u44 (R Z2263 u36 36) 44),Z7176,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3495,(R Z7799 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z656 79),(R Z5040 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1500,Z5839,Z1500,Z1500⟩,⟨(R u113 Z2530 113),(R (R Z7275 u104 104) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3727⟩,⟨⟨Z864,Z5221,Z864,Z864⟩,⟨(R u100 Z1798 100),Z6495,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u63 Z2815 63),Z7443,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4158⟩⟩,⟨⟨⟨Z155,Z4805,Z155,Z155⟩,⟨(R (R Z1181 u95 95) u119 119),Z5507,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z2143,(R Z7054 u88 88),Z2143,Z2143⟩,⟨(R u63 Z3237 63),Z7644,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z455,(R Z4933 u76 76),Z455,Z455⟩,⟨(R (R Z1393 u95 95) u123 123),Z5704,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2349,Z7194,Z2349,Z2349⟩,⟨Z3574,(R Z7852 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u70 Z708 70),Z5058,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1516,Z5859,Z1516,Z1516⟩,⟨(R u49 Z2550 49),(R Z7309 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3793⟩,⟨⟨Z960,Z5256,Z960,Z960⟩,⟨Z1913,Z6615,Z1913,Z1913⟩,⟨(R u49 Z2932 49),(R Z7499 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4322⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z4851,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1200,(R Z5540 u90 90),Z1200,Z1200⟩,⟨Z2169,Z7096,Z2169,Z2169⟩,⟨(R u128 Z3316 128),Z7687,(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4973 u76 76) u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1409,Z5739,Z1409,Z1409⟩,⟨Z2375,(R Z7213 u88 88),Z2375,Z2375⟩,Z3619⟩,⟨⟨(R u15 Z741 15),(R Z5113 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6135,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2654,(R Z7370 u104 104),Z2654,Z2654⟩,Z3848⟩,⟨⟨Z982,Z5294,Z982,Z982⟩,⟨(R u38 Z1941 38),Z6742,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2990,(R Z7516 u88 88),Z2990,Z2990⟩,Z4470⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25968 ok25968)
