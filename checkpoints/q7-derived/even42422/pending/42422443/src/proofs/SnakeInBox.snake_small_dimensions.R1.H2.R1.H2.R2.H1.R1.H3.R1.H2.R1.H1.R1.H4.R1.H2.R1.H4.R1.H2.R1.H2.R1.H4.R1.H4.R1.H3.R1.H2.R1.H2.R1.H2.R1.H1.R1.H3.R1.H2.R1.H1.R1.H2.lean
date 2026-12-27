import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s23063 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 57349) (lf 57349)) (node (lf 10773348921001831055364) (lf 8265069172313467502620) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 47834326425623) (lf 14966669354) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980549875) (lf 13154091076) (lf 16980549875) (lf 16980549875))) (node (node (lf 92918464454789) (lf 878301993364799516) (lf 92918464454789) (lf 92918464454789)) (node (lf 16443138197) (lf 136352327729216) (lf 16443138197) (lf 16443138197)) (node (lf 68725987057693) (lf 1099000917779185732) (lf 68725987057693) (lf 68725987057693)) (lf 9298289549712696230074)) (node (node (lf 5570207763) (lf 1135012670153392192) (lf 5570207763) (lf 5570207763)) (node (lf 1630403) (lf 9298276037806919712880) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 129751499767816) (lf 15638241477) (lf 15638241477)) (lf 3162371)) (node (node (lf 14698111115) (lf 138548129792016) (lf 14698111115) (lf 14698111115)) (node (lf 1974417) (lf 1004400583371014164) (lf 1974417) (lf 1974417)) (node (lf 139104396091627) (lf 1062942977795899428) (lf 139104396091627) (lf 139104396091627)) (lf 3408193))) (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 102265856147496) (lf 57727112241189) (lf 57727112241189)) (node (lf 9076798001593970114710) (lf 14497079384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130803) (lf 15838576732) (lf 16712130803) (lf 16712130803))) (node (node (lf 11476787339) (lf 1135014318951071772) (lf 11476787339) (lf 11476787339)) (node (lf 2040001) (lf 136353669906516) (lf 2040001) (lf 2040001)) (node (lf 1843297) (lf 1062960569982378058) (lf 1843297) (lf 1843297)) (lf 140754468946164)) (node (node (lf 83418980732527781374738436) (lf 16912769148) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12027736546106338197510) (lf 9127321608) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911015) (lf 93467883945996) (lf 16040911015) (lf 16040911015)) (lf 3522833)) (node (node (lf 720662262378037388) (lf 954855485616750616) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 120410953375891) (lf 1062930883168428052) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040943823) (lf 1044942872669356068) (lf 16040943823) (lf 16040943823)) (lf 3293511))) (node (node (node (lf 4630683653) (lf 10939924496) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 9298113868637915480104) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 136904298930389) (lf 1004411580500721714) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905775554793) (lf 1062977062656868412) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537246853) (lf 963877534318641198) (lf 10537246853) (lf 10537246853)) (node (lf 1126004372998013082) (lf 138555109113976) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942183) (lf 129749620613212) (lf 942183) (lf 942183)) (lf 2056439)) (node (node (lf 3691192343) (lf 981902377450422358) (lf 3691192343) (lf 3691192343)) (node (lf 12175328519691862294538) (lf 1062954524547579912) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 132506789404841) (lf 9932603412) (lf 132506789404841) (lf 132506789404841)) (lf 3473695)) (node (node (lf 1269911) (lf 1135023662652096536) (lf 1269911) (lf 1269911)) (node (lf 64327135158293) (lf 111057050353700) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175194345) (lf 129753513033766) (lf 16175194345) (lf 16175194345)) (lf 3359063))) (node (node (node (lf 11208302727) (lf 1335320) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971431) (lf 116560715481146) (lf 131403384971431) (lf 131403384971431)) (node (lf 120410684874907) (lf 129749620613180) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445854497302812360920) (lf 1098993765584699474) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 7600842263877932630150) (lf 864793393975787578) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1581247) (lf 9150593983432754987092) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 74770817515528) (lf 1990851) (lf 1990851)) (lf 8658034801)) (node (node (lf 84628054144109948558278664) (lf 1117024659922944112) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 129755929673868) (lf 1004413776973873164) (lf 129755929673868) (lf 129755929673868)) (node (lf 8255266891) (lf 7748515297854340235284) (lf 8255266891) (lf 8255266891)) (lf 3457327)) (node (node (lf 4362346513) (lf 8855256896282189807644) (lf 4362346513) (lf 4362346513)) (node (lf 134704470319253) (lf 1004410480183771174) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315699) (lf 11945869362) (lf 16846315699) (lf 16846315699)) (lf 3408225)))) (node (node (node (node (lf 155655) (lf 3178869) (lf 155655) (lf 155655)) (node (lf 88859811084653856798556166) (lf 9150539909450900865052) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 103367511432038939215052822) (lf 1062972119015325738) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980582645) (lf 118760544075846) (lf 16980582645) (lf 16980582645))) (node (node (lf 92368171745412) (lf 10940022812) (lf 92368171745412) (lf 92368171745412)) (node (lf 30239992635415) (lf 9150593972437638709312) (lf 30239992635415) (lf 30239992635415)) (node (lf 12839492374438441861148) (lf 108858027245638) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 68727329366077)) (node (node (lf 10134659219) (lf 14227767363) (lf 10134659219) (lf 10134659219)) (node (lf 1459221260487139394) (lf 122608834625599) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1099008067021611204) (lf 7748515291257270468616) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3227907)) (node (node (lf 51129237069837) (lf 8265105194513416765456) (lf 51129237069837) (lf 51129237069837)) (node (lf 50033618214931) (lf 1004410478975811604) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980517101) (lf 13288128548) (lf 16980517101) (lf 16980517101)) (lf 3522881))) (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 15637749927) (lf 105564391079976) (lf 15637749927) (lf 15637749927)) (node (lf 48934106603545) (lf 778332) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577781975) (lf 134156257230956) (lf 16577781975) (lf 16577781975))) (node (node (lf 7453250302387237781643) (lf 864783498371137576) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1531963) (lf 131955757547606) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695256) (lf 115455097012306) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 1056879)) (node (node (lf 10182981046451145187332) (lf 963883583041880142) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 118211393151111) (lf 74773166522376) (lf 118211393151111) (lf 118211393151111)) (node (lf 9076870068535266164902) (lf 107761535320076) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326229)) (node (node (lf 87971467526284) (lf 12885426200) (lf 87971467526284) (lf 87971467526284)) (node (lf 8929206032956583854226) (lf 122606686879780) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16040714415) (lf 972892974139195428) (lf 16040714415) (lf 16040714415)) (lf 3244363))) (node (node (node (lf 13221568645) (lf 981891930814890000) (lf 13221568645) (lf 13221568645)) (node (lf 4093992973) (lf 138550143057966) (lf 4093992973) (lf 4093992973)) (node (lf 136354006221012) (lf 97862910967858) (lf 136354006221012) (lf 136354006221012)) (node (lf 16712130793) (lf 972885277826285636) (lf 16712130793) (lf 16712130793))) (node (node (lf 5301739535) (lf 878304194132918326) (lf 5301739535) (lf 5301739535)) (node (lf 68723839311931) (lf 8265105228598277226574) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892581) (lf 1099008066416705644) (lf 1892581) (lf 1892581)) (lf 2023663)) (node (node (lf 5838921751) (lf 1117010366271782998) (lf 5838921751) (lf 5838921751)) (node (lf 15772377291) (lf 76972189581324) (lf 15772377291) (lf 15772377291)) (node (lf 136904835899561) (lf 118757188632596) (lf 136904835899561) (lf 136904835899561)) (lf 3195173)) (node (node (lf 1237135) (lf 1117012562409111576) (lf 1237135) (lf 1237135)) (node (lf 64327403610181) (lf 118753631862820) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153054011731837160) (lf 107763548586026) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3539287))) (node (node (node (lf 11208417415) (lf 117658683621400) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260750) (lf 8043735281518988918842) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 999919527894007962) (lf 1004411581708681284) (lf 999919527894007962) (lf 999919527894007962)) (lf 8389615707)) (node (node (lf 1224988445433233416) (lf 963877535123947578) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1581121) (lf 8855446079352376918102) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 6567788562548890320904) (lf 7315726437) (lf 7315726437)) (lf 8657969217)) (node (node (lf 1946378259) (lf 864770297587499024) (lf 1946378259) (lf 1946378259)) (node (lf 61028197523471) (lf 1004421473555382284) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846266603) (lf 7969939277134040809492) (lf 16846266603) (lf 16846266603)) (lf 3359031)) (node (node (lf 12953329821) (lf 7822284264148849655836) (lf 12953329821) (lf 12953329821)) (node (lf 134704470204565) (lf 1004418176765280294) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867123) (lf 129754318340146) (lf 68727597867123) (lf 68727597867123)) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 9298140883638609985564) (lf 127005875364007) (lf 127005875364007)) (node (lf 135804250415303) (lf 1826876) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549861) (lf 14093615186) (lf 16980549861) (lf 16980549861))) (node (node (lf 5033271307) (lf 963859940924637212) (lf 5033271307) (lf 5033271307)) (node (lf 12282388647) (lf 123159127523406) (lf 12282388647) (lf 12282388647)) (node (lf 794719) (lf 1062972120894373958) (lf 794719) (lf 794719)) (lf 114852675792889672658419772)) (node (node (lf 14161207443) (lf 14631329882) (lf 14161207443) (lf 14161207443)) (node (lf 11953940565910645915652) (lf 630578720997998600) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274567) (lf 8560235080896750436360) (lf 7047274567) (lf 7047274567)) (lf 3326211)) (node (node (lf 51129237020685) (lf 10469212184) (lf 51129237020685) (lf 51129237020685)) (node (lf 102158438020455122562727954) (lf 1004413777510744084) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7584211023) (lf 753700) (lf 7584211023) (lf 7584211023)) (lf 3227973))) (node (node (node (lf 872488965) (lf 3539327) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 117659019165736) (lf 1400875) (lf 1400875)) (node (lf 66526963769429) (lf 15839256684) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440393833) (lf 972885277557686332) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1946296333) (lf 1008913530189774888) (lf 1946296333) (lf 1946296333)) (node (lf 67623924883483) (lf 131956025983066) (lf 67623924883483) (lf 67623924883483)) (node (lf 12987084341976450662432) (lf 1062972121699680338) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 1007711)) (node (node (lf 10537312389) (lf 963886879429279828) (lf 10537312389) (lf 10537312389)) (node (lf 1035941177349128326) (lf 1004410478170505224) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642341) (lf 127552744914956) (lf 66528037642341) (lf 66528037642341)) (lf 3522841)) (node (node (lf 221199) (lf 14362001432) (lf 221199) (lf 221199)) (node (lf 48933972369477) (lf 1826852) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577380161132323242088) (lf 134148203970596) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3359055))) (node (node (node (lf 882786900221427845) (lf 1116982327450206224) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 7315365925) (lf 117659958689846) (lf 7315365925) (lf 7315365925)) (node (lf 51133398278219) (lf 122608700391484) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249018101) (lf 9003056050843736145988) (lf 17249018101) (lf 17249018101))) (node (node (lf 9731956875) (lf 927848737836482614) (lf 9731956875) (lf 9731956875)) (node (lf 4362575901) (lf 9150593980134220103758) (lf 4362575901) (lf 4362575901)) (node (lf 1876131) (lf 76974940848136) (lf 1876131) (lf 1876131)) (lf 1958079)) (node (node (lf 14429642887) (lf 1080983770423492698) (lf 14429642887) (lf 14429642887)) (node (lf 1663173) (lf 1004396184787566604) (lf 1663173) (lf 1663173)) (node (lf 1080992019110461608) (lf 134150351650836) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3326245)) (node (node (lf 8191210140627507527822) (lf 1135039055815114776) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51132995510293) (lf 127550328922148) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255332435) (lf 127554758180906) (lf 8255332435) (lf 8255332435)) (lf 3391835))) (node (node (node (lf 1122313) (lf 123158389325848) (lf 1122313) (lf 1122313)) (node (lf 11289920813158002606098) (lf 8265123232001670463546) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332555817045) (lf 1004418178778546244) (lf 53332555817045) (lf 53332555817045)) (lf 16980599019)) (node (node (lf 9731956877) (lf 1080966176089964602) (lf 9731956877) (lf 9731956877)) (node (lf 11806492703664705601568) (lf 8855446081551400173658) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852630117) (lf 97865662087176) (lf 7852630117) (lf 7852630117)) (lf 17249050849)) (node (node (lf 85232590957988797898440714) (lf 92368640737296) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16040714439) (lf 1062926485121916940) (lf 16040714439) (lf 16040714439)) (node (lf 16846250187) (lf 11140382756) (lf 16846250187) (lf 16846250187)) (lf 3506487)) (node (node (lf 15101075617) (lf 116558702215196) (lf 15101075617) (lf 15101075617)) (node (lf 9002984002601856041108) (lf 122606687322150) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13724936103172250681428) (lf 14496235580) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3260771)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 8486322021408760414342) (lf 9150666010240467468316) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9076798002144061571270) (lf 13288333382) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 127557845188696) (lf 2023543) (lf 2023543))) (node (node (lf 9597722763) (lf 1008913529384468508) (lf 9597722763) (lf 9597722763)) (node (lf 1499305) (lf 117661971955796) (lf 1499305) (lf 1499305)) (node (lf 1843423) (lf 972888576562495562) (lf 1843423) (lf 1843423)) (lf 139105067245805)) (node (node (lf 7748434236364146507923) (lf 16107044931) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1630279) (lf 122604673597448) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 81373255860236) (lf 16577798375) (lf 16577798375)) (lf 3326221)) (node (node (lf 85837127663781805736280076) (lf 1080949679992307736) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118211795902611) (lf 1004421474092253204) (lf 118211795902611) (lf 118211795902611)) (node (lf 16175194347) (lf 127550328635428) (lf 16175194347) (lf 16175194347)) (lf 3162439))) (node (node (node (lf 1409392645) (lf 878287698908119056) (lf 1409392645) (lf 1409392645)) (node (lf 837765199679471754) (lf 136350717116456) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12691792317210438565912) (lf 16376389748) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 13872528070710259515496) (lf 115454895603772) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537246859) (lf 11678277678) (lf 10537246859) (lf 10537246859)) (node (lf 138001260109995) (lf 136354475212896) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 1044953867785855064) (lf 843877) (lf 843877)) (lf 2105591)) (node (node (lf 954848892909928580) (lf 1080980469741125716) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 50033081278475) (lf 1004421473286946824) (lf 50033081278475) (lf 50033081278475)) (node (lf 13282196222757368004648) (lf 8707836057283482812428) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3522845)) (node (node (lf 1319067) (lf 16643981336) (lf 1319067) (lf 1319067)) (node (lf 64327672045651) (lf 107758515421220) (lf 64327672045651) (lf 64327672045651)) (node (lf 1657395039200723048) (lf 11140562982) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3227987))) (node (node (node (lf 4764917767) (lf 102265520603160) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567594852390) (lf 8855446061760190873654) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 67626072694811) (lf 122609640030268) (lf 67626072694811) (lf 67626072694811)) (node (lf 141303956185305) (lf 9002956974950468698186) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 13892706443) (lf 1008913531129298998) (lf 13892706443) (lf 13892706443)) (node (lf 532543) (lf 9298122900026426048596) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 7231790284410349322248) (lf 1892515) (lf 1892515)) (lf 8658067577)) (node (node (lf 48929945346057) (lf 1080987068958376032) (lf 48929945346057) (lf 48929945346057)) (node (lf 1941701) (lf 105012756185100) (lf 1941701) (lf 1941701)) (node (lf 1925227) (lf 945837291111677972) (lf 1925227) (lf 1925227)) (lf 3391789)) (node (node (lf 6509830173) (lf 8264898035527627112476) (lf 6509830173) (lf 6509830173)) (node (lf 134704738771155) (lf 12819152934) (lf 134704738771155) (lf 134704738771155)) (node (lf 16443662547) (lf 9002956957358282653738) (lf 16443662547) (lf 16443662547)) (lf 3277149))) (node (node (node (lf 9739988966106397196292) (lf 138551552344088) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16308986035) (lf 116561118134336) (lf 16308986035) (lf 16308986035)) (node (lf 51133398294557) (lf 122608700588100) (lf 51133398294557) (lf 51133398294557)) (lf 16846315707)) (node (node (lf 10805715081) (lf 13087801408) (lf 10805715081) (lf 10805715081)) (node (lf 581699) (lf 9298276025712291807322) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 115457848393736) (lf 7852564517) (lf 7852564517)) (lf 17249018049)) (node (node (lf 14698127515) (lf 119856431841296) (lf 14698127515) (lf 14698127515)) (node (lf 1695889) (lf 1004393986301149204) (lf 1695889) (lf 1695889)) (node (lf 1941613) (lf 1098969576328445988) (lf 1941613) (lf 1941613)) (lf 3506491)) (node (node (lf 417827) (lf 131951865233436) (lf 417827) (lf 417827)) (node (lf 48934106587207) (lf 1062972118746890278) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028083) (lf 16375513148) (lf 139104933028083) (lf 139104933028083)) (lf 3211625))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 8043735265026314502172) (lf 1368103) (lf 1368103)) (node (lf 103367511432038939215151174) (lf 105014769451050) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662549) (lf 127556503011396) (lf 16443662549) (lf 16443662549))) (node (node (lf 756683911430455428) (lf 837759151358033948) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 2007189) (lf 138551351017536) (lf 2007189) (lf 2007189)) (node (lf 68725718556701) (lf 1004413780866187334) (lf 68725718556701) (lf 68725718556701)) (lf 2072701)) (node (node (lf 3422773267) (lf 13826023502) (lf 3422773267) (lf 3422773267)) (node (lf 1663171) (lf 122605479125012) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 134149546344456) (lf 16443613413) (lf 16443613413)) (lf 3187075)) (node (node (lf 14698373275) (lf 8265069165716397735952) (lf 14698373275) (lf 14698373275)) (node (lf 131956429406352) (lf 81368088805396) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175177963) (lf 11945787428) (lf 16175177963) (lf 16175177963)) (lf 3440961))) (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 7822257249148155150376) (lf 57727112241161) (lf 57727112241161)) (node (lf 1777753) (lf 14496292952) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 16375513180) (lf 16712130791) (lf 16712130791))) (node (node (lf 11476885643) (lf 819747502097350696) (lf 11476885643) (lf 11476885643)) (node (lf 2039977) (lf 138552693194836) (lf 2039977) (lf 2039977)) (node (lf 70925010313305) (lf 1062972121162809418) (lf 70925010313305) (lf 70925010313305)) (lf 140754468946156)) (node (node (lf 10182981046451145187346) (lf 16912449603) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12027736550504384708614) (lf 12818907144) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 765688906493804556) (lf 16577781959) (lf 16577781959)) (lf 3178773)) (node (node (lf 87971467575444) (lf 1008898681950502936) (lf 87971467575444) (lf 87971467575444)) (node (lf 8929206034056162730178) (lf 1062972117538930708) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16040943791) (lf 1062957271447273508) (lf 16040943791) (lf 16040943791)) (lf 3342663))) (node (node (node (lf 4630814725) (lf 13087408144) (lf 4630814725) (lf 4630814725)) (node (lf 4093992997) (lf 8265123222106065813544) (lf 4093992997) (lf 4093992997)) (node (lf 1117015867454570708) (lf 1004413779524010034) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136905775554777) (lf 7969939303522319876164) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 702640716170477700) (lf 981891932828155950) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9224227823600260169882) (lf 8043735292514105196622) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 134148203970623) (lf 942187) (lf 942187)) (lf 2056431)) (node (node (lf 5838675991) (lf 981902379597906006) (lf 5838675991) (lf 5838675991)) (node (lf 99740291233317385788735498) (lf 1062924286098661384) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835915945) (lf 107762072190996) (lf 136904835915945) (lf 136904835915945)) (lf 3490079)) (node (node (lf 1269903) (lf 1008923970718318616) (lf 1269903) (lf 1269903)) (node (lf 51133264076869) (lf 122609103093796) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175177961) (lf 1044926379994873894) (lf 16175177961) (lf 16175177961)) (lf 3408215))) (node (node (node (lf 13355786375) (lf 1597464) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971407) (lf 123157785346106) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003407855771) (lf 129757338239036) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056315) (lf 1062968266563747928) (lf 2056315) (lf 2056315))) (node (node (lf 1187857) (lf 12483584058) (lf 1187857) (lf 1187857)) (node (lf 1564859) (lf 9298167936022699835476) (lf 1564859) (lf 1564859)) (node (lf 1990819) (lf 1044909887320260616) (lf 1990819) (lf 1990819)) (lf 8658034785)) (node (node (lf 10330573015638421454868) (lf 1117024662070427760) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1695823) (lf 945832893937762316) (lf 1695823) (lf 1695823)) (node (lf 8255266859) (lf 7969876226739257507860) (lf 8255266859) (lf 8255266859)) (lf 3162419)) (node (node (lf 6509830161) (lf 102265050841116) (lf 6509830161) (lf 6509830161)) (node (lf 134704738771141) (lf 1004411579695415334) (lf 134704738771141) (lf 134704738771141)) (node (lf 16309182643) (lf 107764085456946) (lf 16309182643) (lf 16309182643)) (lf 3440993)))) (node (node (node (node (lf 155659) (lf 3277173) (lf 155659) (lf 155659)) (node (lf 88859811120682653817520134) (lf 9298113862040845713436) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119311441748167) (lf 1099000916034355242) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641205973) (lf 129755660517446) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 92368641532038) (lf 13087506460) (lf 92368641532038) (lf 92368641532038)) (node (lf 65424633258023) (lf 116562057658446) (lf 65424633258023) (lf 65424633258023)) (node (lf 12839492372788973043740) (lf 122608834805830) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 68727329235005)) (node (node (lf 10403094675) (lf 14228676692) (lf 10403094675) (lf 10403094675)) (node (lf 1459212463387459588) (lf 122609640030271) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1892455) (lf 8560172030501967134728) (lf 1892455) (lf 1892455)) (lf 3285391)) (node (node (lf 51129505521685) (lf 9298140877041540218896) (lf 51129505521685) (lf 51129505521685)) (node (lf 102158438020456222141603906) (lf 891794096455729172) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980484325) (lf 13556596772) (lf 16980484325) (lf 16980484325)) (lf 3547567))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 128104447402121) (lf 7822284270745919422504) (lf 128104447402121) (lf 128104447402121)) (node (lf 66526963769431) (lf 1826908) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577650871) (lf 972875381952970802) (lf 16577650871) (lf 16577650871))) (node (node (lf 1155085) (lf 11275624488) (lf 1155085) (lf 1155085)) (node (lf 33539064487979) (lf 136353804124246) (lf 33539064487979) (lf 33539064487979)) (node (lf 12986944728738600517664) (lf 122609640112210) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 1056831)) (node (node (lf 10537312403) (lf 981897981551394894) (lf 10537312403) (lf 10537312403)) (node (lf 127008023044231) (lf 122604673794056) (lf 127008023044231) (lf 127008023044231)) (node (lf 1908841) (lf 115458116829196) (lf 1908841) (lf 1908841)) (lf 3375385)) (node (node (lf 270359) (lf 1008911876090232856) (lf 270359) (lf 270359)) (node (lf 8929206034056095482002) (lf 122606955348004) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8855513644349823500462) (lf 118753430536228) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3260747))) (node (node (node (lf 10000375941) (lf 1008895936393117712) (lf 10000375941) (lf 10000375941)) (node (lf 7315365931) (lf 8265105211006091182126) (lf 7315365931) (lf 7315365931)) (node (lf 136354476007638) (lf 122607492628530) (lf 136354476007638) (lf 136354476007638)) (node (lf 16712130777) (lf 9002983993249698086980) (lf 16712130777) (lf 16712130777))) (node (node (lf 5301723147) (lf 864791194952532022) (lf 5301723147) (lf 5301723147)) (node (lf 4094124061) (lf 9150548944137946316878) (lf 4094124061) (lf 4094124061)) (node (lf 1925349) (lf 5460866824533992112136) (lf 1925349) (lf 1925349)) (lf 2023647)) (node (node (lf 12282159251) (lf 1117010368419266646) (lf 12282159251) (lf 12282159251)) (node (lf 14698504331) (lf 122604942032908) (lf 14698504331) (lf 14698504331)) (node (lf 136905372803241) (lf 9932865556) (lf 136905372803241) (lf 136905372803241)) (lf 3227941)) (node (node (lf 1564823) (lf 1080987063388209176) (lf 1564823) (lf 1564823)) (node (lf 48933972254741) (lf 122610042732580) (lf 48933972254741) (lf 48933972254741)) (node (lf 1990771) (lf 108863060230186) (lf 1990771) (lf 1990771)) (lf 3211609))) (node (node (node (lf 13355901063) (lf 117660831105048) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664227982) (lf 8265096210403906191418) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1126021967331868826) (lf 909834883244310596) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 8389615675)) (node (node (lf 1224996691971784716) (lf 981891933633462330) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1441187619047702560) (lf 9150593984532266614870) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7852597349) (lf 747672308961034248) (lf 7852597349) (lf 7852597349)) (lf 8657838145)) (node (node (lf 3959660571) (lf 1008885487810838544) (lf 3959660571) (lf 3959660571)) (node (lf 12322920488879339945998) (lf 76972190040076) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 15906726091) (lf 945837291782946836) (lf 15906726091) (lf 15906726091)) (lf 3408183)) (node (node (lf 15100813469) (lf 8265006121918684200988) (lf 15100813469) (lf 15100813469)) (node (lf 1098997070630109380) (lf 972868785353195558) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 68727597867093) (lf 13153894460) (lf 68727597867093) (lf 68727597867093)) (lf 3539297)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 6715398561535624495238) (lf 8855446047466539712540) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 119311441649815) (lf 13154902084) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549845) (lf 129756465823826) (lf 16980549845) (lf 16980549845))) (node (node (lf 2885902347) (lf 963877533110681628) (lf 2885902347) (lf 2885902347)) (node (lf 12282290327) (lf 131955220676686) (lf 12282290327) (lf 12282290327)) (node (lf 778331) (lf 1099000917913403462) (lf 778331) (lf 778331)) (lf 114852675792889672658288700)) (node (node (lf 12013756563) (lf 15033720928) (lf 12013756563) (lf 12013756563)) (node (lf 15369674949) (lf 666607518017028104) (lf 15369674949) (lf 15369674949)) (node (lf 7047274535) (lf 9002956938666584981512) (lf 7047274535) (lf 7047274535)) (lf 3350935)) (node (node (lf 51131384569877) (lf 954848888546885656) (lf 51131384569877) (lf 51131384569877)) (node (lf 102158438020456222074355730) (lf 945837291984273428) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7584210991) (lf 15570108452) (lf 7584210991) (lf 7584210991)) (lf 3260741))) (node (node (node (lf 1409359877) (lf 89619861536784) (lf 1409359877) (lf 1409359877)) (node (lf 3959808043) (lf 119858042454056) (lf 3959808043) (lf 3959808043)) (node (lf 53332287332377) (lf 15838576735) (lf 53332287332377) (lf 53332287332377)) (node (lf 66528440295513) (lf 107758314094652) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 9887580933094851559428) (lf 1080956280485314600) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 94905178124558541550665754) (lf 136354072559706) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248821465) (lf 1099000918718709842) (lf 17248821465) (lf 17248821465)) (lf 974959)) (node (node (lf 117108525670533) (lf 963886881576763476) (lf 117108525670533) (lf 117108525670533)) (node (lf 1035945575395639430) (lf 1004411577682149384) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642281) (lf 129751768203276) (lf 66528037642281) (lf 66528037642281)) (lf 3244315)) (node (node (lf 778267) (lf 14630469656) (lf 778267) (lf 778267)) (node (lf 64327403610195) (lf 122607492284452) (lf 64327403610195) (lf 64327403610195)) (node (lf 13577380161132323242088) (lf 1099005860212703268) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3490127))) (node (node (node (lf 1105927) (lf 89620666875928) (lf 1105927) (lf 1105927)) (node (lf 7315169293) (lf 123157516910646) (lf 7315169293) (lf 7315169293)) (node (lf 67626206978123) (lf 122608834625596) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905641238745) (lf 9003074065242245660740) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 9731956871) (lf 954870335600754742) (lf 9731956871) (lf 9731956871)) (node (lf 8389140541) (lf 8043744303011894837332) (lf 8389140541) (lf 8389140541)) (node (lf 1925351) (lf 630578718649188360) (lf 1925351) (lf 1925351)) (lf 1827007)) (node (node (lf 14429905047) (lf 1117012567442522202) (lf 14429905047) (lf 14429905047)) (node (lf 1941707) (lf 12818939916) (lf 1941707) (lf 1941707)) (node (lf 1117020816129425576) (lf 882786895388966932) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3162407)) (node (node (lf 2214830105) (lf 1135043453861691416) (lf 2214830105) (lf 2214830105)) (node (lf 64327672045589) (lf 129749620613156) (lf 64327672045589) (lf 64327672045589)) (node (lf 7718199347) (lf 129753781469226) (lf 7718199347) (lf 7718199347)) (lf 3490139))) (node (node (node (lf 13745036271623) (lf 131952334995480) (lf 13745036271623) (lf 13745036271623)) (node (lf 11289920815357025861650) (lf 8855446063959214129210) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725987057755) (lf 972885278027612228) (lf 68725987057755) (lf 68725987057755)) (lf 16980599003)) (node (node (lf 9731956873) (lf 1080971125435793466) (lf 9731956873) (lf 9731956873)) (node (lf 1441222253865320480) (lf 9150593986731289870426) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7315693637) (lf 9127297032) (lf 7315693637) (lf 7315693637)) (lf 17249050817)) (node (node (lf 10537361555) (lf 105562780467216) (lf 10537361555) (lf 10537361555)) (node (lf 8781650092016033906830) (lf 1062972117002059788) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250155) (lf 91263491948580) (lf 16846250155) (lf 16846250155)) (lf 3359035)) (node (node (lf 1008911880453062800) (lf 117658213859356) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1098995421161226388) (lf 1044926379995160614) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13724918087124272316500) (lf 753724) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3309923)))) (node (node (node (node (lf 1138823) (lf 3539321) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 95668786282536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8191327264458147414166) (lf 14966898758) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147479) (lf 129756868477016) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403029131) (lf 1080953531236483100) (lf 10403029131) (lf 10403029131)) (node (lf 2039991) (lf 119860995244116) (lf 2039991) (lf 2039991)) (node (lf 1827035) (lf 1004421477716131914) (lf 1827035) (lf 1827035)) (lf 141304224719085)) (node (node (lf 1220629) (lf 16107724912) (lf 1220629) (lf 1220629)) (node (lf 47834057990151) (lf 747672311309844488) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257863) (lf 9395535884) (lf 15638257863) (lf 15638257863)) (lf 3375377)) (node (node (lf 86322065875085) (lf 1116978477548142616) (lf 86322065875085) (lf 86322065875085)) (node (lf 133605361361107) (lf 81370236551188) (lf 133605361361107) (lf 133605361361107)) (node (lf 16175194343) (lf 129749620326436) (lf 16175194343) (lf 16175194343)) (lf 3211591))) (node (node (node (lf 2483134469) (lf 819744752043212816) (lf 2483134469) (lf 2483134469)) (node (lf 1053944579064422562) (lf 138549740404776) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 123709622509781) (lf 122607492366386) (lf 123709622509781) (lf 123709622509781)) (node (lf 13872528070710259515480) (lf 1098997064119550012) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 86321394720901) (lf 13087653934) (lf 86321394720901) (lf 86321394720901)) (node (lf 855786745484361882) (lf 138553498501216) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 876645) (lf 1062972122102333528) (lf 876645) (lf 876645)) (lf 2105583)) (node (node (lf 1237015) (lf 1080980471888609364) (lf 1237015) (lf 1237015)) (node (lf 12175328519692063694914) (lf 74773166784520) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13282196226605860044840) (lf 9932406804) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3359007)) (node (node (lf 1319063) (lf 16912449560) (lf 1319063) (lf 1319063)) (node (lf 51132995624981) (lf 122608700391460) (lf 51132995624981) (lf 51132995624981)) (node (lf 1657395039200706664) (lf 118758396592166) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3277139))) (node (node (node (lf 4765048839) (lf 107214866432024) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 105565599039546) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104575551798932480008470554) (lf 122610042732604) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 17249018089) (lf 1098989367538188362) (lf 17249018089) (lf 17249018089))) (node (node (lf 11745222791) (lf 1080963977066709046) (lf 11745222791) (lf 11745222791)) (node (lf 516155) (lf 8265123246295321624660) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 7748299118475156291592) (lf 1990891) (lf 1990891)) (lf 8658067569)) (node (node (lf 18143619751945) (lf 1117015863829921888) (lf 18143619751945) (lf 18143619751945)) (node (lf 1613965) (lf 882782499154460684) (lf 1613965) (lf 1613965)) (node (lf 7315742795) (lf 972858889278554132) (lf 7315742795) (lf 7315742795)) (lf 3359023)) (node (node (lf 2214797329) (lf 9150341751067296202780) (lf 2214797329) (lf 2214797329)) (node (lf 119311307530389) (lf 14966636582) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880275) (lf 972870984175124522) (lf 16577880275) (lf 16577880275)) (lf 3342685))) (node (node (node (lf 9740061023700435124228) (lf 756694358065217564) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8929061901273685835922) (lf 119859653066816) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605853) (lf 1044942872669577284) (lf 68725718605853) (lf 68725718605853)) (lf 16846250203)) (node (node (lf 720655664502898824) (lf 1008911880586788928) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 614467) (lf 9150666047623862812768) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 118756383326216) (lf 6778560549) (lf 6778560549)) (lf 17248952513)) (node (node (lf 12550627475) (lf 123154966773776) (lf 12550627475) (lf 12550627475)) (node (lf 16174932113) (lf 9932890132) (lf 16174932113) (lf 16174932113)) (node (lf 7584194661) (lf 11408850980) (lf 7584194661) (lf 7584194661)) (lf 3522875)) (node (node (lf 1368227) (lf 136349911810076) (lf 1368227) (lf 1368227)) (node (lf 65426915254343) (lf 1099000915765919782) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641320661) (lf 108864805060676) (lf 136905641320661) (lf 136905641320661)) (lf 3244397))))) (node (node (node (node (node (lf 155653) (lf 3506545) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 8265096193911231774748) (lf 30239724216359) (lf 30239724216359)) (node (lf 103366625961301253300994070) (lf 1004410480452206634) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104933028069) (lf 129755526299716) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 79174032212100) (lf 878304192388087836) (lf 79174032212100) (lf 79174032212100)) (node (lf 16376021140) (lf 8855392024062220468288) (lf 16376021140) (lf 16376021140)) (node (lf 12839492374438441861204) (lf 1004418178912763974) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70926889492573)) (node (node (lf 5570256915) (lf 14227767331) (lf 5570256915) (lf 5570256915)) (node (lf 1728707) (lf 122606687084582) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 8560090965708674318344) (lf 15906676933) (lf 15906676933)) (lf 3195139)) (node (node (lf 8043618171440365453450) (lf 8043735258429244735504) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728595) (lf 81370236289044) (lf 1728595) (lf 1728595)) (node (lf 16980484331) (lf 491556) (lf 16980484331) (lf 16980484331)) (lf 3473729))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 57727112224777) (lf 8264979106917989695528) (lf 57727112224777) (lf 57727112224777)) (node (lf 53332287348821) (lf 14967046232) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130775) (lf 129757942218856) (lf 16712130775) (lf 16712130775))) (node (node (lf 13624369291) (lf 837761900606865448) (lf 13624369291) (lf 13624369291)) (node (lf 16711688361) (lf 119861129461846) (lf 16711688361) (lf 16711688361)) (node (lf 53332555800609) (lf 1099000918181838922) (lf 53332555800609) (lf 53332555800609)) (lf 139105000128748)) (node (node (lf 10182981044251920580612) (lf 16913031292) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 98531217821735768159698950) (lf 9127583752) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 8707628891700623392780) (lf 16577781927) (lf 16577781927)) (lf 3277077)) (node (node (lf 87971467575436) (lf 1116985074618007576) (lf 87971467575436) (lf 87971467575436)) (node (lf 8043744303020015894674) (lf 1099000914557960212) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040911055) (lf 1098986069003108388) (lf 16040911055) (lf 16040911055)) (lf 3162443))) (node (node (node (lf 9463472261) (lf 927848735286345744) (lf 9463472261) (lf 9463472261)) (node (lf 2885984269) (lf 9150593959243499175976) (lf 2885984269) (lf 2885984269)) (node (lf 123159866687700) (lf 1004418177570586674) (lf 123159866687700) (lf 123159866687700)) (node (lf 16712130805) (lf 945863680062013508) (lf 16712130805) (lf 16712130805))) (node (node (lf 1171471) (lf 1008913530592428078) (lf 1171471) (lf 1171471)) (node (lf 4362575931) (lf 8265096221399022469198) (lf 4362575931) (lf 4362575931)) (node (lf 876579) (lf 134155384815708) (lf 876579) (lf 876579)) (lf 2056415)) (node (node (lf 3691175955) (lf 1008923975214694486) (lf 3691175955) (lf 3691175955)) (node (lf 14698537163) (lf 1099000913752653832) (lf 14698537163) (lf 14698537163)) (node (lf 136905372803301) (lf 111060607123476) (lf 136905372803301) (lf 136905372803301)) (lf 3522847)) (node (node (lf 1564827) (lf 1117010363385823256) (lf 1564827) (lf 1564827)) (node (lf 64327672078421) (lf 115455096930340) (lf 64327672078421) (lf 64327672078421)) (node (lf 17248952557) (lf 1098969576328888358) (lf 17248952557) (lf 17248952557)) (lf 3424599))) (node (node (node (lf 11208351879) (lf 113262784528408) (lf 11208351879) (lf 11208351879)) (node (lf 855780147877691534) (lf 131953878499386) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 138003407790235) (lf 134155384815676) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615731) (lf 1098997064119582808) (lf 8389615731) (lf 8389615731))) (node (node (lf 9346855575561) (lf 13087752250) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564855) (lf 9150566962934502342742) (lf 1564855) (lf 1564855)) (node (lf 1597603) (lf 6272640657369000624136) (lf 1597603) (lf 1597603)) (lf 8658034753)) (node (node (lf 10330573015638421454856) (lf 1135043458626453624) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 61028197556295) (lf 1004418175020449804) (lf 61028197556295) (lf 61028197556295)) (node (lf 7181262891) (lf 882786896999645204) (lf 7181262891) (lf 7181262891)) (lf 3309875)) (node (node (lf 6510092321) (lf 7822257242551085383708) (lf 6510092321) (lf 6510092321)) (node (lf 119311307415701) (lf 909818390569893926) (lf 119311307415701) (lf 119311307415701)) (node (lf 9224480056519836713138) (lf 118759201898546) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3473761)))) (node (node (node (node (lf 286739) (lf 3309941) (lf 286739) (lf 286739)) (node (lf 96218610196615) (lf 8265123215508996046876) (lf 96218610196615) (lf 96218610196615)) (node (lf 135804250415315) (lf 14966734898) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712114405) (lf 118760812511306) (lf 16712114405) (lf 16712114405))) (node (node (lf 92368641532036) (lf 927848736091652124) (lf 92368641532036) (lf 92368641532036)) (node (lf 11437512784544503578646) (lf 117661569302606) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12839492374438441811996) (lf 1044943972181205062) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 68726792364093)) (node (node (lf 14161191059) (lf 14362894422) (lf 14161191059) (lf 14161191059)) (node (lf 1459221259480481796) (lf 122610042732607) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449944167) (lf 9002893888271801679880) (lf 7449944167) (lf 7449944167)) (lf 3293443)) (node (node (lf 51129505521677) (lf 837755296490422296) (lf 51129505521677) (lf 51129505521677)) (node (lf 102157552558725185994768402) (lf 1004411578487455764) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135039063399416036) (lf 14093533220) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3178821))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749897) (lf 113260972589096) (lf 15637749897) (lf 15637749897)) (node (lf 53332287348761) (lf 15570821224) (lf 53332287348761) (lf 53332287348761)) (node (lf 9150697582724241866934) (lf 972875382221635634) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15944059559947) (lf 13087604776) (lf 15944059559947) (lf 15944059559947)) (node (lf 32439015923739) (lf 138552827412566) (lf 32439015923739) (lf 32439015923739)) (node (lf 106390194929471084095537184) (lf 1044950569250971730) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 1007735)) (node (node (lf 117108525670547) (lf 1008919579315667022) (lf 117108525670547) (lf 117108525670547)) (node (lf 1035945575865442498) (lf 882810539452432392) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66528037642343) (lf 118756651761676) (lf 66528037642343) (lf 66528037642343)) (lf 3424537)) (node (node (lf 270351) (lf 13825064984) (lf 270351) (lf 270351)) (node (lf 1744981) (lf 1564708) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 1098997064119549988) (lf 1974385) (lf 1974385)) (lf 3293515))) (node (node (node (lf 13221601413) (lf 1008913528579162128) (lf 13221601413) (lf 13221601413)) (node (lf 7315218445) (lf 9150593962542034059310) (lf 7315218445) (lf 7315218445)) (node (lf 136354476007636) (lf 1099000916571226162) (lf 136354476007636) (lf 136354476007636)) (node (lf 141303956283625) (lf 1044942872669552708) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5301723143) (lf 12215148598) (lf 5301723143) (lf 5301723143)) (node (lf 8389107771) (lf 8265123242996786741326) (lf 8389107771) (lf 8389107771)) (node (lf 1990885) (lf 630578717038575624) (lf 1990885) (lf 1990885)) (lf 2023615)) (node (node (lf 14429642899) (lf 1135024766928781398) (lf 14429642899) (lf 14429642899)) (node (lf 129207314800843) (lf 1004393985764278284) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621465828) (lf 127553281785876) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3260709)) (node (node (lf 1826967) (lf 1117015860944044056) (lf 1826967) (lf 1826967)) (node (lf 64327403610133) (lf 6376095780) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679251) (lf 118758665027626) (lf 7852679251) (lf 7852679251)) (lf 3342681))) (node (node (node (lf 13356032135) (lf 119859854393368) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 9298113878533520130106) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1126021967331803290) (lf 1004413780731969604) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 8255135803)) (node (node (lf 1224996691971784712) (lf 1008908582051905594) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1441222253865320508) (lf 9298167937122211463254) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 7047258181) (lf 93467615510536) (lf 7047258181) (lf 7047258181)) (lf 17249050873)) (node (node (lf 6107144219) (lf 7084252365015470014480) (lf 6107144219) (lf 6107144219)) (node (lf 12322920488879339913230) (lf 122604942491660) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 15906726059) (lf 972858889547218964) (lf 15906726059) (lf 15906726059)) (lf 3424567)) (node (node (lf 12953329809) (lf 8855301932278463594524) (lf 12953329809) (lf 12953329809)) (node (lf 972894631594852500) (lf 1004421475300212774) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 66528306045013) (lf 13556596796) (lf 66528306045013) (lf 66528306045013)) (lf 3162467)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 8486322024707362447522) (lf 9150593952646429409308) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 135804116164807) (lf 13154115652) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443547861) (lf 134154512400466) (lf 16443547861) (lf 16443547861))) (node (node (lf 5033385995) (lf 981891931620196380) (lf 5033385995) (lf 5033385995)) (node (lf 9076653868811560468630) (lf 136353267253326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 945866978798223434) (lf 778327) (lf 778327)) (lf 114852675792889672121417788)) (node (node (lf 14161240211) (lf 15033983072) (lf 14161240211) (lf 14161240211)) (node (lf 14295801989) (lf 1004384089891045384) (lf 14295801989) (lf 14295801989)) (node (lf 6912794663) (lf 1044909887320719368) (lf 6912794663) (lf 6912794663)) (lf 3211529)) (node (node (lf 51131384569869) (lf 981870486713761816) (lf 51131384569869) (lf 51131384569869)) (node (lf 120410953392339) (lf 1004418175557320724) (lf 120410953392339) (lf 120410953392339)) (node (lf 7449960527) (lf 15838576676) (lf 7449960527) (lf 7449960527)) (lf 3293509))) (node (node (node (lf 2483101701) (lf 107212047581200) (lf 2483101701) (lf 2483101701)) (node (lf 102816082649227) (lf 123156577386536) (lf 102816082649227) (lf 102816082649227)) (node (lf 66526426865689) (lf 16376127604) (lf 66526426865689) (lf 66526426865689)) (node (lf 70926621122665) (lf 1098986069003108412) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 86321394720907) (lf 878301994572759086) (lf 86321394720907) (lf 86321394720907)) (node (lf 94905178124558541550600218) (lf 138553095848026) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272225) (lf 118753631895640) (lf 15101272225) (lf 15101272225)) (lf 115457138689183988937637950)) (node (node (lf 14295474325) (lf 981901280086278228) (lf 14295474325) (lf 14295474325)) (node (lf 8486466157489704943750) (lf 909801897895477256) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044900) (lf 134149814779916) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3391773)) (node (node (lf 188431) (lf 15033171992) (lf 188431) (lf 188431)) (node (lf 48933972369429) (lf 12818284580) (lf 48933972369429) (lf 48933972369429)) (node (lf 1657386792662171752) (lf 93469628776486) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3162451))) (node (node (node (lf 2617319431) (lf 107212852920344) (lf 2617319431) (lf 2617319431)) (node (lf 7315365901) (lf 131953610063926) (lf 7315365901) (lf 7315365901)) (node (lf 51133398212635) (lf 111057050353724) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712114409) (lf 9002956972751445442630) (lf 16712114409) (lf 16712114409))) (node (node (lf 11745239183) (lf 981891933365026870) (lf 11745239183) (lf 11745239183)) (node (lf 68723839311901) (lf 8265105231896812109908) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 666607514057605128) (lf 1990887) (lf 1990887)) (lf 9445859000902036996286)) (node (node (lf 963870385950048390) (lf 1135026965952036954) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1663117) (lf 9396019212) (lf 1663117) (lf 1663117)) (node (lf 1117024664621465768) (lf 891794094777925652) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3309863)) (node (node (lf 2214830097) (lf 92369446043676) (lf 2214830097) (lf 2214830097)) (node (lf 64327135043605) (lf 129757338239012) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 1062942977796046890) (lf 16577896691) (lf 16577896691)) (lf 3178845))) (node (node (node (lf 13745036271621) (lf 136350381572120) (lf 13745036271621) (lf 13745036271621)) (node (lf 12550856883) (lf 9150666026733141884986) (lf 12550856883) (lf 12550856883)) (node (lf 53332555816989) (lf 1004421477313478724) (lf 53332555816989) (lf 53332555816989)) (lf 16980598971)) (node (node (lf 9731940489) (lf 1116994973108994106) (lf 9731940489) (lf 9731940489)) (node (lf 140750441922720) (lf 9298167939321234718810) (lf 140750441922720) (lf 140750441922720)) (node (lf 7315693605) (lf 107761266884616) (lf 7315693605) (lf 7315693605)) (lf 17249018097)) (node (node (lf 10537361547) (lf 8265006115321614434320) (lf 10537361547) (lf 10537361547)) (node (lf 1843407) (lf 81370236092436) (lf 1843407) (lf 1843407)) (node (lf 15772246187) (lf 882796790993436708) (lf 15772246187) (lf 15772246187)) (lf 3391803)) (node (node (lf 303139) (lf 119857237147676) (lf 303139) (lf 303139)) (node (lf 1098997070629994644) (lf 1044957720237375526) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 13724936101522781798484) (lf 15570108476) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3342691)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 100066832859176) (lf 1384489) (lf 1384489)) (node (lf 9076798002144061571222) (lf 14093639762) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147447) (lf 134154915053656) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476770955) (lf 1116982328255512604) (lf 11476770955) (lf 11476770955)) (node (lf 12953510057) (lf 123159530176596) (lf 12953510057) (lf 12953510057)) (node (lf 1827031) (lf 111057050501194) (lf 1827031) (lf 1827031)) (lf 1153060609606975724)) (node (node (lf 15944596496403) (lf 16644595832) (lf 15944596496403) (lf 15944596496403)) (node (lf 12027736550504854511682) (lf 1004393985495842824) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257831) (lf 76969840771084) (lf 15638257831) (lf 15638257831)) (lf 3457297)) (node (node (lf 88521223348365) (lf 1134992876326060056) (lf 88521223348365) (lf 88521223348365)) (node (lf 120410819158163) (lf 122605479362580) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175194319) (lf 945863679390810148) (lf 16175194319) (lf 16175194319)) (lf 3227975))) (node (node (node (lf 4630618117) (lf 837759150552727568) (lf 4630618117) (lf 4630618117)) (node (lf 1053937981793255562) (lf 8265096200508301541416) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 136903762043093) (lf 882803389875388466) (lf 136903762043093) (lf 136903762043093)) (node (lf 13872528070710259417176) (lf 127550328897596) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 9731940485) (lf 927848737299611694) (lf 9731940485) (lf 9731940485)) (node (lf 1126004372998078634) (lf 136355548954736) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 942181) (lf 1099000919121363032) (lf 942181) (lf 942181)) (lf 2105567)) (node (node (lf 1677910035) (lf 1117009268907638868) (lf 1677910035) (lf 1677910035)) (node (lf 12175256455500754599946) (lf 122604674056200) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13282196226605860028456) (lf 765693306687799316) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3408159)) (node (node (lf 1319055) (lf 1008919572671741976) (lf 1319055) (lf 1319055)) (node (lf 64327135158341) (lf 108858027065380) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192107241) (lf 11140825126) (lf 132507192107241) (lf 132507192107241)) (lf 3293523))) (node (node (node (lf 9597689991) (lf 105564055535640) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594819598) (lf 7822284280641524072506) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104576584825608357357961242) (lf 6376095804) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018073) (lf 972892974407680082) (lf 17249018073) (lf 17249018073))) (node (node (lf 13892706439) (lf 1116992774085738550) (lf 13892706439) (lf 13892706439)) (node (lf 516151) (lf 9150566961834990714964) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 9002677715489687502856) (lf 1925315) (lf 1925315)) (lf 8658067553)) (node (node (lf 48929945329673) (lf 1117015865977405536) (lf 48929945329673) (lf 48929945329673)) (node (lf 1941645) (lf 1004411577950584844) (lf 1941645) (lf 1941645)) (node (lf 7315742763) (lf 81370034962452) (lf 7315742763) (lf 7315742763)) (lf 3408175)) (node (node (lf 4362346521) (lf 7600842270470639566876) (lf 4362346521) (lf 4362346521)) (node (lf 134704470319301) (lf 1004400584578973734) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880243) (lf 1062942977796309034) (lf 16577880243) (lf 16577880243)) (lf 3318163))) (node (node (node (lf 9740061028098481635332) (lf 878297595318222876) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466517) (lf 123158187999296) (lf 1466517) (lf 1466517)) (node (lf 68725987057749) (lf 1062957271447494724) (lf 68725987057749) (lf 68725987057749)) (lf 16846250171)) (node (node (lf 1204243) (lf 1080969474624847936) (lf 1204243) (lf 1204243)) (node (lf 680003) (lf 9298240000213807661152) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 9127559176) (lf 15906709733) (lf 15906709733)) (lf 17248821441)) (node (node (lf 14698111123) (lf 131951059927056) (lf 14698111123) (lf 14698111123)) (node (lf 1974497) (lf 14966489108) (lf 1974497) (lf 1974497)) (node (lf 8389533805) (lf 972870983906312228) (lf 8389533805) (lf 8389533805)) (lf 3350935)) (node (node (lf 1400995) (lf 138548935098396) (lf 1400995) (lf 1400995)) (node (lf 48934106488855) (lf 12819185706) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114419) (lf 115461874925636) (lf 16712114419) (lf 16712114419)) (lf 3285391))))) (node (node (node (node (node (lf 90119) (lf 3539313) (lf 90119) (lf 90119)) (node (lf 56628540203047) (lf 8855392004271011168284) (lf 56628540203047) (lf 56628540203047)) (node (lf 103367511432038939215151126) (lf 1004411579963850794) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104933028053) (lf 134153572876356) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 756683911430455428) (lf 864780749122306076) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1499191) (lf 9298140903429819285568) (lf 1499191) (lf 1499191)) (node (lf 12839366271999406669852) (lf 1004421477447696454) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 68727329366109)) (node (node (lf 5570453523) (lf 14228414548) (lf 5570453523) (lf 5570453523)) (node (lf 1613893) (lf 122608700391487) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 1044909887320457224) (lf 16443547845) (lf 16443547845)) (lf 3219847)) (node (node (lf 1286173) (lf 9298113855443775946768) (lf 1286173) (lf 1286173)) (node (lf 50033618231379) (lf 882786897200971796) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175177957) (lf 13153894436) (lf 16175177957) (lf 16175177957)) (lf 3506497))) (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 11342766217) (lf 9150422822457658785832) (lf 11342766217) (lf 11342766217)) (node (lf 66526426882133) (lf 1564764) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577880279) (lf 134155988795496) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624500363) (lf 878304193193394216) (lf 13624500363) (lf 13624500363)) (node (lf 136352328237224) (lf 123159664394326) (lf 136352328237224) (lf 136352328237224)) (node (lf 70925010313249) (lf 1004421478253002834) (lf 70925010313249) (lf 70925010313249)) (lf 140754468897004)) (node (node (lf 10182981046450943836164) (lf 954876383787122766) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 127008023109831) (lf 14966390792) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 9395732492) (lf 15503777959) (lf 15503777959)) (lf 3293461)) (node (node (lf 86321998758028) (lf 1134999473395925016) (lf 86321998758028) (lf 86321998758028)) (node (lf 8929188018558074372242) (lf 91265840758820) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040911023) (lf 972888576092618788) (lf 16040911023) (lf 16040911023)) (lf 3195211))) (node (node (node (lf 10000343173) (lf 954870333050617872) (lf 10000343173) (lf 10000343173)) (node (lf 7315218469) (lf 9150666016837537234984) (lf 7315218469) (lf 7315218469)) (node (lf 1117015867454570708) (lf 1004421476105519154) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136905775456473) (lf 9002956971651933814852) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3154255887) (lf 1080971124630487086) (lf 3154255887) (lf 3154255887)) (node (lf 35738222026781) (lf 9298113889528636407886) (lf 35738222026781) (lf 35738222026781)) (node (lf 106994141370981130044981282) (lf 1062977062656868447) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2056383)) (node (node (lf 5838659603) (lf 1008923977362178134) (lf 5838659603) (lf 5838659603)) (node (lf 15772278987) (lf 666609717040283660) (lf 15772278987) (lf 15772278987)) (node (lf 132506789388457) (lf 115458653700116) (lf 132506789388457) (lf 132506789388457)) (lf 3178789)) (node (node (lf 1826971) (lf 1135024762163740696) (lf 1826971) (lf 1826971)) (node (lf 51133264076821) (lf 122609640030244) (lf 51133264076821) (lf 51133264076821)) (node (lf 17248952553) (lf 11408998442) (lf 17248952553) (lf 17248952553)) (lf 3490135))) (node (node (node (lf 13355835527) (lf 116561319460888) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260774) (lf 138550948364346) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1126021967331868874) (lf 891820484734795844) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 8389615723)) (node (node (lf 18143082815497) (lf 927848738104918074) (lf 18143082815497) (lf 18143082815497)) (node (lf 1564847) (lf 9298140915524447191126) (lf 1564847) (lf 1564847)) (node (lf 8929278100447367282850) (lf 91268592222216) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 8657969249)) (node (node (lf 1269787) (lf 702640708586242064) (lf 1269787) (lf 1269787)) (node (lf 43435743043599) (lf 972854491702034444) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040960235) (lf 7969903248337021779988) (lf 16040960235) (lf 16040960235)) (lf 3326259)) (node (node (lf 10805813393) (lf 105563585773596) (lf 10805813393) (lf 10805813393)) (node (lf 134704738771093) (lf 1004413778718703654) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 127555295051826) (lf 2007157) (lf 2007157)) (lf 3490145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342709) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 9150566931048665137180) (lf 100617059360903) (lf 100617059360903)) (node (lf 119311441748119) (lf 1564732) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114389) (lf 118761349382226) (lf 16712114389) (lf 16712114389))) (node (node (lf 1138699) (lf 954870333855924252) (lf 1138699) (lf 1138699)) (node (lf 11437512784544503480342) (lf 119860592590926) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1826911) (lf 1062958370959122502) (lf 1826911) (lf 1826911)) (lf 114852675792889672658419804)) (node (node (lf 12013723795) (lf 14631067738) (lf 12013723795) (lf 12013723795)) (node (lf 11953940565910645915652) (lf 860264503768612872) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986815079) (lf 8560199052099731406856) (lf 7986815079) (lf 7986815079)) (lf 3318163)) (node (node (lf 33537050976269) (lf 864776894657298456) (lf 33537050976269) (lf 33537050976269)) (node (lf 102158438002440724053245970) (lf 909808494965243924) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1957999) (lf 14496235556) (lf 1957999) (lf 1957999)) (lf 3195205))) (node (node (node (lf 1089541) (lf 3506559) (lf 1089541) (lf 1089541)) (node (lf 127554691580040) (lf 116559507521576) (lf 127554691580040) (lf 127554691580040)) (node (lf 66526426882073) (lf 15571083368) (lf 66526426882073) (lf 66526426882073)) (node (lf 2039929) (lf 1098976173398655026) (lf 2039929) (lf 2039929))) (node (node (lf 15944059559941) (lf 981891932425502760) (lf 15944059559941) (lf 15944059559941)) (node (lf 67623924949035) (lf 123159932829786) (lf 67623924949035) (lf 67623924949035)) (node (lf 12987084341976450695200) (lf 1062964968028889170) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 1007727)) (node (node (lf 14295408787) (lf 1080977173353726030) (lf 14295408787) (lf 14295408787)) (node (lf 963883583311200390) (lf 882780300131205128) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66527500754985) (lf 9395994636) (lf 66527500754985) (lf 66527500754985)) (lf 3490073)) (node (node (lf 221207) (lf 14227767320) (lf 221207) (lf 221207)) (node (lf 51133264076883) (lf 778276) (lf 51133264076883) (lf 51133264076883)) (node (lf 70926084186217) (lf 129749620588580) (lf 70926084186217) (lf 70926084186217)) (lf 3342667))) (node (node (node (lf 13221666949) (lf 1080953530431176720) (lf 13221666949) (lf 13221666949)) (node (lf 4093943821) (lf 8855301946572114755638) (lf 4093943821) (lf 4093943821)) (node (lf 1794139) (lf 107758515421244) (lf 1794139) (lf 1794139)) (node (lf 141303956283609) (lf 1098986069003305028) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5301985295) (lf 13087719478) (lf 5301985295) (lf 5301985295)) (node (lf 68723570860061) (lf 9298140911126400680014) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 6272523563778688778248) (lf 1876163) (lf 1876163)) (lf 1958111)) (node (node (lf 12282159239) (lf 1008926176385433690) (lf 12282159239) (lf 12282159239)) (node (lf 8634058124478159274122) (lf 860280996711710732) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9150666052579048063144) (lf 129752305074196) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3309861)) (node (node (lf 1826959) (lf 1117024657037197336) (lf 1826959) (lf 1826959)) (node (lf 64327672045637) (lf 14966030372) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852679219) (lf 11409260586) (lf 7852679219) (lf 7852679219)) (lf 3359067))) (node (node (node (lf 7305658333200028598407) (lf 123156241842200) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466419) (lf 8265105217603160948794) (lf 1466419) (lf 1466419)) (node (lf 9224371956382669815962) (lf 945863680263340100) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 16980599027)) (node (node (lf 1224996691971768328) (lf 1008913531397734458) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 11806492703664705601568) (lf 9150666042126304673878) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047258149) (lf 765686707470549000) (lf 7047258149) (lf 7047258149)) (lf 17249050865)) (node (node (lf 6107389979) (lf 85771570872336) (lf 6107389979) (lf 6107389979)) (node (lf 13893198023) (lf 1044912086343999500) (lf 13893198023) (lf 13893198023)) (node (lf 16040943787) (lf 1098959680724238356) (lf 16040943787) (lf 16040943787)) (lf 3473719)) (node (node (lf 15100813457) (lf 113260167282716) (lf 15100813457) (lf 15100813457)) (node (lf 1098997070630109332) (lf 91265841201190) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 112434676557187077582389332) (lf 14093533244) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3195235)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 9298167905236374257692) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 135804116164759) (lf 14966882372) (lf 135804116164759) (lf 135804116164759)) (node (lf 9298276040563618513108) (lf 14496268376) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5033517067) (lf 1008895937198424092) (lf 5033517067) (lf 5033517067)) (node (lf 1581239) (lf 138552290541646) (lf 1581239) (lf 1581239)) (node (lf 778319) (lf 1004418179181199434) (lf 778319) (lf 778319)) (lf 114852675792886373586534460)) (node (node (lf 14161436819) (lf 16107044899) (lf 14161436819) (lf 14161436819)) (node (lf 1026937276495052932) (lf 74773166325768) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040927463) (lf 666609713080860684) (lf 16040927463) (lf 16040927463)) (lf 3326217)) (node (node (lf 85837127663781805736280084) (lf 1008892084880637976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 133605092925651) (lf 972858889748545556) (lf 133605092925651) (lf 133605092925651)) (node (lf 7449731119) (lf 16375513124) (lf 7449731119) (lf 7449731119)) (lf 3342661))) (node (node (node (lf 4630585349) (lf 734172510832263184) (lf 4630585349) (lf 4630585349)) (node (lf 129204361715851) (lf 131952670539816) (lf 129204361715851) (lf 129204361715851)) (node (lf 66526963769369) (lf 16375513183) (lf 66526963769369) (lf 66526963769369)) (node (lf 66528306077785) (lf 111056849027132) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9731940491) (lf 878304193596047406) (lf 9731940491) (lf 9731940491)) (node (lf 102816351084699) (lf 131956428636256) (lf 102816351084699) (lf 102816351084699)) (node (lf 1153045214564909216) (lf 122610042765400) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 2105595)) (node (node (lf 14295408773) (lf 1008922877850550356) (lf 14295408773) (lf 14295408773)) (node (lf 58829979639883) (lf 972852292678778888) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282160193960349040680) (lf 1062926485121630220) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3490077)) (node (node (lf 86441664369572614215221262) (lf 16107044888) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 51132995625029) (lf 14965768228) (lf 51132995625029) (lf 51132995625029)) (node (lf 1657395039200723052) (lf 97867675353126) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3195219))) (node (node (node (lf 4764803079) (lf 100066497314840) (lf 4764803079) (lf 4764803079)) (node (lf 1351139265865924620) (lf 138550679928886) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 50033349713947) (lf 122609103093820) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712114393) (lf 1098987168514932806) (lf 16712114393) (lf 16712114393))) (node (node (lf 11745222795) (lf 1008906383028650038) (lf 11745222795) (lf 11745222795)) (node (lf 8389107741) (lf 9150548947436481200212) (lf 8389107741) (lf 8389107741)) (node (lf 1892547) (lf 81372987424776) (lf 1892547) (lf 1892547)) (lf 2105473)) (node (node (lf 13745439023113) (lf 1080987066810892384) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624713357) (lf 14966423564) (lf 13624713357) (lf 13624713357)) (node (lf 1117024664621449384) (lf 909808493555843092) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3326247)) (node (node (lf 4362346525) (lf 7822176177757792567324) (lf 4362346525) (lf 4362346525)) (node (lf 119311307530437) (lf 134155384815652) (lf 119311307530437) (lf 119311307530437)) (node (lf 16846332147) (lf 9002893906963499352106) (lf 16846332147) (lf 16846332147)) (lf 3244381))) (node (node (node (lf 22541666230281) (lf 136352529055768) (lf 22541666230281) (lf 22541666230281)) (node (lf 12550824083) (lf 113262583201856) (lf 12550824083) (lf 12550824083)) (node (lf 68725718605909) (lf 107758515617860) (lf 68725718605909) (lf 68725718605909)) (lf 16846315739)) (node (node (lf 10805715085) (lf 1116999922454822970) (lf 10805715085) (lf 10805715085)) (node (lf 565315) (lf 9150666044325327929434) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 111059801817096) (lf 7852564549) (lf 7852564549)) (lf 17249018081)) (node (node (lf 12550643867) (lf 116557896908816) (lf 12550643867) (lf 12550643867)) (node (lf 1974479) (lf 747678908379611156) (lf 1974479) (lf 1974479)) (node (lf 9224444023324234301610) (lf 945847186716147748) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3440955)) (node (node (lf 319523) (lf 123155772080156) (lf 319523) (lf 319523)) (node (lf 1761367) (lf 1062940778773078054) (lf 1761367) (lf 1761367)) (node (lf 13724936103172250566740) (lf 15838576700) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3178857)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 8264961092519480180776) (lf 22542605918217) (lf 22542605918217)) (node (lf 9076798002144061472918) (lf 14966997074) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986667575) (lf 15570108508) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624254603) (lf 1116999920441557020) (lf 13624254603) (lf 13624254603)) (node (lf 1581225) (lf 131955623329876) (lf 1581225) (lf 1581225)) (node (lf 1827023) (lf 1044946171204460618) (lf 1827023) (lf 1827023)) (lf 1153060609606975724)) (node (node (lf 46731190542357) (lf 16912449571) (lf 46731190542357) (lf 46731190542357)) (node (lf 12027664488512300269574) (lf 860280996443275272) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911047) (lf 91268860657676) (lf 16040911047) (lf 16040911047)) (lf 3490065)) (node (node (lf 720662262378037388) (lf 11274616856) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 133605361377491) (lf 1044916484390510612) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194287) (lf 972885277557686308) (lf 16175194287) (lf 16175194287)) (lf 3260743))) (node (node (node (lf 2483200005) (lf 864780748316999696) (lf 2483200005) (lf 2483200005)) (node (lf 1053944578863022218) (lf 9150539916047970631720) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 136904298930391) (lf 1004410480989077554) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872528070710125199448) (lf 134148203970620) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 10537279629) (lf 954870335063883822) (lf 10537279629) (lf 10537279629)) (node (lf 1126004372998078618) (lf 138554572243056) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 876647) (lf 127550328922204) (lf 876647) (lf 876647)) (lf 2105535)) (node (node (lf 1677910023) (lf 1135023667417153620) (lf 1677910023) (lf 1677910023)) (node (lf 12175328513094792527882) (lf 1044909887320743944) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136905372803303) (lf 9002776801278559600660) (lf 136905372803303) (lf 136905372803303)) (lf 3440927)) (node (node (lf 1826977) (lf 1117005965339246616) (lf 1826977) (lf 1826977)) (node (lf 46734814781461) (lf 122608834625572) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194349) (lf 127554489745446) (lf 16175194349) (lf 16175194349)) (lf 3342675))) (node (node (node (lf 10134560903) (lf 286744) (lf 10134560903) (lf 10134560903)) (node (lf 96218744414351) (lf 9298023806540972556346) (lf 96218744414351) (lf 96218744414351)) (node (lf 138003407855819) (lf 14966030396) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712016089) (lf 9002984000946279481426) (lf 16712016089) (lf 16712016089))) (node (node (lf 13892968591) (lf 1135014320695902262) (lf 13892968591) (lf 13892968591)) (node (lf 516143) (lf 9298140914424935563348) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 9127100424) (lf 1925283) (lf 1925283)) (lf 8658067521)) (node (node (lf 10330320810210796666888) (lf 1135030264486920288) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 15906414733) (lf 909804096918732812) (lf 15906414733) (lf 15906414733)) (node (lf 7449960523) (lf 1098959680723976212) (lf 7449960523) (lf 7449960523)) (lf 3440943)) (node (node (lf 6509830169) (lf 7822203199355556839452) (lf 6509830169) (lf 6509830169)) (node (lf 117112149942421) (lf 882796792805621798) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315731) (lf 1098971775352143914) (lf 16846315731) (lf 16846315731)) (lf 3375457))) (node (node (node (lf 92918464454791) (lf 819744752848519196) (lf 92918464454791) (lf 92918464454791)) (node (lf 2007219) (lf 131954281152576) (lf 2007219) (lf 2007219)) (node (lf 53332555767837) (lf 1062972120760156228) (lf 53332555767837) (lf 53332555767837)) (lf 16846119099)) (node (node (lf 3422724115) (lf 1116998271643877440) (lf 3422724115) (lf 3422724115)) (node (lf 1614019) (lf 9298276029010826690656) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 127552476479496) (lf 16443580645) (lf 16443580645)) (lf 9482761497348356702400)) (node (node (lf 12550627467) (lf 136349106503696) (lf 12550627467) (lf 12550627467)) (node (lf 1843345) (lf 801722103908155412) (lf 1843345) (lf 1843345)) (node (lf 13429788193594314408036) (lf 93464662720548) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375425)) (node (node (lf 1466531) (lf 7896134290838605381660) (lf 1466531) (lf 1466531)) (node (lf 65426781003847) (lf 11409285162) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664576213) (lf 118760409858116) (lf 139104664576213) (lf 139104664576213)) (lf 3375473))))))
set_option maxRecDepth 524288 in
private def p23063 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6da388c73b036d05c63998170801f1c44007470d8e1a003a384c709001d1c16382800e8e031c0400742b585b60ad222ec49308b9100e24a8402880f12542034405892a1012204c49508110db624b836c867b0bec19e434185f60d0219dc2fb06750e4617e8390895b124425644a9892212a2255c491095533561e58cd49e6b079479a4f2d85c63cb218bc2ff062d3c4e0fd8f129e3707f478d4f0b85c63c2a780c0bf1e013c5e1828f169e9b078c7724ec38dd63b0a76ec5e31db93c660f584b69d4f018c75342b385b60aca75ac2f91d690e6e24d839a9d1b0b9c7464e878a023a1a133c2e704cd09b6173826c86e7127c1b9423983fa08e211ec1fd047908ee0fe823a88cf126c233434f86060d3a14ac2e505290e8e18283a285870b8c16142bd85c60af215dc2e3057508660fd8218842b07ec10a421b83f6086a11fc1fd047d0eae18283aa874b0c141d2421383f6084a199c3010665108624e8420883f127420f441d893a107273cc2e31cf109ee0ff827a848307f4120433186020cc2196c30106590cbe180832e87530c141d44419893a106220dc49d083511be24d846e88d7126c2354469893611a2236c49b08d90cd618083349e230c147884efd83fa3bf2272c4e51e313d2e0f48ee89d2f127474b410b83f6042a7a4c1631e8f1f8c396c8170e5909a610982190a4209a27a2c041061d3d0e0938f419de20c3a3e3c7e90f8d1db640b876c9e7f167c2e44f3d82ee067a406c5f3061e1e544064f3b83d20bd279cc72710190cd60368527066919be0ff86750cde09ea79bc0db01ae00b2187c2f7061d3cd624886eb09593cce6a58df3031e34ba798c2c708fe3c723e7c2e701aa3a320d5c6e3092a3cbc1c387cf0fa220ac41287df0f863bbc0d584068e731e2c39c4f1d83ca3c72797c16f0cda0e1c22e4f2d8cea0af2258c49109610c5e02483169e5714742a949c3886a10c421389c28b37166c2cc84e69e531f8c40ac81710293c9e24881d908fe12b2792c51d0a9d35be6b78e4f077e3982791c2f700820494778830e9e432e9465983bf19013c7e7038d51077e385278ec4910dd612b476382f09e370c0c2ba84e69e33135c0108218857f0b8c15f4f17821a0ea26cfcf0f1e2536766ce83b7075e367a6cecda90786367278ac49d0932111a789c06104313c4624d849d07453c3e29285210da909c60fc82709e1b095468d43a7860a04341d34f0b8cea0afa75ec6ef1d793c2618283a69e0f011c0444f058602146c1984ecb83f6147410a47f9818e0b742c986e71d9616e43adc7f90eb53c0e063825c9e03079c77f42c185c60b0277fc17703493bf62ba80a7047d09ae173826a9df713b429c4ef98b4e168c273430b85ee0c2a77bc42f085a2ae277ac4ed061d3bce01e831189e60c423cac7dd0f291c9e3ee87269d370bdc0c88e9b1d723bc63cb87298efa1ca273dc5271cf53bbe21884ac9ddb1bf40f882f49dd7164c16f80c704b53ba637982f49dcf164c2be85b685df1b7c1774ee589221b9c2574ee383da0bd2770c2f709e60c3276fcecf0dda1b52729c301093e127419a465b8c92196c36a4763903a1d8a6d1cda309f213d47294da39b4613c46d24edd822e0eaa146c2dd05191c5638a878e9d870b647614edb806e0c3276cc425085a270276bc49d029e00b40b981d09dab0b643738ec51d961dfc769c82b0eb53b463f08735904a1cd2767c6710cde139a10bc1fb042d39ee0fd8e7a9d9b19cc3514ecb8b26081412e439b8cee0e6c2354ec98922079476184af1d8f1e1c3f3c7e90fcd3b1616e8ec383ca0bca760c04b021200b2159c66d02de0aca75fc2e30cfa3af62cc86d4896f126425b4ebb8c0e1a820d4c0d503da03ea0d3c1a7037206a275cc3d501fe049a75bc4ef04013ad628a805b06453ace03d87490e2b207c38a4eb181ea021a757c6ef0d393ab60fa822504013aae3e0882b0e553aa6381878c9d4f133c26483309d4b061c0934ea38186066c0ce81d09d431e443fdc8110ff51c2e385880b0be91e963d2881d0f193a7e00d80131d3b03d40424e9b89ee01041ea83109d330f0408081269d2f18ac0a9841c9d2b07640db84ad0e7620ac3ef4e93824e1cf63a687258ffa1c92326c1b70fa2209439e46418c82193436a4e9182ca18f4747c72f0fd22062746c59f04d53a2e16e81410c3a0a3c31e87691056204a046c09d0185022e04680110115042e28e8229052601a410c4109821604240e84e8985ce09a26bfc49f0b520dca353c24b1afd1a9635286b70d4d1d5e035802c8e271c4c3ab47a18fba1e823fcc82b0ffd1e6640e87a48e071c0c3cc47bb8e161eea3d6c51106411c1e38387f88f371c1c3cd426585ce0992387c70f0f593a1e1f28e848ea720743a94e8585fe0c5a741c6dd0dce15fa740c7e50e3b200c38e414f829a0544016414b829e052c01642f585c20bd273fc67302f211aa73ec0c701d939ee03682189cf307a417a42f185b20bc273bc07f010200b273acd2104a6374a739cd1b1b2a39c61268d7a9a6b094c69a49c5886610c421289c49cdf06ec0e081a49cdb1afc35b8177057d39ae35f86bd1ad7019403481d09a2f1af435b818308d533561d883c31ad5332e17b83cb061500c67358ccb006200d468b4ccb9cd6335401d8cca9cd700cc01c803f199939a612a824b1a41399e12582511af5) (q (ReplayFast.packedGroup 6 0x11be77e81fd08de028c0be823f09ba00b2820cd8f1c36094c696503f82a6108268bd0230d7609ac0308089002640bc37d82971e261324269858d1a2d3e260ef8f889a2f08fc1b08d17069d40f63348ee6a077077c0b24d359b2e34d47145039a06e2aac21b89b0a06f10ac21689b8a06b186c31d503382824092818c4d3047d044608a811103a140be0248088a05b103c1f9502b834a3bfc0ba823e93a710cc550499b93360b5c4e95029886226ba813c01300360222812c6e303be10dc7c450239d1209942d3829f052e3c4a810c2290aa5407e171817703a140760bb82c0a03705e41a4846ca03309145d650179b0a349c1228dc6a02b1dd43c05013813a40427f0cfe1061940462b6823c9ebf07947af4fed83c23bac3748ed30efe0bca2abcfed033115562aa84c90aad403e1a78360a01b03240ea900b9f3a083e74080ea81b7036c107826a9f733ee40755009872a107275ec491085a050c75e84b0a00f01541054ff58b523fd2802c26503920a52801c04701093ffe23e81df1ffd40060a9841e8ebb1ff43ae4fff88663b6e2568edb0d253ff61d583f29ff715b46fb4ee78dba3b9a7fccf3704d53fbe7f783950d8211aa7fbc305060611a27fac0df04d53fae1198eeb1fd60ad27f9c17703453fc60da80ec9fdf0e54234841d0696053a0c0c34b030211b27f6c7370ef13fae3ba875c9edf05ac3358f6f03311cce39687329fd3012c0464fe78096030a74bc3951d2d3f96293806d06653f8e38c87969fc314e47efc7070f1d3f7636386a29c773ddc1794e31808e3aec0164d5b9c76356c1ea8e309fb73b6c2564fd98e5a1e0c1794fd78e6a06627eac3e91d093d660f28f589fa7043c0164fd1818a1c42202c42d028612c420287c50fc53f3e3e887e09f9b3d8c7614fcb85e206647e4c7370f0d3f1e06480ea9f8b1bec7714fc382e605d473b4fc18306074276bc0bb1dad3e5e0b58f969f7f05cc0ba802c9f2f0b3c7cb4fbd82820592774c1ed1dd13eee0bc81a49f731c7439f4fa98b26031c3ef87e51da61c744008eeb1f5203aa7dbc6b90d821a8a7dac6f11f6719d43514fb18466371a7d7c6270da917762ee86d49f5b07a47d5c6fb05e9096e2cb825a9f5309342db4fa78a721c1c3a44fa58f0e3e8e3f384b09f43018c0424f9f85aa0bba7cec4810dba12ba7cdc6c305813e660b58f978cd60ad27cac56d04753e4e36f82f10d2a3e463fe87809f1f08cc15a4f8d8fe21f142044f8b8ce63d760bc8f5c9e5f3cbc2db4f8989623d1c0b24f87818204cc0d04f678dd23d9a2d1c26504d6168c11f4f8589f63e0e02183091f0308047bfc7510f2d3df674084b09ef73b4c38d4f7985e23dde39781649e1b12047864f758cfe11ba7a6c11f02c53c360ec80b11e9a3c343f281b10e3a03aa7abc5911ead3dce1788f6301d53dc62c98f679ece201c2db4f6f8d2a1ce639c88269edb018410b4ee79dce12ba7b5c14302c93da60bc846c9ebb0d142364f0d83b23d723ffc66b105a164c11987ff1da61dcc786825a8d530d142ddc1830cfe11b22dac5bb0d5216d27b3c1d71ecb1ba41784f638e3e1e1a7b0c0d51d113d7e37582f09ebb3d347adced103313d6637582f11d8e12ba7abc0c906d53d5627f85529ea720042dc4f518ce611b27a7c2f1100f1e244034f2f900a12c2397c72f0f0d3c360d882b49e0712bc402c7e710093bd62cf8e888e4303b439085b89ddf1eec3c9445d8cd21172773c6951db71ff43f04ec98446364a762c7ef0fbd3af638887de9d77017402f81d08e1b1c343a04eb9836e1fca75bc0eb0b6e1c8639088069d6303240764ea39b0e13dc6cb4e9b890212b274ac3bd1a8539f62cf82668ef71dec3f54d9f80963a8a665c4911d2909a60fd82688357186c0d5483183f6367a417c6e31ddd20b636d8ee690570b64764482989263cba412c0371de919c63388ebc90470944786481f85be3c0a177c2d905dd0c4617b8310903b0bdc76d481780823a6a3d6c2f90f5920460fa8eb690171bac762480380823ae23f4c0451d611f763768eba85e70b64179425b85be096a1a1c2fb06851f4e0f08e7c895f1244257431d85f20c72191c2f906450a3e16e828e841707dc105420983ee082212ec2df04b90cfe17d833e84b30b7c12c420183ea0802139c1f904e50bb616c82ec85d70b64175430d85ee0c323c5c04119950c2617b8308871f0bf41c7431f85f20c7a190c2f906410c9617c832487170bf41c5439385fa0e4a1c6c2fd0719116e249845a86d7125c1b5473b8f161cea3c4c78b0f111dee3c5877a8e631e2c39847218f161c820dbc7e9036d1cde3f487368f671fa43d9477d8fd21f4a38fc7e90e3d1cbe3f4872e801f1df400747518efa1d4238cc77d0e311c5e3be87168ecf1df43b3470d8fba1c323dec7dd0f79200640188008ec3200c3b047c5902e1f123fec82510451f4641287d08eeb20943ba4759904a1d623f7c82b0fdd1c4641587108f8320ac3e047b190561ec23b9c82b0ee51da641587688feb1ff440547d98ffa1f620b8c81102e11f5e40887d68f5320443d447cb903e1f2a3a2c81d0e891c0640e87008f6b20743da46b590621ad23f9c82f0d691fc641686b48fdf20a435a44c78fe2131a3f6c7ef098d1d163f684c68e871fd426347418fe6131a0dbc743036d1cfe3a081b68e771d140db47338e7e) (ReplayFast.packedGroup 6 0x1b1c8234b0f97b23e8c5d680350076010c596835b161d412628885369d9701848014c2d985a2f6417282e704523b2a823cbd90472304c6188bfd06be09145a950458bb23c22821cf81061940c626d8240a05f194c2a65023806e0c3c38a807a9ff7170c2a6479f8e161e7a74ec71700f908e617182e505ce08ec74e82389fab03d48014fd3828640d47e4ce8f02c53f1e3fa85f28e93010c3a482009f4f015c03e4fa3844e276a3a4c7490e0e29ca363c6c705c61b4417282e71f46134c2bb821b003608e27d1c2e305ce091c11d8bfc9f331e5c3a888109ee700d44084f6f9f461dc276dc4eb1db53d6e2778fa710213cf624b80cf036d1c163cd87048e7b03fc39e4edb8b9e39e274ec4d30036086a745cfc9032d1596288831c812f025c2b283409d0f018c74e4e798c6e0f342f947958f2a0c32735c5d90c2d390608b85e304f538f60278e8695ff0b8c1738af095ef0b8c1738f949487013c5214af1813a08e2577c191024d1cf6092873d102129d62888057064529ce2888efa94b3174c083838e948f141c1f183169487141c7ea4a278fea1d32512c3e9143f013c7424a0f8b9e17ca4f0c5d91e2d276e17282e713b301841094257885e095a4e8c1e11ee5272e3c486b48bc307f40fd82668bbb17842ee49a78cd61a524cec6b90d9217224cac0bf03ce06923abc1d102221d5a4c6c1830cfe11aa3bcc6dd1db51dde06880d300591dd637b8f188ed73d8c17947598dba11cc257463f8dee12da2abc1e31f8d139630f8149051d11be13585a30d7639e205dc1ed01aa02ec7ad8e88856b12040cc42578286186c20340bb83da03547748e41053e3f142ab8eed017602f405f82570afa1b5a12bc09d1fa6098410182a101560b8457d8afd14260b5c4e581d304ae0bd414b8a5909ca345c0b381830ee22bc439b899c84af074c16b8231047e29cc2b98f9902d61ddc3bc876d0e6e345c0cc8a5908f6036c578849b08dd02ee7768ee91c8207b41508fc50aae0ad406a809d1fa6080c14f823101560b8457d8afd13960a5c52c8d170ed61d6431f82f504ae0b5c05d8a128c7f08c40558a73059a095a15aceed0aae0a8455c81ed01aa390404e8fd3053e18fc4ca82970aae080c05582e105ea263450f8d170ee21dac39b8775056a269c05e84e4934f059c0bb818313b2290c0e982d7133b11ec0cc42b5846208fc51284d30cd60b3410c82b502ce39aa4c6ce4105420a7c7e2855506ba26324cac5571dd23bb455d498d8a66389236bc37f157518fe2ab863e817702ec0bb84e48c7f0dfc4da455783da0a8406a8e41013a3f4c14f80ab1dd2155c14b863f03b21b5c4d386dd13191b5e15085571dd21b5c4ca899b8afa26ea4ccc26f0bce0a124cace41017a18fc0f682a11f8a155c77489d105ae12044e786e303b20a5c06a8e41013a3f4c14f80ab13c11b5e31f81d9052e07b415085571f8a0354720809d1fa60a7c0558ee90dae273c4e886e3131b120451346d78c7e390414f82a10aae3f14774855506ba061c7128533133637da31fc29703da0a842ab8fc501aa39047e9829f1dd20bd431f80bf133918fe04e80d503da0b8405f89990afa02f4272863f131a060c4ca8473148d18fe15482cd1ff608fa2d8c4fb061d155e7e285b10dae077c0f680d51c8202747e9829f0156155c57f8a0f047e134c265856d1e4a276c16b8a750c7d276e4ed8a759b2a389414b82251e263402507caff0aae16c436b81ed01aa390404e8fd3053e0b8417a8297148e12042398a0f017a060c2724a4786ba3882513c2d7017a27860f682f501aa0b84272816703321cd43f084ae8aaf390405f8fc50b621b5c36e81df03da0354720809d1fa60a7c11880ab05c2155c17a86b9052e39ec2be8a1913c202f427281c103062bdc7458423085a107c57745578aae15f44f0c2d71431155e2be8a1914ea12047cc816b0aad18fe36e8a2713b6291c240857d1edd16c672080bd03da3eac17a829f01aa390404e8fd3052e2bfc21b862f0dae1b740ef820301560b842728167096215543f187e10fca1db440a87351002345c4f085b10a6628722d8c63f0c7a38f435985b093c3278424082d7033138f634486871c792bfe05f8e4089cb139435e86b71cd6074410c8aff20611b5e79e81ed0dae0bd279ec1ed01aa3f4c10182971e793f4e1358f5b8d760bd279ec1ed05ea1be477481df158210dc25887e30eda345c52b4ec1813a07f4760446f847e13740fe802d022211ba771c47b08f22b8a745c1d902da11d47ad84ac9c830a7c5294d17828218741474a539a2e06a477186f90df6035435d826b0dfa1adc35c86d703da408c7748a5295ff07f411a8fd3057d2b56217843515a9294e14b8f1309a6132473d855500c2080c0448013008e08fc2c68f3d205e2bfc4da8ab9146a2adc52985331d152bfe211841f03820afc13f8d3515fe18dc55d89f71c822ada57fcafb15fe28542be82d71bed390616b857d1c8140be2259041201f26d47e0cef7154d345e0d48ee30df21bec06a86bb04d6018437e86bd0d6e1ae40f6902300e23ba417083791a2e044414b902f01123c4c73d8013008e132426984d5047e163480783ab02aa3f02807d043208211341ca900ea087108c20f813b03820afc13f9043208a40a681489b8a08b40944e9504388460fd268bc37903523b8c06a8ee91a2d))) (q (ReplayFast.packedGroup 6 0x32f46598451155e127424d842b15492b9624c849d09362b9465e8cb3075e312a572cc2f0d8a1af424d8637194e0ee422883590d3a425465d4acb8c5e2b9254acc2f194a2b2c54a863719362b961f28f1495971af424c849d0d9619841f28444952b1d042528c9a8e83126424e8ab9206e2aaa252c3e5137d0336615803b185e03348548c1705ee13b401e84a50e82325c65283b70b9a0c3c3c68a950e8a07d45e14a95893a127c289851117ce0cd46414741985e13b43a0803d076e2c3c3d2830e894b03342528741a152307a073c03d031a039c05944a580761d042528ca48e631cc435a49c9898612fc82b4741985600ec60b803d185e13b41db830f0f1a1ed474184a504fa3132252c4c31856033460b83b7007a30bc276830f0f261fd4252453989da089429c470f8192078c263cf7d01d912962f98499093a428a006c45105f62c3c3d5870f0f761d0400683908947127424f85130a222f8419a8c68819b30ac01d8c2f0d7a1b2c3308acb18da320463a863709462f840668c750932127424d8ae515e610b44e440cd8a2607dc31b83c509d60bec2288c71176e03342e584c68947320463a8637160e127424f833518d20fee24c849d091e126c24f8a9515722acc555836706ca1294251845508a60ff41fd8eb895971b2c01d86bd0cc230ac6178b45159618dc6124acb963e2b2a5d9c49d093e2fb419a8c86968b30bc5a285130a222b425a2cc2f197a00f42768bcf061e1e343cc8ca517661e5c38b870305ee1b2c35e8661093a126c5658c79176e135464583051dba31340fc874520da2fec5eb8fc120e62d141128fa6a0e7011c837c22720dd41b624c849b1d6a42b42158337155d322e24e849f065a324a63cccbd0932127424d83eb1966312e2288adb08562b4a5e7c3cf078632f258fc03d09da126424d84c10a2614445688b1f079e0fac1878add15c21e4c239907c963f00f483583ad10192b4624e849f17f60cd46494acb807a13b417b849d09362c7c6528cbd07860c3c3c6879917662f3c1828edd189a07e43a28ab3019b126424e849f066e2b44565842d01992f3e24d83eb1966114456e4bb7893a126c8364bb3893a126c26185cb161e41b46594b1f807a13b424c849b079e0c3c3c987f5163e0fac56e8ae108e617da58fc3cf09da127424d810d163e0eaa1c4c49d093e144c2888bf1066a322a01dcc2f176641a45be90af007632ac63c8389076242ca1c4cbb3185e2df485790b1007631e401e84ed20d232ac048830f0f1a1ed41c4904b179d0e265db906919560bec1c49072979f0a04625438987121c045e78c8b07f242ce4df8cb6979f014c24e849f065d2ede0fa8bce807700ec5db83b7182d2ede8348c1e807742c4834803b08a2307a501c56d0b1900ee24d80ab037e071c01d81a5140500ee834819500762eda858cc57049e2f0a857c507143d2ece5d98b7c9d07114482545358e0e14d25d9c3e107d20eb46178e8317762f3c5e38bc309da00f418784510f1a1ed4825828117653a0e61783ad07d20f8401dc03b09de093c6288c5f18b2315c228830f0f1a1ed4825828118752b5e3c887fb0f261f6456b8487090a074c34283fe95af077c74183fe95ab2b5424c849d15ae10b45704ad58932127421b8ad4a15b016c28a8320a15711444fa50a987b641aa853c5cf0be942960a181df085a1b747a484aca14718bc22550a18f4a0c4284fc55b0f721eec3d487930682000c188509d89e60c2284dc0fd1e4542663948120a12f114484ac68715bd424e2288687156942461d28f11002a1334742508f87ba41a2846c6571e29422e28383e3143d422624e849f20bd1c2e3858792a10f0f7c835508589b60eaa505c4990936282c56f847515c5420e24d849f2103029c2ba834e87ff10041ff836706ca3ae283fc01b018526fe24c849d0889033624c849f137d032e06580cd0e0141f63fa85ee937f26f421589bea0f7127424d9064a0f3127424d849f065a0cbc269801b069d3ce679c85f484b7033c12d5077a0ca0fca83ac589070541ce24e8a9895cf127424d847308fa2b4a56cc49d09362b642388ae68f9710e43e5878e8e1b04042e6870c9ea73d4c1794805900a16e27a9cf530f0941c67c886929f8318bc24c849d086e3f02837c061011141b608683aaa0d7127424d9066a0d317647885067821a0e92832c3051db9418e1438270a0c32d7419a8b4ca0bf018c19746978dba1a5a82ec6f11e31416e2398a02905f124423e85eb105e3ca431d431787ba0c5a29bcfdf0a6d39e62758e78a0b3130c1c847bd8f7a1d9282bc38f00120c8a82ac67308cd401e288805706413f1e2899006898f3f1c26350538c221a7a81fc62b207d4146777830e8b63010c2d8504f903618ea826cf9f0e221dfa7e5c1d71f95412e08385d307213cf679e87f2a08f13ec021830c90371e2440d4ffb897a0c3a743c0451d0d1d0e13987670e853e8e0ee82f2985b1b941794bd989b6185a5a0c45107212cb627e8ffa963f172c2f94b0f812211441a046c7961e0c1c5d68bd9163e1b1c5964b0f961e2d4c58fcbd904722eb41228bfc961f2c3c5ec8c13163e276c10e8bad185a13bc7cc830c963f2c3c6098bd904722eb461684ef061a3e8c58f824706ba2d027d1c7970ea22c3c5d68c2d169f08944084b2d97b208e45d68b4f048e411a363c35f06ae) (q (ReplayFast.packedGroup 6 0xcd42768271061e1e34381811b019a126424e81bf038e126c1d28aa5154e0c8c23a805300ae27cc58e81a1018202fc04243a589460cd42768271061e1e4c3fa811b060e108c24c849d09360fe45f483051dba0e945ee83f501fe3c8c3078ef68947010c5d443fb80020c3a1d2c49d09360c1476e906b20d22f745be8edb17f50c5e211827102361af424c849d037e071c365849b0a562fc418b8be706ae2d340d0819113e227cc4fb89f5085611cc58f89fd0c0e198218bc335160a046c24e81bf038e2fc41fd8bfb0a0e0e9418b8b4d03422fa40c883f913e50fee21186bd0d9614ac2f386370cc20fea1d2c35717ce127424d850717e20c5c1d28be8876b2fec31b8bec874b0fe42288aa484e30eb41389069074a0f2c1df908d194d0e961d6827120d2128c63883b5211a31d2138c4a3182e143401f84ef09460eb408d83350932127424d83d507963c845fd8cbd060a3b741d28f11189a03f400e84d50b96143c1388287043208743a4862f0885143e3ca87648a1b128c2868bbb07aa2f5a286c50d075a41a45e3450d89460efc5dd44a389460eb42668f110a0e143a251c50d075a128c846850f8a1e33141e08caa8a1f0f4c1dd8cb28a1b0eb424e849b152a0e92252c7a10e9d128e1d684a320d2129466283cd196d12961e983c71979128e25183c70776329a251ccab076a32da223d0a310190cd624e849f18360cd45ed438987b241a2066c5110a26142c1c48bb3088e128c5048be3024a283c06684a516f90496024906e819b1444289872515a20e245d9844709461f24287850d0972130424e848f093600cc0668ead0e8e1d3c3a687b50e4e1fd40928acb15e5049608083c1071e04941c885f30bea050c31a86691f191c9622384a30a22144c1c48bb30a5f0f8c84644478a22144c3928447075a0f541df8ad120d22bca223c7250a22144c1c48bb30a1e12e4260849d093e14bc56886570e620cd48448a0f088e09fc5ee47318e4a010425c85110a260e245d9852f15a2195c187878d0ec6143c260850b17c6289c3988a0f088e09fc620444780820c3c3c687b50ec62ecc24c849d01fe3c8c1388157051e111c3b883d90f8e2bcc204838e944f0a1c1488c4101fe09c2297c725008214bc06647c9893a127c5848335160914be25c84c10a5d1c96288851307122ecc25c84c116fa033485484c500862bcc56883bd0a5f2034187852f1f01114e51382008713144c28886cb084614ac35e83890cc22b4431b874087132c0c288851309721304285849d09360e2457983051dba114c83483dd0bb22b7425183ab008203f400e830f1e46394c3c6815d17c62ccc6208763160d0e261c483851606144428984b90982142c0e681c7050609fc0668add023200fc08087c9024a1c8c39287630e9a08041128a0f21122f8c6208b07a0c61cc23e4c2ff0d9e073c0ae8a0f211201245f18c5303f6089c0308f6d049e00b43e4809d1d110e261c4838508462b5614183ec8713128c5818389080612e4260849902020104791830f15aa1e343cb87b50e520e3c1c88127085a18247714b038a22144c5838b0315a12c1e1e2838896070eb4288851320d22bcc1d7838895e7127424f8be9066a3212507c49d093e2ccc19a8b1c9413127424f832c93ff08947b947c9893a127c8304731844e3c4a38cc27d16f9033624e849f019918c604e823c898b195c2624535844a2c9a262c3e71e29129e021904288a70f84835440385062df204fc49b093e027c1a7436796a2420c5b04337999233143468c648643328c2288cb0828f041c2e98742807700ec841814685f709345d5420b9fbe3bea0c6c253048a30220a3cc11049230020a2c10704e5040e29a878e81cf15b411f40cd8a2614445d48335177d01660f286eb05e63b1c79a403b815630bc24e81bf038e123c24f803b019a2e745c88b0303422e9417d809109d62bcc5c4803d079e0c3c3c687970f1e1d4c3cc87170e321c1c504842315ba01641a084c50abe15840818b8d066a42245bc8b1500aa039c11187011df601f410581450c6218d4398816282072e945ce8b89079e13ac01e830f0f1a1e6404880ab037e071c0d0842300b20d042b0855f098a130c19e82fb093a126c1b38147154a0f3c275803d061e1e3418d81030e01051e5d28b9d17120f3c24d838507e62a6a081c147079e13ac01e830f0f261f643fa8b03093a123c24d8b95060a3b745c08103031a186c2f9418d880e1f243e2873b0fe20634253848680b32b741e784eb007a0c3c3c987f50f1a1c0c17d8b03093a123c24d845108a62e541828edd170207e42e78a0f0c6218d43a2855f066e1fcc3e389ff0806101c02c832093ff126424e849f159211d44ff4add893a127c289851116f20cd45c64a09974a2e745c483cf185e1af424c86cb09362e6433083f50c6e282456e4af3974a30bc35e84990d962bcc5cc86610c6e2c7c5834a0995c211d45044b1f93f611d455c4b0789362aca579c4eb15ca2e542e683b9160e2e342888af2960f127424f832d0a162bce00683590ab62e8a572c49d09362b2e1eb9090952b005474240cd807630ac0668a951596129484386bd0d9619843a0849b194e11445594acb985600ec0668a95210e30bc5658ae515e613ac31b8ca70b9a0eb46178b1f1766144c5834b1f8a222c1e006855b06b232ea579c4990936) (ReplayFast.packedGroup 6 0xc925dfc1651d1e18ea5d9c04304012eae00e808497531f443c04b9d8cbe15523aac43b1e3106be0d781968413145402d8755041105ee0bd8e7697031b945b44b7980d208625b6c37f08952da60ee8f7896c3017c2104b5180da085a149c06905252c7655e8437156d1c2606b8b1c82e305c43844b4d939a40a2570c39507d514362868ae0968b18740a08eb89683018402f8294967b1b8c0ef843709612cce008907e85270a4c10c4b2b885e3daa585c1e516150dc61b8806d06612bce0098af29647015c8114b1f885e3ad23d0c37f08991d563aa87a11d692c3e0ee8b0e963b02741324b159e9212c2587c43716152c360e480fa96171bac7d28f5e9613008c061481d8c3a18f203dc03700f61c5638a881c960f3ca42584b0583ce02fc07d4b0381aa0992579c01b01092bbe0dc81c301f5067e0f3819e95d7018c19845378a6e0c32573c3710eb12b7614181a695b3079c07d42bd8d860af415f8261014608f256bc6c30d76414a0a3c2fd028d2b4e2768fe08c7f110431f4ad1885e3f4a565c1df1d790ce62388338901b1b644064a2788e640f239ec03f0e791d262768748856b076415a4a258dba3ffa4e1c6e91ee11ffe16687fe835710ac0d5483193b620c22d0c1d90b41116e4e1845a941f00fc10040cb8776032a504c4ed1e89278601e830e93a72b9c56c49cd886e274a4e4c2d71e1920be115882e938b088c7e349bf83ae3e7a4d6c1eb1f75259e0ec8f9c85ef0bdc779482585ee20921f0c3e113c1256e22087749293126c73f400d801a2fd2435c4ed103921a627b830e90bf18ac800482f89fe194c795482b8a2e146436a480d886220ba3e4c61d05191e560bc846a8ee31b2436185e50b350e7e33b839e8ecb07040dd81a0873f05e41cf846a8ec708b404547598a3e0cc23a0c6d10d9212740a8841f0e63019c0e8472595761c66551843313751c5e0f380d303a11a1614d82a30429193628982088c6b09f40d145f38d8e087c59145d183ba058a2d0c475095914be434886b09cd143e0eb81e103ba259a286c62f201d0c6e215831a898b1f5c3dc44ab929210b44ad44a3886611fc6b6445b938a27344e2842915d5111e2d084e688031bac41543fd8afa1b6c2db436d819216441b643e983e21bf425b43dd813a08fa1d2c6bb0d861a721c4c6ed0cc10ce621288291f9e12aa191c1e30eb10c6e371903484e31fac3c48ec2831732948418c0a812b126424d8aaf13ea120455a4079837e071c295809500f2423c0c5827116d2329c01d811b034214ac01d8cb70322126c1a890ab193509c603c908f04e232ac03c8507144a0cd41fc8b7d031609c424e81bf038e2db40d089f3031e317a138c335031601e4295831b07f212740df81c7064627cc0d0811b07d200ec138845106a22d82191c3f90932127424d8aa508ea2a9a18dc079211e307a138c49d09360fe41d78ad283170d6c03c40cb82022d0203cc40304fe01e460b827109da3c8c07e80cb0243040407f8c448197127424d85d9075501e6006807900c2305c1388095066a13b4020830f0f1e1c1c24e849b019617641d58015184a3f04044821d14e5032e065833502420fe460f412184e2126424e8aa70242127421b860f1555048624c849d062d01e660b8271012a13b4020830f0f2e1d44394811b0932127403c81210316032c1f68317953210b454e418b83162ce47568bca8317126c2ec849d075603f40ae812703262caa090c079012a32dc0ae8b3c819702546124079812a0cd460b827109da010418787970e2e1ca43c68499093a126c24f89b1135e26cc4d689b510be062c18b80790202329c307903680f30c6c17c848f0242032c38081d902da0ce41918b0d1672329c03c8401015a3ee2191c48f07fa0fe4585864d08b50c5e24d849d0bb2426c1d5418b8236127424d847507da04842ec80fd0755027e01f8e930401025604a852f182d025604a8389183d025604a84ed04e20104080830f0f2e1ca40938c2b03263042006c31717da00345be90a917d2027c2628bfb07722fc204fc31717da14ac0068b7d00762d345d490a917d213bc0fa833505f203340c58bfb0b9a0c8c5f084a3061e1e343da874517e2156404f8be70e323a0c5ee432397f642a45f486c50d7a126c1f2835706be2f9c5f88bf90d3a425a0c5c31717da003404ac4c516f900365f88271066a00345f084a309da0c3c3c887fb0f2e1ca43c687b50f320c8c5f483a5160a123c1ee844717ce11441c68391098617441a0833b012a0d745fc8ad70242062c1ff85af0d0a15fa223c271001a2f8425184ed061e1e5c394835507bb0e945778b4c876b114482c8b0e801b0c8c5f48271062e2fb406683b507c62fec5f884eb0b9a0d6c5a6835106b22f9c5fc855b00190ed618b89bf17d90c8e138831717da2b945f084ed09462b945f0849d09360c1476e8bdd09320c8c1ec8bfb0b9e111a191cae517c2127424c844320d23c443178bfb0b96203218bc3350d7a126424e86cb0a56108c1918be1076a09c418b8b1d02ba26d44d789b107f240dc5f483dd0cc10ed601d835b16990c8e19a8423019a1af4365852b09da128c1918b7d175207d42868be920d60f8433083b50e81143617c83f907620c3c3c687030f6a27243a285cd0ba62fec1408bdc86470c8c5f843a5893a126c08080ff17d241945ee43238946)))) (q (q (ReplayFast.packedGroup 6 0x3d922d9cee90b6528663098609089916ce1bf8423051e15e47bf86c30d762bbc35089950c1209fc7858eb313c616ca2d5c50d0b5516ce7b8858f0b6628645858fb88b57163c2d58f709433163c52685b2900f201c50c4ccf8486333a40bcd311c4e380c6a68de7102e387a6d9c4f71b653a8e14882849a2713e47144d0d9c520f546a74d0984423d6a66ec3db1fb5336e75184f909f6381a66ccd0919b2336c1de8cdc9a1334241ea83bf1a25342668683c11a11370e6e682471c3536fe7038dff079a350a683cd9919fe341c66f4d999b323b246b84d99844a087c6df4b239b122c8c6c34d739e3e0f041ea8dfc9a0f08941108ce699d717342fa4ce19ae6341c670822119d535ce6e18d99044635ca6e1c21f044a370a676cd0119be091c676500599f636ec7cec21f1b1d3dfe1ae8efa9efb14cc55c45ab949a16ac53e4f71956e2c2c53f4f4f99f638641118dba8b571ba42d58f4f14313d9e5148a371ece2752797c51709fa1542759ca2913aa28841638e769d2b33ec6c782251c313a4e553842913692b5e3088e928d3f1b0c35d869f15ae3a4e300859a9cef28a45858a348b6729f455c8ab713ee075c29985b29ccf28e451a8437133d37563048388851f0a3c77d4201806a3acc1004dd3854611322f1c5e32009368e27a8200992f13cc6d14b4f806e21ac7bf8b4e932f265c64b4dcb9b2637441238e249b3737241238d869a6f36241238dca93c7278c4f382cb14b5265e7338dd304863652286c9970a19325e6e38df7048e36124f1c2d1058a278a286cfc70a192aae69b8dd5048a366a39fc8010e7d2a66119825a937326e454c8aa108522aaa57dc6c90a3e3ab47cf49c383ca077443745ab83ba075c4c8428f86fe0a3c2d385a91d220d4c57d808115d616ac15186c3060a119c01386bb0d9240d43508613089a270a2d5c6c30d76162c1478e910b563be23a4ce091c3237fc3a48d8e95f70a3c06a835d06a63a442c4837f15de2c3457d86c308da16a42c586c9054608bc1308f9d01523dc477c83050032108481a844b1387383470b8e0f08a224422d5c6010d410a3e1478589017e26541bc817502e62bbc78685ab1ced0a3e2c4837f053e15e415189c3051d2d3623a890e939b2d344e689b495f70a8c7be4a858dd20bca527c41f1f19286637485b68ec33a546a3416183ba0582147c58f1502293c14c8a7d13523f1c3718f2f0dc61b0c35d8fd314310966147876104b1293e50a89a8949b1b9c79744a3823e128a50cca4f13da3a4c5424a15886e29f24e7cadd0d41270e4cb8a15132e163c50c89c30f0e1e1437587e7100212c42db89ce942b163c3728c2d0f0e1e1450a87e71002325c2db89b6942b163c4e186e505e61e1440085b7156d16ce37485b3100e3d924e1ca1505a2293457d89c314293c567968f151e1528664cb8a18939f2c744e74a1985d60bcc3748a18a0a727dc21b899094330b4450c49979f8e07740eb89968ef7259c3bd8f96a06b108c81a4b078dc610ac583831aa08717ac218847d0ef140f6042822ea07304d40d34e9b8db210dc74d50378236058a3b7c60105091d863b0876ea06b3a3c7c6481b903640d2814c6c30d763f4a4b6c1dd03a625b2811c1e50961403e3fe868ea00b045c1d44bcb80b62f2a800c04501093ffe2de8f7c939b2d344e6843515393f8608683ea828b173c0a2417b82fe05ea2d5c4d909be16aa7efc6e505e13f6e08681389fa7184c3504fcf8592278a069c0d300dd3f261cc841c9f8f07947dcc1d903be263a1f7d06507dd2a6621a842f153126e64d789b1084e26e254dc47508fe2a6a7d3c85f1f193e9628085a49f3f147c1964b0d83762c327bcc4c91ef13e7603687589f1b40e48074a51828605045284e8f9d563a3a286c9ab03a627aa22dc45b169a14327c0c6e50dd22af27bec4fd0b493de626585aa9e1b135c786409b813602640e84c5f809a030a033c06706610ace13782b2939b273455c4a258cd60b34512480f886a0bba15ac48118be0ad2389c713101d3dce3e38786835f0b4408f8479035d3dc63008ee29edf07f40fd81ff20093dae3d987869e93007c1984f458a56207279ac1e3096106be0e981af05e10bbe08f81dd05aa120c17781af8f061e1c3968737035d3c8e3ac84209e43050430e8ca29e2b05fc11e4f11872e1072749c1411d253c3626e85aa9df71b0c35d86a29def159c2c64ef3817e069a771c6c30d761a820d7c1af02c5169628b854c888f16942234edd8db217ac31d4edb82ee3c2a75ec04b02713ab620e841902a20cc2755c30506021062749c43303be047c7a48f269d2307f40fd8b029d1f053c20f4e7f8bd61a4a729c0a1047933160e084208e7319a40b686930e72065a5b4c14316d132de16982ee995708f405080fa99473f2431d4c97886e322e37184b08e13054c14a46978846217a203c1d30db2120421b8fdb0d2d05260a484068b471c242d14c7980e208ba62fced10959314e36e847d095931360dc846a98973aac0b24c1b89020b5478e4c0b82360fca604c2751e15300613a8f0b03820a523e4c1410f912fc63718bf08813186c2044bf183be2fc25fac6e709612fc668b84371edd2fb62888f5a97d3010c1874be782120552368c6d10d9e1b2414a82b703a12f8e21b8a808e671ccc0b14bdd8c3a05047484bcf889a0e542254bcb8a2a) (q (ReplayFast.packedGroup 6 0x444636a845f2219443e1bc8526a21b176c1d44fc988160fca7b0c48103b23b9a71ac5670ad21b526afc437028240ea17ad10d05e9268621889a09ab7159c2b68f609343268421b8a3e8a1318342844d538bb20ea2302c6251f9117e62fc860509cd0f366ad83cd1aa60f246af43cd87960f3471a4f418ada3d02886c1bd04d5442e020830c9e8713b428985369e83039c11d80a104d534ce02083d11e85312e217814318961022645c0d504d5208e0f18c8a82473d040914709904636541278d328c5718ac384420b841621aa884c36f0a4d441e26a84cd0a9944161b783309ec7075c54287870e3e078406480b101d503a67b180e8833305ac1678198a2070f3c4f04faf893a3eba1cec297043106b626a84cd0aa505f62ee827a81df05f41ce846881d303a40d680ee8b731b843c18785102a20042dc863ca2030b740a0873a9fb31b7c0b6847b1f951d76293885e8d2315f433582330d221d7477548058dce201484a4fa98dce3ea484a454983ba3f620b0c14103ba05822a1c5430a92139a5f3cbe703a13f8e360842081673f8c05950ff89b213442a64db389da36ca87ec4d309961532834c1fd20d13d562cd85c89ceb194c7aa496b83ba07844b54d199cea34640c98d26a1f7127424f8f90a1f3194c226445389f2114c67543c182020f0487bc5cd072143d624081d90ef143ce84a8ec7150943c60bc8fdf83d6068a3e8c47710511f0e3e887c28bf7182c2fd84e68b4f0b9c2d386d49f23146c1964b8598ba313c1e88b848ad719dc2b5846c8f2b1a4c7c88fde869b19dc273834d08d919fe2eb85d90f29060e0c1867f057d209e413878905e143be27f86168ad70c0c281856aa1db146c2104f7583063dd233bc6770cf6139a561c49709261244566843b1585189e28c862709cd013e02783df1d09000e24b8493000501360268e848ad715ac27350eb807a43643d2830ca1d312542488a6f059a2bb2867d0db219e43724ffc75113fd439e37a86250cc1439600e813880071e7438187a90f1a0cf4001830ca1b3125c24990d8a1c70f5409150e187920f3c65a50dd8926124486e50df843a129a262c493092a17341dc90df098a0e2a86fc49309221a1c1dc8484a1bb1a1c24250db892e124c2ad833a8acb125c24a8564a1b3024419e4eef9dde434a86bc19121a6131424350d58322121a869c493092a04041c650d1867a433e3cc87d4a19b1c0c53a50cb8376106a864c057063d431e2ad83408a4f01b429350c58a8a14fc2734d6b9ad6086a293c52706614306314841e9d1b167c74690c104cd430e4ea80771321177e00d80d704323a322edc5df0bb61b52860c0d7047d42fe782851b00ce01b474650bd8bae175436a50bb844e022a85cc2291e55206e372881b05e542de0ea82d70162066285ac66908ee1a3a859c1e105a60bc279bc12b02623cda858c1e1215f0b14178462389fa1532175c1970e6a1e0417546218c46188427350ad8b2216da3b5c1e10ed542ae30d842f0c7942a6312843d0cc1426e0f080770ed71dac07650978286186c37282f30f061cb43e288150ba2095c1e0863a8813050c21784088e5f1cbc54250958dce3cd2848c6ed0d3916e635985b8a11b189420f507f826203040d34e1d9c3a388c1e18e06a0fb0cb47cf85238a461b52837c82b0a9941b62f0802d1e6e0184135506983f609b2831c017003e021a830c30305fe0d8282cc1e105e1415e3b580ea97b3140c5ec858ca06b13542a64f4989b23d22764cec91c02388c1ea8d4aa05f0f446fe501b8992134c2c64fef9c0238441df8d4a9fb715a42c64fb98d861adc2e44f7f8c261a927b8c6090d493d9e2a2853f1d9d3d962a085471d9d04a603c8c2e824704a400281229e5f146c2a8454f89fa134c2b4865b0a9d2e761148b9c9e23145c8174e75832206546a04e73957629f416a89f69ce309146e841ab88e206aa64bc579192d25b60ed896c9cd3189c7884dd58ce63da25a8c52716a11d5e33d901a87ff125c1ff474386021d5a0fcc1f90e8536fe32f844c9ae73fdc7f74b6180c62d826a8c5bd1e5d348e55b8ab108ea27e24a2c6e309590a3e1478efa90eb005400e8088895725142558874928b348c437842f1289348e21b842b0a5d2aae5a08aaa851f162414745ab9ce616ac73a82451a650a3e1478efa9a3b36fc1e483cb1aa12d067348b411a3a091c6914b4184a639c2149c017003e0222147c3791dd20dfc3648d73051e3cbc6ea82931eca0a9c42f8f8d0d92375415386c30d761a8413f8b41011201147a74f6580c61d627a7cd8f1a5a093c6f84f1f9b1e38641108dba9e0710cc4394d739dc60dfc50c4161950a1cbc0b0446b838211aa3ebc4850f231f5c3c844a789f6129a3b0cd730ec23c7a68fcd310442347a692cd251be93b267648d51079e350a764c3d307a2381a692cd85044236e2149c2930b7e3bea290c521042930063738f030b6d201e4038a8485270a4c77d49cf849e34922d9c4ef00ae08022d5ce73048e39d21b8ce25057b34041128d9485270dfc364828f1e5e16cc6ea8f7f05261b0c35d89ce85273ba41b889e31d920a3c36482bd0526300415342bd8b660a3c7978f4f0ace1b0c35d82bd04fe1a821b8cec9051e3cbc2bc85ab19c20a4e2d9828f0d9214841498371149d3b2614785791d66163c7b34eb394520b444ea4d4d900e) (ReplayFast.packedGroup 6 0x76425687eb0f120ad44df88f8856b0ba41ce816d0cd210a424086dd03b212b43f087fd004e137416b823d056a1a541268dc688630c0418288d1207e24a218dc09705fe0c1418d911f10a90c6e04b82ff060a0c6c88f889e86370c6c39687e316790c6e04b82ff06020c1418d903f223e12842148893028640ec038844b04010c6e0ef82ff060a0fcc214811b026a058c0a08880812f025c4b288790bce10c440c831a88631f9c59e431b8dc610a418083050c760c6c30e88de823b10a460d4097875a025c347811c880f0c0418288b5207e230208ec5e7023a1b74250849108520c0418183050902448c42a889f1eea3fdc23381df110a059c0e081c30d82198c36182db06e6108444688930286186c1c8887d073a413c65b43918b2e3cf208ec6dd0852009c26e8303060a1a441ce823d023a0b5c353843110aa15e47ba81df112a12b433483fe823b0bfc18183050a5e198c334866508ce254c44a886d080e04747198e371c72427c1c8469188521a42347c0970bce1a3a348c2d31e391a3e08d91170d1e11cc4a9886d0d220b4c5874691a22e11cc36e839d11f2230c88981a7038605dc05580bf11d6255416682330d223dec4a88e4912551a3e08d86dd08521a3c25681e303be3bcc41a468fa22e1b743f087eb0ffa1e2442d81df196e23e488981770d1e15f47068693059a3eb4479485ba22e21b43348693059a0b4c42d88f9049705dc8894097812e04d412591170dba179c6ae847312a621b40ef842906020c145688f210c4b250c81f88d48497445c36e85e70852009c26e82cd05a60e7447c823d222605dc475885b0cd211cc0ef8d3d095a092c1ffd00f0fc1025e04b83e707fd14be21490f50ef2077c42a43ff8dba12841808303060a14bc6ab8d55170635646ae8481224621547fb846703be059c0e081c30d82198c361842106e6224c1ff888c8a5f179c250852f1142352a297c6dd08520c0418183051eea3fdc23381c10d82108431282cf10aa227c29788928c4b1b7421488f710b623a4297c61b0286077c651443185ae0b344424097894210a41818305012e24fc1408e2d1c56120489182cd1eea2212214c2ff060a108c297842915aa24f2214c52f084610a431284308a5f108c18083050852106c0dd8eab0d7212dc31282ff10e2257421a8da707d614bc309895e8e733d2c47c452f860a0bfc21184290602106c0dd8eab0d7212dc438862512ba10d46d383eb07da0a0408d85e706061b0423381c10d061b645a288a11132074c15f87388853108c27084cf09ba135c74184290a5e251c6698775168a252c21a893299a7108c17f830519a62b5656a83ea99a710a444984dd09ae133c270852f00560bfc00c8305126604e408f8cd51aca0ebc6b0442988463a2c66984289d17218c217891c9d0724342168862886310cc218493d927a219a707c6df0ed51a3e3478e0d8cd619a447548c585b20b7c1ce88c49b8716442c98da9925a3994462442990c610a44854da7927a24da43bc0c9108d10c621888769b3b0a8447c4d7d9cca22fa6b6c9031cca22ea6b4ce8b20b124be2c9892e9acf19a436f86929a5b02c47e547678ece363a3dccdc31b1d1d9e6e682451a5909ce0e386d4812f3e7401384dd05fe0c0c1828d671b4e36a46d581070ba611446ce83910f7e1ee43b387a904e6025c154823f1af9359e6b383051c2e0edc7074d679c2e38341828e0f1ac7010c27d8e82927f0bfc18183051ac60fb46b38d691ada11441db893e9d0741447414bb389f62eca890c70b061143360bb82ba9c1b0c0c7064393892a124c1c9493f86060c1449a90f91fee445c233893f03721adc25b91209f3b0bfc6ff4ccf873a22ea4a6d0cd0f1908066c782ff1bfe13ec67d8301129a08747048057060a383c1518299053e08047c2891d119e23e443183bd077e1b940f08f20929b008426784d7115a363c7ce82251b76386410c829b1e551c56754830e80fb1c5403e48df91be40fc4a64955890211cc66742dd85ba0b7c45a48a1a2462554450439d873a02ec47c47218dc203242c885330e413e260a1842d1f114496181830511ca3dd448848d991b240fc4a349a78afa269a1cec39d1085333e41c911710910e7647c839d199d4036806895d0dce258a806c6e10dc625622abce810aad2d1617f8305026a0fb2237c1db16890e7614f802109ae0e74013846f038607a426e8f3b0c6a1aec736823f04cd333e47c80270032030c667495592aa257a669c2ff060a183c1f54ccf911644947328ccf06fa2494481891501624032667d12520c2133c26e858c92ab11d44aa4ccd99a6333c6665125a0c216247328eed070523be2c88a4c8e73253c47782cf0e71448e891847b0902253a891c89908e62252890d1210906120449b5121911e11f444c46258c4a3aaa88fc13507e5447630983eaa237189421f8eaaa1f30c0c18290549ccb16a4180830301be0dca72ec1c10376068a724c301060616741b94ddd9cba39241de8e649b5f1bbc35186c30d4a43e42e446a79bba1a9c6d74ddd848609446ee511782f23fda7bdc5571ef6096a49ec437085a445c49e86251265446618083050282050c4695117884610b475589329aff037c6bf48d391a640fc49951158992135429f8f54a22707a40d14be397c626a252dc2c920851dee4f38a830ef6296a80ad015137d))) (q (q (ReplayFast.packedGroup 6 0x9040f081dd106909062f586d908520bc43ca878308ee20541258edc83570b3c4454197832e0b3c48e83911132025c44781ab073a009c15484dd048217ac27084cf0672185c01582ff00320c142038dd91bae0efc09c8d3e880f0b3c48e83911132025c44781ab073a08cc43e4197922a025c4859117123a0e4427084cf012e0ce430b82a90056009c26e85eb08fa06ac0cb839d04f609047178ddf055638fa143c457125e22f20d5c66b03ca296a0cbc91d07221b6433582db012e10a41808305207e14bc0cb8431126e06ac49382870f0e1fcc2cb88bf073a0b247af42878fce12a20d5c4291cca0de41bb88bf108e24ec84a85931d89065e1808305207e14bc48e83910db219ac27084cf012e0ce430b82db060617ac0d58947032e253c3e883870efa396472a87f306ca370c496837712b106ae1c8891d0bd60c04182903f050e1b6433581ab128605bc16690430d260794410839d0ee63e3c20341ab923a06ac1c8891d0bd62894436446f86fe18921c8c33912490b3e19c8925012e0b3c241890a859f11bc04b886708de10c4167891d0db219ac0b582db012e074c88c866d117e0e44493873b06f2031c423473b8852332c1ba89368723125c1c8466d812e44640e984291cca0e744938f1d137e125c49b8787036e0dfc43b446f830e138426780970672185c01582ff00320c1409c8760867343e419c837f08de189604b842900420064224869488df0ce416d89110cda18941be816f092624741808305207e218c48d8843119e1b842c880c908dd1ce61ba89028c4b240c1ba83388b1f07745424431923a025c18083050b1d0ce648e8339086218944a74691812e1132312c6e306ee24ac3128381109118962148f350fbe1fac769878921620e7454c88c288630ce421889148b43025c4854431812e242c2c482a9012e009c26e8471047e36bc2148ddb1b56091c73143399236403404b8429067224d44a78431125639941bc88c306d62122218c49105b610a41808305086222540ec816b1e4e1fac2d0839d1186033c4368acb220218922d0c4291e6110c639c842920461fac3c481e5215d0ce619c891482930e1c0a44339a01a025c214833910860de421885910b26249c45e847100b20e72218c0970862242a2c7c61b0c3a234a218d00d0cda124c16d891d08520c0418281ab08e212a43ef87ef0c3a233c81f890c867305bc336849305b6247404b842903c642543ef84310c360ce42c74431886224722c7c7ef0b22164c6be8926886310a484a87df092610c42c7861d0fde16442c989291cca23022c7c42903c643cc1b5839d080d10c621490950fd61f7c0f18301060a163c2d087ef0c32108409d873b018e032421845a18b22164c218c4311cca101a2c7c429212a1f7c0f1861d0fde164c45d90f30739115e2c88597118d092e18083050c36187431240c5851e322a04bc91d018a245404b8863167a1f8c40a8301060a40fc371842905fe233c0a082b502361874125863a86d310a431d861d119d0b761389022856b077c58a4097818a025c17f830508964472062c0c5012e1bc44868301060a10ec86584b6818b031443141f18dc6168208ec7b5101233aa062c097018a43e448840c5812e184c0a1858f0c361254214830106061e7c0f882dd08ae047416c86e517020594625872b0e5a1da415a86f120521a8433186750fe21a4438880c506d20dcc47382c711191a460b68690823b115c0a18429023a1cac0b2411d91f21bcc170839d08ae184c0a1849507ee43e40158021004e0bfc1828769023a0ad644c88c5109a05b415a871085bb07c43e3814308521b940ee8e3a83e31e7c2c7809710321cac396878303e21f1c3728fa283e3115c61684570ed2184c0a1849507ee43e40158021004e0bfc182839d11f20b843798839023b12640f883f30d420a5c33a82dd030a04745f3816f1fa1206604b86130286163c21482ff060a206422b903707e520e64268077053e22c240cc429012e184c0a182ff060a1f1c60585d08f8f025c77488f88f3f025c30983f70942112c17f830507d51a9e7a389448d2b0214100469182ce05bc4428f0b181209bc3e488808d1f13ac3cf87ac8b1f025c17f83050c26447a22bc1d303b620e21b5c1e31f510c6e36e90b31d8e3cd2125c5e707e5065e18083050c36187446c4097812e24541bf8197111610a40108019010a080421d892506fa0dac88b81350636092c43181db06ea21121b5c6db0db2258a125d11706360c041818fdf0386092c2c783731205092e88b831b0496210c0638d6c8497445c22b824b0a5e0dac48e861b1219092e16c82db05be0e7447c824b116d14be24a84931285115e334891086d7445c18d81eb0346059c75c837510ca050c494431b892e218c48e891b121a210c48881430db2186c2c880c903b619a418d87f31d721f1c3d9825708ae0daa18dc2d905be333a0cbc097032e245215ac0c9018e36a20cbc187004e00640cb837f0185065e26784dd20c20df42c6411d85d20e7445b8297053e232445382051a2d025e43189250636025c15a811d11f2065c4a9842909021b740ec84ad0fc620543b6872d052e235468b8d5f103a088c14f88ae832f10a424086dd03b212b43f0873505fe0c0418183051eea0fcc7fb84670236059c0e086c1032e108416790a511d10ad621484810dba) (ReplayFast.packedGroup 6 0x9244708ee90186346a12cc1ff03fa021c79682590952135c47044a983fe07f40438f2d004a005c25480c3095a348212cc1fd04b20b2c6e344a99dd2021a12cc4dd0052133c44d859309520b1444382a1053e0a5c429889d10f621fc10281410c3a0962267c1ff03fa021c7968fc5099e221a26ec1fd010e00a4012801701862d0426e8897106e137c44d84e10b1207f44e78d8089c3021c0fe85891555137e2c986e71dd61d6c2db44dd85960e7226bc1ff03fa021c79684cf8752371a254c1fd1b8d0996254835d0739021e043835d0951021e1ce8921010e07fc0fe82d305ae09948668886898f07fc0fd81fd1b6a0aac6db44ab938623ec0ef885c841f083c257408789a2137c0438fc50b1a12a60fe8996810f0a7c04342bb83d23eea043c4d109be07f4043858d132d021e0438841115601dc43040879242005c00f808703fe00940fe84a90956030c66684ad057606e47d544ad910602c441e44ab83fe07f48668017003e021c47184a9805207f4166823319dd115e10f8cf28863030c1ce4029917207ec0fe8b030051052627181ff09a2137c0fd84d90c560a6c255402991720524014843107050abe0fd82a310ba23fc21b9033167a01c43f1822f102a3d12145c2af05120a2c75c443183f607f473e442981921daa203c83f107a0b1c41b43a9858a0b4444142c38c561122132c901059a23820a4c0df0b5241a2014c8b903f607f474885e11fea39f413281490586007c3618f6903921aec271802903f6005c78c84290752115c04284490cbe101a161c1fd058505260fe814905870d4c1aa85aa829322e474888411172178435d81fd03f609940de8e911cfa1b0c0e184b7084611b43648f6f086207fc16184a91112233430f890f120e238c0a484790f8620a2254c8b91d2217840fd8ff503fa39f413281bd08621b0c0e1801f0392138c014846d0752115c4988891128211e425480b11a5d12a645c8e9108df009400b80c288af1b2479144318d7612dc214c01f09a207ec00b84410b4a0214203cd07045e22aa1d9c22d0aa10e760fe901687231b6c4d3437b886e0c121b4c6e50ed50d96375876a860b18740a0872d0eda20540b187c90c76046c4cc43038b2200aa180c6430c9e1b5217fcfd501ea3a7c02f805d1b3d0bb62df85c521790b7655d89f708f62aba167c4fb09da364a143c2210e79097636486bb0cc1086e36f907105d9080600c86790cfa43120f8cb4d1225065e1e483b31c8905861e283c3075e391a069c479090611fc57a40cf9a323cca044c1d903ae07544ba402b8dd23d4a013c20d01a5006600c802705ba3672010c1dd0e5e174200cc1f1032e009c01082ff09ae0c1445689150882242c01580190446089432b829b043235d46bb83bd1af10066431801903e200840448197019e009c21482ff060a195c150829b19b223e4467811b02c100ae0cb8027088207c443180190042022426784d7019e16b42a8802b06fe0a1a015cce3004e138401582ff06060c146888d0f1a1634541db84511ac624d4682829b1eea09ea0cbc21b043a10a4100822d032d086e21482010042006404440cf819e07c61518026819f246c0f888ad0436008416784d704320c0401388cf10860dec3e789031176033c2cb820504ba1d7c769876d0efe1394405890d22362452180c02109ae086400c839d119e22ec102808919cd07c616788cf04360b3c21480190042038c0438201004e195c6ce84290032008407180870402009c01582ff060a07c40f0891522361104431890d121629440b2861f19b21cac09c87c1222e052448842dd8852092a10dc21b0702246a167c29b004d0a1e42180771159092e37582dc8437210c456807710c507de115855083e3210c0f084290dd612c40f887e512061c7473287d3117507c606484c6832f009c317842905fe0c043a4414785b205b482640978dba12b203ec03700f9009e0fb8097111610a448e8027122a065c89281f10fd61e240a38ee91d8623e20fbc097032e3c044724097804e025c21480210032113434a402790c60dfc0a38197123a009c17f80190606210c472837d0e72076c0fb891b01861644064888b0dc20d8405885791d6d07de33a86f11db607ac0bb86a10502068a0a3c92506d2247414384970db219a427084cf012e185c2d085eb08ee330c0a390b5104207dc12583650fde187416788ce828f051c2d0847706d107de1808e56828f168448e85eb059e008426b8391073a086c27084cf012e185c125855b0b42138426780970c2e065c17f8301060a393c72b8e611ade3714279827d03ee14540a38e2e87230b3c2d0891d0bd6138426780970c2e0bfc17482a7043a393c2538db0859f168448e85eb06020c1481f85a109c2133c04b8617032e0c141678e6086d3065c89243398cce19943f642878b42247419c8739122a16840cb891d08521b8c492847d06d20a1c3f087fd216a44921b4c197224a10a448e85a108fa0a1c3f087fd0dc61ce427084cf012e185c33486930d2210a41288dac867317ac49242cf921a0e1c89242878dc612a2125c3031cb5090630e863a83571b043504197812e242c19c819703560dfc180830508de40fc1be84e109ba0aa488b8681093224741c886d90cd60b6c2f58241073a23e417086fd06ea0a1c78686d50c320da440987ef09262442120c66b0592)) (q (ReplayFast.packedGroup 6 0x1b1406983870d39034e0b780d3091e282a069c4990936034c355847108ee285a355c49b0932034c508847d14190e1e35587310e5641ac39783d3070d1cbe5d283d10e5d1cc61dc83b70e5f0d64640472b99660f3c1ac8c708d5705bc36286bd091e1a84505448f82de126424d848f20b62812247c4990936120423d8ada870f123c1c34635807e3422247cba507720f3c5ca8ae517110e1e1e28b9886bf0d7c65d43218932127422d42b5988a0fe4620416f838e06fc0d2872f0642274c05589950936127c0b7847d08e21094567873103c603241c382b509610e1e37186eb15f20a84543416f838e06fc0d281a30e5e0c844e98387132a1cac2398987093e2b1c06481e302dd0ad63f2871d01d505be0e389c102863b640df81a302361b142478635056a0afc3558a6d02de1cca395c6c5038e126c56f82cd0e7a29a21c3d06b093631641ad835506ba314462b8c63076e114484f8adf20961a1c61d828118c90c860e381bf034a126424d8321070e0d6c1aa8c510e56315a1c3c72f06420e1c0df81c703461b1424c82cd0e92114423b873514d6420c80e47498d8a12640e3849b14e21cf613e82be86431cbc0df81c7034641ac0d28c590e7a0d541ae832104a22f1a39ec49909362bd4345828319651cee34387398d16318a39ac1c7037e068c62b868b050632921c3c499093a126c5768af5070e2b8a398c98508fa262a397c1bf038e069436286bd06ba1a8a395c451076e2b6a1b3c6c50d7a3f4a17dd065183d06361b3872b2106063417d8bd48e570c84129872a86cf2dcc5a58b65048e11441b3472b978611445e346fd9936114465345ff8bfe0da215ac143056907960f28d4c8d3f0fd45db83ea8d2b13ac2778bd68d273f3c4f346918b06161c1b446818b0a162c26e45fd8c1a17f41b4467d8cfa268451f8433134919f64d18a45086a28f233bc4f7079e1a1c38583108ce302c4805466d885e2da2075c1e301d5117623d845c8ccf0e5420d46658e6a42da327c4fd0b19190e03587308c7702c44e846278de63f4a1d4c3a90341029e05385750479189630484488c43080c787851d0251187e06e802c8c0b06d40b245fb85a23d622fcc1e3208517ce2398a3288bb05b422e8ba9137d16de26c851d0a3601bc016453d86d219c42a6453b887612dc0dd900883ef14740fb45238a7a12e429d451f8a3e148a00cc0190bf116ce00c91148b4300647fc45438032150a2cdc0190bf515ae00c856a869b00641a64597803219da2bfc0190c4d14be00c8f5489cf006483644e580323b5a271c0191f7d138600c8f6489bf00647b344dd80321882267c0191e6d131e00c8ad6895b006434f417b803205ea255c0191f85111e00c8446895300643b8446f80321dda218c0191d81101e00c8ef887530064718439d8032166a1c8c0191dbd0dee00c8ece829700640a5414f8032053a016c01900590da600c84e684e737441108db483f303fc2e781f8838b07141394197859a0e4203fc3c5032d009e03f802686cb0edc6b1430b807a0c2a157c2d51fb10aae27f8f10851310f430242658be62eb212cc4f7220508ce27d8db2840b07944b541ff83c22a12043c2250b65020e0e98e9a80531b9440e402589e615fa00bc02903fa005c7d8846e802f11bc0148233002e00940fe80bf0106093c690408383fa35ea00bc1fd010e005c2c4899680e334841218d1a802f00940438f4b04b201c4041801f03f6005c81e4083810622a2038c1ff03fa021c7968071040a0a8c16288f4840b09640ff81fd010e3cb4132407180e2108c12c81ff03fa021c796820504cb020c16288a48107007c0fd801701050816372820504ca20cc0ee8a850f060c1414c883a84cb00a406381fb18f20da2102c6e5109e21cc0f082f30f060c1414c88da82930c143f14071840a0094043905d04b2007c0fd801700e223ec13281491152020e0418d0682930a6415788ca80e30094043905d03fe07f4796802903f6052411782a3053201c42558a850f061e1c396876d0e3e0d94144837b073a23b4425886f1fda0aac3e4439d805210dc3e9883286f700a43e98850851307fc0fd81fd1b9a37946dd82ab051223b481d885886cb215c46e88d7107610dc8794149804a021c82e81ff03fa3cb40fd837b06ca052478f8dcd1bca0aac452437b83fe07f40438f2d00520b14476883d114a031c76a4365805207ec46b883b1146031c6cc8364840b0094043905d04b207fc0fe8f2d005207ec47888fd06f622cc26382051e3e052446d437b92ae21cc0f286eb05460a64761896111b60dec3c14259804a07fc04380290a5643fc3048285026a0a8c14d865f20ba12ac12c83a9073a23ec41f88a90ff2232a1d4c9571e0624e21cec0290b2600aa12cc1fd1b1e090c6e6402584b20dfc267825906fe07fc0fe80871e5a00941ce83a9110d0e76012883703fe07f40438f2d110600a40fd8297053e418c43f8853095221ea012c39d03fe07f40438f2d004a005c25684dd080e10c226ec37f04b1133e0128017086111be0ff81fd010e3cb4471439d81c611bc267839c89af1bc476644cf859607fc0fe80871e5a12b41d488e0895b3bb412c44a9840a01dc25482ab19d112a601481fb03fa081403b8ce484cb1bac37186e711fa0a844b0425984b207fc0fe80871e5a00a41198883004a005c13282d10486) (ReplayFast.packedGroup 6 0x91e6c88dcf048e3882231c4f9141d0d3e2328571069d071623181c48aa3165c236403b85c6080409240398202064401c803b0e46049a2a7c48108e627d2138c2711679034606c80d1070508d603b81db1eee07fa0bfc23502fe3e6c744453d89fa3cba29cc6f1096d14d603480650239147e1128f848a2b0f544018ef110d1127e0cd811c893b19d4350449b886a3d3224cc0a3023910c66cb8e27044a340a215c0f703a1109630b84030baa175c2e085c70249100e81a8616801b003432143f9801a147a1d4c00d07510fbe006853c85ff003417f42ed801a0bb2180c00d06010f960068e34876b003488843b3801a44320bec00d02f90e4600685a6870f0034837409b801a026a1b3c00d0bb50d7e00690bc866f003483e4335801a35aa17ec00d0a9d0bee0068716856b0034415421f801a17720fac00d0e8507c6006901e83a300342184111801a04420e7c00d1d7507360068d9e838f003478741bf801a20c20c6c00d0cb5062e006839082b700343204129801a3afa084c00d0211049600686d4823b00340e840d38db239fa066c00d0c860cc2065c00d03f61a6434d85851e1e0da2006c00d185502567498425086626c2047c65f217101e6011823e80b70474065403b8f321ed41da401f936626d423989ba801b007c00680d300761a0c02d80cd011e01e43418499093a06fc0e38f8d012a32f40d0868706bd023e069800d019a007c04740cd84061b4c36286bd0c4204a430a902080b7007c069860f00761a0c02d808f819a0fd202dc00d003e1af4069860f0d96198428e82a3007607ec36283130aa2023c13e908700b61794348408f81a6183c04741218a3a154204fcabb02de26ea01dc0d3037e071c1b3809f0242046c0c9803a824301e45be40cd826a025203cc0d3026a01e204fc0d306ce007c2158c5a811f007c069849d09360fbc142407986ce025202dc73b066d00d6842834e803f00340698499093a126c00f8035044e04940309073089621d41f983ab09aa0a6c10c4035801a007c069803507ca0d6c0df81c703421b1435e86a1012900d60068693185e080c19a803500b6034c1d684ed06121e3c3838499093a2c64225862f0a6a29ca02dc0d3075a1a4c61784ed06121e3c38380cd09321274225862f0a722ec201ac69316622eec6178225006a033424c849d21463d6a00fc2030da61b1435e8621025208a473a400d9762003400f8c2f0caa126424e8f8d003e30bc3498c24803f00340c5818d04fe423c06983e3007e01e41d68499093a126c090801f050e311c622805b056a31045528aa71d6a11d484c87a280b7126c83c8c4308a226ca00fd08f01a60f8c189831500f203342f3801f211241e404780cd0932127424d8b390dfa18d40ad8aaf160e2a9200fc121007e13bc03c8221019a14ac0fa80d3075a1b3c3658529039a329c623805b1022027c17e85d3003e1d1c0c38745012a15642ff41cd819a023e7e0863480b704840e681c70236046401f84ef044207d406983ad0932126c6538c871022027c17e805b0e8e07c4380808f0059062e0c6811b001a01e406983ad043e073c1f6907b05f631d47e0818a85f7088406983ad1f09087e24c849d001a195c225418d801a034c5be83e7031a18bc24c849d1f1a30920c6c52b031a01e20e7c0cd0c69063661780cd0c6a100a091c0410245062e5dd8287187d0036006818b031a087c27e80d30d261a7c26a835d039d025624c849b05ba025423a847313f9073e0e781bf07020ecc07d421f801a06343b18bdb17622c9c10f80d3075a336c5d88f83182d06361ac818b801a127424f818b031a3e44649418d83162ec417d86bd0d8a1a7400680d3075a13e40c683f921f62e34648908707ca1a1c6428c870b9a0e1c2f788090f321ed428a8c8308a2431c00590f68a2b420c1ab8c07049a2d721fcc49d093e3e44634418d8316003424e849f031a1a1c7c88c90831b2ec427c80d3075a2fa43c987f5060e062c006818d07f21a4c1f543f9893a127c83d8f911881063627c90a683172ec417d800d031a0fe40c5869305f2034c34f85cb0aba14545fc8be1008619da2aec4f903ea034c1d6869517d231fc2fa88090e8a156c2ae8c6d2106301234ac4f90e15062e00682fb1762063417c81f501a60eb45fd8cc91902145464b8be90f1a1a4c34f85cb03151a4e24c849d0d250fe60068499093a0fe4349c65f08950fe617d8bb1031a0be40fa80d3075a1a7c2e583f9192e1a1c5fd8c810a2a2fa43c6818b8e8a156c2ae818a87f31ce4664418d8d7a1b1434e80d3093212740c68ba3210e0f946588cbb07f21a54215418d81a61af4362869d09361a4c1f283d7174a1a1c55a8b9508a206345c846938d7a1b1434e8499093a1a4c5d28cbd210e10ac65983f90d2b1a542398aa68d2b127424d8aa48d27126c343842b1732421c55a86fd031b0d5c0c6442b893212742158aed02de271a215c499157610b44dd4387893a0e1c2158aac870f126455d42fb98721af4362869d1822046c0df81c703261a2c01dc1a313f90036006803b185e1a5406983ad1762305c1108f8280770d6c617869501a60eb424e849b17622d5c110803b0322027c07f810105f63032190c69313f905be2168aac81a705bc19080d309321274304844286430e1c1908c24891f19542aa438782de1824069416f8d7a))))) (q (q (q (ReplayFast.packedGroup 6 0x14a4144484d825a066c006802c90973a8401248499472267c2178a3087470d9c1d1484786be43ba2fbc85f0bed0c5e2cf85a0812b025418b48458a02287a421ca370afa28ea420ceb31ced155e2ab8822907f146c1b944af895e047241ec2b506d120ee80887668b5316a406f826c907325ec05889f6906f3e1466f4835933e28d42198a2e906704941fc862c9063340466f825319a120ae4cd89b68e4301dc0ed87208bef2de420f45f18afa2aea09bc5f7097a17c2097c137025d20a673d8b792119206606a8e528eb72f8c3ad44db89b62062410ca810a6629fa40eca8314fa11cc53d445d93ee2abc22e8aba8cdf19bc350414b8b2616444ee4113829603d4045410f821e044a28acd411bd637e428a8de09007140c1f286990b191dbe6a183b71a8d12be0e284ae862f0c5c4d746ed8d5e3e4a348c6ed0d4119460de8372894b129475a45fd93d2264c503869113bd0f2615b903104f50a4e23f847d13f909a636086b70cc1052e0a5870884bb029c2d54249876e397a110c22114562c2c51e4245834e3b2406789f0847339cc12589e68443288c51582c9148107de13e83f4837f38740df8dff079e385a0dfc3c9078a38020a5c239029613f404581f70bc2409c3b7414b8296022c110829b0dda06fc8138802837f022c0df82688443052c14d808b0542409c14983590472406c1bf83531e2609142b6901101ce17f464585bb1e02097421182dd0f7a36f470f82211b2109163178813048a346c6bd8d711b0e00f42898ad304923492322c6510c892066266858c8297052c04580bb204e09d2409cd311ce2364a203c40704d5202e6988d93049e37d2172c3db16c1052e172808b204e052c401c28f0edf322c13ad01100e106ae35c81aa829721d481382a7047201c400b856d14061f0c073850304ea052a172c2a70522018417288031e0e3a8c3b780ca90070a9c030808b0472406c7b68d5b0b1a140c7838ea28cdb180406544e78dca19b2134c9db00c2276406a826882970a1402390730296139c36482948f8f3d04038473b8a061bce501807084730e04045410389da040c1874069847201a201dc6f5007510ae078842a8197162c065463b85a218ea0a3c1d7028d1a460ee88028cb707743e345e18702196a28ac0410a29090637282408b4317842d0417f8dc21cea06bc0d702fd1276379849c8513005c348414d829a0a22404c01706d1071e10181c6900f07546b441478926051a401c593100d1f1e21390968acf0b4469642fd8ace0bf2139c3d91cd509163e384a71a3e0914139477d8efa37c2089c11302391fe63f88a351eb228a2398c9d514760b5451445b3957627dc53e901513ee3e5c53145998e620a1200cc6ef0b6617242cc801904b901be0a7840b00dd12be08883b287ff1b741ff84ae8dfb1bf409244df89be06323f9c6f50b65115e6c284571b711b1e33c827a89cb054427241bfa04e06fc33a80e68937074c24d4131825604c401645778d8215da0e3c6c7038d153e52e82cb13d10b7616e854f13fa11d455a47f1947628d424089d480730eec01c47ed85723e52059c03d01660c2a39acaf70fd9191632287348fdb2ed45ac82451805073e24089f082ab073c0aa47d386be185a3e8c3690a5318a429447cf846644823e3cd291b0e09146e4414b82960a9a3e1d02704791e3e2b9823a86431e3c19047c18ae604923deca29049628d23dcc5990bf90cde37a86610d9a0cda34ac2b90d290cde37a866121ce0cda3aecb531862094c5d643378d820cda315c75d0c551c2e7c6870b0a4e18aa3d1cd9b1c091e7e6c28df5044a33ca3cacd8f19f638640438e088bbf177c11d478f85a20b5c1658a5e8efb386c1288d8e8eef36142538dea84872ff41218bac80e3405c038824f049235ea2b8c5711a751dc657b87708e131c246c28d2704a637da3b8cbfd20322d4a3b4c4ed09d23812237c46f15b11d7e0208d3a828b05146fe475b9356285454444f589ea344a3a4cd831b1a05146cb410b8392042c13546d386be1b4a3a1c0a3047d1cf627e87328c7b1b8431e473b8dc61b6457e43f186be0d9c1f847398a36430233cc2e3024a04a609486788aef15dc2bf412f825e00b20a2c1450f7a2962251c99f146a27542518a2e8e6b0f942fe41cb8d9a072c5278c208e670f942c644e5816a1392398ce4107e51cbe37785c88e570d9c78447238a6a084a2eac44b0ba90cd60e383348e2f019410c45ef803617ba385c4231f4d176e27d85da8cf319e41b445ef802217ba37ecfaf0c520da22fcc1e30bf21ab440646d588fa3b9a369c36707e51b3e77e836086630fe419846cb847e136c13d46c58dc21b8c55b46bd8c8a194409246ab9e82099a34fc56d06d11a7605180e68d2b192c32e81248d271384351465b851e3bda321cfc90895190679c81268c6b2a7454d89f08c4302c44f346158d421b04294837a8bff2bbc0cf44ad802e1bbc25685c88beb0f941b445ef803a139a2eec1c3037a068a26ec4dd0bba279a26ec2d305a227f2034c09d00d23f9a10fc35f043e0a120c5c4fd0ada062a034c09d039a067403481d082ab055408e418b8b1a0b9c130851d0a9a13740c545e58d360d7a2eec2d7150514de27685368bb70f447c145d78d0e1a346fc45d59f1a1ee22d3c37b0d3915c66c58d911b1a00e468d455d8b2e119a232cd371c15) (q (ReplayFast.packedGroup 6 0xc6c151835906fa374c22584e90da60a221ccc40b0fa10c6e13b82bf05520e642df85c50846341c20985890635104e142801705420bd422580710ada1fb42c386fc87330df4154c22f057e09dc209838306a60d647fa83990552197414d8ec90af2069c06785fd215216621cccec9002e0a84226844b07e6102c1cc839508560dcc35d86c31e76189c16e8d070be910ae02880d888270afc13b81a71dda033c16d829b07131c8c40542db854e11041ac8ec913e109ee153869504f501e616d852500f10afe1ac827707ea091213bc35d04ed0aa62118115101509de1ac823384fa21f2114c5b316161dea0c1d05313f5052e209844a828b343470240879b2238841298d2e804f0a8c008c087045200441c090fd004e0d747ff864f191609f44194027810e0e0487e80270223216438440278022021c14f827d06f20dfc114821d070203546458b03160a1b0c1478fa50e12168c21582a903060afc3fc81c1075a009c7c883f7028a0e141ed877d01ef11743ad408786f2021c117852706b20dfc10e80f70466038c3214087810e1c2207bc0e3089a27343ca4087817e004410e80e306f203c407b835b02123af41178233075a149c0434011854609dc008835d06fe2c341c090fd0c9e0e242ff82291ffe322c774852b0af20de4286802b819e13544f58a13029600aa008c70904ee08a400b837f02220d6c05e80110a0327343be4111802e113405e8110828b1d247c28de3028a381a1c4c42306fe0e044e68f8d07ea1ce4280854c84d3005c1c482690d0242423cac5270f29190e1d680868c5b29e416889f0855f29fc4fc8ab1055e2afa274c2a30c86374a13bc4e904660874071822f06f2149c3164023804609dc0734821a05a374a274c35909d1117622e82dd080113a6117910f09d21c2410e80e306b618b67648087906e18b45918f85010e37ea344cf5120361542088c35b002303dc07883f507e6044407880b7005a00445b645d78d16175c71443cd9c421a24711413389ba0f340994803812a04ca34ec7090d3a01c231ecf290c791ef6559853315611c8e4ea89fb0a6627e2099c133153907ee7128d9304a237d2036c1fb00da00b2365c1a9093a3e5215bcabb16162a0a087c0a3021e0adc36546bf857210822d4c6bf1fb913d66c28deb08ae3e12277c9e31e161372230c4ef146909b67f2826d0b523e7a08ac8210f7900d608a8034814b1b0435b8802806b0294230803489d313d46ca84e91b2519ee4c68efd047e19ec23342e185c22bbc0d48722904313bc12588208793047408783c889df3df455b44b18dba12c2167c2cf1b0e13bc70148379b263e14701483390f601c2121c243181d046600b802d0232030a2fac5f51c0118b641b8cf48beb3e146c845cb879e0edc70a42679dea1c5c1334569843e18b42fa4099813203821f2c56910660f92037c5cb00dd143e287898e8fe7124424a849715911f3e6f58d4107a237ca3b8ce11077a388a08cc4e3023106be37281ae8ebb108c68e43c981460f22350c6f10d41101e00b840682ff12840bf469f8ee21d7226cc4d90fe5098e2b782628aef0a64089434f814a0d3a16dc1fd0d3d0a2e16d828a80df179c3e74011802201ba175c1d705d510d63648576884b13fc21241af886a06ba2b5c5030ad511be43f8d86874f11bc26683a691033de4444487d90fa2204441880a91170b144f248899dc63bda443c26b0d56070c7854885940a092c4f44883844a33441278cf2910321f4253887f9bd6093c694487d9b0a361c6cb8d911b061a2c1e785cf0f9d21ee2b68f151f2901e603c812484c7098c72942b98d720ae243cc9f713e610b44c840399a4e35046f68df3007237ba290ce7b1afe1482237d06702f211ba257c22d022511a600a8baa846711a41198da509d63682207c40f081a12ba43bc61d02822efa43ac2a3022509262258bcf049121ce1e78f8490e308a4090486787d6219c1d5486f88761662436c43b1ff921360ce884c870f1a6434d838690cf3f841fa45b9890233f22ccc5990b7616e2432caa1145e14cc54f48639bfa381c1dc8e00833f3fbc1dd902e825b2bbc096819e8c3f3fd41c145159b0e380c1128cf489ab033c30f446f874e419c26a85508473033c11c851482672c2c53c412d825a04cc23748619a0e1cc242fcd911c3e089467e4721947626044dd8a970e422afa42eca7f157e0b544fc452196a2084c290806506e5187e12589ed029629320bfc17f0dba1b9c58040d981b2187a2dcd0770509086e164821a85870b0c15344f98b72163a234c23309f213bc7284249998a11a20bec43f065d05867b9840880ff01fc0b08249079e05f2124c1610492392a42dc9af145e01dc4bb46cd8d721b3203fcddd00fe393c1d88e608b6b14cc2da483982f211a211ac14104691fe600890e48d9b1b0436486fc85731b0436486cd0df905f61dc8e4280f315cc15c807902f91d5e2e484c71d5d1cc639887f88ce3078c33846218c423d6441c431b945228ec51a831b12e10e7e3ab839f06d12166318899690af003408e80cd01b200b2349c6ef0d25126623f80588143028424c4855802a2c22419c4111065214e1e7868710951a4e00b869290a3138475743b5881a0ed2310c62112e5213e6fc8df70d0e37ca04bc1e3012d10f621e86d31ff9212e42583108f832bfc3e083dc8513) (ReplayFast.packedGroup 6 0x272c0ff42058d9a10620fbc50707c601320e6c2270225011e0238cdc839708ac03087e8824705741e58122834b15b48098caa81d303a40ff417b840a0bca0b9cc09054d058e0e181730b6d05561368d7e81c3055482e86a502f6038482e84b5034605547db8efb034e1bc4060801709c61a8c0e185a90d4a39743aa843f081e058c210417b8c2618920b1c6130c221124195837a82ab03841ae81a681c303841a980e106aa038482e84b50de206943518375069d04e63c8830e8213218c2e5877081f3005c2728e6e81c341746ea80e101f20dfc01740e186fe0dd41ae80b90b521a947db83e10212012c00b814f08420734033832b099e0382084c35d20ba1a941f3862481f31a94845836081ef1bec79f40f3883e106c35c86c108da0eca040c4c909fa141413b808101ee162c1bf80f30a060d7426682a305361cc426e8ce1043220a400e80f904660fd207cc8031e1201fa079c37f06f2162c1ae80f7010209dc282850309fa03e4079802681f30a9c07c89cd03ee1c2a07cce950e6103de26484fd01020a5c14f80bb042a09dc28285031a0e058a079c2e304ee278c39a40818226020407980f901ea09dc282850309a215dc43a829f0b160de41bf8ea703960a24084813907d60e1407b817b0d3903de1bf81cb01e603e407a815515c203dc7a7428987ea27347a7416387d2058c1fa84a284ef00bc1ae81e709a209d60d28aef0956044a12fc6ef09fe1a642c085bd0bca20f2124c4ff024a13843e941719fea42fa0b2c5cf01fe1902082c1dd085e206a049c6e10c3610bc2c980c703b60b7c0a184950b1e3fb43c187870efe1cb43e281b70fde059412b809308b20414158807300ea05c2122c54b2151016655b805914fd058e08d8297054209147748eed133e287451c87f102c628d2122c135017e0a843d081ed034a05d405d83e90cfa09120b1c141086e077c3538162848b20ec8204239870229fa10fd0ff21fa13f4311857f21d904ce27f8402819f0e044b840858a36441203cc3b70b6101a61ca853b096e1b04626405184be01a2018c653084900be1ae869f06ba00bc2e1803107060d4c03c853d05fa35446bf805080f313f443882a321fa3ffc3118ff50a3601461b98e5300e100c61ac802f0b8613f4438876300620bf46a885550c9e063415086550dee197c33a8f19037e278c27a4031805e170c27e8871054643f47ff86230c9e146437881250cea1f1a017c35d005e04cc018402f8062033c281835900a2005c1c185830b7e0bb41b4850b0b5a01e42f7808b010a0874017846f0a6e202a067c0510062033c83a8133a1762bcc09940cf80622bcc067808b044e04ce7fa8274819f01440188359002e0e0c2c185870b8a16fc43a80cf2176112c22682b902660fcc369839882670b9480140cf90ea022c14f80cf07ea27340d38132819f022c1138af308d2011c18b827480a30d740678017006201442348af3096a0ea40bb80e700e1033e1ba80cf0062014404582a30966005c2c58585043e09fc30986010d3211241b482b9072220ca10fc031019e014423484b30aee087c11c866f050908e68018ee30bdd087e067803106b20df41a98051096615dc122858b2176005c801806311021852067c03100a2022c1518577002e033c1a983590aee09141ac835301160a7c13e804719ba13746f68de11bd637cc6c283651bdd033e141828880a30dd41f4837d00620d6400b808b08d22bcc15180cf09b6406c0288aeb03d63c641d486b9038205dc0bc841f01ce0eac56a89b90ecd033e018808b044e0df42c58539037a033c203826b0c022222067c03100f32bcc13a40518116087426e87768073102c294403186ba01442818283002e08e401886570072087414c829f1ba6286422583ad07c60f6430181a7045e01e41a9858306ee0ae42938249022901e61c186ff1dee16341a983e500f100e601880510cae08e42818283002e00e4309869b0d32110c10f85bf0b021bf201cc051047200c432b85030506033c1768617075a0f8c1ec81a706a6160c1bb827709ba00e213bc0171f56112c0dd82b90842149c683846f1f0a15c2067c657019d00c60188051045e19b4018805104720a8c28182830de60bb415440318062162402880310c12033e141821e806308e402882830062005c13b85ad057e18bc30786450a160d640d38f4f101611bc0678725106a040c4fb847d10bd0afe028827705da140c11c82830553185c81c8f4f019e060a13bc0510a060a0c77b8fdb0d7a087a11cc0510506005c11c865704ee0a641448601019608ba144c4b306fa140c5ec8ef7203610ec2b4427780a20a0c11c865706fa087e0d3821e8473014411c822f0cda0df439d423986fa0144141873b0c12417410fc0cf0711045e193841e80a30d74028411585ba17d203ccd7f06e6070c0de81c91fc60cd2028c289057e01442c483590552108c13b8079052e0a440d3823880f309dc14480510b8a16fc2c3821f050a01e4038405185120afc13b82a907060d4c1ac811505320a8c14f8dd309d2112c02883f31afe208400b81a703e60a1408b80d9079201c208ac35906a60e0c2118521052e0a6c1488115102d0aa615f827705520a641ac8353048b21bc12242a9857e0a2413b82a8844b379c67882251b050aa677681a71d46033c16d4289857e09dc15485c50b7e))) (q (ReplayFast.packedGroup 6 0x8441f7422784220c020fac2110765026e108809a83e308441b341a584220d7a0cbc21105f5062e10882b482b708440ad41258422049208ec211023905fe32983d9026505de804839508d5052e6a08df31bd6176c6c2413b9fde17d206fc46102fe28ec51b8a3903ea06944b881e3044e07a40a58a2102ee3b943f187e50eda200442183fd215a062c35986af145a0ffc14b80df0bce17ac50e81f1145e04ec09a828d04de0a120bbc17703d211f40d18135145d052e1138461034a25c40f181f51476052c05581971cce12c20cbca3708c21f843fe819708e60aec5194227834a25c451b8a3b08c2272439141a5946e210c1bc81a483eb28a451c846104e2267a0a5ca39147611840a58a2905922c3c4cf414b947628dc0a587ff1435052e2308a3b044e1c8c0a580bf14a5052e2308a3b044e1c8c0f489710706084406f846103c628ec11387230cd622ac42182cd144e1b545198a2f068a05e441c8f871afe0474006839503ea0ccc0a588490172406c69c4227890207644b38ed10331088e1ee86ce83cb07747de418d9b260944712413f84220632094c6c10251040e37d859f05e902ce679869b01663402007c1031546003c09f85b9153904fe007810315460dfc1ba897715160754758871d0f0a26fc7768a7882070844341800f027e061c68081e509420dfc1be83750de225dc54f8a8b19fa075475881030e3633443d8835b1eae33d484e87930fb21214227845119f221546a983a507650796007818703ca33441aa8cfd0c6a16ec53082cb19e5079667e81038206003a09fc00f06ba33f46688103832a33ca007c10306b2003c67a41039a0233cc059c25119bd003e4f88b25164215e41ae835319fa334467b803d061602443c687970f2602cc3cc87d901c6003c54e81e3027e122c1a0833d0dba12fc2af856106c63ac438783830e3616b42e187ef19fe18cc081413f953a0d74668835319ee024467e8579089e11cc2288aa319f241d47a585890bc60d8c53c8a9f1db60cfc530855f058a0792007c909120a12841be848d090e2a7c4d786db044604f409f800e844734045928b2106a60dfc1ba8cf712ee2a2c22a80c903b61cfc856420b8416341a10fc5490ba1008e011896d0a1d084e1c080808423084417182e7181e2ff47ca8aff186209545a942118462090a0fec40b208903fe07f8de883df102c22241d7a152136419641d186c20ddc84041aba18625ba0d4c7bd14650696516899f1cce08cc51a418b8b6a20b450d415581be05520b9c5c30d25048613282fe822f09940e8404980923e82085c629022d01a621d806880230e0400840c38096030c07dc19d04ca127a065c43d07e90316156828a814f012c42640a3876a1caa050c179002e3e2c7ae834506ea0ddc55f86c3107203bc55b86dd06f20e141ca80a112fa2aa41b981e3063210144db40a1837a3e1c06c4081805e1722037c23b047e042c05040398dc21b6c560402383a607540eb896880230dfc0118a03007212bc00880cb04d2044c11388891916404c43d827d06b20a2201cc0390047162c0114039814e028c4ca856d14060044065803904d22bdc01381ab014e02dc36580a302e608ec153837900de399c7c6808119c2084429385f6814f00440658a03007209a457b80270ada206480880e7017605cc0dc802a80df032c57b8027002200e40378e950102404405d8eb2810300440658a03007209a457b8027016e028c365817313c501be0088df080732bdc06580271406178401c818d0242088a01ccaf70196009c2aa402b86ba03ea011c0110102280a008c37f002207340534011804600e4008402386b200ac1ae80a7002209840d482e7051e032c0fe818b0d06108c420887d0a2a10c442f8291004609ec1e7806e814f00ac062801080730b9c065802680570044173828f0846032c2b6864f14061414015835d0072009c42f81a9108100e66c88e0121be044a015c35306ba15b4008828f084608c401585bb0e8611b436186ab039a06a4190822880570a3c16e4011851e15b40088a031f2a029c28285bb06fe00ac3e1821d05ba38042538d90805715b411e801b2036193c57b80cb034a009c0f6821710c1004601580110b160dfc225844d0ada08f481384af01963e540fe82271dc621ec13e827906d200e41ac83f280573e5406586750d2100467ca867501961a4443d827d01963b8c147901315ee029c2b68e531f2a127418b81ef06b206940dd802b0896113411e801b03fa0fcc1cb858b06d200e400882128057112c226850d084615e429584fd043e0b941ed802a83df07bc0d243179f2a15b411e80a318110a3e0f3856d017e40aa065c50314062bdc300827f051e032c443887a81ab035420342238cea1aac3c7420b843a044a03ec29f022501ee03d86e30dca29f203dcab90dd62a0202ac055006e13cc43582230a261e347a1807b00fa082c3a985af03b63c844e242fd80ae1c1453a41f3853e07ca176c2ed013a0d744cb42ed826a3f9a172c5a5107e1532079c02d001a053c3a080f285b7213c2eb83cc84cb0d6c609828304ca2eb461a8873184d099610e811304c90afe07f82b9832634ca12fc50304be0e1a13bc4fd203609dc2a642b1870220aa154c2a907a20f2c70b42a99a920f0c6a542778cb2191c39e426d8b220792119c1df11dd086637482d90c3a) (q (ReplayFast.packedGroup 6 0xc4108832704d21c0c3c68ee084d3011c1628317167620bc5f7418f82fe05dc0de804717362e5c1db8b9303662e2c0ca8b9f031e1f54119c703058a0c5c589882f16ed06ce01a8154832b06f42768b55007a0b44186418f808e05dc0de8b9b02fe2e5c1d683070926124401886830912063c5c2417f82ee06540de415582ee06f40bf8155032b0f2c1e18b9a82ab2d540aa90d90f321e3418581bc82ab05fc2118177037a2d542498491193a2e3c0aa8191090e1f643c9878a82ff05dc5aa81bd008e124c2488195193a2e3c64c819107a20b9424387d90f26282417b8c9f1942194c2e1821102fd06560bb8b55037a00f40238493092a43643d587990f761f643c6819503660cc417385b105c612f41c582330ca6170c108817f178908ce0de8b5505ce13b40bb8cbf05f62e7a0d9cb5521b21e643c68177037a0eb40d98233173e13b48754233837a0c1c119804683670eb40de8307008e0f440d98cbf046700c4329821106c106ce0de84ed221506560bb81bd16aa32d45cb83d105f506061df90d282ab05dc0de8301171d039e18780a58926124455780a5092e0ddc248832f14022d541c080b11305029619781bd060e011c17f86a9068a0de41b080170a060294344818108ce070c07385d9088e0dcc1198155072a10545ec82690df20c840ca41558d6206cc24a849114de43a44c48ae902aa3fac52542338a061a6c2c2823306d10bfe1978b55092e124450089bd05fe0d4c1a58333049a0cfc18d867b17fd0bfe24b8491065e0bfc500433f82ee047c5bd42ff831e06560bb81bd060e2d5462a8d41170a0bfc62e418f82ee2d540c7819517350cce0bb8b5517420644660432f82ee069a193c177037a2e841e88cc086030f2c64c41778506011a034c0690d7205da113c497092a089a171c2e317410b962498491193a2e3c86b8c9485c7330417f8ca082ef1adc0bb42cb8776434a0c5c4ff0b8e056c0c58552837b125c24a8491037a2a9c113c375151906f616582e3170e2d540de830118ed06f61718047092e124c24881bd044e2abc54889130cfe05e41b783270ad60d82113c2cb065d06f61658497092606f40f581a102f20b920dec2e305961d945aa8047092e124c2488aaf1522244c33f8179034206f4113850318fa094c5dc4227869a111c269810b06e61afc1ec844d08be089a171c2cb008e125c24984950922141c171835106662abc5488aa7122619fc0bc834d088e0684193865086670b8c197c1eb034205e4187c49709260b961ba8a8e85c72d5417182e5032230a2171c35106b22e6c5d08b8f21b21eac3ec82e31a810c060c882e5892e12444f7837513ed0b8e2498491032a1a34244422b862e0b145ef8b2f0456044a165cc151486011a127c565058a2cfa083c5d3020e0e4a09cc4ed061d03ee1688a08808f0c0409c8b6b060204e40238b47049e2dc407d8c3707a6433c1a88b5e808f04e4180804716c6093c5b88c37098a2daa023c04701f60c04127813916e230dc1a88b6b219e2d7a023c0fb0602093c09c8b71186e124c2488b4905962c441a88b6b16be0f1434390db16ce1eac02387d9030e1222165c301027203ec1ef884516de093c5b8835116be436c4ff87ae82730d6c07dc24f01f631f45dc8251189d048686d8c6a81f703ec1278c37079e33045e6825118b903ee09080fb006e0ccc1278355027233041988c9c827330dc27b830f0f261f641278493092204e4242868b18c10486180824f186e2d6c63e82cb18ed03ee180824f186e04845ad8c7d18ee03ec165d0cf04b30d5463540fb82422cbc63b830116b6096461b83c507a60ee46398b8701f631ba090c259186e0b9409083cf077a0b2c8708b3b195203ee801804700be017407d412185ca093c0908cc1179a010c198833e82430b9412c824f186e0484020813916860cbc0228c37008204e412782e31f42323a090c25905ca04841278c3717a62dd458b90dd20063b2c3ea8063174e1c0c18b8bbc8243093c61b804302722e840908b42865f12bc66342e5986e0c045b583cf0666010c5a4425984b20cbc07a8b2484b3305461b825905ca00dc61b8333066204e419fc355193904e627b8138866b0d5459a4333986e13dc180824f16e22dac09cc13921b90cc685090da865f0c045aa432d892e124454e837515150c6e24b84910fe60e545624317892e12545e5430184b2094c5d742ff8122125c24990d105f509661278c32806b102c1b7832f0fe600d425a800c849f0d6412c835d16b62ee41278c4e84b3096461b84f721d60d745aa425986b20d4c1ae8c3716be31ac64e82590d16315217dc4930922435212cc493092209641e787d685cf43643d289e085cb0f3c61442e390d20b46754856485970f3c1ea8b9a858b125c24a90c8856b07fc7b5836c83c3078482b42ad82e612b2148c0110e110a3e168888a804f0e0425780270aa9097e2be8c008423005c12f406f842201ba079c21101e509de108827684bf084412f420584220812124c211049103e610880f8804f08440134031842200c2087c211021d029e10880a681470844051428b84220e8a065c21101950a26108884684f7084442b426f84221caa134c2110e65029610880a484cb084426f426184220fc2121c211066108f610885348477084421240cd84220332006c211001908ce10883f88453) (ReplayFast.packedGroup 6 0x3b6c4cb8e5d0bba3bf4578809d0b4608340608119070635fc0f7850081132b74031404380861d7c6c34043808600fc6a1405f80be400a042c055005d01e6084800f90b6003a035c0b90261018e02a802f0d49015605f805480c3067c3b78fee80ab079c00b827480a7022431085fb150625cc4b386710fc206c47eb404589ba0e040228abb12f627dc53e80b10dbe2744064804786ee2a42022c4dd070201142408981150602c437589d101920ddc54b40459f8e002426e838113fa25bc4f38cb716161e1c38f804501da060c37a860f10f209140d54045870225bc064837713dd00c655d897b13ee29f436f863b0362159a004c009157627dc2418a9c80130a4c0e78aa2800f09446f5400389fe06941b440018006308c0008055008e13fc28d86530a9a0184000801700aa146c02384ff0062125c249849106aa0df41bb855d1599000600080310012001c1ad8c66800f00040048c8d000e2d3c5de403d87b207f2004c045000e000c0048cb91792000c023803d05062e5a01ec003007a147a004c0470cae0a0c0048cbf173e014c65683d908161122029cbd103021eec3c980788013011c1418657000e018460e805317360edc0044061808e125c24a83d908162a341ba8442800f011c2498491000e01ac58b828316762c4c1e885b10f261f6424381931651001e0008031008e001c0308a471d0e319a030c0070062011c0fb8b2e80a70efc7778824800f000c018835b18e5000e031800317a2011c32a80550a3613fc001806b000e01141e58041092a124458b8b2d02ba154c0308439043a014c74e87cc800701ac5928007008a0f2c0ae800280c701ac003806302ba2c92035c0311d0e0152031c007008a0f2c020849509221f2c09c406180aa001c02283cb00822f4c0428331178101560008c18808b018460a400b80c64002004c047104a1e343da810704fe2dfa003c17716f50016035801d0096066c0ce827a8007125424887cb0b61000600080050006093a002c001000a00c424b8495008a002c0038cad173e043400b8003063e014c74f802c800f1594001c007001200c402a83550005002e00380010012002c65c80fb007b0f4465a400b800e00041e580fb17a2001c1e580fb000216c43c68703062e07345f940078002018463d80a50ac900060308001007a1e9c3cd800a800300c41aa805500120004001c7030f1a000c0038c9880071e743d484970926000c25d833a800f328464e84f307860c22000c03106aa125c2498495058a0c5c18f831d000e000425c830d0f1a1e6419e8b3503962f9201ac2110d32056a004c061001200d459782c5014b1e743d4803d80620d741aa812118f900d600480610062011c1ae835518fa31ac86d87a70f360c5c2b28bdf105e31ea004c03509da00242b24035806a1e7438187a90f1a411c02a8bd321b6411c5e08355006100d624b8493092a0b1418b831f063a001c000805309720c343c68799067a00f401a804717a220bc5d3403d866a00c201ac03121be1fa2004c0310e06000c3c6904706aa2f02002c03106b60024002804718e600d45c383e7007900d601a8009000a31cc018849721a61edc3cd831717be039c0528c7b01ea401c59740a5862e2f7c05280e7808e13fc32990b8814b0c5c5ef849718f6401c85d8b2e806b00141d6803d006a0eec63b403d801200146398031007a041c3db879b062e2f7c05280e7165d02960238497092a015c53a832518f6142c27f86530a9a0df4226403d808e0a0461e4009800a00c400483af06b631da004c03d001101861ad8030807b1edc3cd800500620d6c005c565045631ea004c0050062011c24b8493092a434c1c6838b0016002426184c1064a1e743d48343006a290c12c403580620d6c5c34005892e124c24a803d076201841c6838b000a00d2030c497092a1edc3dd879b0f260c7418f84b907f500f601e83b7196a00f41db83bf00c2041c3df87b70ea21e6c05240619736011c1408c48807b01843c687970e061ed43a882c5062e1594869803c80c3124c24a8061071a0e2c0028ffa80c31efc3db87510f360b1418b80610aca00f601e80a58aca0c5c05284af00622e7c5f980e781ea3b2a052c317058a2c6c127804709fe194c02a8f2b16862c5c10e80431b4501863db879b062e0b143df8751008e03ec01e8061167e2c6c27f865300aa3cac5a1821d09e6283c58b4061808203ec3db879b062e1efc3a88031014a2fcc0308bd10fd213ec10e8a0e814b0c5c01881cb00aa0c445fb405586ba00c201ec031166e2fac0e58cb8806b002425e8715063d00c605280350062039c01e8069065900f611380a4806b00c40aa8b55037a124c2488c29007a01540c884870faa1f643da879305960bdc1a98155191e00d46574055814a12cc211815502ee06f402385e717160dbc8848f4906a605f45bb8ba1162601545cf84ff0ca6146c7c8854d0aa610ec20885c1049100f65aa81bd02aa05dc0238195007a2e7c1a98ba105ee08cc3c6403d96aa06f401e8497092612542488191090e1f543ed87d90e061ca43c989e109720c94004812682fb02942598155008e0dbc0318ae720be3a9c0be8243034a10ec56186730c2d00c60de817f031e0f441df8cb5195206cc6448031032a32fa018c1bd031e0f440bf8cb5077e32a40d98c89008e0eb45aa803d0ca6)))) (q (q (ReplayFast.packedGroup 6 0x3e204cc1b9021d02563768d4c811319c44b381b10cca1f82043c6730c4d021616b81d9090215f412f86af1ec10206159828480ff01dc214406d813a317a033c56f0ae604fa032c6df104e359a015c02b00220e0414f80670542155414b8eed1dd207ec05d863109a608540324067852200ae14f807d005633b415083810aaa372c2d580b7017e02f41bf835506b61c8c2ea82470f460fdc43584610f1a11d423f87030352219453a80ef072a119482a806d00c900ae14f807d03da00ac1bf80f1054201f40f683810aaa204c14b8ee905c2019610580de803f007c51a85f31475007e03b801e80bf0eb47648f170211017626984cb0065016e1ac804f86b61c22026c6e50dbe2c0201dc085041500de147854e8067154c003854c801b00cc003859f002e0032019c59f07021bd404040258006062c28e86751d19003614d86f50a8a14fc09f8267025215cc006401d8c6e00fc2318f5b0e9a13043fa8e78802b02fc0964005802a001400e4015800a0df437a835d0b920e9415186f506ba267433084231e7e13641c080ab011600543428d06802b033c50d8a351476031c0f180eb1d0212c2002c6f5002e170400280151cfa04fc32482010f8100561ae853f000e04fc360801505361c5a002c35d0dea0e0400b85450a7e001c2e0865506fa0d6c002865f027e19241008597004a030405c8e8f006e21d43428032806f0fac0f888668067001c145807f145e02548024025802e169c59987e9042e0a8419084570eed007600b835d09b21bd43dc85c88037019404c40158dea005c2cf8f3f1d1200ec3e0400b8552350c1e38dfe800b005432b865f06ee0d7437a81d7002a192c32b865f06b60ddc1be8025006e00741c0800b0a4e005c22281ef0656006c00287f880370d7428486f5002e169c15182a105361d8400d84a90b91006e00d82791a0e088200dc017073a1b1a00ac01b06ba1bd400b80150caa00ca01bc35d0dea1d6478285c8804b0e04005842306ee149c00d8655045e009200dc37706b61bd41c080170035009621183770a4e0df41ae86f5002a195437a80170a5e341c305883480370cdc29f85450b823c147c8813f0c9200940338ead0b2e006c00e81f50186032a019c60d0a5d00560d285d90b3a2bea006c5df047d001e003837d0019004e579805f200601740614007800e170c38440078026152c00a854b0026001c1be8f8d006615042a3835b002e08742e385c104c20fd41f68369072a15cc0928619006e184c1d68114806f152c0098f8d000e0fb41ca83f50bce170c2958381014a3eb43ad807b02f61e0c3c388150fce18e455c897f15820c8c55940338b86265a00ac37d13990036006854b1f1a004e00385c30ef9003600385c30efa004c006801b006d00360098015000e151c2a585c30a820e0400b80250066043420a804f006e27347348395073a0d8405385c70cf206140f9800c806f0ddc78240338a96273400985410b86001c00a8025083a151c00b8435026a0e047f48708804b07040dd83770199004e2a58017004a05444e6812f000e00940a8854b039206ec1bb80150a8e170c2a0801700263ab421a81170e11004e4e681c1002635cc1c28397082e013c11483610172117414f875a804b005400385470b86005c20f841b086a013c012809d06c10096003841f0a8e106c08680170d921ae42a08025073e04d40fa40258702005c2e1854b000e005420d841f0a8e013c21a89cd0cce3f9c0e8401586aa02242e1801502e2097200ac0070a8e152c2a08017002a3c6c2ba8205072e273200ac5c30b55001e0198007002a151c2a585c30a82087400b85ad0b8e170406d80030086156401280371b2a34ec1e8884b0d1a3612012c5591b2238845d9874b0ff604ec012868304e500ce2e180331b2238841288df2806700cc01bd0df000d00ce2e18007045a16b466f8d951b2e00dc42984c30ced001e00a85c31c0a00540038d86802b00541ad85c3010d00561ad805b002a0f4c02680330b86005c2a38541043a171c2e080a301fa36341be854b02020fdc2254101802a040402d85cd009a0df400b85410a8e171c2e080a306a215742e183d30bce21441c787bf0e520b740198ea481470f5c54a80a2802b151c2a08017002a170c00b805b0bce214471e85470a820d442ae8d471a9e424c6a2405b80b60df46df405b87c6170c1ad8d34809b08b471e810700b6013466b405b845a340a026c5c3045a049c1ab8547009a0f5c68083ad0d0e13c467c8cf70b9a016a093c22d0b8620c2083c22d0b8607dc418401587ae3a1400a85c70b82028e051826f03ea154420681c481fb03f469582531c2503f6231874f0e4e1d1c3da8453078211ec74c40db87ce152c0b9823a81670bb4058c8551d7902262a58547217102160e3821680c70154017806305063edc77d8089010a041c4cb408580c609fc72e8fb7010a18247a582a7052a3b6c77d81130112184437780b301b60d6c7928017030e0b3c4cb809d018200b407e8121024e06340588d910572361a058c2511c0a02c428f41279be634cc6f541219a76353c1288d4081b7036c08ccaf1132d021604280a4820f3ecc3e0400180020862062c001018903ee00081b681db000438840e780021ad2052c0630c263bec05281730e5d02c66a783d11c41029604480630c120154070827f0506) (q (ReplayFast.packedGroup 6 0x299403c82cd0fbe1de43b985e70101020e0418035156e004c5588abf08e629fc1698f588107018c004897d006a2adc53f86eb00262ac44fc8d2302da159a01ac035010627e47768a7f1f020dfc4be83751526032431d4083815200d455e8eed14fe26dc0ee8c2d0f0e1c7c0418eb10135020e01a8abd1dda29fc4db81dd185a1e1c0f58f8105b2020c0ac8375152603240f081350109020e1ba89b700ee28dc01a8abd1dda29fc0ee8c2d0f0e07ac7c082d9152603240f08099043e050414c8a54806b11044ad801315620fa44db8a7f006a2afc022c0a501462a4a01ac60700a9004e0098035157e021c42e8044806b020c3398034808b02a4009808714fe1b7c82c87870e3e0b644fc81d501060dd454980c900d22aa41d689171232005c4db80450286027c317863f01f6426c75880ad015e06e40b58169031228dc0398701073629943c687f70b760c2c29183510692150c72640879dda020a009c0a90026020a022cabd0db226dc0ed8917123229fc82c84e70f061e2403b80448027038455f89ad002602ac04e8a7e810702a4071838301062afc0548ab7014201bc4fc40838106021c53f40838166020c1698abe81072adc33987dd01062af2059cab7161602cc05a8abf068a41541ca8aa9085a26da05ac0b301522adc0f186eb05e21e1c3f38967014227e2059c0a901c60e0a054c00912f902964fc81d308f605b436f82d5137e00243c3897d0e3e03244038eb102ae051a051c1dd0dbe1a0c174885d05e21e1c4fc87e712ce0dd455b409f8dbe1a0c174885d001225f44e8809f01922a4a04fc1dd0dbe1a0c174885d05e21e1c39b89f9055e0dd455b848103321aa4532409d85a61b7c4e880c901370dd454940998236055c042409583c63f347584085815603940d0816701f5016e00880071f720d547b440098022016c00486090c260dfc50c850080b7002402ac0110d4900261bf800907022adc004805500560dfc2f8837906fe39cc02d40098056002202dc50d14fa0dfc6a6859115210026004805506fe143402d808506f2026404a82d304da27ba04cc4dd04da2a5a04ac48105aa0252042c9e7010a2a0a02dc38100aa08e455f838100b500261bf8381001215f455b8055070229fc02dc2d31eb212044fc40098dae0ac402a805b06fe27f426e8a830bf60adc587800905ba108c04f8ac10c1e2b8204bcab708660162047c0d1015100766ca8e291c4a00746a7408ba08a09fc31540898e062c7a041c271136d00ce0088708802b016c1418015004a000c247821d053e00cc309800b0c5a052a019c003091e0a7c10e805b0506005426e814a802b000c32a84ff0066145c28d84af002e0a0c0318133002a17740d3907f010602947ef838280e3170400b826480af108c11a40458e5a1f1440a805d1656015c022405383c6083a022c6df05b242ac20481050c3613ac82485110bd21fdc38387030e8a0ce43d6859501cd00c63cf8776805f1374022803100a610044f34011805e0d74008807080170aa40058e0081070d541b9407988e6025a037c4810111019e36c81d3010610dc0a4405d83ba0584616405193760df4006c00d130200ac55d82711505003655d8437001a092c541400d853e2aec21b8a3b00ee038c0458cfa8007170c384899700ba18c4012877d06b6171c006859f0702001c1be8377217e000c17a8fa7054d000e31880170a3a0144001875d0d4a0b6c1fa8aa280bb265c033805c80d719ac10d405f9fe2409201ac6130d41009e77f800f1fe5006e00790f0802707a40bc82bb0346003e007819d033608f400b806a801f006c0258355001e004c0ce835d04fa04d409582a3004e12dc35d8e6d0b420462013c01703360674025845b132e0274079401b80260d743be400f83362654009811306b604d414181bf001d004e013801b0892066c4ca801b0cae009c00b801306b60d541d382a300f1006e00d8027817e0bb200dc0170336006c05180b5032e04c200dc04b002e017c095806f011e004c01a801703360674025811d01b20df400d8027045d023e776843f04fa005c0cd819d054e0b0c0a9823d013604c2037c04b0336005c0ce844d0172053c08e800507060374098405f8172053a01ac04b002e066c0ce80b9029e133c08e4025804a197c01385c30195009632f8027000e06b42e3805b0b82005c02e84af006a13fc14180250512023c20385dd04fe0eb408181c309de13d201ac0270b860e0432f8423006a0ddc38480ab0d4a0b6c54b89811576155c560403586fa009e02f865f006a009c017405f932e197c02e80c1017a265c32f8035004e441c5ce805d1fea0e0c25a82db00de098c7d2822301ae1c241aa85bb0166017c13180b7023a1b4404c8284816f397442a80b68167045c17680c302a21122037c0350cbe009c5ce8ff5070612d405e8997220e005c02e826b00de03340598708819b0b6c384804f0bba0d5476488550b7602de05b8aa2806b197c2aa821d173a0aac14180350e12033413f835b04d60a7c0a581c30bba13ba01ac2ab006a09da066c65f0197017408840c18c621c22059c4cf016502f64cb865f220e2e7402e86a509fe1c2431883dd1fea03547da8382817703d480040a583820292051c1bb01450136374804c8133070c04c4069887601a205bc86d07e9029e17c82fc814b05d40b140a38392) (ReplayFast.packedGroup 6 0x31c16f807500be076c0048abb00d20a6455a8a57048205043e48029043e03b4275816d02c900360098ac10006001c2c9803503fe1dfc769881f0f0620543b68fed0dd2031c02f81db12460a6452b824102821f2410380010bda087c062856303f1001e02f800705462b02003c003001a2a0c0048abb09f2005c00389fc802f000c2988035001a2a0c0ff8783102a1db4396807300be01dc00b849b0532295c30e8241051a345c85387130c99005e0a0802e801b0a7c02f400980120a8400640138546017a006c00915060a8c1258719084626ec004805f002500262508009001a005a004ca571582128400d8a490012080c5f889ba8037128400d800d8846003200dc00306d600d200bc03500062b0441187eb0f12078c7618067150614cc14e8a3a8027004c0a680030dce128401a81db0022100476180e90ed602543c180ab036a031c54b872d1492057c08d819113fa1d94846810b1cd20ca400d83f506c20d1c00b401b86260c544048045005a0d1c11b801a8027000c373816f155a092c7c48a83054a017a003c06300262b04776806315060dd4003400f83ba0bcc3c1872d0c0a1daa003c0630026003c00f81eb000600d40ee82f30f0a20043bf8ed30f0e1ecc38f87830eda1f1416c8923123e001c54b821d01923ac415a83031eae42b40f0807500e60c64298852d0ab6093404c809104b600741048aad014e345c09e8a570d2e008200fc063137500762178143020a095c386802080270a8c0318eed0536000c5418a3b006a295c4dd80570ee9000e00180128037000c04740098006002200cc003153d003e001804c800f000c0294005800a1c24007804b0076265a002c04f000a389400a8d4f028a009a002c04f1c0a365400282bd094d00166a78113000a386c2578e25000e0124705821d039a36546e0803f003600644088bed084e129200dc113000a386c257821d04fe007200ccd4f1b2a00fc0e68dc10226001470d84af1c4a001c0248e0b043a37a44088bed050e02243a34007822608740034005895e044c10e8d4f1c4a365401f8f99009e0012003cd95094e3812002ce051a9e01040128e250ed20c32001c03300060df400c80050df601940f4801f000e006c023802280333eac002c005000e00641534067900a2fd4359863c8037006c51d4065802203da02fc9bb147601dc01a40098012187a02dc00900d9016600480b080930024024405380121c82028c00910a9011e0048b32802f005c2cd4045802e138a01dc009011900b600b802c806b00244c040278022365470280271c4100be14c8a56805700447bf40278022009c71485b10f261f643fa87970e523e1410e82db1bee04dc0c990e3091a10dc089877d004a0dc2013cf85043a13ec008827f002a04840fd851f004e094407f82b8804f044c679402380223ee401d401f80221a943778017098e000c109401986fa006200dc00912e227540378a34803300640038009052e28a44b98a7d004e26a403b801f00350036560800d1375007e59e87e50e3a017a00dc29b15010066003800905d2006400f802306fa28d44bd89b500ee006c38e878505e60a6c03d401f8032001c004837d146a25ec4da807706ee2a440648e0f00c62aea00dceb1008d0066125842300360064125801b09420044015401b80121bac00d84a1000e0a6c200824b08e6108c7c689cd06ee3a5c5478979003e10a200dc01b130100ae7bf89cc8033004400b80710031006e0038a3b06ee2a5c064909b1375001e00d800705a60874008870906b61dda003c37d0546006c003806315822aec125842300a1001e00380111f72006c1748017070200bc37787568037006c14f802b07020df4017402b86ee0e0400d829f12e629dc064837d14fa009c1518a8115061b6401a8a790056207402980ab207100d636c880d0bd617e423e86ad07fe0954029402b80b640e2013c1db1351006e00882ac8027009c0338013136e00ac55e801b157e009c07089f90022135c55881af153d00ae00d8abf004e03844fc801109ae2ac40b68013153e11e44db811f054218248488a7f0cea0bac1638a64804f006c55f80111ee226dc55b81df00262a7c219801b157e004455e844d0d8a009c53f80971d86126432d84710f0627e455486a515620c144a48f8b14aa0e8404540278026113454f89b7156e10cc03e829f146e155474a401b936e004c54f801b156e10cc0ef8c5308fa1f8c02c872d00560a8414f829712fa2af451b8a5500ee357a00dc9b70036108c0328a7f03ba1b7c17987830e5a009c55e82a305360dfc51b8a5512fa01dc0f24027936e006c211806514fe077436f82f30f021ff402281eb004e2994164866b00262a7c2f580d3006a11dc00790f1156101964db8013153e0a84015829f052e2af44be8a3714aa1b642f581db00ee21da022c013153e27e41778066803726dc0098a9f00362ac423b8065008a019e7768a7e80cb004c54f81eb0eea009c55e83e914ca17ac0358a7e803726dc0098a9f07d229fc0328abd101e27e400d89ac80cb0fa453f86df06ea2a4c4db82a306fe28dc03f897c806b004c54f89ad01c22ac455f847700c9004e00989f9010600d455b801105420a5c7bf8abd136e29540338abe8027004c0318abe8027002401a8ab7136e077c0098ab108e619a404181e912fa04d41508ff3163a))) (q (q (ReplayFast.packedGroup 3 0x7fc3c1876d000e076c560842f001e295c0a087c91a2e080c0008a4904123fd415a8a96800300d400181ff0efe1ba416c8593018e3fb400080ed0462031433181670582299a007c299001300d4001800d150607fc3c3871f03b6017c7588a9700120dd455d400d800e108c00483e91575001e003800d00060a8401c803503b6000c14f82a1052e28ec5608a570a662f72006c007006a000c54186e9001d001e02f8007053e2a0a003c007006a01cc491891f00061ba40ff87830f8a20540098ac1001a005c556810500ba024c12b90ab0b9a3d8c3474017801a2a8c0098ac10006001c01a81ff0efe1e0c40a876d0dd2) (ReplayFast.packedGroup 2 0x4400280190af60484006801504fe00c41128515057e217a006c01100c600ac02c8121000a00642bd85f5001a00c412881931b0e337c09189d700c60a7c01b8fb51109003600a8054801336440218d3b1b0e337c6c98d8907a225341884007932e016c3844001937600241518009043a00d4001800d1506)) (q (ReplayFast.packedGroup 1 0x240088063000d0026008870900c6011c05d805500c600ac02c805100220014006800b00c20094822803d07ee002412887ce801b0154031802b00b2) (ReplayFast.packedGroup 0 0x88005000e00042be8002800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23063 : (runProg 6 (evenMask 217) (s23063,get4 s23063 0) p23063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h76 h82 h88 h90 h92 h94 h100 h102 h104 h110
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23063 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z888 u26 26),Z5168,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2204,(R (R Z6296 u24 24) u88 88),Z2204,Z2204⟩,⟨(R u90 Z2998 90),(R (R (R Z7527 u24 24) u88 88) u110 110),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z179,Z4140,Z179,Z179⟩,⟨(R u90 Z1324 90),(R (R Z5715 u36 36) u100 100),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2364,Z6568,Z2364,Z2364⟩,Z3175⟩,⟨⟨(R u1 Z415 1),Z4550,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5872,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2570 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3317⟩,⟨⟨(R u79 Z659 79),(R (R Z4867 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6120,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2781,(R Z7200 u82 82),Z2781,Z2781⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z974,(R (R Z5248 u36 36) u100 100),Z974,Z974⟩,⟨Z2241,(R (R Z6382 u24 24) u88 88),Z2241,Z2241⟩,⟨(R u127 Z3045 127),(R (R (R Z7562 u24 24) u88 88) u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4188,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R (R Z5772 u36 36) u100 100),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2454,Z6623,Z2454,Z2454⟩,(R (R Z3226 u94 94) u110 110)⟩,⟨⟨Z481,(R (R Z4586 u36 36) u100 100),Z481,Z481⟩,⟨(R Z1788 u36 36),(R (R Z5973 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2633 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3399⟩,⟨⟨(R Z719 u110 110),(R Z4930 u76 76),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z2122,Z6163,Z2122,Z2122⟩,⟨(R u127 Z2846 127),(R Z7254 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4010 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1075,Z5297,Z1075,Z1075⟩,⟨Z2280,Z6416,Z2280,Z2280⟩,⟨Z3099,(R Z7730 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u102 Z291 102),Z4348,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1497 u94 94),(R (R Z5788 u36 36) u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2515 49),(R Z6695 u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z518 15),Z4674,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1896 u38 38),Z6022,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2680,(R (R (R Z7084 u24 24) u88 88) u94 94),Z2680,Z2680⟩,Z3464⟩,⟨⟨(R u79 Z747 79),(R Z5041 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2146,(R Z6203 u82 82),Z2146,Z2146⟩,⟨(R u104 Z2891 104),(R (R Z7318 u24 24) u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4082 u36 36) u76 76) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1168,(R (R Z5665 u36 36) u100 100),Z1168,Z1168⟩,⟨Z2339,(R Z6527 u94 94),Z2339,Z2339⟩,⟨Z3118,(R Z7839 u110 110),Z3118,Z3118⟩⟩,⟨⟨Z349,Z4470,Z349,Z349⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5848,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2537 113),(R (R Z6753 u82 82) u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u63 Z3269 63)⟩,⟨⟨Z587,Z4722,Z587,Z587⟩,⟨(R (R u102 Z1975 102) u110 110),Z6072,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u49 Z2717 49),Z7131,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3540⟩,⟨⟨(R u15 Z766 15),Z5124,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2172,Z6256,Z2172,Z2172⟩,⟨(R u113 Z2956 113),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3842,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z940,Z5176,Z940,Z940⟩,⟨Z2214,Z6344,Z2214,Z2214⟩,⟨(R u90 Z3004 90),(R (R Z7534 u24 24) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4150 u36 36) u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1355,Z5748,Z1355,Z1355⟩,⟨(R Z2372 u38 38),(R Z6587 u110 110),(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3195⟩,⟨⟨(R u65 Z434 65),(R (R Z4563 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5918,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2593 u82 82),Z6842,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3321⟩,⟨⟨Z680,Z4890,Z680,Z680⟩,⟨Z2096,Z6132,Z2096,Z2096⟩,⟨(R u102 Z2793 102),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 Z1005 92),(R (R Z5258 u36 36) u100 100),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2246,(R (R (R Z6387 u24 24) u88 88) u110 110),Z2246,Z2246⟩,⟨(R u127 Z3061 127),(R (R Z7566 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z244,Z4210,Z244,Z244⟩,⟨Z1447,(R (R Z5776 u36 36) u100 100),Z1447,Z1447⟩,⟨(R Z2475 u40 40),(R Z6659 u110 110),(R Z2475 u40 40),(R Z2475 u40 40)⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z485 u26 26),Z4628,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1809,(R Z5987 u94 94),Z1809,Z1809⟩,⟨Z2645,(R (R Z6949 u24 24) u88 88),Z2645,Z2645⟩,Z3420⟩,⟨⟨(R (R Z723 u94 94) u110 110),(R (R (R Z5002 u36 36) u76 76) u100 100),(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨Z2134,(R Z6172 u82 82),Z2134,Z2134⟩,⟨(R u127 Z2852 127),(R Z7278 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4032,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1084 22),(R (R Z5472 u36 36) u100 100),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6435 u110 110),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u92 Z3106 92),(R Z7759 u110 110),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u15 Z309 15),Z4424,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1504,Z5824,Z1504,Z1504⟩,⟨(R u113 Z2525 113),Z6712,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z531 15),Z4686,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u102 Z1905 102),(R Z6035 u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2688,(R (R Z7090 u24 24) u88 88),Z2688,Z2688⟩,Z3489⟩,⟨⟨(R u79 Z751 79),(R Z5049 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2150,(R Z6215 u82 82),Z2150,Z2150⟩,⟨(R Z2907 u88 88),(R (R Z7401 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4098 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1179 u88 88),Z5688,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2343 u110 110),Z6536,(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u63 Z3127 63)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4492,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1606,Z5857,Z1606,Z1606⟩,⟨(R u49 Z2542 49),Z6766,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z619 15),(R Z4740 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1996,Z6084,Z1996,Z1996⟩,⟨(R u113 Z2731 113),Z7158,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3572⟩,⟨⟨(R u79 Z787 79),Z5141,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2182,Z6272,Z2182,Z2182⟩,⟨Z2966,(R (R Z7499 u24 24) u88 88),Z2966,Z2966⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z961,Z5186,Z961,Z961⟩,⟨Z2223,(R (R (R Z6360 u24 24) u88 88) u94 94),Z2223,Z2223⟩,⟨(R u90 Z3009 90),(R (R (R Z7553 u24 24) u88 88) u110 110),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u1 Z201 1),Z4166,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u92 Z1369 92),(R (R Z5764 u36 36) u100 100),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6596,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3199⟩,⟨⟨(R u65 Z447 65),(R (R Z4572 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1737 u38 38),Z5955,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2597 49),Z6871,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3327⟩,⟨⟨Z689,(R (R (R Z4911 u36 36) u76 76) u100 100),Z689,Z689⟩,⟨Z2108,Z6140,Z2108,Z2108⟩,⟨(R u63 Z2814 63),(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3886,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R (R Z5271 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2254,(R (R Z6394 u24 24) u88 88),Z2254,Z2254⟩,⟨Z3073,(R Z7692 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u22 Z261 22),Z4240,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1467,(R (R Z5780 u36 36) u100 100),Z1467,Z1467⟩,⟨(R Z2479 u40 40),Z6668,(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u90 Z502 90),Z4650,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z1814 u100 100),Z5992,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2658,(R (R Z6956 u24 24) u88 88),Z2658,Z2658⟩,Z3439⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2138,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2138,Z2138⟩,⟨(R Z2880 u40 40),(R (R Z7289 u82 82) u110 110),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3680⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4042,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u22 Z1094 22),(R (R Z5611 u36 36) u100 100),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2300,(R Z6496 u94 94),Z2300,Z2300⟩,⟨(R u92 Z3110 92),Z7767,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u79 Z328 79),Z4440,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u22 Z1514 22),Z5833,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2529 113),(R (R Z6717 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z556 79),Z4700,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6044,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2696 u100 100),(R (R Z7094 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3496⟩,⟨⟨(R u79 Z757 79),(R Z5055 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2154,(R Z6223 u82 82),Z2154,Z2154⟩,⟨(R u49 Z2929 49),(R (R Z7408 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3735⟩⟩,⟨⟨⟨Z141,(R Z4108 u76 76),Z141,Z141⟩,⟨(R Z1259 u26 26),Z5698,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2349,Z6548,Z2349,Z2349⟩,(R u127 Z3152 127)⟩,⟨⟨(R u104 Z383 104),Z4502,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1630 u24 24),Z5863,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2546 49),(R (R Z6793 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3293 127)⟩,⟨⟨Z643,(R (R Z4774 u36 36) u100 100),Z643,Z643⟩,⟨(R u104 Z2009 104),Z6095,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2743 113),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3578⟩,⟨⟨(R u79 Z794 79),(R (R Z5150 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2186,(R Z6280 u110 110),Z2186,Z2186⟩,⟨(R Z2988 u26 26),(R (R (R Z7517 u24 24) u88 88) u94 94),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z967,Z5190,Z967,Z967⟩,⟨Z2236,(R (R Z6367 u24 24) u88 88),Z2236,Z2236⟩,⟨Z3018,(R (R Z7558 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z221 65),Z4176,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R (R Z5768 u36 36) u100 100),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6611,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3208⟩,⟨⟨Z455,(R (R Z4579 u36 36) u100 100),Z455,Z455⟩,⟨Z1765,(R Z5964 u82 82),Z1765,Z1765⟩,⟨(R u113 Z2622 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3380⟩,⟨⟨Z695,(R Z4918 u76 76),Z695,Z695⟩,⟨Z2113,Z6152,Z2113,Z2113⟩,⟨(R u127 Z2834 127),(R (R Z7245 u82 82) u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3980,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1070 u86 86),(R (R Z5275 u36 36) u100 100),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2264 u36 36),(R (R Z6400 u24 24) u88 88),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R Z3093 u28 28),(R (R Z7719 u94 94) u110 110),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4330 u36 36) u100 100),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1491,(R (R Z5784 u36 36) u100 100),Z1491,Z1491⟩,⟨(R u49 Z2509 49),Z6679,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z507 u76 76),Z4662,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1886,Z6012,Z1886,Z1886⟩,⟨(R Z2671 u36 36),Z7029,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3458⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5019 u36 36) u76 76) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2142,(R Z6195 u82 82),Z2142,Z2142⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z7309 u24 24) u88 88) u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4074 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1151 u24 24),Z5647,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2314,(R Z6512 u94 94),Z2314,Z2314⟩,⟨Z3114,Z7807,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z341 79),Z4456,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5842,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2533 113),Z6738,(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u63 Z3265 63)⟩,⟨⟨Z574,Z4712,Z574,Z574⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z6058 u94 94),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2700,(R Z7122 u94 94),Z2700,Z2700⟩,Z3528⟩,⟨⟨(R u15 Z762 15),Z5069,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2165,(R (R Z6238 u24 24) u88 88),Z2165,Z2165⟩,⟨(R u113 Z2946 113),Z7478,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3746⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4120 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u90 Z1268 90),(R (R Z5710 u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2355,(R Z6556 u110 110),Z2355,Z2355⟩,(R u127 Z3163 127)⟩,⟨⟨(R u104 Z397 104),(R (R Z4516 u36 36) u100 100),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5868,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2550 49),(R (R Z6800 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z648 79),(R (R Z4863 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6108,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2753,(R Z7187 u82 82),Z2753,Z2753⟩,Z3595⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5154 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2191,Z6288,Z2191,Z2191⟩,⟨Z2992,(R (R (R Z7521 u24 24) u88 88) u94 94),Z2992,Z2992⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,Z5173,Z917,Z917⟩,⟨Z2210,(R Z6306 u94 94),Z2210,Z2210⟩,⟨(R u90 Z3001 90),(R (R Z7528 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z188 u76 76),Z4142,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R (R Z5716 u36 36) u100 100),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2367,Z6572,Z2367,Z2367⟩,Z3177⟩,⟨⟨(R u1 Z423 1),(R (R Z4560 u36 36) u100 100),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5882,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2572 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3318⟩,⟨⟨(R u79 Z660 79),Z4879,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6125 u94 94),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u102 Z2782 102),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z980,Z5251,Z980,Z980⟩,⟨Z2242,(R (R Z6383 u24 24) u88 88),Z2242,Z2242⟩,⟨(R u127 Z3049 127),(R (R (R Z7563 u24 24) u88 88) u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4202,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R (R Z5773 u36 36) u100 100),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨Z2466,Z6624,Z2466,Z2466⟩,(R (R Z3227 u94 94) u110 110)⟩,⟨⟨(R Z482 u26 26),(R (R Z4587 u36 36) u100 100),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1789 u36 36),(R (R Z5974 u24 24) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2634 113),(R Z6935 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3412⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R Z4933 u76 76),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨Z2130,Z6164,Z2130,Z2130⟩,⟨(R u127 Z2847 127),(R Z7255 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4012 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1081 22),Z5303,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z2289 u100 100),Z6420,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3100,Z7754,Z3100,Z3100⟩⟩,⟨⟨(R Z294 u86 86),Z4352,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1499,Z5818,Z1499,Z1499⟩,⟨(R u49 Z2518 49),(R Z6697 u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z519 15),Z4676,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1897,Z6023,Z1897,Z1897⟩,⟨Z2682,(R (R Z7085 u24 24) u88 88),Z2682,Z2682⟩,Z3465⟩,⟨⟨(R u79 Z748 79),(R Z5043 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2147,(R Z6204 u82 82),Z2147,Z2147⟩,⟨(R u104 Z2897 104),(R Z7350 u94 94),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4084 u36 36) u76 76) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1171,(R (R Z5668 u36 36) u100 100),Z1171,Z1171⟩,⟨Z2340,(R Z6528 u94 94),Z2340,Z2340⟩,⟨Z3124,(R Z7844 u110 110),Z3124,Z3124⟩⟩,⟨⟨Z353,(R (R Z4474 u36 36) u100 100),Z353,Z353⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5849,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2538 113),(R Z6761 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u63 Z3270 63)⟩,⟨⟨(R Z588 u28 28),Z4724,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1977,Z6079,Z1977,Z1977⟩,⟨(R u49 Z2718 49),Z7132,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3553⟩,⟨⟨(R u15 Z767 15),(R (R Z5128 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2176,Z6260,Z2176,Z2176⟩,⟨(R u113 Z2958 113),(R (R Z7491 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3847,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z941,Z5177,Z941,Z941⟩,⟨Z2217,Z6348,Z2217,Z2217⟩,⟨Z3005,(R (R Z7537 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4152 u36 36) u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1356,(R (R Z5761 u36 36) u100 100),Z1356,Z1356⟩,⟨(R Z2373 u38 38),(R Z6588 u110 110),(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3196⟩,⟨⟨(R u65 Z437 65),(R (R Z4564 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5930,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2594,Z6845,Z2594,Z2594⟩,Z3324⟩,⟨⟨Z684,Z4897,Z684,Z684⟩,⟨Z2104,Z6135,Z2104,Z2104⟩,⟨(R u102 Z2796 102),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1006,Z5261,Z1006,Z1006⟩,⟨Z2248,(R (R (R Z6388 u24 24) u88 88) u110 110),Z2248,Z2248⟩,⟨(R u127 Z3063 127),(R Z7583 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z247,(R (R Z4214 u36 36) u100 100),Z247,Z247⟩,⟨Z1452,(R (R Z5777 u36 36) u100 100),Z1452,Z1452⟩,⟨(R Z2476 u40 40),(R Z6660 u110 110),(R Z2476 u40 40),(R Z2476 u40 40)⟩,(R u63 Z3236 63)⟩,⟨⟨(R u90 Z491 90),Z4632,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1811,(R Z5988 u94 94),Z1811,Z1811⟩,⟨Z2647,(R (R Z6953 u24 24) u88 88),Z2647,Z2647⟩,Z3432⟩,⟨⟨(R u15 Z727 15),(R Z5008 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2135,(R Z6176 u82 82),Z2135,Z2135⟩,⟨Z2855,(R (R Z7283 u82 82) u110 110),Z2855,Z2855⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4034,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1085 22),Z5495,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6436 u110 110),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u92 Z3107 92),Z7762,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u15 Z315 15),Z4426,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u22 Z1508 22),Z5826,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2526 113),Z6713,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z550 79),Z4688,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u102 Z1906 102),(R Z6036 u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2691,(R (R (R Z7091 u24 24) u88 88) u110 110),Z2691,Z2691⟩,Z3491⟩,⟨⟨(R u79 Z752 79),(R Z5051 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2151,(R Z6216 u82 82),Z2151,Z2151⟩,⟨Z2912,(R (R Z7402 u24 24) u88 88),Z2912,Z2912⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4100 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1180 u88 88),Z5689,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2344 u110 110),Z6539,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u63 Z3128 63)⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4496,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1627 u24 24) u28 28),Z5858,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u49 Z2543 49),(R Z6768 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z621 15),(R Z4747 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z2001 u40 40),(R Z6087 u110 110),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2732 113),(R Z7159 u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3574⟩,⟨⟨(R u79 Z788 79),Z5144,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2183 u110 110),Z6275,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2977,(R (R (R Z7512 u24 24) u88 88) u94 94),Z2977,Z2977⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z964,Z5187,Z964,Z964⟩,⟨Z2224,(R (R Z6362 u24 24) u88 88),Z2224,Z2224⟩,⟨(R u90 Z3010 90),(R (R Z7555 u24 24) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u1 Z211 1),Z4168,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u92 Z1375 92),(R (R Z5765 u36 36) u100 100),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6600,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3200⟩,⟨⟨(R u65 Z449 65),(R (R Z4574 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u102 Z1755 102),Z5959,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2598 49),Z6873,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3328⟩,⟨⟨Z690,(R Z4914 u76 76),Z690,Z690⟩,⟨Z2109,Z6147,Z2109,Z2109⟩,⟨(R u63 Z2815 63),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3974 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1025 22),(R (R Z5272 u36 36) u100 100),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2255,(R (R Z6395 u24 24) u88 88),Z2255,Z2255⟩,⟨Z3079,(R (R Z7693 u94 94) u110 110),Z3079,Z3079⟩⟩,⟨⟨(R Z269 u38 38),Z4242,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1470,(R (R Z5781 u36 36) u100 100),Z1470,Z1470⟩,⟨(R u104 Z2497 104),Z6672,(R u104 Z2497 104),(R u104 Z2497 104)⟩,(R u63 Z3241 63)⟩,⟨⟨Z503,Z4652,Z503,Z503⟩,⟨(R Z1815 u100 100),Z5996,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2665,(R (R Z6957 u24 24) u88 88),Z2665,Z2665⟩,Z3445⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2139,(R Z6184 u82 82),Z2139,Z2139⟩,⟨(R Z2881 u24 24),(R Z7291 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3686⟩⟩,⟨⟨⟨Z88,(R Z4050 u76 76),Z88,Z88⟩,⟨(R u22 Z1095 22),(R (R Z5613 u36 36) u100 100),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2303,(R Z6500 u94 94),Z2303,Z2303⟩,⟨Z3111,Z7768,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z331 79),Z4444,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u22 Z1515 22),Z5838,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2530 113),(R Z6720 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u79 Z557 79),Z4704,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z6046 u24 24) u88 88),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z2697 u100 100),(R Z7118 u94 94),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3498⟩,⟨⟨(R u15 Z759 15),(R Z5056 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2155,(R Z6227 u82 82),Z2155,Z2155⟩,⟨(R u49 Z2932 49),(R (R Z7409 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3739⟩⟩,⟨⟨⟨Z146,(R Z4110 u76 76),Z146,Z146⟩,⟨(R Z1260 u26 26),Z5702,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2351,Z6551,Z2351,Z2351⟩,(R u127 Z3153 127)⟩,⟨⟨(R u104 Z386 104),Z4504,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R (R Z1631 u24 24) u28 28),Z5864,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u49 Z2547 49),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z645 79),(R (R Z4849 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2029,Z6096,Z2029,Z2029⟩,⟨(R u113 Z2744 113),(R (R Z7177 u82 82) u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3589⟩,⟨⟨(R Z810 u76 76),(R (R Z5151 u36 36) u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z2187 u110 110),Z6283,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z2989 u26 26),(R (R (R (R Z7518 u24 24) u88 88) u94 94) u110 110),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z969,(R (R Z5212 u36 36) u100 100),Z969,Z969⟩,⟨Z2237,(R (R Z6368 u24 24) u88 88),Z2237,Z2237⟩,⟨(R u63 Z3024 63),(R (R Z7559 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4178,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R (R Z5769 u36 36) u100 100),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6612,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3214⟩,⟨⟨Z459,(R (R Z4580 u36 36) u100 100),Z459,Z459⟩,⟨Z1783,Z5967,Z1783,Z1783⟩,⟨(R u113 Z2623 113),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3392⟩,⟨⟨Z702,(R Z4919 u76 76),Z702,Z702⟩,⟨Z2115,(R Z6155 u110 110),Z2115,Z2115⟩,⟨(R u127 Z2837 127),(R (R Z7246 u82 82) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3998,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1071 u86 86),(R (R Z5276 u36 36) u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2269,(R Z6408 u94 94),Z2269,Z2269⟩,⟨(R Z3094 u28 28),(R Z7726 u94 94),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨Z284,(R (R Z4332 u36 36) u100 100),Z284,Z284⟩,⟨(R Z1494 u94 94),(R (R Z5785 u36 36) u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2510 49),Z6684,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3250 127)⟩,⟨⟨Z512,Z4664,Z512,Z512⟩,⟨(R Z1892 u38 38),(R Z6015 u110 110),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2672 u36 36),(R (R (R Z7039 u24 24) u82 82) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3460⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2143,(R Z6196 u82 82),Z2143,Z2143⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7315 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4076 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),(R (R Z5653 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2317,(R Z6516 u94 94),Z2317,Z2317⟩,⟨(R u92 Z3115 92),(R Z7814 u110 110),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u79 Z343 79),Z4458,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5843,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),Z6742,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3266 63)⟩,⟨⟨Z576,Z4714,Z576,Z576⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6063,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u49 Z2706 49),(R Z7123 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3536⟩,⟨⟨(R u15 Z763 15),Z5071,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2166,(R (R Z6240 u24 24) u88 88),Z2166,Z2166⟩,⟨(R u113 Z2952 113),(R Z7479 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3749⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4122,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1287,(R (R Z5712 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2358,Z6559,Z2358,Z2358⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z400 u88 88),Z4538,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5869,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2551 49),(R (R Z6801 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z656 79),(R (R Z4864 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 Z2066 104),(R (R Z6115 u24 24) u88 88),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u22 Z2766 22),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3596⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5155 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2197,Z6292,Z2197,Z2197⟩,⟨Z2994,(R (R Z7522 u24 24) u88 88),Z2994,Z2994⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3831,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,Z5174,Z922,Z922⟩,⟨Z2211,Z6312,Z2211,Z2211⟩,⟨Z3002,(R (R Z7529 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4144,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z5735,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R Z2369 u38 38),Z6580,(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3191⟩,⟨⟨(R u1 Z424 1),(R (R Z4561 u36 36) u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5890,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2573 113),Z6815,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3319⟩,⟨⟨Z669,Z4884,Z669,Z669⟩,⟨Z2083,(R Z6127 u94 94),Z2083,Z2083⟩,⟨(R u102 Z2787 102),(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z986,Z5254,Z986,Z986⟩,⟨Z2243,(R (R Z6384 u24 24) u88 88),Z2243,Z2243⟩,⟨(R u127 Z3050 127),(R (R Z7564 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4206,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u92 Z1438 92),(R (R Z5774 u36 36) u100 100),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨Z2467,Z6628,Z2467,Z2467⟩,(R (R Z3228 u94 94) u110 110)⟩,⟨⟨(R Z483 u26 26),(R (R Z4588 u36 36) u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1791,(R (R Z5975 u24 24) u88 88),Z1791,Z1791⟩,⟨(R u113 Z2635 113),Z6944,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3417⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R Z4935 u76 76),(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨Z2131,Z6168,Z2131,Z2131⟩,⟨(R u127 Z2849 127),(R Z7256 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4020,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1082 22),Z5308,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6428,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u92 Z3101 92),(R Z7755 u110 110),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨Z300,Z4356,Z300,Z300⟩,⟨(R u22 Z1502 22),Z5819,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2520 49),(R Z6700 u110 110),(R u49 Z2520 49),(R u49 Z2520 49)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z524 15),Z4678,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u102 Z1899 102),Z6028,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2684,(R (R Z7087 u24 24) u88 88),Z2684,Z2684⟩,Z3467⟩,⟨⟨(R u79 Z749 79),(R Z5045 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2148,(R Z6211 u82 82),Z2148,Z2148⟩,⟨(R u104 Z2899 104),(R Z7394 u110 110),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4092 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1176 u88 88),(R (R Z5669 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2341,(R Z6532 u94 94),Z2341,Z2341⟩,⟨(R u63 Z3125 63),(R Z7845 u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z354,(R (R Z4476 u36 36) u100 100),Z354,Z354⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5855,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2539 113),Z6764,(R u113 Z2539 113),(R u113 Z2539 113)⟩,(R u63 Z3271 63)⟩,⟨⟨(R Z590 u28 28),Z4732,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1989,Z6080,Z1989,Z1989⟩,⟨(R u49 Z2719 49),(R Z7133 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3560⟩,⟨⟨(R u15 Z768 15),Z5131,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2177,Z6263,Z2177,Z2177⟩,⟨Z2961,(R (R Z7496 u24 24) u88 88),Z2961,Z2961⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3848,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z949,Z5183,Z949,Z949⟩,⟨Z2218,(R (R Z6352 u24 24) u88 88),Z2218,Z2218⟩,⟨(R u90 Z3006 90),(R (R Z7541 u24 24) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4160,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1364 u28 28),(R (R Z5762 u36 36) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2374 u38 38),Z6591,(R Z2374 u38 38),(R Z2374 u38 38)⟩,Z3197⟩,⟨⟨(R u65 Z441 65),(R (R Z4568 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5934,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2595 49),Z6847,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3325⟩,⟨⟨Z686,(R Z4909 u76 76),Z686,Z686⟩,⟨Z2105,Z6136,Z2105,Z2105⟩,⟨(R Z2801 u86 86),(R (R (R Z7209 u24 24) u82 82) u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 Z1016 92),(R (R Z5269 u36 36) u100 100),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2249,(R (R Z6390 u24 24) u88 88),Z2249,Z2249⟩,⟨Z3068,(R Z7623 u110 110),Z3068,Z3068⟩⟩,⟨⟨Z249,(R (R Z4216 u36 36) u100 100),Z249,Z249⟩,⟨Z1464,(R (R Z5778 u36 36) u100 100),Z1464,Z1464⟩,⟨Z2477,Z6663,Z2477,Z2477⟩,(R u63 Z3237 63)⟩,⟨⟨Z492,Z4636,Z492,Z492⟩,⟨(R Z1812 u100 100),Z5990,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2652,(R (R Z6954 u24 24) u88 88),Z2652,Z2652⟩,Z3434⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2136,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2136,Z2136⟩,⟨Z2859,(R Z7286 u82 82),Z2859,Z2859⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4036,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1086 22),Z5504,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6448,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3108,(R Z7763 u110 110),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4430 u36 36) u100 100),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u22 Z1509 22),Z5828,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2527 113),(R Z6714 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z551 79),Z4692,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1911,Z6040,Z1911,Z1911⟩,⟨(R Z2694 u100 100),(R (R Z7092 u24 24) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3493⟩,⟨⟨(R u79 Z753 79),(R Z5052 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2152,(R (R Z6219 u82 82) u110 110),Z2152,Z2152⟩,⟨(R u49 Z2920 49),(R (R Z7406 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4104 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1181,Z5692,Z1181,Z1181⟩,⟨(R Z2345 u110 110),Z6540,(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u63 Z3140 63)⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4498,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1628 u24 24) u28 28),Z5859,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u49 Z2544 49),(R (R Z6779 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z622 15),Z4757,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z2002 u40 40),(R Z6088 u110 110),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2733 113),(R Z7163 u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3575⟩,⟨⟨(R u79 Z792 79),Z5145,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2184 u110 110),Z6276,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z2979,(R (R (R Z7514 u24 24) u88 88) u94 94),Z2979,Z2979⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z965,Z5188,Z965,Z965⟩,⟨Z2229,(R (R Z6363 u24 24) u88 88),Z2229,Z2229⟩,⟨(R u90 Z3011 90),(R (R Z7556 u24 24) u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u1 Z212 1),Z4172,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1393,(R (R Z5766 u36 36) u100 100),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6607,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3201⟩,⟨⟨(R u65 Z450 65),(R (R Z4576 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u102 Z1756 102),Z5960,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2610 49),(R Z6878 u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3352⟩,⟨⟨Z691,(R Z4916 u76 76),Z691,Z691⟩,⟨Z2110,Z6148,Z2110,Z2110⟩,⟨(R u63 Z2820 63),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3976 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1063,(R (R Z5273 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2258,(R (R Z6398 u24 24) u88 88),Z2258,Z2258⟩,⟨Z3082,(R Z7696 u94 94),Z3082,Z3082⟩⟩,⟨⟨Z275,Z4320,Z275,Z275⟩,⟨Z1471,(R (R Z5782 u36 36) u100 100),Z1471,Z1471⟩,⟨(R u104 Z2498 104),(R Z6675 u110 110),(R u104 Z2498 104),(R u104 Z2498 104)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u90 Z504 90),Z4656,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1817,Z5999,Z1817,Z1817⟩,⟨(R Z2668 u36 36),(R (R Z6958 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3452⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2140,(R (R Z6190 u82 82) u94 94),Z2140,Z2140⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7293 u24 24) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4052 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1096 22),(R (R Z5614 u36 36) u100 100),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2304,(R Z6503 u94 94),Z2304,Z2304⟩,⟨(R u92 Z3112 92),Z7786,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u79 Z334 79),Z4452,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1516,Z5839,Z1516,Z1516⟩,⟨(R u113 Z2531 113),(R Z6731 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3263 127)⟩,⟨⟨(R Z562 u76 76),Z4708,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z6047 u24 24) u88 88),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2698 u100 100),(R Z7119 u94 94),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3505⟩,⟨⟨(R u15 Z760 15),(R (R Z5063 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2156,(R Z6228 u82 82),Z2156,Z2156⟩,⟨(R u113 Z2940 113),(R Z7442 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3742⟩⟩,⟨⟨⟨Z152,(R Z4114 u76 76),Z152,Z152⟩,⟨(R u90 Z1262 90),Z5705,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2352,Z6552,Z2352,Z2352⟩,(R u127 Z3154 127)⟩,⟨⟨(R u104 Z392 104),Z4506,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5865,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2548 49),(R (R Z6796 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z646 79),Z4855,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z6103 u82 82),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u113 Z2745 113),(R Z7178 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5152 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2188 u110 110),Z6284,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z2990 u26 26),(R (R (R Z7519 u24 24) u88 88) u94 94),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,(R (R Z5237 u36 36) u100 100),Z970,Z970⟩,⟨Z2238,(R (R Z6379 u24 24) u88 88),Z2238,Z2238⟩,⟨(R u63 Z3025 63),(R (R Z7560 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4182,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 Z1425 92),(R (R Z5770 u36 36) u100 100),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6615 u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R Z3224 u110 110)⟩,⟨⟨Z460,(R (R Z4584 u36 36) u100 100),Z460,Z460⟩,⟨(R Z1786 u36 36),Z5968,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2624 113),(R (R Z6906 u82 82) u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3395⟩,⟨⟨Z708,(R Z4920 u76 76),Z708,Z708⟩,⟨Z2116,(R Z6156 u110 110),Z2116,Z2116⟩,⟨(R u127 Z2840 127),(R Z7251 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4002,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1072 u86 86),Z5294,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2271,Z6411,Z2271,Z2271⟩,⟨(R Z3096 u28 28),(R (R Z7727 u94 94) u110 110),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u102 Z286 102),Z4340,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1495 u94 94),(R (R Z5786 u36 36) u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2511 49),Z6688,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z513 15),Z4668,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1893 u38 38),(R Z6016 u110 110),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2673 u36 36),(R Z7078 u110 110),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3462⟩,⟨⟨(R u79 Z744 79),(R Z5032 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2144,(R Z6199 u82 82),Z2144,Z2144⟩,⟨Z2886,(R (R (R Z7316 u24 24) u88 88) u110 110),Z2886,Z2886⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4078 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1154 u24 24),Z5656,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2318,(R (R Z6519 u94 94) u110 110),Z2318,Z2318⟩,⟨(R u92 Z3116 92),(R Z7833 u110 110),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u79 Z344 79),Z4462,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5845,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2535 113),Z6747,(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u63 Z3267 63)⟩,⟨⟨Z580,Z4716,Z580,Z580⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6068,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u49 Z2707 49),(R (R Z7124 u94 94) u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3538⟩,⟨⟨(R u15 Z764 15),Z5094,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2170,Z6244,Z2170,Z2170⟩,⟨(R u113 Z2953 113),(R Z7484 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3756⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4132,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R (R Z5713 u36 36) u100 100),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2360,Z6563,Z2360,Z2360⟩,(R u127 Z3165 127)⟩,⟨⟨Z406,Z4542,Z406,Z406⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5870,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2568 113),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z657 79),(R (R Z4865 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z6116 u24 24) u88 88),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u22 Z2768 22),(R Z7197 u82 82),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5156 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2198,(R (R Z6294 u24 24) u88 88),Z2198,Z2198⟩,⟨(R u90 Z2995 90),(R (R Z7525 u24 24) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3832,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z935,Z5175,Z935,Z935⟩,⟨Z2212,Z6316,Z2212,Z2212⟩,⟨Z3003,(R (R Z7530 u24 24) u88 88),Z3003,Z3003⟩⟩,⟨⟨(R Z190 u100 100),Z4146,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1341,Z5746,Z1341,Z1341⟩,⟨(R Z2370 u38 38),Z6584,(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3194⟩,⟨⟨(R u1 Z426 1),(R (R Z4562 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1712,Z5914,Z1712,Z1712⟩,⟨(R u113 Z2575 113),(R Z6836 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3320⟩,⟨⟨Z671,Z4888,Z671,Z671⟩,⟨Z2084,Z6131,Z2084,Z2084⟩,⟨(R u102 Z2791 102),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 Z1004 92),Z5256,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2245,(R (R (R Z6386 u24 24) u88 88) u110 110),Z2245,Z2245⟩,⟨(R u127 Z3056 127),(R (R Z7565 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4208,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 (R Z1445 u76 76) 92),(R (R Z5775 u36 36) u100 100),(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨Z2470,Z6656,Z2470,Z2470⟩,(R (R Z3229 u94 94) u110 110)⟩,⟨⟨(R Z484 u26 26),Z4624,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1808,(R (R Z5976 u24 24) u88 88),Z1808,Z1808⟩,⟨(R u113 Z2636 113),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3418⟩,⟨⟨(R (R Z722 u94 94) u110 110),(R Z4936 u76 76),(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨Z2133,(R Z6171 u82 82),Z2133,Z2133⟩,⟨(R u127 Z2850 127),(R Z7267 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4024,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1083 22),Z5310,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2291 u76 76),Z6432,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3105,Z7758,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z308 15),Z4360,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1503,Z5822,Z1503,Z1503⟩,⟨(R u49 Z2524 49),Z6703,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z525 15),Z4680,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u102 Z1900 102),Z6031,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2686,(R (R Z7089 u24 24) u88 88),Z2686,Z2686⟩,Z3488⟩,⟨⟨(R u79 Z750 79),(R Z5046 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2149,(R Z6212 u82 82),Z2149,Z2149⟩,⟨(R u104 Z2902 104),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4096 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1177 u88 88),(R (R Z5671 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2342 u110 110),Z6535,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u63 Z3126 63)⟩,⟨⟨Z364,Z4484,Z364,Z364⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5856,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2540 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u63 Z3272 63)⟩,⟨⟨Z618,(R Z4733 u76 76),Z618,Z618⟩,⟨Z1990,Z6083,Z1990,Z1990⟩,⟨(R u113 Z2727 113),Z7147,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3561⟩,⟨⟨(R u79 Z786 79),(R (R Z5138 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2178,Z6264,Z2178,Z2178⟩,⟨Z2965,(R (R Z7498 u24 24) u88 88),Z2965,Z2965⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3849,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z960,Z5185,Z960,Z960⟩,⟨Z2219,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2219,Z2219⟩,⟨(R u90 Z3007 90),(R (R Z7552 u24 24) u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z194,Z4164,Z194,Z194⟩,⟨(R Z1366 u28 28),(R (R Z5763 u36 36) u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2401,Z6595,Z2401,Z2401⟩,Z3198⟩,⟨⟨(R u65 Z446 65),(R (R Z4570 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1736 u36 36),Z5954,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2596 49),Z6860,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3326⟩,⟨⟨Z688,(R Z4910 u76 76),Z688,Z688⟩,⟨Z2107,Z6139,Z2107,Z2107⟩,⟨Z2806,(R (R (R Z7210 u24 24) u82 82) u88 88),Z2806,Z2806⟩,Z3633⟩⟩,⟨⟨⟨Z35,Z3885,Z35,Z35⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5270 u36 36) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2252,(R (R Z6392 u24 24) u88 88),Z2252,Z2252⟩,⟨Z3071,(R Z7629 u110 110),Z3071,Z3071⟩⟩,⟨⟨Z258,Z4236,Z258,Z258⟩,⟨Z1465,(R (R Z5779 u36 36) u100 100),Z1465,Z1465⟩,⟨(R Z2478 u40 40),Z6667,(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u90 Z495 90),Z4640,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1813 u100 100),Z5991,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2656,(R (R (R Z6955 u24 24) u88 88) u110 110),Z2656,Z2656⟩,Z3437⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2137,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2137,Z2137⟩,⟨Z2870,(R (R Z7288 u82 82) u110 110),Z2870,Z2870⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4038,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1093 22),Z5605,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2295,(R Z6495 u94 94),Z2295,Z2295⟩,⟨Z3109,(R Z7765 u110 110),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4432 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1510,Z5831,Z1510,Z1510⟩,⟨(R u113 Z2528 113),Z6716,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z555 79),Z4696,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1923,Z6042,Z1923,Z1923⟩,⟨Z2695,(R (R Z7093 u24 24) u88 88),Z2695,Z2695⟩,Z3495⟩,⟨⟨(R u79 Z755 79),(R Z5054 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2153,(R (R Z6220 u82 82) u110 110),Z2153,Z2153⟩,⟨(R u49 Z2921 49),(R (R (R Z7407 u24 24) u88 88) u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3733⟩⟩,⟨⟨⟨Z139,(R Z4106 u76 76),Z139,Z139⟩,⟨Z1235,Z5694,Z1235,Z1235⟩,⟨Z2347,Z6547,Z2347,Z2347⟩,(R u127 Z3151 127)⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4500,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1629 u28 28),Z5860,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2545 49),(R Z6782 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z634 15),(R (R Z4758 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 Z2004 104),Z6091,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2739 113),(R Z7169 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3577⟩,⟨⟨(R u79 Z793 79),(R (R Z5149 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2185 u110 110),(R Z6279 u110 110),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z2986,(R (R (R Z7516 u24 24) u88 88) u94 94),Z2986,Z2986⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z966,Z5189,Z966,Z966⟩,⟨Z2231,(R (R Z6364 u24 24) u88 88),Z2231,Z2231⟩,⟨Z3012,(R (R (R Z7557 u24 24) u88 88) u110 110),Z3012,Z3012⟩⟩,⟨⟨(R u1 Z213 1),Z4174,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R (R Z5767 u36 36) u100 100),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6608,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3203⟩,⟨⟨(R u65 Z452 65),(R (R Z4577 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1762 u100 100),(R Z5963 u82 82),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2621 113),(R Z6884 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3359⟩,⟨⟨Z694,(R Z4917 u76 76),Z694,Z694⟩,⟨Z2112,Z6151,Z2112,Z2112⟩,⟨(R u63 Z2826 63),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3978,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1065,(R (R Z5274 u36 36) u100 100),Z1065,Z1065⟩,⟨Z2261,(R (R Z6399 u24 24) u88 88),Z2261,Z2261⟩,⟨Z3085,(R (R Z7708 u94 94) u110 110),Z3085,Z3085⟩⟩,⟨⟨(R u102 Z277 102),Z4324,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1490,(R (R Z5783 u36 36) u100 100),Z1490,Z1490⟩,⟨(R Z2503 u110 110),(R Z6676 u110 110),(R Z2503 u110 110),(R Z2503 u110 110)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u90 Z505 90),Z4660,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1885,Z6011,Z1885,Z1885⟩,⟨(R Z2670 u36 36),(R Z6990 u94 94),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3456⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2141,(R (R Z6192 u82 82) u94 94),Z2141,Z2141⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7307 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4070 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u22 Z1100 22) u24 24),(R (R Z5616 u36 36) u100 100),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2313,(R Z6504 u94 94),Z2313,Z2313⟩,⟨(R u92 Z3113 92),(R Z7793 u110 110),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u79 Z340 79),Z4454,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u22 Z1520 22),Z5841,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2532 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3264⟩,⟨⟨Z567,Z4710,Z567,Z567⟩,⟨(R u102 Z1957 102),(R (R Z6048 u24 24) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2699 u100 100),(R Z7120 u94 94),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3506⟩,⟨⟨(R u15 Z761 15),Z5066,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2164,(R Z6232 u82 82),Z2164,Z2164⟩,⟨(R u113 Z2943 113),Z7452,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3745⟩⟩,⟨⟨⟨Z158,(R Z4116 u76 76),Z158,Z158⟩,⟨(R u90 Z1267 90),(R (R Z5709 u36 36) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2354,(R Z6555 u110 110),Z2354,Z2354⟩,(R u127 Z3162 127)⟩,⟨⟨(R u104 Z394 104),Z4508,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5866,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),(R (R Z6798 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z647 79),(R (R Z4861 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6107,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2750,(R Z7182 u82 82),Z2750,Z2750⟩,Z3593⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5153 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2189,Z6287,Z2189,Z2189⟩,⟨(R Z2991 u26 26),(R (R (R Z7520 u24 24) u88 88) u94 94),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,Z5243,Z973,Z973⟩,⟨Z2240,(R (R Z6380 u24 24) u88 88),Z2240,Z2240⟩,⟨(R u63 Z3037 63),(R (R (R Z7561 u24 24) u88 88) u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4184,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R (R Z5771 u36 36) u100 100),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6619,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R Z3225 u94 94)⟩,⟨⟨Z472,(R (R Z4585 u36 36) u100 100),Z472,Z472⟩,⟨(R Z1787 u36 36),Z5970,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2632 113),(R (R Z6918 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3397⟩,⟨⟨(R Z718 u94 94),(R (R (R Z4927 u36 36) u76 76) u100 100),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z2121,Z6159,Z2121,Z2121⟩,⟨(R u127 Z2841 127),(R Z7252 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4006,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1074 u86 86),Z5296,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2274,Z6412,Z2274,Z2274⟩,⟨(R Z3097 u28 28),(R (R Z7729 u94 94) u110 110),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u102 Z288 102),Z4344,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1496 u94 94),(R (R Z5787 u36 36) u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2514 49),(R Z6691 u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z517 15),Z4672,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1894 u38 38),Z6019,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2678,Z7081,Z2678,Z2678⟩,Z3463⟩,⟨⟨(R u79 Z746 79),(R Z5034 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2145,(R Z6200 u82 82),Z2145,Z2145⟩,⟨(R u104 Z2888 104),(R (R Z7317 u24 24) u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4081 u36 36) u76 76) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,Z5662,Z1167,Z1167⟩,⟨Z2338,(R (R Z6520 u94 94) u110 110),Z2338,Z2338⟩,⟨(R u92 Z3117 92),Z7836,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u79 Z346 79),Z4468,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5846,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2536 113),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z586 u28 28),Z4720,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u102 Z1969 102),Z6071,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2712 49),(R Z7127 u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3539⟩,⟨⟨(R u15 Z765 15),Z5095,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2171,Z6255,Z2171,Z2171⟩,⟨(R u113 Z2955 113),(R Z7485 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3758⟩⟩,⟨⟨⟨Z173,Z4138,Z173,Z173⟩,⟨(R u92 (R u90 Z1318 90) 92),(R (R Z5714 u36 36) u100 100),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2361,Z6564,Z2361,Z2361⟩,(R u127 Z3166 127)⟩,⟨⟨(R u1 Z414 1),Z4546,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5871,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2569 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3316⟩,⟨⟨(R u79 Z658 79),(R (R Z4866 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6119,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R Z2774 u38 38),(R (R Z7198 u82 82) u110 110),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3614⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5166,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2203,(R (R Z6295 u24 24) u88 88),Z2203,Z2203⟩,⟨Z2997,(R (R Z7526 u24 24) u88 88),Z2997,Z2997⟩,Z3826⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23063 ok23063)
