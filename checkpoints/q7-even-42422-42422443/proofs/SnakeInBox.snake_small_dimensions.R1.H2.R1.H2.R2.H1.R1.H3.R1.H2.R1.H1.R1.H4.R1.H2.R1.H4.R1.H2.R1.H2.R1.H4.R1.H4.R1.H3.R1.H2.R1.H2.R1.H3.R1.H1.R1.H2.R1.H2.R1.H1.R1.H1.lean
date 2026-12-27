import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s34363 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 882796792335859750) (lf 57349)) (node (lf 4362346513) (lf 119857237147676) (lf 4362346513) (lf 4362346513)) (node (lf 13893165191) (lf 882786897200971796) (lf 13893165191) (lf 13893165191)) (node (lf 1925227) (lf 828737105206640648) (lf 1925227) (lf 1925227))) (node (node (lf 10268778629) (lf 3391835) (lf 9002857885863061717048) (lf 10268778629)) (node (lf 57727112224777) (lf 864786791604420654) (lf 57727112224777) (lf 57727112224777)) (node (lf 63228026200147) (lf 882810541734133802) (lf 63228026200147) (lf 63228026200147)) (node (lf 16309182643) (lf 909828284765110284) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161240211) (lf 131952670957608) (lf 107759119499332) (lf 14161240211)) (node (lf 133603213598867) (lf 963875879145603136) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332287332377) (lf 107759119401023) (lf 53332287332377) (lf 53332287332377)) (node (lf 70926889492541) (lf 828743700665794580) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14698127515) (lf 1080981567977472016) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029082) (lf 860280996443275272) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471083827036192) (lf 1098993765584724050) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17248952513) (lf 9002839860469435924516) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1204363) (lf 3440961) (lf 990883183661350950) (lf 1204363)) (node (lf 417827) (lf 1134992876326518812) (lf 417827) (lf 417827)) (node (lf 12175256455500754599946) (lf 1099000914557960212) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1639378441399517284) (lf 1098953083654373384) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13624369291) (lf 3539297) (lf 945857082321141816) (lf 13624369291)) (node (lf 10994736874783047434250) (lf 105565599039546) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 981902380672499858) (lf 1004410480989077554) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136355885498596) (lf 1062957271447273484) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 83572884127876) (lf 131955757965398) (lf 9003074065242245660740) (lf 83572884127876)) (node (lf 135802102669479) (lf 8043744299713359953998) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 108858027212870) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664527069) (lf 9002893894868871446548) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127537679366701088780) (lf 8264898033328603856920) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980091037) (lf 122604674023432) (lf 16980091037) (lf 16980091037)) (node (lf 1925349) (lf 134148204068959) (lf 1925349) (lf 1925349)) (node (lf 3260681) (lf 909817290051633188) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221568645) (lf 3195211) (lf 882798991359115306) (lf 13221568645)) (node (lf 30239321546759) (lf 123156577386536) (lf 30239321546759) (lf 30239321546759)) (node (lf 15906611397) (lf 90166329475108) (lf 15906611397) (lf 15906611397)) (node (lf 1941733) (lf 1062930883167813644) (lf 1941733) (lf 1941733))) (node (node (lf 11745239183) (lf 3260781) (lf 9003074058645175894072) (lf 11745239183)) (node (lf 15839084708) (lf 123159127523406) (lf 15839084708) (lf 15839084708)) (node (lf 51133264076821) (lf 101161445752888) (lf 51133264076821) (lf 51133264076821)) (node (lf 2039929) (lf 6980042764) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 92368640737296) (lf 990907372917112912) (lf 14429905047)) (node (lf 66524279021593) (lf 131956025802836) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555767837) (lf 1004418179181199434) (lf 53332555767837) (lf 53332555767837)) (node (lf 974943) (lf 1098959680724336660) (lf 974943) (lf 974943))) (node (node (lf 990895282853224596) (lf 7896071238244798824472) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 106115557171361) (lf 105014769303564) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047258181) (lf 666607518621007880) (lf 7047258181) (lf 7047258181)) (node (lf 3408153) (lf 990882084955062308) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208417415) (lf 3162451) (lf 9002893911361545863218) (lf 11208417415)) (node (lf 1384489) (lf 1116985074618368040) (lf 1384489) (lf 1384489)) (node (lf 131405532717199) (lf 1004410480183771174) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175186156) (lf 91264834125836) (lf 16175186156) (lf 16175186156))) (node (node (lf 87970662170760) (lf 3219847) (lf 1098981670956695612) (lf 87970662170760)) (node (lf 8781505959233624260750) (lf 138553498501216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 105015977771068) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140754200477880) (lf 9002749779680795328532) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 101715094446217) (lf 9664364560) (lf 1098993765584666706) (lf 101715094446217)) (node (lf 1116998273120780440) (lf 1117024663345496150) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16980353181) (lf 120959097602128) (lf 16980353181) (lf 16980353181)) (node (lf 1827007) (lf 7231889378995314442276) (lf 1827007) (lf 1827007))) (node (node (lf 1564827) (lf 1080987066072563736) (lf 1564827) (lf 1564827)) (node (lf 1613893) (lf 122609640030220) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 747672311913824264) (lf 7047274567) (lf 7047274567)) (node (lf 3326245) (lf 828753596270444582) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 548869) (lf 3359031) (lf 891803991053746214) (lf 548869)) (node (lf 10805813393) (lf 1080966175619760156) (lf 10805813393) (lf 10805813393)) (node (lf 13356277897) (lf 105013293219860) (lf 13356277897) (lf 13356277897)) (node (lf 7315742763) (lf 846751502642413576) (lf 7315742763) (lf 7315742763))) (node (node (lf 11342651529) (lf 3178845) (lf 8117450199120411656248) (lf 11342651529)) (node (lf 57728185999369) (lf 1080981569990737966) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033618214931) (lf 1004413778987139114) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867093) (lf 990893079265738764) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46731190542357) (lf 1966115) (lf 8117513256112264724548) (lf 46731190542357)) (node (lf 1089973376418857106) (lf 8265105220901695832128) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12691792317210438565912) (lf 1062957277017636932) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 68726792364093) (lf 8707691946493453205524) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111115) (lf 9298140877041540218896) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026781) (lf 882810539452432392) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564941984) (lf 6980100184) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3219847) (lf 846766896878944292) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3178821) (lf 990883184466690086) (lf 872488965)) (node (lf 1466531) (lf 9298140883638609985564) (lf 1466531) (lf 1466531)) (node (lf 15772278987) (lf 860280998322323492) (lf 15772278987) (lf 15772278987)) (node (lf 1639378441399517284) (lf 1062924286098735112) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9887580933094851559428) (lf 3260771) (lf 1062950674377605176) (lf 9887580933094851559428)) (node (lf 15772016811) (lf 16107651130) (lf 15772016811) (lf 15772016811)) (node (lf 51133264076883) (lf 1004418177570586674) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147447) (lf 111056043720716) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677910023) (lf 83572547584016) (lf 1062958370958999622) (lf 1677910023)) (node (lf 9076653869361651826838) (lf 9298122896727891165262) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 1004423676470984774) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345131228) (lf 990873288056635412) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 103914386186389) (lf 100065759117336) (lf 103914386186389) (lf 103914386186389)) (node (lf 516151) (lf 122604674154504) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 747672307484426248) (lf 1925351) (lf 1925351)) (node (lf 3195149) (lf 90165859713060) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3342667) (lf 93464394596394) (lf 1105927)) (node (lf 100617059377319) (lf 1080963977401778216) (lf 100617059377319) (lf 100617059377319)) (node (lf 15839494346) (lf 990896932388569124) (lf 15839494346) (lf 15839494346)) (node (lf 16175194347) (lf 846766893925957644) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222791) (lf 3482023) (lf 8117450201319434911804) (lf 11745222791)) (node (lf 1433647) (lf 14630469716) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 122607895248952) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306077753) (lf 129749620686860) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 48932092846101) (lf 7895963147455695224848) (lf 6980042832) (lf 48932092846101)) (node (lf 106115288719529) (lf 1117015860944044116) (lf 106115288719529) (lf 106115288719529)) (node (lf 12839366271999406669852) (lf 1004423676739420234) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105583) (lf 6789149506826970382372) (lf 2105583) (lf 2105583))) (node (node (lf 221199) (lf 7896134288639582126104) (lf 221199) (lf 221199)) (node (lf 1153027620231151800) (lf 122607894986764) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 6936714436824497684488) (lf 7315693605) (lf 7315693605)) (node (lf 3490077) (lf 9003074047650059616292) (lf 3490077) (lf 3490077)))) (node (node (node (lf 22541666230281) (lf 3293523) (lf 990889780731052082) (lf 22541666230281)) (node (lf 57727112241189) (lf 9150548923247225389096) (lf 57727112241189) (lf 57727112241189)) (node (lf 1071978770998050958) (lf 122606687223846) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1990771) (lf 1062940778772611084) (lf 1990771) (lf 1990771))) (node (node (lf 10738606216) (lf 3506557) (lf 990895278289256508) (lf 10738606216)) (node (lf 4362412049) (lf 9150449851752004452406) (lf 4362412049) (lf 4362412049)) (node (lf 1108007568553951430) (lf 891820484734795844) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255135803) (lf 7305658332095684329492) (lf 8255135803) (lf 8255135803))) (node (node (lf 828750302635278484) (lf 1080963975791165456) (lf 120953259130968) (lf 828750302635278484)) (node (lf 1531963) (lf 1135039062123446362) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 6980100176) (lf 778331) (lf 778331)) (node (lf 8658067521) (lf 801730900605157412) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826967) (lf 92369446043676) (lf 1826967) (lf 1826967)) (node (lf 11953940565910645915652) (lf 122610311200780) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 765686708812726280) (lf 16040911015) (lf 16040911015)) (node (lf 3309863) (lf 8707691956389057855526) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 91265371340838) (lf 77978150488493595035746308)) (node (lf 15100813465) (lf 8043708243428550230044) (lf 15100813465) (lf 15100813465)) (node (lf 13289160840) (lf 81370236518420) (lf 13289160840) (lf 13289160840)) (node (lf 15906726091) (lf 882780300735184904) (lf 15906726091) (lf 15906726091))) (node (node (lf 1812045835) (lf 3342685) (lf 891813886658396216) (lf 1812045835)) (node (lf 101716168319113) (lf 1117024660661141550) (lf 101716168319113) (lf 101716168319113)) (node (lf 102158438002440724053245970) (lf 1004418177033715754) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724918087124272316500) (lf 103359462211596) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10182981044251920580612) (lf 113260637093966) (lf 990899676335767620) (lf 10182981044251920580612)) (node (lf 31339772796951) (lf 1117024661869101120) (lf 31339772796951) (lf 31339772796951)) (node (lf 51133398278219) (lf 1098986069003329604) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245789) (lf 846758099712180244) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 33537051025429) (lf 1117024658647875600) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953559227) (lf 1004411577682149384) (lf 12953559227) (lf 12953559227)) (node (lf 942181) (lf 134148203995224) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 7748515306650433257508) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 801734197529428010) (lf 1409392645)) (node (lf 10773348921001831055364) (lf 95668786282536) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15772246155) (lf 882810541331480612) (lf 15772246155) (lf 15772246155)) (node (lf 16980484331) (lf 765693303332175884) (lf 16980484331) (lf 16980484331))) (node (node (lf 1206980094371930116) (lf 3211625) (lf 990893079266000952) (lf 1206980094371930116)) (node (lf 102816082649227) (lf 119859653066816) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995625029) (lf 1098976173398417458) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130791) (lf 6979977228) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893331) (lf 8264825971336519286800) (lf 111056580640842) (lf 10268893331)) (node (lf 35737953558553) (lf 9298140911126400680014) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 1062958376529264710) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 8117513229723985657876) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121506840682645) (lf 117657945423896) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564855) (lf 1098953083654496264) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 74772696367112) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 1098968476817162276) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4765048839) (lf 3490127) (lf 990885382684606506) (lf 4765048839)) (node (lf 127005875314855) (lf 1080969474959999016) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535523139655) (lf 1062954526426628132) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 945846087204503564) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187857) (lf 3309941) (lf 909830484191166524) (lf 1187857)) (node (lf 91277957943849737030778894) (lf 119861129461846) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102762089264516544363790356) (lf 1062972119954849848) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66527500640313) (lf 6789140490831622602772) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84628054252196339615170568) (lf 9150341744470226436112) (lf 1062970465587003472) (lf 84628054252196339615170568)) (node (lf 136901614297257) (lf 1135043453861691476) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103322218715) (lf 1062972121162809418) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056431) (lf 7453232293481722200100) (lf 2056431) (lf 2056431))) (node (node (lf 86441664369572614215221262) (lf 1008889885857841176) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 565315) (lf 122608700391436) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 738665112659066888) (lf 16443613413) (lf 16443613413)) (node (lf 3473695) (lf 765703201487142950) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9740061028098951421958) (lf 3408215) (lf 1098976173398622258) (lf 9740061028098951421958)) (node (lf 31338833174537) (lf 9298167911833444024360) (lf 31338833174537) (lf 31338833174537)) (node (lf 184724396580942) (lf 91266445205542) (lf 184724396580942) (lf 184724396580942)) (node (lf 7718199347) (lf 945849385739436044) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570453523) (lf 3473791) (lf 990895279094595644) (lf 5570453523)) (node (lf 167130062716944) (lf 8265123229802647207990) (lf 167130062716944) (lf 167130062716944)) (node (lf 9076798001593970114710) (lf 107758515519556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 6789167512429386874900) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269787) (lf 1080977169930895376) (lf 1099008059235991640) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 122608834625599) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827035) (lf 134148203995216) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 7305739405685070168100) (lf 17249050873) (lf 17249050873))) (node (node (lf 1318945) (lf 8264898035527627112476) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 129749620613132) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 6936804508817045258248) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3309867) (lf 846767994779959334) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 1098969576328790054) (lf 1335429)) (node (lf 8265006124671490523280) (lf 981870486714220572) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 58829979639883) (lf 81370840555540) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846250187) (lf 74772696924168) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033517067) (lf 3440993) (lf 909828285167910968) (lf 5033517067)) (node (lf 828755251310133384) (lf 117659958689846) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 120410953375891) (lf 122606955855914) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028069) (lf 909834881834975244) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86321931657349) (lf 16106815523) (lf 990899677141106756) (lf 86321931657349)) (node (lf 93696104730989123407757334) (lf 1008919572671791182) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104575551798932480008470554) (lf 108864469598278) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141304224719069) (lf 882786896731209748) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537050976269) (lf 6715371531134182948888) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091067) (lf 74773166686216) (lf 16980091067) (lf 16980091067)) (node (lf 942147) (lf 1098999263142862940) (lf 942147) (lf 942147)) (node (lf 3457287) (lf 8707745998485074772004) (lf 3457287) (lf 3457287)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 828755796904312874) (lf 4630683653)) (node (lf 15369314469) (lf 102265856147496) (lf 15369314469) (lf 15369314469)) (node (lf 8634058124478159274122) (lf 1004411579561197604) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980517101) (lf 81369229328396) (lf 16980517101) (lf 16980517101))) (node (node (lf 3154239499) (lf 3342697) (lf 990893080071340088) (lf 3154239499)) (node (lf 15906349227) (lf 138551351017536) (lf 15906349227) (lf 15906349227)) (node (lf 46734814781461) (lf 1004410481391730744) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880247) (lf 115455700910092) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 85771570872336) (lf 1098989367538090058) (lf 12282159251)) (node (lf 66524279136281) (lf 1008923970718318676) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605909) (lf 1099000917913403462) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007735) (lf 81370840498196) (lf 1007735) (lf 1007735))) (node (node (lf 990879889489084564) (lf 7084369463003828371480) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362575905) (lf 105014366601228) (lf 4362575905) (lf 4362575905)) (node (lf 8929278100447367282850) (lf 6051198663690790535176) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 990882084149723172) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3244369) (lf 828760193877082162) (lf 11208302727)) (node (lf 8486322024707362447522) (lf 963862685006069800) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100949364644900102929465358) (lf 1004400584578973734) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 1062939679260966924) (lf 16040714415) (lf 16040714415))) (node (node (lf 5435957261) (lf 3424633) (lf 103359999246396) (lf 5435957261)) (node (lf 855780147877691534) (lf 123159932829786) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426781003847) (lf 1004413780195098684) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956283577) (lf 7748371182666264117268) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 101715094462613) (lf 1080959577744588816) (lf 1099008059235991632) (lf 101715094462613)) (node (lf 136902151184537) (lf 9298140915524447191126) (lf 136902151184537) (lf 136902151184537)) (node (lf 139103053766813) (lf 115455096930384) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023647) (lf 8117315080136474017828) (lf 2023647) (lf 2023647))) (node (node (lf 1564833) (lf 8265105198911463276568) (lf 1564833) (lf 1564833)) (node (lf 1614019) (lf 122609103093772) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 7231871349203642138632) (lf 16443547813) (lf 16443547813)) (node (lf 3195173) (lf 7231925408891845099558) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10268778631) (lf 3227993) (lf 846777890384609336) (lf 10268778631)) (node (lf 2751766537) (lf 11677630510) (lf 2751766537) (lf 2751766537)) (node (lf 184724396580880) (lf 860288695306485802) (lf 184724396580880) (lf 184724396580880)) (node (lf 16443662515) (lf 1098976173398310924) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161191059) (lf 756694358065217564) (lf 8707755023276515573828) (lf 14161191059)) (node (lf 11289920815357025861650) (lf 1135039059975962682) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 66526963769431) (lf 107758515585092) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846250171) (lf 6936804515414115024916) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107389979) (lf 131951059697680) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393267) (lf 1004384089891045384) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555800657) (lf 1004423677276291154) (lf 53332555800657) (lf 53332555800657)) (node (lf 17249018097) (lf 828752497295687716) (lf 17249018097) (lf 17249018097))) (node (node (lf 6509830173) (lf 102265050841116) (lf 6509830173) (lf 6509830173)) (node (lf 12027736546106338197510) (lf 1004392886789505044) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621353597059760168) (lf 828737103596027912) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3211569) (lf 7305793449980110340134) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90117) (lf 3195187) (lf 882796793409601574) (lf 90117)) (node (lf 6509830161) (lf 123155772080156) (lf 6509830161) (lf 6509830161)) (node (lf 15503909063) (lf 1004410478975811604) (lf 15503909063) (lf 15503909063)) (node (lf 7449976939) (lf 8707691939896383438856) (lf 7449976939) (lf 7449976939))) (node (node (lf 11342520453) (lf 3440987) (lf 882806687403638840) (lf 11342520453)) (node (lf 3825541129) (lf 1080969475362652206) (lf 3825541129) (lf 3825541129)) (node (lf 50033483997203) (lf 1004410480452206634) (lf 50033483997203) (lf 50033483997203)) (node (lf 9224480056519836713138) (lf 101160438923276) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161436819) (lf 1134999476013858856) (lf 1062957271447371844) (lf 14161436819)) (node (lf 837769598262853778) (lf 1008911876090396736) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426865689) (lf 107764958167108) (lf 66526426865689) (lf 66526426865689)) (node (lf 68727329366109) (lf 828743701202665492) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627475) (lf 9150548910053085855760) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 1004396184519131144) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140752589668572) (lf 1099000918718709842) (lf 140752589668572) (lf 140752589668572)) (node (lf 17248821441) (lf 846766895268331556) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1335443) (lf 3506497) (lf 91266445148198) (lf 1335443)) (node (lf 1351843) (lf 8043744272225569259548) (lf 1351843) (lf 1351843)) (node (lf 12175328513094792527882) (lf 747687702325149732) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1639378441399517284) (lf 990866690986934280) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13624500363) (lf 3162467) (lf 101160975990840) (lf 13624500363)) (node (lf 10994736881380117200906) (lf 12482936890) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1089988771729391762) (lf 1004411580500721714) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 138554908754148) (lf 1098986069003108364) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 85771907383428) (lf 1008926174237950042) (lf 108857557385286) (lf 85771907383428)) (node (lf 7010591510958326464662) (lf 8265105228598277226574) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139035) (lf 122608834773062) (lf 138003542139035) (lf 138003542139035)) (node (lf 139104664527037) (lf 9002902902068126203924) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127663781805736280084) (lf 1080956279746527256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1135012671898730652) (lf 990866691188293640) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990885) (lf 134155384815720) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 909817290588504100) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3244363) (lf 8707746001783609655338) (lf 11074183301)) (node (lf 88859811120685952419553314) (lf 16107503656) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 129757137682628) (lf 122606553006116) (lf 129757137682628) (lf 129757137682628)) (node (lf 2072813) (lf 1098959680723648524) (lf 2072813) (lf 2072813))) (node (node (lf 13892722831) (lf 3309933) (lf 882808886426894396) (lf 13892722831)) (node (lf 15839232170) (lf 16107814990) (lf 15839232170) (lf 15839232170)) (node (lf 64327403610181) (lf 122607895183416) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528440393817) (lf 129749620555788) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1253401) (lf 6862945479326081286160) (lf 115455700910160) (lf 1253401)) (node (lf 11511056563710617518104) (lf 1117012562409111636) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 68725987057693) (lf 111057050468426) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138689183988937637950) (lf 9003074038853966594068) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270359) (lf 8265006119719660945432) (lf 270359) (lf 270359)) (node (lf 141300197728441) (lf 122606955347980) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258149) (lf 9002677715489687502856) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 9003001990056021557284) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355901063) (lf 3195219) (lf 9002902918560800620594) (lf 13355901063)) (node (lf 2751782949) (lf 1134999473396285480) (lf 2751782949) (lf 2751782949)) (node (lf 131405532684431) (lf 1004411579695415334) (lf 131405532684431) (lf 131405532684431)) (node (lf 140753663541484) (lf 945847186716147724) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 87970662170760) (lf 3375485) (lf 945859281747066940) (lf 87970662170760)) (node (lf 4362461225) (lf 16644964472) (lf 4362461225) (lf 4362461225)) (node (lf 103367511432038939215052822) (lf 122608163815484) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140754200461496) (lf 6272640663966070390804) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 101715631349897) (lf 123154966773776) (lf 9003002015344788996178) (lf 101715631349897)) (node (lf 1116994424628641944) (lf 1080987070501748826) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1135030266232520860) (lf 120952655151184) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445859000902036996286) (lf 765702102512386084) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826971) (lf 9150593950447406153752) (lf 1826971) (lf 1826971)) (node (lf 1459221260487139394) (lf 6376062988) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7047274535) (lf 8707610875103090622472) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 7748461264554416341030) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 90119) (lf 3424567) (lf 891803991590617126) (lf 90119)) (node (lf 12953329821) (lf 1080969474154692636) (lf 12953329821) (lf 12953329821)) (node (lf 1622212) (lf 81370236452884) (lf 1622212) (lf 1622212)) (node (lf 7181262891) (lf 8117414143935113560072) (lf 7181262891) (lf 7181262891))) (node (node (lf 6198790635083801870468) (lf 3244381) (lf 882806689014251576) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 8265123225404600696878) (lf 101716168335525) (lf 101716168335525)) (node (lf 63228026183699) (lf 105014769614890) (lf 63228026183699) (lf 63228026183699)) (node (lf 112434676557187077582389332) (lf 101162049536012) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10182728842672787832836) (lf 1966243) (lf 945863680867319876) (lf 10182728842672787832836)) (node (lf 8929061901273685835922) (lf 1080981571198697536) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12691900403601495457816) (lf 1062957271447494724) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 114852675792889672658288700) (lf 9002839851673342902292) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698373275) (lf 1080987065535692816) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311931) (lf 882780300131205128) (lf 68723839311931) (lf 68723839311931)) (node (lf 140752589668512) (lf 14966128728) (lf 140752589668512) (lf 140752589668512)) (node (lf 3227907) (lf 9002857874867945439268) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 1062940778773151782) (lf 1409359877)) (node (lf 1351717) (lf 1080987066340999196) (lf 1351717) (lf 1351717)) (node (lf 13893197963) (lf 1004396186398179364) (lf 13893197963) (lf 13893197963)) (node (lf 200119438647396) (lf 1098953083654569992) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 1206973497100812292) (lf 3309923) (lf 1098979471933440056) (lf 1206973497100812292)) (node (lf 12550758539) (lf 138550948364346) (lf 12550758539) (lf 12550758539)) (node (lf 48933972369477) (lf 105015306682418) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986798647) (lf 115454224498700) (lf 7986798647) (lf 7986798647))) (node (node (lf 3691192343) (lf 7084234350616960499728) (lf 990900775847395398) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 8265123242996786741326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 108864469794886) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131196) (lf 81370840432660) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121506572230805) (lf 105563317338136) (lf 121506572230805) (lf 121506572230805)) (node (lf 516143) (lf 1062954524547579912) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 828737101985054728) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 990882084149657636) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3359055) (lf 990885382684540970) (lf 2617319431)) (node (lf 96218610196615) (lf 9150404808059149271080) (lf 96218610196615) (lf 96218610196615)) (node (lf 129757137682628) (lf 1004423674189283364) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175194343) (lf 882795691481792524) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706439) (lf 3178869) (lf 9002893916859104002108) (lf 13892706439)) (node (lf 3154468903) (lf 15033172052) (lf 3154468903) (lf 3154468903)) (node (lf 51132995510293) (lf 105015709335608) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528305946681) (lf 134148204068876) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 48932092846089) (lf 8043537100045640073232) (lf 129749620555856) (lf 48932092846089)) (node (lf 106115288719513) (lf 1135030259721961556) (lf 106115288719513) (lf 106115288719513)) (node (lf 105181121531399715726983196) (lf 111063493050442) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2105567) (lf 6936723459416915230756) (lf 2105567) (lf 2105567))) (node (node (lf 778267) (lf 8043708241229526974488) (lf 778267) (lf 778267)) (node (lf 9445602264933595545760) (lf 122608163454988) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7852564549) (lf 738665111048454152) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 6789167522324991524902) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9739988966106397196292) (lf 3391829) (lf 97863514849330) (lf 9739988966106397196292)) (node (lf 3825541159) (lf 8265123222106065813544) (lf 3825541159) (lf 3825541159)) (node (lf 1071978770998018190) (lf 1004418176765280294) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679251) (lf 828755793682972684) (lf 7852679251) (lf 7852679251))) (node (node (lf 1204243) (lf 3539325) (lf 103361073053756) (lf 1204243)) (node (lf 1369129474180055056) (lf 1080977172481032246) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 999917328870719638) (lf 1004411581708681284) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599027) (lf 747678907909849108) (lf 16980599027) (lf 16980599027))) (node (node (lf 828746454143238280) (lf 864770298930003984) (lf 1098999263142838360) (lf 828746454143238280)) (node (lf 33539064487979) (lf 1117024664016584800) (lf 33539064487979) (lf 33539064487979)) (node (lf 778327) (lf 14966128720) (lf 778327) (lf 778327)) (node (lf 8658034785) (lf 9002812838871671652388) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564815) (lf 7084306414808068325404) (lf 1564815) (lf 1564815)) (node (lf 11953940565910645915652) (lf 12818645004) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 765686710423339016) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 9002839861568947552294) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3326265) (lf 990883183661285414) (lf 1106053)) (node (lf 12953329809) (lf 8265069172313467502620) (lf 12953329809) (lf 12953329809)) (node (lf 1622152) (lf 122605479329812) (lf 1622152) (lf 1622152)) (node (lf 15906726059) (lf 8707745983091911983112) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885787659) (lf 3318163) (lf 891813887195267128) (lf 2885787659)) (node (lf 828755251310133384) (lf 1135039059170656302) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 102158438020455122562727954) (lf 122606955724842) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936101522781798484) (lf 103359999082508) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10182981046450943836164) (lf 1008919577168183374) (lf 107759119564868) (lf 10182981046450943836164)) (node (lf 31339772698647) (lf 1135039060378615872) (lf 31339772698647) (lf 31339772698647)) (node (lf 67626072694859) (lf 1099000917779185732) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245757) (lf 9002857866071852417044) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 33537051025421) (lf 1135039057157390352) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557187741) (lf 909832137216704520) (lf 106115557187741) (lf 106115557187741)) (node (lf 876647) (lf 134155384815704) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 882795692824231972) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 9002812842170206535722) (lf 2483134469)) (node (lf 10773348921001831055364) (lf 783718699776720936) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129207314800843) (lf 882795693293994020) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941739) (lf 828743699054886924) (lf 1941739) (lf 1941739))) (node (node (lf 1140973575) (lf 3228009) (lf 101162049798200) (lf 1140973575)) (node (lf 8633913991695749628042) (lf 123158187999296) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045651) (lf 1098976173398679602) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130775) (lf 129749620490252) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268893319) (lf 1080947483116503056) (lf 990902974870585418) (lf 10268893319)) (node (lf 66524816023607) (lf 9298167932724164952142) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555817045) (lf 1062958370959122502) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445872510601273245884) (lf 8707809040083765051412) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121508719763613) (lf 123155503644696) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564847) (lf 1099000913752653832) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 990866690986311688) (lf 1925283) (lf 1925283)) (node (lf 3457297) (lf 945846087607533604) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79187223900077411688054791) (lf 3539279) (lf 93465468403754) (lf 79187223900077411688054791)) (node (lf 100617059360903) (lf 9150449844055423057960) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028331806795) (lf 1062972118612672548) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040943791) (lf 90165859352588) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140973577) (lf 3342709) (lf 909830484728037436) (lf 1140973577)) (node (lf 96218744414351) (lf 123159664394326) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762974726248130400518164) (lf 1099000916973879352) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955258445950812216) (lf 6936714443421567451156) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84628054252200188107210760) (lf 9297915697060171284496) (lf 1098999263142838352) (lf 84628054252200188107210760)) (node (lf 136901614297241) (lf 8265123247394833252438) (lf 136901614297241) (lf 136901614297241)) (node (lf 123709890977949) (lf 1098989367538212938) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056415) (lf 747687703466000420) (lf 2056415) (lf 2056415))) (node (node (lf 1319067) (lf 131951596568600) (lf 1319067) (lf 1319067)) (node (lf 581699) (lf 108864469516300) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 6272640657369000624136) (lf 15906676933) (lf 15906676933)) (node (lf 3490079) (lf 765703202024013862) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740061028098951421956) (lf 3424599) (lf 9003001997752602951730) (lf 9740061028098951421956)) (node (lf 57728185999399) (lf 1117024660258488360) (lf 57728185999399) (lf 57728185999399)) (node (lf 1513262256791076880) (lf 122606687420454) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16577896691) (lf 93464394285068) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 3506559) (lf 8707854098070271393852) (lf 10134659219)) (node (lf 1466419) (lf 1080987068085829686) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 122608700489796) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846315739) (lf 765693305882492948) (lf 16846315739) (lf 16846315739))) (node (node (lf 1946378251) (lf 963849490866536464) (lf 1099008059235991656) (lf 1946378251)) (node (lf 94905178124558541550665754) (lf 14966128703) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 134155384815696) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 7453313358275015016484) (lf 17249050865) (lf 17249050865))) (node (node (lf 2214830105) (lf 1080956280014962716) (lf 2214830105) (lf 2214830105)) (node (lf 47834057990151) (lf 129757338238988) (lf 47834057990151) (lf 47834057990151)) (node (lf 66527500754985) (lf 7231952413996934955016) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326251) (lf 846767995316830246) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 945847187119161382) (lf 1138823)) (node (lf 303139) (lf 1008892084881096732) (lf 303139) (lf 303139)) (node (lf 50033081278475) (lf 122605479460884) (lf 50033081278475) (lf 50033081278475)) (node (lf 15772246187) (lf 990866690986868744) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 3473761) (lf 909828285704781880) (lf 11476787339)) (node (lf 101166412513416) (lf 119858981978166) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605092909203) (lf 1062972119015325738) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982863588) (lf 107757508788236) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 702645114753925252) (lf 16107462740) (lf 9003002007648207601732) (lf 702645114753925252)) (node (lf 101717107957927) (lf 131955220447310) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 108858027147334) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719037) (lf 8117450179329202356244) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51129237020685) (lf 7084306412609045069848) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021021) (lf 122604673957896) (lf 139100906021021) (lf 139100906021021)) (node (lf 942115) (lf 1099000919389798492) (lf 942115) (lf 942115)) (node (lf 3178761) (lf 9002893903664964468772) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3260743) (lf 9002839863767970807850) (lf 4630814725)) (node (lf 1026913085091496068) (lf 105564391079976) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14832722117) (lf 909832139095752740) (lf 14832722117) (lf 14832722117)) (node (lf 16980517101) (lf 945837291111350284) (lf 16980517101) (lf 16980517101))) (node (node (lf 5301985295) (lf 3178861) (lf 9003002001051137835064) (lf 5301985295)) (node (lf 15906349221) (lf 13825114190) (lf 15906349221) (lf 15906349221)) (node (lf 64327135158293) (lf 1004411580903374904) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781975) (lf 1062964968028782604) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 702640712344371216) (lf 990902974870650954) (lf 14429642899)) (node (lf 35737953443865) (lf 131955757334612) (lf 35737953443865) (lf 35737953443865)) (node (lf 51133398294557) (lf 111063492853834) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007727) (lf 1062930883168370708) (lf 1007727) (lf 1007727))) (node (node (lf 8117414157133615939732) (lf 1080963976328036376) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8657575997) (lf 122606552645644) (lf 8657575997) (lf 8657575997)) (node (lf 1876069) (lf 6124985639985762959368) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 90166933520420) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355786375) (lf 3260753) (lf 9002839868166017318962) (lf 13355786375)) (node (lf 8486285992611741450374) (lf 981877083783987240) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644900102929432590) (lf 1004403883113906214) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855513644349823500462) (lf 1098968476816801804) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5435957257) (lf 3449251) (lf 990895278289190972) (lf 5435957257)) (node (lf 1071961176664260774) (lf 16107913306) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 47834326425623) (lf 105015977574460) (lf 47834326425623) (lf 47834326425623)) (node (lf 140754200477940) (lf 738671708655091732) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 101715094462601) (lf 100065222246416) (lf 990907372917162066) (lf 101715094462601)) (node (lf 136901614182553) (lf 1080987070233313366) (lf 136901614182553) (lf 136901614182553)) (node (lf 16980386013) (lf 122609640030288) (lf 16980386013) (lf 16980386013)) (node (lf 2023615) (lf 747687705076613156) (lf 2023615) (lf 2023615))) (node (node (lf 1826977) (lf 1080981568514342936) (lf 1826977) (lf 1826977)) (node (lf 1630403) (lf 12818448396) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 747672310303211528) (lf 15369543845) (lf 15369543845)) (node (lf 3227941) (lf 9002812839971183280166) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11342520455) (lf 3277145) (lf 846777890921480248) (lf 11342520455)) (node (lf 7046766629) (lf 16107552814) (lf 7046766629) (lf 7046766629)) (node (lf 1728595) (lf 1004403883382341674) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 846777889042399244) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 1008895937198424092) (lf 909834882237677636) (lf 12013723795)) (node (lf 102816619585683) (lf 7896134310629814681664) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332287348761) (lf 122608700555332) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846119099) (lf 7231952420594004721684) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361555) (lf 1116971880478834704) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109995) (lf 860277697908342792) (lf 138001260109995) (lf 138001260109995)) (node (lf 70925010280529) (lf 115455701016658) (lf 70925010280529) (lf 70925010280529)) (node (lf 17249018081) (lf 8117396144929766834212) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214797329) (lf 105563585773596) (lf 2214797329) (lf 2214797329)) (node (lf 12027736550504384708614) (lf 1004393986301149204) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196222757368004648) (lf 7748461248061741924360) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3244337) (lf 7453367402570055188518) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155653) (lf 3227955) (lf 8707745999584586399782) (lf 155653)) (node (lf 6510092321) (lf 16107405340) (lf 6510092321) (lf 6510092321)) (node (lf 14430036103) (lf 1004411578487455764) (lf 14430036103) (lf 14430036103)) (node (lf 8255283307) (lf 9002839845076273135624) (lf 8255283307) (lf 8255283307))) (node (node (lf 10268844169) (lf 3490139) (lf 7748515317645549535288) (lf 10268844169)) (node (lf 7046897705) (lf 1080977171944161326) (lf 7046897705) (lf 7046897705)) (node (lf 63227623530515) (lf 891817740988891178) (lf 63227623530515) (lf 63227623530515)) (node (lf 2007157) (lf 945857082320945164) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 11678277678) (lf 1098986069003206724) (lf 7748434236364146507923)) (node (lf 1089973376620322978) (lf 131954280923200) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 66526963769369) (lf 107759119622212) (lf 66526963769369) (lf 66526963769369)) (node (lf 68727329366077) (lf 8117396136133673811988) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111123) (lf 8265123208911926280208) (lf 14698111123) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 1004400582565707784) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709958095008) (lf 120952655151192) (lf 123709958095008) (lf 123709958095008)) (node (lf 3162371) (lf 846766895805202468) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 1062940778773020710) (lf 7158066364012550996100)) (node (lf 1368227) (lf 8265105201110486532124) (lf 1368227) (lf 1368227)) (node (lf 12175328519691862294538) (lf 747687704472633380) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 200118431989860) (lf 74773770731528) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 909820593553129611) (lf 3195235) (lf 990893079265935416) (lf 909820593553129611)) (node (lf 12550791339) (lf 117660227125306) (lf 12550791339) (lf 12550791339)) (node (lf 1089990970752647314) (lf 97862910869554) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 138555110105316) (lf 108857020432396) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 85772108734596) (lf 131956429054048) (lf 990900775847329862) (lf 85772108734596)) (node (lf 9076653869361651925158) (lf 1080981572138221646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855819) (lf 990900782491205702) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664395965) (lf 9002920916466635718676) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127663781805736280076) (lf 9150341748868272947224) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 532543) (lf 1004423672310235144) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 1099008066416705644) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 909817291662245924) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3260747) (lf 8117477213021594533930) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 138549740404776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14765605060) (lf 1004418176631062564) (lf 14765605060) (lf 14765605060)) (node (lf 7449927727) (lf 747687700647411724) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745222795) (lf 3342701) (lf 7748515319844572790844) (lf 11745222795)) (node (lf 129754989936804) (lf 138552290541646) (lf 129754989936804) (lf 129754989936804)) (node (lf 48933972254741) (lf 1004418177973239864) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528440295513) (lf 134148203937804) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 31337759285257) (lf 7084306408210998558736) (lf 1062964968028782672) (lf 31337759285257)) (node (lf 11511308765289750265880) (lf 1135026961187029076) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725718556701) (lf 122609103208522) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105595) (lf 6272640672762163413028) (lf 2105595) (lf 2105595))) (node (node (lf 778273) (lf 1080969473886257176) (lf 778273) (lf 778273)) (node (lf 141300197728417) (lf 122607492284428) (lf 141300197728417) (lf 141300197728417)) (node (lf 7852630117) (lf 6125057697579801018376) (lf 7852630117) (lf 7852630117)) (node (lf 3490073) (lf 1062939679261524004) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13356032135) (lf 3227987) (lf 9002920932959310135346) (lf 13356032135)) (node (lf 31338833174565) (lf 8265105207707556298792) (lf 31338833174565) (lf 31338833174565)) (node (lf 1071978770998051014) (lf 1004413778718703654) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17181843694) (lf 91265370996748) (lf 17181843694) (lf 17181843694))) (node (node (lf 9731948680) (lf 3391869) (lf 8117513251714218213436) (lf 9731948680)) (node (lf 3154452497) (lf 16913399932) (lf 3154452497) (lf 3154452497)) (node (lf 118211661586583) (lf 1062972120223285308) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 6789149498030877360148) (lf 8389615707) (lf 8389615707))) (node (node (lf 6789122479188201341064) (lf 16107307024) (lf 1098993765584797778) (lf 6789122479188201341064)) (node (lf 9150449853405433495704) (lf 9150593986731289870426) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1826911) (lf 122610311200848) (lf 1826911) (lf 1826911)) (node (lf 8658067577) (lf 765702103586127908) (lf 8658067577) (lf 8658067577))) (node (node (lf 1237135) (lf 1117024659184746520) (lf 1237135) (lf 1237135)) (node (lf 1459212463387459588) (lf 14965997580) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 6912794663) (lf 9002758780282980319240) (lf 6912794663) (lf 6912794663)) (node (lf 3211559) (lf 828753596807315494) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155655) (lf 3506487) (lf 909818391173873702) (lf 155655)) (node (lf 15100813469) (lf 927827290783072284) (lf 15100813469) (lf 15100813469)) (node (lf 13289160840) (lf 122605479264276) (lf 13289160840) (lf 13289160840)) (node (lf 16040960235) (lf 846751503716155400) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 3277149) (lf 9002893914660080746552) (lf 1138699)) (node (lf 92919941079177) (lf 1080983769014026286) (lf 92919941079177) (lf 92919941079177)) (node (lf 102158438020456222141603906) (lf 93464864358442) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936103172250681444) (lf 1062950674377408524) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 83418980732527781374738436) (lf 1966147) (lf 8707809066472044118084) (lf 83418980732527781374738436)) (node (lf 1499191) (lf 1080983770221985856) (lf 1499191) (lf 1499191)) (node (lf 12691900407449987498008) (lf 1062972120760156228) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 114852675792889672121417788) (lf 7231970434992514236436) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8043618171440365453450) (lf 9150593946049359642640) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 1004410478170505224) (lf 68723570860061) (lf 68723570860061)) (node (lf 843877) (lf 129749620613208) (lf 843877) (lf 843877)) (node (lf 3252619) (lf 7453367401470543560740) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 1098969576328986662) (lf 2483101701)) (node (lf 1315073083908046852) (lf 9298167905236374257692) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 15772377291) (lf 860288694903832612) (lf 15772377291) (lf 15772377291)) (node (lf 16175177963) (lf 738671705165299724) (lf 16175177963) (lf 16175177963))) (node (node (lf 1206980094371930122) (lf 3342691) (lf 945857082723811384) (lf 1206980094371930122)) (node (lf 15772115115) (lf 12885590080) (lf 15772115115) (lf 15772115115)) (node (lf 64327403610195) (lf 122607492726834) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986667575) (lf 5906235404) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838675991) (lf 684626313834856464) (lf 108858631192646) (lf 5838675991)) (node (lf 1515577) (lf 1080983771161509966) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 108858631249990) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345000124) (lf 1098959680724140052) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121508719730843) (lf 113259898847256) (lf 121508719730843) (lf 121508719730843)) (node (lf 1581247) (lf 1062924286098661384) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 846751500762972168) (lf 1892547) (lf 1892547)) (node (lf 3260685) (lf 90166933454884) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4764803079) (lf 3408207) (lf 93465468338218) (lf 4764803079)) (node (lf 127005338443943) (lf 7084387486198430908456) (lf 127005338443943) (lf 127005338443943)) (node (lf 15839494340) (lf 105014367158308) (lf 15839494340) (lf 15839494340)) (node (lf 16175194319) (lf 909817289648668684) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892968591) (lf 3195253) (lf 891816085681651772) (lf 13892968591)) (node (lf 3154436111) (lf 1966164) (lf 3154436111) (lf 3154436111)) (node (lf 64327672045589) (lf 101162049855544) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926621024345) (lf 1099008059235991564) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 84626873552489231146975240) (lf 8264898028930557345808) (lf 134148203937872) (lf 84626873552489231146975240)) (node (lf 136902151184567) (lf 136355548954708) (lf 136902151184567) (lf 136902151184567)) (node (lf 12839492374438441861148) (lf 122609103339594) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105535) (lf 7231871364596804927524) (lf 2105535) (lf 2105535))) (node (node (lf 188431) (lf 1080977170467766296) (lf 188431) (lf 188431)) (node (lf 1153027620231151776) (lf 107764957872140) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852564517) (lf 738665111585325064) (lf 7852564517) (lf 7852564517)) (node (lf 3359007) (lf 7231889380094826070054) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740061023700435124228) (lf 3424597) (lf 1062947375842721842) (lf 9740061023700435124228)) (node (lf 2751782921) (lf 1080987067146305576) (lf 2751782921) (lf 2751782921)) (node (lf 8781650092016033906830) (lf 122606687289382) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 882798990016725004) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422724115) (lf 3359103) (lf 1062952873400926268) (lf 3422724115)) (node (lf 167130062766120) (lf 131953609834550) (lf 167130062766120) (lf 167130062766120)) (node (lf 1108007568553951382) (lf 909834883244310596) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599019) (lf 747678908983590932) (lf 16980599019) (lf 16980599019))) (node (node (lf 828750302635278472) (lf 1080969473349386256) (lf 129749620686936) (lf 828750302635278472)) (node (lf 33539064487963) (lf 14965792780) (lf 33539064487963) (lf 33539064487963)) (node (lf 778319) (lf 129749620613200) (lf 778319) (lf 778319)) (node (lf 8658034753) (lf 6936804524210208047140) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826959) (lf 756690504942682140) (lf 1826959) (lf 1826959)) (node (lf 1876165) (lf 14966128652) (lf 1876165) (lf 1876165)) (node (lf 16577781927) (lf 801715505831755784) (lf 16577781927) (lf 16577781927)) (node (lf 3195179) (lf 7231970444888118886438) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 91266445082662) (lf 1138821)) (node (lf 15100813457) (lf 1080977170736201756) (lf 15100813457) (lf 15100813457)) (node (lf 1605768) (lf 990873288258060308) (lf 1605768) (lf 1605768)) (node (lf 16040943819) (lf 909801896888844296) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033271307) (lf 3375457) (lf 8707755016679445807160) (lf 5033271307)) (node (lf 101166412513444) (lf 105565330604086) (lf 101166412513444) (lf 101166412513444)) (node (lf 102158438020456222074355730) (lf 1004423674591936554) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724936103172250566740) (lf 990895278289027084) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10182981046451145187332) (lf 131955220398115) (lf 1062957271447437380) (lf 10182981046451145187332)) (node (lf 65424767508519) (lf 963883575726997582) (lf 65424767508519) (lf 65424767508519)) (node (lf 50033349713947) (lf 909835989198389318) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067180221) (lf 882786896194338836) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 18143888187405) (lf 1080949682676662296) (lf 18143888187405) (lf 18143888187405)) (node (lf 139101174472891) (lf 1004413776705437704) (lf 139101174472891) (lf 139101174472891)) (node (lf 942183) (lf 122610311299164) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 8117450188125295378468) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 828755795293700138) (lf 4630618117)) (node (lf 1315106069256880132) (lf 1080959579355201576) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 129206509461643) (lf 1004410480049553444) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175177957) (lf 846758097832804364) (lf 16175177957) (lf 16175177957))) (node (node (lf 3154255887) (lf 3260777) (lf 1062950674377670712) (lf 3154255887)) (node (lf 12684976293) (lf 16107700288) (lf 12684976293) (lf 12684976293)) (node (lf 51132995624981) (lf 1099000916571226162) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130743) (lf 134148203872268) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282175639) (lf 9150269686876188377104) (lf 111057654382666) (lf 12282175639)) (node (lf 31339772715033) (lf 1117024662808625230) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057755) (lf 1062972120894373958) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056891) (lf 9002956945263654748180) (lf 1056891) (lf 1056891))) (node (node (lf 121508719730837) (lf 16107372568) (lf 121508719730837) (lf 121508719730837)) (node (lf 1581121) (lf 105013292728332) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 74773770108936) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 8117513238520078680100) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9597689991) (lf 3178833) (lf 9003074050948594499626) (lf 9597689991)) (node (lf 127005875364007) (lf 9298023796645367906344) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028197556295) (lf 1099000915631702052) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911055) (lf 990882084149297164) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140957193) (lf 3252619) (lf 8117477222917199183932) (lf 1140957193)) (node (lf 131403384971431) (lf 16107880534) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 882810542942093372) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445145505848) (lf 7231862348601457147924) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054252200188107194376) (lf 95667175669776) (lf 129749620686928) (lf 84628054252200188107194376)) (node (lf 106115288604825) (lf 1080983771698380886) (lf 106115288604825) (lf 106115288604825)) (node (lf 16980353243) (lf 1099000918181838922) (lf 16980353243) (lf 16980353243)) (node (lf 2056383) (lf 7748380198661611896868) (lf 2056383) (lf 2056383))) (node (node (lf 1319063) (lf 1116976278525345816) (lf 1319063) (lf 1319063)) (node (lf 614467) (lf 122608834625548) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 6789149491433807593480) (lf 15906676901) (lf 15906676901)) (node (lf 3522847) (lf 765703203097755686) (lf 3522847) (lf 3522847)))) (node (node (node (lf 92918464454791) (lf 3178841) (lf 1098976173398753330) (lf 92918464454791)) (node (lf 57727112241161) (lf 1135039058768003112) (lf 57727112241161) (lf 57727112241161)) (node (lf 184723389923344) (lf 1062972118746890278) (lf 184723389923344) (lf 184723389923344)) (node (lf 16846332147) (lf 93465468026892) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403094675) (lf 3539327) (lf 9003002003250161090620) (lf 10403094675)) (node (lf 11289920815357227327522) (lf 1117024661198012470) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 66526426882133) (lf 945863680263340100) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846315707) (lf 765693306419363860) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959660571) (lf 981863889644453904) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 105012487356424) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 115455096979538) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 828752496758816804) (lf 17249050849) (lf 17249050849))) (node (node (lf 2214830097) (lf 9297915703657241051164) (lf 2214830097) (lf 2214830097)) (node (lf 56630687883271) (lf 134148203995148) (lf 56630687883271) (lf 56630687883271)) (node (lf 1621361843598311524) (lf 7305739390291907379208) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3359023) (lf 846767996390572070) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 945847188192903206) (lf 1204359)) (node (lf 319523) (lf 131951865004060) (lf 319523) (lf 319523)) (node (lf 58829174300683) (lf 1062972117538930708) (lf 58829174300683) (lf 58829174300683)) (node (lf 9224444023324234301610) (lf 74773770665992) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624270987) (lf 3490145) (lf 909828286778523704) (lf 13624270987)) (node (lf 101166412497032) (lf 16107618358) (lf 101166412497032) (lf 101166412497032)) (node (lf 133605361344659) (lf 1099000916034355242) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135043461982863588) (lf 107758045659148) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 702645114753925252) (lf 1008923975214694486) (lf 1062957271447568452) (lf 702645114753925252)) (node (lf 135802102669491) (lf 1117005965339295822) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357895706) (lf 122608834707526) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224653501) (lf 882786897804951572) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 51131384569877) (lf 756688305919426584) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953559197) (lf 1004418174752014344) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 129755190755432) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 891802891542118436) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 846770194340085802) (lf 10000343173)) (node (lf 1368103) (lf 11274977320) (lf 1368103) (lf 1368103)) (node (lf 15906463941) (lf 1004413778584485924) (lf 15906463941) (lf 15906463941)) (node (lf 1974509) (lf 81369766199308) (lf 1974509) (lf 1974509))) (node (node (lf 9731956875) (lf 3195245) (lf 1062950674377801784) (lf 9731956875)) (node (lf 12617859236) (lf 117661569302606) (lf 12617859236) (lf 12617859236)) (node (lf 51133264076869) (lf 1004413779926663224) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577781943) (lf 1098993765584617484) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 8043483056850111528976) (lf 111057654448202) (lf 12282159239)) (node (lf 66524816023593) (lf 1117010363385823316) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718605853) (lf 111057050402890) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007711) (lf 1098959680724205588) (lf 1007711) (lf 1007711))) (node (node (lf 990895282853224602) (lf 9150404799263056248856) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8657575993) (lf 105014500835340) (lf 8657575993) (lf 8657575993)) (node (lf 7315726437) (lf 6789068426640514777096) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 1062939679261392932) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208351879) (lf 3293521) (lf 9002857882564526833714) (lf 11208351879)) (node (lf 8486322021408760414342) (lf 1008898681950863400) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644899552838074382) (lf 846767993639108646) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140753663541484) (lf 828753594659684364) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5436088337) (lf 3506553) (lf 103361072988220) (lf 5436088337)) (node (lf 1071961176664260750) (lf 138553095848026) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215151174) (lf 103360469008444) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315284664) (lf 8117306064141126238228) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88520954912905) (lf 102264245534736) (lf 115455700959314) (lf 88520954912905)) (node (lf 864792845495894168) (lf 9150593984532266614870) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101304989) (lf 6376063056) (lf 15101304989) (lf 15101304989)) (node (lf 1958111) (lf 8707610890496253411364) (lf 1958111) (lf 1958111))) (node (node (lf 1269911) (lf 9150548914451132366872) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 6375997452) (lf 1663171) (lf 1663171)) (node (lf 1099008066820014244) (lf 747672310840082440) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3260709) (lf 6936804525309719674918) (lf 3260709) (lf 3260709)))) (node (node (node (lf 92918464454789) (lf 3293529) (lf 8117414170323392626744) (lf 92918464454789)) (node (lf 31338833158153) (lf 1080963977804431406) (lf 31338833158153) (lf 31338833158153)) (node (lf 50033618231379) (lf 1004406082405629994) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 882806686598234124) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161207443) (lf 837761900606865448) (lf 909834882774548548) (lf 14161207443)) (node (lf 133603213631667) (lf 8043708263219759530048) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526426882073) (lf 990899676537126980) (lf 66526426882073) (lf 66526426882073)) (node (lf 9298289549712696230074) (lf 7305739396888977145876) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361547) (lf 1134986279256752144) (lf 10537361547) (lf 10537361547)) (node (lf 7010609527555859234970) (lf 1004392885984198664) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471084095537184) (lf 122609640210514) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249018049) (lf 828752498369429540) (lf 17249018049) (lf 17249018049))) (node (node (lf 4362346521) (lf 10469670940) (lf 4362346521) (lf 4362346521)) (node (lf 14430101703) (lf 1004396185324437524) (lf 14430101703) (lf 14430101703)) (node (lf 1621361843598311464) (lf 828737104132898824) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3309873) (lf 882796791798988838) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 286725) (lf 3309875) (lf 9002893904764476096550) (lf 286725)) (node (lf 10805813401) (lf 138548935098396) (lf 10805813401) (lf 10805813401)) (node (lf 8486466157489704943750) (lf 1004413777510744084) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 846751502105542664) (lf 7315742795) (lf 7315742795))) (node (node (lf 11342585993) (lf 3539291) (lf 882806687940509752) (lf 11342585993)) (node (lf 7046766601) (lf 131953072963630) (lf 7046766601) (lf 7046766601)) (node (lf 63228026216531) (lf 909832139498405930) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528306159701) (lf 101160975794188) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1220629) (lf 13087801408) (lf 945863679793578052) (lf 1220629)) (node (lf 1089971177395601554) (lf 8043744292016778559552) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12691900407449987498068) (lf 122608700686404) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 68727329235005) (lf 828743702276407316) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627467) (lf 1080983767000760336) (lf 12550627467) (lf 12550627467)) (node (lf 1548349) (lf 1004403881100640264) (lf 1548349) (lf 1548349)) (node (lf 1153045214564941984) (lf 122610311200856) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3187075) (lf 8117414159328276348964) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3547567) (lf 1098969576328855590) (lf 1089541)) (node (lf 1400995) (lf 8265123215508996046876) (lf 1400995) (lf 1400995)) (node (lf 14698537163) (lf 1004393987374891044) (lf 14698537163) (lf 14698537163)) (node (lf 200119438647402) (lf 990866691792273416) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 9887580933094851559428) (lf 3228003) (lf 101162049732664) (lf 9887580933094851559428)) (node (lf 11745452171) (lf 123157785346106) (lf 11745452171) (lf 11745452171)) (node (lf 8929206034056095482002) (lf 122607492530226) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 108858631045132) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910035) (lf 6198790635077291409424) (lf 108858631127110) (lf 1677910035)) (node (lf 9076653869361651925142) (lf 9150548944137946316878) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 990900776048754758) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104127525053) (lf 81369766690836) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 85837127663781805736230924) (lf 1080959578281459736) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516155) (lf 105012488110088) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 666607512983797768) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 945846087204864036) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3293515) (lf 945849385739747370) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 7084369471799921393704) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15839346884) (lf 122606553071652) (lf 15839346884) (lf 15839346884)) (node (lf 7449731119) (lf 828752495148040204) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706443) (lf 3285391) (lf 882808886963765308) (lf 13892706443)) (node (lf 15839232164) (lf 14362001492) (lf 15839232164) (lf 15839232164)) (node (lf 64327403610133) (lf 105015709204536) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528306077785) (lf 120953259130892) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 48929945329673) (lf 756683907872915472) (lf 120952453791824) (lf 48929945329673)) (node (lf 11511308769138242289688) (lf 131956428505172) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 12839492374438441861204) (lf 990902975072010314) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105591) (lf 6567788577942053109796) (lf 2105591) (lf 2105591))) (node (node (lf 221207) (lf 9150449835259330035736) (lf 221207) (lf 221207)) (node (lf 869299194305118368) (lf 105015708942348) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315693637) (lf 6789140484234552836104) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 1098968476817358884) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3277139) (lf 97862441107506) (lf 1122313)) (node (lf 22542605918217) (lf 1080981569588084776) (lf 22542605918217) (lf 22542605918217)) (node (lf 999912930287337614) (lf 105014501179430) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17181843692) (lf 91266444738572) (lf 17181843692) (lf 17181843692))) (node (node (lf 10738606222) (lf 3416479) (lf 9002956967253887303740) (lf 10738606222)) (node (lf 4362461201) (lf 1080969475899523126) (lf 4362461201) (lf 4362461201)) (node (lf 135804116066455) (lf 891820491177246788) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615675) (lf 7231871355800711905300) (lf 8389615675) (lf 8389615675))) (node (node (lf 720660063086346376) (lf 138548129792016) (lf 9003074072938827055186) (lf 720660063086346376)) (node (lf 1116998273120665752) (lf 9298167939321234718810) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 794719) (lf 12818645072) (lf 794719) (lf 794719)) (node (lf 8658067553) (lf 801730898994544676) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564823) (lf 1135039057694261272) (lf 1564823) (lf 1564823)) (node (lf 1459221259480481796) (lf 120952655151116) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911047) (lf 6789167505832317108232) (lf 16040911047) (lf 16040911047)) (node (lf 3227943) (lf 828753597881057318) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155659) (lf 3522871) (lf 945847186716491814) (lf 155659)) (node (lf 12953329817) (lf 7896134290838605381660) (lf 12953329817) (lf 12953329817)) (node (lf 13289160840) (lf 1004418175557320724) (lf 13289160840) (lf 13289160840)) (node (lf 16846266603) (lf 882780299124572168) (lf 16846266603) (lf 16846266603))) (node (node (lf 1006739467) (lf 3293533) (lf 7453376419664914595896) (lf 1006739467)) (node (lf 101716168335497) (lf 1080987067548958766) (lf 101716168335497) (lf 101716168335497)) (node (lf 102157552558725185994768402) (lf 122606955659306) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724936103172250681428) (lf 1098979471933243404) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10182981046451145187346) (lf 131954281570368) (lf 9002956971651933814852) (lf 10182981046451145187346)) (node (lf 31339772796967) (lf 1080987068756918336) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 1098986074036666436) (lf 1794139) (lf 1794139)) (node (lf 139105067245805) (lf 846758099175309332) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1286173) (lf 9298167898639304491024) (lf 1286173) (lf 1286173)) (node (lf 68723839311901) (lf 891817738707189768) (lf 68723839311901) (lf 68723839311901)) (node (lf 876645) (lf 129757338239064) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 882795692287361060) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 9003074048749571244070) (lf 4630585349)) (node (lf 1315106069458231330) (lf 1135039057962696732) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 14698504331) (lf 860290893927120932) (lf 14698504331) (lf 14698504331)) (node (lf 16175177963) (lf 747678904554258444) (lf 16175177963) (lf 16175177963))) (node (node (lf 1206980094170578948) (lf 3178857) (lf 9002956965054864048184) (lf 1206980094170578948)) (node (lf 15771984011) (lf 117660629778496) (lf 15771984011) (lf 15771984011)) (node (lf 48933972369429) (lf 1062972119552196658) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130803) (lf 120952453726220) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838921751) (lf 7895891089861657165840) (lf 9003074066341757288518) (lf 5838921751)) (node (lf 35737953558569) (lf 9150566958536455831630) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956382669815962) (lf 122608834904134) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513899808129212) (lf 945837291514511380) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103914654638229) (lf 10201235480) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564859) (lf 1062972116733624328) (lf 1564859) (lf 1564859)) (node (lf 1892515) (lf 74772159496200) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 1062939679261327396) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617368583) (lf 3457359) (lf 1098971775352045610) (lf 2617368583)) (node (lf 100616656707719) (lf 864783493069537320) (lf 100616656707719) (lf 100616656707719)) (node (lf 1695823) (lf 122606553202724) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 90165322481676) (lf 16175194287) (lf 16175194287))) (node (node (lf 7600842263877932630150) (lf 3277173) (lf 891816086218522684) (lf 7600842263877932630150)) (node (lf 7449468967) (lf 16912449620) (lf 7449468967) (lf 7449468967)) (node (lf 64327135043605) (lf 1062954527768805432) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926621024313) (lf 6125057704176870785044) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 84628054252200188107210772) (lf 1080956279209656336) (lf 120953259130960) (lf 84628054252200188107210772)) (node (lf 101717107875993) (lf 138554572243028) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101305051) (lf 1062960569982378058) (lf 15101305051) (lf 15101305051)) (node (lf 2056439) (lf 7305658340891777351716) (lf 2056439) (lf 2056439))) (node (node (lf 778263) (lf 981868287690965016) (lf 778263) (lf 778263)) (node (lf 1153027620231119008) (lf 107758515421196) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6778560549) (lf 8117306057544056471560) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 7305676356389798494246) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9740061028098481635332) (lf 3359063) (lf 1098976173398556722) (lf 9740061028098481635332)) (node (lf 7046766631) (lf 9150593959243499175976) (lf 7046766631) (lf 7046766631)) (node (lf 53331750412305) (lf 1004423674323501094) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255332403) (lf 93463857414156) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570207763) (lf 3383707) (lf 1098981670956761148) (lf 5570207763)) (node (lf 167128854757392) (lf 1080981570527608886) (lf 167128854757392) (lf 167128854757392)) (node (lf 1108007568553853078) (lf 1004413780731969604) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599003) (lf 9002758786880050085908) (lf 16980599003) (lf 16980599003))) (node (node (lf 828750302635262088) (lf 9150449830861283524624) (lf 134148204068952) (lf 828750302635262088)) (node (lf 94902964506261946789871642) (lf 122606687084582) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1843423) (lf 129757338239056) (lf 1843423) (lf 1843423)) (node (lf 8657838145) (lf 7231952429390097743908) (lf 8657838145) (lf 8657838145))) (node (node (lf 8191210140627507527822) (lf 8043537106642709839900) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1613957) (lf 129755190755340) (lf 1613957) (lf 1613957)) (node (lf 15503777959) (lf 9002812823478508863496) (lf 15503777959) (lf 15503777959)) (node (lf 3244331) (lf 7305757421183091310630) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 1062940778772955174) (lf 1204357)) (node (lf 15101075617) (lf 963856087936303132) (lf 15101075617) (lf 15101075617)) (node (lf 1663051) (lf 1004423673115541524) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 945830694042075144) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885804043) (lf 3408225) (lf 9002902921859335503928) (lf 2885804043)) (node (lf 92919873962120) (lf 12214501430) (lf 92919873962120) (lf 92919873962120)) (node (lf 133605361377491) (lf 105014769811498) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028083) (lf 103361072824332) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 86321931657363) (lf 123156241842260) (lf 1098986069003272260) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 981897974504915022) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961290) (lf 1004413780866187334) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139105067049149) (lf 7748515297854340235284) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 33537319477261) (lf 92369177608216) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685107357) (lf 105012487913480) (lf 12685107357) (lf 12685107357)) (node (lf 942187) (lf 1062970465587028060) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 882795693897973796) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 828755795830571050) (lf 2483200005)) (node (lf 11342749829) (lf 100066832859176) (lf 11342749829) (lf 11342749829)) (node (lf 129207314768011) (lf 891817740586237988) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175177957) (lf 909808493555515404) (lf 16175177957) (lf 16175177957))) (node (node (lf 5301739535) (lf 3309929) (lf 1098979471933505592) (lf 5301739535)) (node (lf 15906201765) (lf 136352327729216) (lf 15906201765) (lf 15906201765)) (node (lf 64327135158341) (lf 882810542673657912) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880279) (lf 115454627168268) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429659287) (lf 6198808649475800924176) (lf 1062960569982255178) (lf 14429659287)) (node (lf 66524279136297) (lf 981902372551442516) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555816989) (lf 1098987168514957382) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056863) (lf 990873288056700948) (lf 1056863) (lf 1056863))) (node (node (lf 846764701413228692) (lf 136349643374616) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 4362575929) (lf 122605478772748) (lf 4362575929) (lf 4362575929)) (node (lf 1990819) (lf 1062924286097981448) (lf 1990819) (lf 1990819)) (node (lf 3195157) (lf 945846088681275428) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134560903) (lf 3211601) (lf 828760193340211250) (lf 10134560903)) (node (lf 6715398561535624495238) (lf 1080977171541508136) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 43435743043599) (lf 1004396186532397094) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911023) (lf 90166933094412) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361882121) (lf 3375481) (lf 945859281344397372) (lf 44531361882121)) (node (lf 131403384971407) (lf 138552827412566) (lf 131403384971407) (lf 131403384971407)) (node (lf 48934106587207) (lf 1004410481660166204) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554745) (lf 738671708118220820) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 84122774184073) (lf 783705505637187600) (lf 134148204068944) (lf 84122774184073)) (node (lf 136902151184553) (lf 9150566962934502342742) (lf 136902151184553) (lf 136902151184553)) (node (lf 14832853149) (lf 115461539381328) (lf 14832853149) (lf 14832853149)) (node (lf 2023663) (lf 747687704002871332) (lf 2023663) (lf 2023663))) (node (node (lf 1319055) (lf 8043744270026546003992) (lf 1319055) (lf 1319055)) (node (lf 680003) (lf 111063492804620) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 6936723444023752441864) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 9002776811174164250662) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9731907719) (lf 3211609) (lf 9003074055346641010738) (lf 9731907719)) (node (lf 3825541157) (lf 105564793733166) (lf 3825541157) (lf 3825541157)) (node (lf 1513262256791076880) (lf 1099000915765919782) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16443662547) (lf 97861903990796) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013707411) (lf 131952335323160) (lf 1098981670956892220) (lf 12013707411)) (node (lf 11289920813158002606098) (lf 1080969476167958586) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 48934106603545) (lf 1004418178778546244) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846250203) (lf 9002776801278559600660) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107144219) (lf 1008885487811330064) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648939) (lf 122604673400840) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843297) (lf 122609640079442) (lf 1843297) (lf 1843297)) (node (lf 17249050817) (lf 7748461263454904713252) (lf 17249050817) (lf 17249050817))) (node (node (lf 4362346525) (lf 1080959578549895196) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504854511682) (lf 134155384815628) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196222757368004648) (lf 7453313342881852227592) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3178801) (lf 8707709970787567370278) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 9002956955159259398182) (lf 1597575)) (node (lf 352291) (lf 1116978477548601372) (lf 352291) (lf 352291)) (node (lf 12175328519692063694914) (lf 1098959680724262932) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1941613) (lf 1062924286098538504) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 3514795) (lf 9002920936257845018680) (lf 11476885643)) (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (node (lf 1089990970954113218) (lf 882810542271004722) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 138555110105330) (lf 107759119400972) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 85772108734610) (lf 131955757334563) (lf 1098986069003403332) (lf 85772108734610)) (node (lf 101717107859607) (lf 1135020364117213262) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 1004418178912763974) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224522429) (lf 8707745989688981749780) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51131384569869) (lf 7895963151853741735960) (lf 51131384569869) (lf 51131384569869)) (node (lf 16980123837) (lf 74773166751752) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 129757338239080) (lf 1892581) (lf 1892581)) (node (lf 3227913) (lf 891802892078989348) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3162443) (lf 882798990822244394) (lf 11074084997)) (node (lf 30239724216359) (lf 117659019165736) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906611403) (lf 105014366961700) (lf 15906611403) (lf 15906611403)) (node (lf 16980484325) (lf 990873288056143884) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731956871) (lf 3244397) (lf 1098979471933636664) (lf 9731956871)) (node (lf 129754989936804) (lf 119860592590926) (lf 129754989936804) (lf 129754989936804)) (node (lf 64327672078421) (lf 101160438980664) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577650871) (lf 120952453791756) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 1080949682139791376) (lf 115454627168336) (lf 14429642887)) (node (lf 66524816023577) (lf 1008926169741606996) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057749) (lf 122609103142986) (lf 68725987057749) (lf 68725987057749)) (node (lf 974959) (lf 9003001981259928535060) (lf 974959) (lf 974959))) (node (node (lf 990895282651873428) (lf 1080966175351324696) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 96718788228421268288241696) (lf 122606686879756) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852597349) (lf 666607517547266056) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 1098968476817227812) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355835527) (lf 3342673) (lf 8707746006181656166450) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 131952670310440) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813078204559) (lf 846767995786592294) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663541484) (lf 882796790993436684) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 82209907356971112272592904) (lf 3187075) (lf 1062952873400860732) (lf 82209907356971112272592904)) (node (lf 1071961176664227982) (lf 16107962464) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103366625961301253300994070) (lf 122608163618876) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905708437688) (lf 738671709728833556) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 101715631349909) (lf 105562780467216) (lf 1062964968028831826) (lf 101715631349909)) (node (lf 1116998273120780456) (lf 9298167937122211463254) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 139103322218653) (lf 14965997648) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958079) (lf 9002758795676143108132) (lf 1958079) (lf 1958079))) (node (node (lf 1269903) (lf 8265123213309972791320) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 14965932044) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 8117315064743311228936) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 7231952430489609371686) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9731907717) (lf 3359067) (lf 846777891995222072) (lf 9731907717)) (node (lf 57728185999397) (lf 1080966176827719726) (lf 57728185999397) (lf 57728185999397)) (node (lf 63227757764691) (lf 882798990016897066) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846315699) (lf 891813885987192844) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013756563) (lf 1008898686447255592) (lf 107758045757508) (lf 12013756563)) (node (lf 133602945163411) (lf 1080977173152120896) (lf 133602945163411) (lf 133602945163411)) (node (lf 66526963769429) (lf 1004423676336767044) (lf 66526963769429) (lf 66526963769429)) (node (lf 2072701) (lf 7453313349478921994260) (lf 2072701) (lf 2072701))) (node (node (lf 12550643867) (lf 8265105194513416765456) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150620029098) (lf 1004393985495842824) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095471648) (lf 1062972121699680338) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17248952545) (lf 8707691955289546227748) (lf 17248952545) (lf 17248952545))) (node (node (lf 6509830169) (lf 117658213859356) (lf 6509830169) (lf 6509830169)) (node (lf 15503843527) (lf 1004406080929234964) (lf 15503843527) (lf 15503843527)) (node (lf 1621361843598295080) (lf 8117396129536604045320) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3326257) (lf 7748515307749944885286) (lf 3326257) (lf 3326257)))))))
set_option maxRecDepth 524288 in
private def p34363 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37f42dd91a31ef11e260c7814302351e1e43788ef0f7d16968fe90b723d24164415878910ae20a43c3886107c21694287851f23b642b4781866b092603ac21f85570bba010c09145a5907e16646fe85a50b4210e422790a31d0e035c23a51e9899e132425b8f03216242b407c91f4a0b316ec1f3483f8b764164843883f23d1468e1408230907f20b43c687ab0b3237f4743808d107d41662cc8dfd1d0e00a404685bb0bb63de414082310fb61e343d5883f8b36428a3c7c7030c51166e01480d7015516662cd90870bb6174c7bc90b523da1e3c2cd90870ba642d48fe90b7107e19ac85685990b2e023401085bb0b4a168c252850f084a40de8d186248b37166c74348b1a3de20b23f5d1b91051166e1f091fd216e20fc33690590b3616642cb85950f1e023401085bb0b4e168c45891e90bba20a43c387eb23ee40dc1518369061147de01a91f6a3eb16942d184b723e920fe41f90b5116316ec2e9908723d220c43c987df0baa3de410d88b1242920fe3c785bb24323de42ed908723d220b43c6883f117e426c0519207206d47a61e8920507cd20fe303878f24323de42ed908723fa42dc2dd862507a2023401085bb0b4a168c45d88bf0f0e1e3441f882d084a0f8c28784b723d1486630f91fd0b76086c11585dd23da0f54303840921261784909c6250b3a482645d88df114547b63c7909b1d0e028c81b86090c3e47f411585dd043616ec8f68835a3de1f6a3c7d1fd216e20d42d385a524263de490490870082009490c827b0f1d4866335866d215a040c82c478fa4263de490e8f03006e47f485b821b0b7608cc3ee878f119e1f6c3c688bf2412421c2e990b524321c0c2668692a43b20d42d385a523fa42dc9098f792412421c020802501d6086c2dd85a101ee4164336921d045e1f5c3ec87870f1220043fc82f906d2487c81b82b31d0e0b2417780d92145487e9099209210e174c14f82c0845f086c117521da426486e13d8f78a3d7086c8f55219a16210ec84d92178c0e1892904d2131ef200ec1e8821b23fa42dc2dd9209007a3c0c90b91e6a413484c7bc803b043620d48fe90b70b76169c2d280252412485e41887930fbe485613d8232846b086c11a5213906a47f485b85a70b4a00fc01285db210e175485a85bb1d0e00d4904882d0f1a22fc31386250e0a182483d82b5206d48261e891e707d63c0c25b80f92159481e3048624916317542e98f790076421a41ac0591fca08742dd88351ef209a4458822e906b20d42ed9087240b00d47434835a41240dc41a80591fca481c84392051ef2016c84983d30b76175485a83e7105a1e3445f91fd216e0ad483d92118e0a189a8fbc5bb07ce20a43c388a30baa42d42ce920f0cda1c1482c91f720f5482641a80591fca481c84392051ef2175485a805b212608741e985bb0c124822907c3e70c524836416920b91aa22fa904ce8701260f9c41487870fd60b2c150520580b23f9410e85bb2409481e10e85bb0bb63de4902c269046520d602d90930092007441a90871162480e2ed8f78a4030b2c81b48358fbe1e4c41887d70f0e20d42f083d323fa42dc2dd85a50b460fec1f484d5096e128c85648b180b23f9413485bb0fb21e24458805b212647fe2f085f8a3fb16ec2ec85d71ef2421c1e8803b23fa1f7c3c9883107cd47f62ec8f790bae421c01d85bb23f547c68f887eaa3f709ec11851f98d7e050419351f78b4e168c1bb8308a3eb42b428f84a4a3e720fc8f8c8df105147be3c688bf0c4947b62ed8f7923d700cc11a51e9894a42b20abc15d02ae07ba8f3c5cb0072133c1f551e58cfe1bec18451e3897603bc08951e18b9a08d28efc6bf028213b28eec1f903a215f43e688ef1129476e287851f215a0f5c33580ef0925476608991d78fba1ee646387b8a3ab20fc46f87a6a3a7066c05851d18f8a227c46e51cf83ae075416f87570651235e32782de8ccf0ea409586a906321b5440488ef11ad0496377852a823f049400b811e8c5715bc2c546278c56163c31346618cc21d2433351cd8b2617e28e5c0f501e607ba8e4c80111be232a8dac5fb0fc746d43f151c78cb211a28e2c3b30cb20b7a8e1c3b305b91cce2ba865908d91cc639887450e65462e114918aa353002400191a8a38315d423451bf8bb2447a8dec7e9107b224c41e51bb91be20fa8dcc787106946de00380010bc609128dac8df115d46ce46f87eaa36320dc42048138e0a18a23cbc7971025219e3c78866a35f002400091ad8bc20fe28d5c789116120de3c48836a353181c21151a78846469642387f0a34720fc46f88ba8fcb23843f242d987660b62423c793108d46863f288e10fd9467e46f87e2900b20143f7c8d50fdd46762f185faa33703e409147b391921eca8ccc13b027e00928cbc13d027200928cac133026200921e6c3ad0799464e37781810a554646032825c8d4b15c4213846880fb03dc183407580ea01f4012469f8d4a168c34f518f8a0213fc27989dca31b25ec4bb84f912e5462e07b8679060d46260ea81dd037916b6103813502d9007e112801f0b5a097a8c3c1d703be06f2118c21b0461461611285ab05fa097a8c1c74d0e8a05fc1c0518181ee00942da8308a2ff0a2c163517da2fa13fc27a8b52a2fb2d942798b56a2f712ac25e8f30a2f30f4426283e4a2ef16dc2da807b010600928bac205077d) (ReplayFast.packedGroup 6 0x11962ba846488d715d4235432587620c92194c3b106510cae1d8832a893f0f7c24f4385875e0e121bfc3af06fd0df61d7837c84bb089412e4259844a096212fc22504bd0c0e1148302860f08a418344a787be129a250c3df0941095e112825689e315cc27844ef8ae613ba276c57309d90c8e1d88322864f0ec4193430b84520c2a182c22906090c2611483088567089c159440787b6101a252c3df094913a62b984e889d715cc27543c9875a0f221e5c3ad07950f1e1d683c68a5f15c4297452b8ae214aa294c5710a5114b62b8852c8b0b15bc2c245838ade160a2c4c56f0b114b1e1ed92c6a58b0d4c962528987be4a22974c5d9246549661119258a3bf15cc8ef51f5845247d28fcc3b123f14b9e3278664a5cb053c971c8990f87236c3e142dd84ae09742f482dca5c3464420852dfa322104a96ec0f92396499c91552db80720fa296cc5ab0d39202e46d880aa5af01740f751c9a3920bda96ac2a506f94b4e0bf81b6a5a3095c12c80130b3e08ea468c69107d220c446852cf81da292a966c20b07994b2e10783cca5930174064825a917f016445f52c780ca17bc20340c98192031401243e987a20fa2962c3b10d6a04d419352c38ace1dbc2be52bd8ede14042a081091372488495e46498c921972960d2c1095a131c2618f16a5834b0425d84b71e314b0679784cf220d128e1ef84a2a57f4afc80084cf1dd54afe26384c31dcd235e1d980c111ad4af60fb8389257705d40d152b98976442295bc76b0ad64ac423e887f110223bc473889510e249340e184e0a56b1dac27f854113724ace0fc88a103461f2e41387caa56305e4374847d0a353ed67da8f911daa12d47ca45818ace1602957c4ff09ea2992956ceeb1fe6066473251698a0613fc27a89d88c97444c79c84cb22d1192632586490b714aae1d881350645291e44c88d991b623624dcc56703f215042be49999372291c4cd83331331291e19f8339148d26e61a08337067a26e2586cb0d16094aa67068db503323702586cb0b08fa2c32953c059007a022a952cf21222e12bc88752519e7e446c25c916294970f4401c811124a20fa2251c681094526f652589bca54705f40db52a18ae61aec20184eea53f15cc8c8928b0d7613ba94ecf1321ce12e4865529b842205a2251c10309454a661ee861b0b71161e2b782110eea161a1c0c3af07014a5e01f805901152ba6108858694a71824049859d054222b43f9c81b0fe5292e529833b0662292a529ca53066a2ba24e3c1db03d205924dec9bd134a0cbc4e3517da31e45f423e8b5ca52b03e425252938bda4a2a948c01d01154a3e2578c46a51b312c62284a9188d4a2e02c825ca51315c42b9849e8bdb17b42f48762a50b0a941bf42f784420bda872d28521c94a1e3788380a1cb439425790e8a50b130425a819d21c53ed67da8ed909623b727dac4cb09723ed2941c3df09454a06037927f916e1e8e44987a287070ebc1c1527d875e1bc41c1527b82fe06f293cc20901cd0b7e1d982dea4ef0eb410583c6a4eb17042fd527385b649c632b86530b71142e26b850a87cb0f441f242a3843e024c151458b8efe162a1e7c783079d49be2e083e8956f088c145832704bd2a7e06c80db1b5526de4db8ab7152a0cfc54f4ab786620ce455b49b7936e26a419989aaa4db010c08d526b8e9e1d143705269850e09b47334de39bc609bc7145267826e13b2932c3af0cea19e41c251a787aa182c8d3925ca4c700d41f5526183a607740b3525f875e19d433c837ea4bb087c04c82a287d7171c1f551f18b8e18241e8821f012600d415191f107d520c64498830a4b7074c0ee816ca4b3176c023823aa4af176434e5255a3ae04423ddc8930f75494e392869ea4a320cc3dec81b0f79493e2d485ab0df946462f79190a49b13fc2be524b875a1e0c10b83caa4931e0c2c452478f06085c1e652458182039a921c777079949063b483bea47f084c1e6523d87a2171c1f348138b8a204a91dd1b30fad48e633684c701da044417b80e90f6948de90e87710ec548d61ed85750ae6101a0b7c78302dd200604c82a081d3237c40040e581d2075c07252338446010c11d416f8ade085c2c5416b82d607540b752318206129a18bc3a9062d48be371882aa45b00bc1f3522b87b6017c0668406a4070f6c2ba920318d148a618d9190a44f00948cb82ff064d489624c8b168feb23bc3fa522383b207ac0715221912e1f1e47387c6a43f04dc0b6521d8dda1bac2dc425b844a096a8c8c225232148661d6877d069a0f3a90ac3ad079d482610980e8a40b05dc28e51c78aea03348e3446987b60b7c234920380ca101a8fec823113b227c44e51f7873e1caa8fac68102060c1a0e0c6730b721ac435041bf837e074c0e051ef8b3a482431451ed899e03b408942338b8608ca8f4c5e500a20fea41fc2310f3b01b43c6c7d90dc723843ce45a58c9e198a2ccd0b30b3237f43718f79050220fc2dd82310fb61e343d585a521363a1c04a905981aa02aa45fc06508211b8e2cc85db08291b7e37187470dbd20fe017802d2406421a2d2c5991bfa47f485b85bb0b4a0f4441f45a58b3237f48fe90b70b76169441fd0870bb6174c7bc90b5050210ec85887030462189c3c9d20b0fb516968fe90b720b220b4418878d0f2622fc3ef85a5216220fc2ea90b523b71c0c313483f8b32)) (q (ReplayFast.packedGroup 6 0x1e463c887f0a73b46ac415539b80ce08f414d53998eaa1cba9cbc50125854e561fe846aa72700f49428024a7230ff4232538fa1de3c4426790c6a71b4a14045538ba5ba15f298cc6ef26314e262008466a6e707e4280810926e626e29c3c13502d14e163b98664a70716842d886a0a6f30aac9bc538187fe10e29bfc20703794df64408896a6f74cfc1f453578ee618ec2d25355a6ae0a941e681d303ae4d52129c25326f30bec012537782f605f401252438426490a9bac18103794dce9718154a6e3175c350536f8e8e1d3c397536d8f622312376c643037e49ec0de872f0e6205f437692e905660b129b5c6b70ec519ee33d8762a6d317ec9b3d1ab0fb14d964119363913a16029b0c8470fa14d7e33986a083eb07d49ad8645871a19129aec2a90b714d6e2a1876708454d663bb92caa6af0a943a287490706077c9975355a65e1d441c1535382ea1b9c1ba5351918e207a9a7c119022e00922afc7750abd4d360c09318a69716049a4d2e302a54d1e8d588bca68b019c11e8296a687173c9a0c03b07c608c499fc7e110654bfe1df92ff02a54cf68cb8328a67702ec22d53398df614ba99bc20f06aa485231bc6370b714cd68cb8322a41f1ab4355c12f09c519163738175074e150c3b381f90ace225444b88150f8e231c1ba837303460694386870b241e024c304866d01da189445d91b301d21f5415082f70d5619144535333826a0c9a998c6f503060c041c2532f854a470a996d1f507092b8e571932b8c7a1982475c439088d1f2e3e588eaa653021c072451d82f21472993c0c124f14c960eb81e502cd4c8e09a8328a643016412d455f841a157c2c4531f8c3e113298ec55d263708342c25319884e14b298bc5c925d61e4c314531588560292989c427238d4c4608481a2a61f1d5c277530d8186039a985c3b30aea471c3b184290ce616e2984c0c123854c1e01f823aa60b48840d252f981824be2981d1fd08451f063e387c0a603156c2c452ff8f8a208a97ec1770dca4bee23e851aa5f3193c8e152f78cb2470a97ac867105d4bce1c88308a5e31b9428d52ef83ca05b296ec8c7112d4b5692c8414879f0eb41e752c9842218aa95bc20d0c554ac641887d0a54b1fcc3e9529f80b6102a949c20b24294a1602a805703dd49ce0e888a8a4df006c04548d18b9623422cec8ad0b3949361fe84ee91ab1b9446a52498ece49062a1857ca473193c16d522d82061a04184522780260074091520f8e161714386520587664b72234c3b308d1294e10f8a52956f2adc12d52038762489a8eec56723b947b61e8920e85bb089416e51e18d4e4ada8bed16922f9474e1d99272a39f089494951ad844248e28d3c22525914606112929ea2f34b0495251758ed649324dec03123a5199e19c86668f1f17143c749998452460247ac3af25a923ce2b492b091e300bc93748ef8132469a476c3b32509239e4cc89bc91cb15bc92448e1874a49021f5c3d107d5237e2b9920291b70f4491648018c16200246ac5692409233e0ec91ce91930f4c8d6489f806e4782449c5cd046908ce10d82328aff00e48f6422d843608b2150c21f0541108e2b3857e87ef0f4c1fb43fb87a60fea18cc3a90631091e10e8246848708741214245843a09121d5c3d508450dc61d3837085a30eac16842f984420be217ac22105e922161d29174877f0e941df43e787a20f9a413c03922f10f8e1e883e289230f5c24843f987a60fe2246c3d7091912561eb8494891f0f5c24745198ad2146228ec5690a3911662b684588a2f15a428b47cd904e1f32412c827104920664138818901f209c40741d1913e07423e4c89f0f91214644f88509037227c44247c5913e1f12008c81b00211ffe40d87fe8fc3206c3f047b190361ec23d2c81b0f491e464498790911f224c447487d912621f242ec89310b91ebe44987ae90d3224c43440539192014a427c8c9109d21b646d886c90e7236c43948c791ce2392440c8e7110121ae473886a914f23bc453479591de1e5243fc8ef10fd21be477886e909723bc425481591de2052404c8ef101122b646388ce911b231c446487b918e21ea408c8c71021222e46a888a90b3235442c484391aa210a3fdc8d50ff51eae46a87aa90ef238443b485791c2215a3fcc8e10ff11f5646f87d48f0b237c3c2486191be21823a1c8f10e8522ae47a8742915323cc3a148a791da1d0a2cec8a90b392296453859c914722942ce47d5914616723e9c8ad0b391f46455859c83a31f4c0e847cf8fa207423e6c7d503a11e663e781d08f2b1f340e840538f32014a008c79500211e463c880108f171e2c00847858f0a00421b7c3a706dd0dce1d3837286eb0e9c1ba451b8ad2146a26ec56b09b913862b584e089bf15ac26f44e38ad6138a22ec56d08b9116e2b6845a88430f54210442587aa109220fc3d5083d124e1eb84928afb159c2be517b898a45ea961c205258504962b881248b1715bc2c55297851a4a5a1e7c217079d2ba62b78ae8a517089494552678ae6499a94cc22725314a1e1d79286a52b0f7c94a52298bde48a292ec60b24b94bb61099244a4631a0491851e787a2479a975c5c923d5479611491e4a3d30f4c8f451938ab2464a8dfc5db237d0b6e1d982da85c30ecc170423b844608ea236c57508d9149e2b8852688730f7421c407d845201f2233c57508cd) (ReplayFast.packedGroup 6 0x30fc2288c2f037a067c50a4c81977a51fc3af81eb0e9a0764a5b82b701c232045c08c851782035421e846b19161994a408c868eab4a94a598bbd28fe52fca5b87551a0634ac5d38beb087a03540498d671a965274228860b193f1e9c8dd83aa8eab327c21e8bbd296e09843aa8d24993f2ef4a5b8b89193e2f3406a88b7298b1ebca4e4d2583d607640708bbd28fe34945ba94c397b6036ca414d258ebe1d343328bbd28fe2e4c06a806d0f3e1eaca4e4755977a52dc0f581d901c251fc692843d0eaa2dd40268bd29a4b2e240268ce68eab1d7c3a68bbd0cca52dca3f8b93009a03546738bbd28fe1d543a681d903c211042c4852d1a4a261c4c5853315992e4e0f5875f08d62e3c5cb8b9301b25202a5fd4b3177a51fc3af81eb0e9a076461b8c31177252f621e846b187e30ec22889718cca039c06c8970a54b52cc5de947f075e0ec41d9825704b2012400d85a9056652fc6268c37185230c45dc8093254a10f461f8c3b08a2182ca6152a5977a52fca158b7b189a1d7c0f5874d03b24a94070865f2979530e46494c1a3620eaa968c22525a152fe5de822507660ec496854bd850e253aa59c3e1177a52f4a5b94b5189a0f9c41591ab296e52caa5ecbbd07c251fc20754bb8cee4a0aa5cc3af0766343aa54cc29292e30eaa2bc6770b714a9606a8bb89a1f0b1c15e8d098c260aca670c1431495335630592a524b9332e144802f106620ac3d291ab00de0ce493a4cb78f4a01ba655c0292951327ea3f8ce70bc209842fc8c9f1a06171c6ce8cb719560adc64b4cb7844a0ec41d9828b25a132ae64f8d030b8e36746658d0f1956515c15d8ce0993f08941d883b30b7a17042df8d0925a20a2c65b82bb056e33546409457193d52de146942aa96b52d42e185c1186152d668185cf189947468e8814ea96751fc61b85e1285609842fc54b18a3e127aa18d431146d52be26792cea95b013403754ab8d922b8aa54c0d500d9515e1d783ad06d6515aa53c5b10d395296009801d0241528e147942aa9431c8c3515369a6d208ba687c3af07620ecc18283030b56007412f4c9f875e0ec4687945d193d527e09183a10d45527604980aaa93746ac2fc5499a8fe0ec41d985df0bc2097c02c8b8ea92f0ebc1d994958c36028c1595493805a08ca451c8a30bf552469b385f8a91f18243ea548d8c160eaa9b1c28b246520369b1880c9aaf11446b085111aad30266b0819b1811522e2828b52a90b16fca42548990ce20eaa43c5c326d208ca5b2c4fb16c952163369472a9071d7c3a6866503d611ac5e98bd7290311444b8547f87620ecca3ec5ef00ca097aa38c5cf007651c2a3dc09528dd4dee9bd8234a8f317841fb54778132182c2125475812a02baa39c6c7098e1a42a38d44f046951be3ef87af015d51b63ee88ad0d1951ae33b869a8617040c340830aa8d3514c055546796220ce4573546581c2197ca31c0d512c951862de8624a8bf1144561545d8cf20c12555c3891555516e32f8ae4a8b3024c0575457876e2a821a3c3b7068d515630482a2a8a71eac3ed54518462513e3ef883107cd513633b87210d45512e55a8a7b05ce25924fcc9fb13f20e2c5034c678d8e2b8a5dec75f03d61d340ec8bbd18ce039c332944981b22592a22c7d923561f6c90585c32889511e11787db0fb2482c8d594458c4a164c2fb54438bc249d2a20c6cb15c550fe044816ca87b19c40788490a87703e4090543981ae24a2a1bc2350d2250d645687dca86719dc94a5431a8620cbc19a89aaa863265c1988a3aa85f00fca16c5d9047550ae1d883b32853016412b542783ae077c0db5425844e089416d5423893613c2a10c7790cbd19ee33f867aa83f1b9c38653b1804a03249d8541d806e08b2a0dd1c305be0aa412685b8a833075c8e05417826e059aa0ac03f0049504e04e8446a82308240de540f841e0f1aa06c06f28171e34118540983161bec29552dd8ece4b7205fc0bd017e0092980c2110eea4c021b9c1750dce0dca93ec39924f9501e10b88e4a80b1af41955403842a18aaa00c39d07994fe61ab93f8a7ff150c0d253fd8a86298a9fdc5cf07d14fe63be9214a7ef4fdc14382791ef94fde700827b1b8d203e40788a0a7eb14f429d8b4aa60b07e40bb8537260a15f29f1c33927c54fce19c812b0d520c629f8d3f1217a1b2c8b953f18d8e1b4486053ef89fa140c59c53ed828213c29a5c1ff26954fae0ff8152a7d31a9c36953e382564f8a9f3c17b036d4f9608080fd03dd4f8e3b581ff0a0a4d2a9f0c3af02fe07ba9efc17f07054f763a2866492f72c74237897aa7b72dac4c8846f16694f6632c80cd08d54c560639314a7af102414b53d588120a72374c1af23951476374851ca50f05fc94353d38cf21a829e8c04b048d4efe32c93bea79f1f1440653cd82720c8a9e5c84f11354f261cb927aa78714fc0ff93c2a78f03dc18153c5828213ba9e1c50125bb15f496e870aa783032416f53bf819a0b7a9dec42f031214b29ddc01d02354ede21393b6a77306140f753b78e8a1d2429681df23814ea61a492150e8e1d249d453b58b820f9a9d9c7cb0e154ec615391c2a75f04dc92653ad83be14b2451d1ab11454eae280897aa74f092416d82d90eae4e9a9d4c24905be4e9e0f28328a6ab0e449aa52f7819a4bda9d2c03507ce4e8e05593a18f6220ca9cfc83307cd))) (q (q (ReplayFast.packedGroup 6 0x2eeaa62c26129520a1c5bb54bf95c62edc01c85c117ca13141f488330f7a2f945db94bf0ade15cc08894c38a0a4fbaa5fc5730ae203ac07780ed17c22f1434084a6a96b15cc2b894b4a97b03dc93654b78cee4a22a5ac0f9094152ce1ef9230a953175498354a784f62eeaa51cbd5258e2efaa4cc5c10ae615d4a218bd5258e46745df5497944214d450c54918df6062c1c14bc78b8e2f1a337c66f0dce0be2a41c20f06b24852a40c22504460a528bac5670a7e1a248ba8a470da551a63bc86e0a89f0d3c194544da73a17e29fdc5c127db1b4413985faa6f70a1c2fc533f8b7e51ca434c7bb10d2044427e8490a54b0144122529581b202aa3e7c6071069014e02987ce801b124400683fa8fe7182c049842510921fcc3d887e1054202ac92ac2e50461488e3638506a3c706648f151b18dde149a8d7c6c70be920fe2de883ea3534d9c1184d9d81ae02c26b3c0950155355e04a8d569ac3178402683f89aaf181c1d54d4b8636097269dc5e327a134c62f085fa9a5749549754d198d7e4fb268ac40700b6105211ac0f105f2322c11a4d09848a0bbc3fd87e69a07147c94a4ce780764fea66dc38d0d25325e2e6866d04620bdc645c0e90fad321618782cb048531e601d823498a3173c01d937a98771c8461bc5d10d4530260a3806e97d718243144bdb8ba2513204bc8b710620f8a027c21d012e013c0084bd78b42529a5e9d19f04892f363dc882f23cd2f1e45883e89783012c133940c977b03ac5254bb985960bb25c9c6090f1d2dee04a851108492dd63f0822e8eab20d4117401f96ea1d545bd85c3177a51fc00f8bb904622e4c3ed920b28c218243038c85292e34525dccb7b04f61d525c9cb7b0bc22dd43aa8b898b862ed200fc01f177a51fc6988b750eaa2dec5c0c5c304f620fe11881e18fb246ac8ff401f97122ef4a3f875f03d61d340ec83b3075a10f423580e70cca007c5e98bdb17ae520c2288aff05ce2a1200fc1eb03b22e24073843d08822dd43aa8b7b0b862ef4a3f83b10766007c11281e1107e019ca15805929460104a4c826104be08c42d487d70fbe1f648dd87af23562e0405280251726024ca4e945901b2346469d8c090c1603e42128d5707552e4e3af874d0cca2dec6458c7901b252025c0cb8908822dd41d783b305720acc04680ab015e03645c0483f8ebe1d345c4866503d60764073843d16ea1d545bd85c3177a51fc1d783b317260a0406a82310fbe1ebca4e80ab107e02346844b819ac2067c66d483f96ea1d545bd85c3177a51fc5e08c851702322c026828101ae20fa5d5c06d24fe17e25c4cb750eaa2dec2e18bbd28fe2eac67385e117722e24a15826117692ee65bd8bbd28fe339c2f087550b860a045dad49104612eae5ba875516f6170c8fd875516f6170ca274b75977a2dec3aa85c316ea50ac1308bab045d2dd63aa802d00662dd25d5c7d923562dec3aa827b177a00b4a4c85c30bf12e9e0a4811096f72dec3aa803317d52dee5de8b7b285609843aa822d17d62eac64b80930eaa00cc5d34bab977a0ec41d98b7b00b2097c2d4942b04c21d541d782b3011a2fac019822d174f1f7c3d780ab01b2359a5cbc02d172d2dee5d38beb16f636745d5858f17712eae5f58b7b1b3a1d545d3802d176a18045e38c970c16352c21e8d03046a4cfc5d54bc78eaa00b41d783b30566023413c80d528d208c25dccbbd28fe34ac026875504561634a5a843d1ace352c228809529820fe25dacb7b1b3a2fac3aa8ba7005a08d45de947f1a561f5c3ef91bb10622eac681843d1ace352c228809507552eae3aa802d07cd2dee5f58ba716f6352c04a8bab0fbe1ebc2cd8d6697574bac3aa4b7b8eaa2fac2e48ba7005a525c64b8b7b172f09e41184b7b81261f7c3d790588eab2ef43aa8b7b189a2faca5b8029174d2dee5d58bbd16f652dc5cb86090c0e52a25cbcbbd16f652dc5d5942b28fe30dc1308c3e96f71d545cb8b7b00522ee25cbc755179a2eac5de947f0bb62e5c0158029176a2f4c9b185e1178e0a2464388b324165184304860729652e5e5ba8bab0c3e1d7c0f5874d03b2038432f8b96985f18246174c3188a246a48d891ae97df22bc2fc4bab8eaa2eac6288bbd28fe30dc3af81eb0e9a07645dc8035297a30c25d5cbbd296e2eac5f78bcd987600bc0148bcc98772e2401a8b7497df2ef4a5b947f0ebe1d3421e92230cca2fbc5c98b7497df2ef4a3f802929852eae5f7802917552e3e06d89648eab4a945de875f03d61d340ec8755187652dc070865f171e2e9ca318bea999f1ea4371806c971f1d7c3a68bbd0cbe07ac0ec94b701c20a2c1308ccf171e18243038b9729672f04a4b8bd6972f2ef4a5b896501aa03645cb4ccf8ebe1d3432f81eb03b203845de947f1a622eac6678bef0bc2013406a806d0f4a22e4a40c3b1075a17f44b6833312d12e3e5c794609a4b1784643c5bd0bf12e3e5de94b704c251fc46188bd0f5e46ac6928c870b7a47fc5de947f171e321406a94970156025468a4d258b7a47fc5e94c8791861ebc45d91b301260a8405583ad05ce2ad261dc75518a230ec1604c81a98a230a61dd2a504c231345de947f186e525c61d8607187d3126a4d88bc987f16f42f08c2f8bf230a69a386248eab52cc5de947f0ebe07ac0ec81e10eaa320461b8c2918622ee4a4b844108da30ec15c863d1892) (ReplayFast.packedGroup 6 0x136e09681ff09f61d9c972857c87eb016c91a42c589b60fd468385c70c3e1d743a585730ae235ac32e8cb713be45f41628d7d296a12845de8c1a858b136c1fa8d070b8e52fc244848729a22ea4162882907c50b1626d83f51a0e171c1628d4d0c0e0f542b9857523760eac2288d2f258e016c6399235043a177c3ea54d189b60fd468385c7058a353430383d50ae615d401788db105246ec1d584511a5e4b1c639821d00961e128beccb7058a35342ba841b163532de1fa94d51a0d313e2558d8a8f5b133c25b94eb18350fd63ae84db0c3e1d2c32e83f51afa52fc3d6847d0ade2d1c3ae84db0c3e1d2c32e8d6b07ea35f4a5f87ad08fa0b146a681ed03b6313c228846f1a5e539c4bc4c4f8aea2c6a3d6c3f51afa1eb46d184db0c3e277c5e6c4ad1b15277e2b8875d0e9619745a043f5858a35342b9857109424a2400e85ab246a34bc1fa917d09b60b146a68d5717d90fd62b885730942007494485ab246a34bc3d68da3296a306c1ec9231195a03b4336822109b617141628d4d0c0e0f54a5f884710861f441fa8bed012a00c43c547ada9a2362c2eb89df297e07a42b981db0aea135c69792c718e610245d4816702da012c0228d6b0f5a48d400e81230fa62f340148bec979b01bc3cf87ab031e36745f647d384c2099c9748c4e8f5b012c10e82c51a9a136c30383d513be16ac2ef86a106b60d4c974918b189e32b42e4802d04ce19c465b87d289b72fb46cf87ad09b6365416294b71afa53642548d8a96d3076c0f18571020e066c0dc8511096a286226dcb6909b6306c39080310ade15c42b194d3031e53a408a44dba97e1104a5a8d7d187616ac26d47ad9b3e368c3d68d95179a52d46be866b058a353404a856f0ae2110468380350b9612dc1f48833105e1ec445686930dfe158c0c780aea3c715bc2b88b3f0e961d646c586db09f22d0a5e6cda3183600c45e68d7d23c61ee441794dea3c703bca7780310ade15c408691e3031e338c3938562979b53bc2b98571094203ac2208111179a341aa77c4cf16d1537e8f38b698882341a3d6cda3058a353404a94ef29be306c0cd80af0f5a1ee45b454ef8062306ca6fc2c51b4652d46be84b329b33534288856f0ae22cfc6b585791b152da6018819b099a04525a5d4b518350b162b98571058a35f42ba8b4b087200842504b4b858a35f42d892888f1f1bfc34e42c5858a2fb226dc5730aea362c68a94de894f15bc2b88a21168a14dc5a542c593be52fc3ae874b0eb215c42538c1b29de367c16284db1b2a536432f8b690e06368c974878f0d3d2da65a7847d16d153664ef84a7183653bc26d82c50ea61d2c39787290742326697485d900861d2c3ac85710aea048c01084390b621a843c7c35b0dc1136e2538c1b29de367ca7a8c990c120f5c26d81b50f1e1bfc3928da30b8a10ec3148d07118612dc41892628f1f15bc2b8856289b753d416142c5a9ea53bc62782c50066277c2538c1b29de367c2e494f51932024c30494bf0ae615d426d818f036a02bc6ca87b10f5e23143ef86290f1e08c437f8da30d3e53e40b08d8b1752135ca6c54f98e961d6437044dba9de367c2e494f51932182426d94f78f62231431254f58ae215d492ac0a30c3610e226dc03329de367ca4e84db1a0e49545d480d71ad54956a5f8d8b09ae102469744db87ae15bc2b89255096212dc26d8d94a4ab024c30480330b92498c414883323661f8492a82a0a9e703dca78c679061153be2b885750c2210f421f8d6b0872341c6ca808d006a12c41f294ed90661ec494a44a781de00c42538d9f087a10fc6838d950972066c08694e98f7220bc1f244a7894e00c4077810707ae277ca5f81e903b6362c0b384d7095e34bc08687b9081220bc9318d06894f15bc2b8818f033606646ca8ce3094e136e6d184d98e4a158a253c19b1b2a063c25d84d90336365421d84a71a0d13662b7857108af1bfc2b1445589b6136422b845524e5277e4ef8d8aa2fb11446b549dfa2fa5344a5f94e9139f15bc2b889df09e6273aa74c47d135d45f63a5875929d21b6c60d917d29d752d46be54e78812038a8bed4bf0ade15cc2b88d8b22fa539aa74cda3297e1d2c2b787591b161b6c26394e793aa13e44e844a78ae615c401c85cb23ce20cc41787bd115a044434980eb01de19a42538d7ca9cb15cc2b894b2a9c7011409054e181ee0482a6fc4d71a5d52fea5f940b29b952fe3ae874b297e18f432e54bf9ad6529e2b98575297e2c94a53846f130153762b989daa9ab5354a698c1aa9ab52d4a6a8d8aa9b721dc41549738ae615d458a846f12e553666978267258e31caa6bc75d0e96197aa6ac4ab1af9534e26784b91b465346a5b8d7ca99f1eac3cf54a783da076ca5354cb8f561e2aa5fc56f0ae62d6aa53c08501c5502e3ae874b0cc931e601480d5281601ca04bcbed0b822f9463c94bf294e532404b86d11792532c1f488291066467c3f094cf04622eeaa67c5d125d24d8c14882b7177e2ddc5e185e3009653361658244a99700ec0178bbb16ee526614892e8812f2f9463c94c9297e529c5f685c1012e5262a64c4ab296a2f82a53cbed04c24ba4a5354bf97ca2fb43a58759297d531e2b985710cd219ac5f080f9094d53162ea9232a97f2fdc36d8c6698f32edc5f68be5098a52fc36080390b820fa441591ab293220cc3f094c518f2)) (q (ReplayFast.packedGroup 6 0x2a42888c1703721e7a50fc5730aea178c2f08bfb258e30123cfcc21009e1d2c2b7875918261b6c36384bf174a2d2429b8a1e8a2302a43cf844516e62d94a5a874b0eb215c436d8a5b195a14442548b42995b15bc6c184bf169215e46ad4c4f973a102468f4a5b8ae2364c6bb84b314b52d963cf80a9088a2dcca5a856f0ae615c46278d931b0612a45b24c4f809e1b1c6bb84b3139d306e60d86c90d8e332260dcd930da2334a5ffcb950812345a5b9d4b516e52fe62b985750bc6178463292c71a2d2fb64288458801b165c2c9800c87e712241f9878490df1efc43784e2979b15cc2ba85e30bc231849638cea975352d467b4ba58ae22d0a5bdc5730aea31b49638d2296cb144459f84f9166d2cce2b9857518ee4b1c69c4a5b8a222d0a4b9c26124e91e7e0548d9b009e52d46bc8d4912e633fc6c384ad0f3d25ce1f084448fe715cc2ba85e30bc231bc9638d288153013c3f980a9088924f601a80af125f1ec49cf40a9a96e013c2b785730aea11245b980a91b0e35e46b2879f125e24f42048d2909ae1144591493d9aca07b42b7857303b615c40718ba501ae261423e897e925f35946c3804f03da07a42b981db0aea140427984ff127a34a4963840918de038c5d2827501ae2524497898306b605b249ec74b0ae61d642ba83f108a2104c4e48b2702c21b823cfcd65012a0f542b985750f3e24f45b28d28927b35940f6857303b615c42ba92c7081231bc0718ba5043a012c13a89730052035c03689750f3612243c2479f9aca07b42b7857303b62ce426b8d290812038c6568ba4815352dc02781ed0ade076c2ba8a5b1aee356c2bc80a91632114468f840901c632b45ce40a99ab602540f6857303b615d459984511a3e4b1c2048c6b01c62e7402582750052035c036893d0f3e14ec3d580a8966715bc0ed81e30ae215d4595853b0a72284c59987230379296e2b785710aea14444e784a91abe296c06b8ba10812348c2288b2b0a7e2cc431c8b2c94b7357c04a81ed0ade076c2b88575127a038c043840925d2348c623845100662cac210854110921ec4054493d8ade15c449e85411309273e28881ed0ade076c2b88575162e2cfc4e7857908a211bc69194e712e9273e2b78571167e15cc59b804f0e961d642ba8d5f09ae13e427d8d1d1686273c96384090dc231a45cd835b04ea296a5b9c1ed0ade15cc0ed8d411a8a352469f84a90af22ce426b8d170812038c6568b94943314fc56e493d8ade076c0f18571127a26140de853f0e4626223f9d4b703b6078c60b8c070372303c28887f3183a16f4303903716f51fce50c819f17fe0aec5fc85c30fe528662b785711432289c29f864314511fce01982b90fe62ff25afc5c323d5277e8d585f48fa703dc18442c585224c1a027cd6b16e60b140a181db03c6013c6ca8c4f183606f408f404f858a362c02789df1a0e52dc6be81430ae615d45f6843b1a9a2d7c08f818f177a34bc963840918e62ea43e9804b0052035c6678d9c977b135c2288bbc910f2f342b78573110e2cf25e6c56f0ae6530a5afcbed1b162dcc671804f296e35f4162856f0ae6076c0f18c1b036e06642578b5e977b15bc2b985751646140458a4b739b162dcc6ca8bbd17520b140278bed296e35f40f6856f03b612a45e684fb1ad6038c656c0d712ed2f3602794b71afa12a42b7857317992ef64ef8d07009e52dc6be856f0ae610246c58d2f1ad612a426b8bbc989f013c4ef8d07296e35f4162856f0ae612d46c581471752102469784d7179b35ac5dec57916712dce4ef8d07009e52dc6be82c50ade15cc2b885750e4a158c0da843b183635ac6a68d8b095e051c5d484091a5e2d9626b84511629277e02794b71afa313c4ef4b5f942e13ec50d4b4b80a217941fc49df93be15bc56549df9b160b1427d857f8ae62b1a027c57f058a1d2c2b787591b161b6c02784fd110f13ec5a4404f9b46013c683857f110e362c3ac874b0db6277c6a687530ade15cc21d843d1b2a35ac6cf87290af21c0c5af49df881234bc16285730aea35ac2288b1d09fa2c52443cbed009e341c2bf8da30ea607b43a581db1752221c6a68d6b01c610ec21e80d71b2a367c394870312f9221e5d48bed009e341c2bf81ed03b635ac07180d716ca221c6ca875d0e96110432e8978927715cc2b884a1251200742d59234910f14c42888d7d1b2a2fb40ed81e3296a306c0dc819b127515fe6d1857f1836131c6c547ad9086355a2bfcda3296a2f346be404f9b461eb4027803517d9013e6d185cb07d220bc456804f0cd61a441628da3009e19ac2e583e9105221842bf80ef13be12422bfc2c50ade15cc2bf94c31b1519be07b8043024115fe60d8da3009e19ac5de85cb07d220bc45688330f620b140a1868b0afe36543378d9f0e0a338c441c1b5023d19be60d8d95058a050c3378819831e047a337c43f17da35ac6a6809501b202a22bfc5710aea144429e87031a9a367c308843917da0234057404f977a368c2e583e9105e22b441480e910660b145b985730aca15c46be83df246232b45a5866d0f7a172c1e8857f01da1a4c34881f302ee19bc17c82f70a7a146c1c6812b1106221c40588190f9a4fcc02793528f3321cc3cc4b65858a1d2c2b785730eb215c46c586db196e2d945ab4cb78ade15cc2b884fd29152ef62b9857123c62cda4efc4fd1b15) (q (ReplayFast.packedGroup 6 0xf9c686925904c2122445788b70f5e0a8c30087ee923f0084a2c818f02450036629882b23560034244891984c24962244c78b0bf1003641591ab10661ec460e8c5300861e2ca7a8c9b0ae215d4686800d0bf61b042448da50bb21a842d887efa8b210e40c7879f8042048a244c4891b1d003641494b51afe0f5ca7a8c9b043e1e2c2b8857504c24ba46d2866b096e1f543008439003620a443091b90086098411d859f246a34d400684d71b1d1e2e2b985750bc617845b2448b82c20482151c3d723661f5415186710cd60da465794f31b490bd630491b30faa5154338866b06d23284a798d12815300cc02785c3000e15c42ba8b5f0fbe1ebc41880a90c2210f421c83e7011a4a5467940a9800e53d411582c0801334349038c82800f013c054848b000e00cc0048b5f0fbe1ebc17a8d51012a02ac06c8d6e85eb013c2e1803316be1f648d5827b05ea2fe42fc4481836a0fce0b0811e85eb181c04a8cd280131104019804f0b8652d45af87df1062502c1f38008800f02a424582f5006a001ca0594b50882002667b81ed03b633cc073878a800f013c3ae874b0cbe00a401a94b507e6001c6a08cf7173a102468f8c311ab5001e0f681db000e1e7c073878b1abd001e2de80350012000c003857319de2f343038625117646ec3ea8425090e120459d479f980a076c0f680e70b7a00a4000856f0ae6181c3c58b9b0812189468e85e109ae1e7c5ad478b81b2120e2b98571180d0fcea5a8d511afe34345d78d8f081235bc69a8ba509ae529a17ac48b296a013c3ae874b0eb20fcc17a86850906197c6bf8d8f0db61b1c2568b4c891315cc2ba86c724ea510c2f18b64890702a42458441009e0bd42df94b50ea607b40f1940b090633bc67b8c35179a0f5433580430576175466b82b7014a0e0c641821f0c163354452836b0fde328440080f713320c0c165823b049e3182241c483009e16fca5a8c45187a12dc04a83e929da310a241c04f0b7e1d4c3a581db03c60aec15b83cd070612243c583e9090620cc3d880ab01b2337a3c5d4b5096e130c6bb44db88a22d2a241c04f0b7e52d41f48833105e1ec445680ab090603643358d5a891302540498c88890702bc66d8693071e2bda17ac75d0e961994054848b07e6120c220804f03da076c17a80e1123212246aa878b1a25122606a8287088214c42b9872114b61ea42448cf323561b8c3fc8857179a17f403982f108f226044c9833f09b524662208bb309122e3217ac04f05ea24642448d5492331e2c17ac441186a344c15d92e9056e24ec52d8cd718760a341488c8319421e9c3348c6119720dac18780e905e91e2e04a804f0b8212246b994ed07cd12262e0892f14b5120ea5a874b03b635fc6298da516864ba467283cd03da15cc0ed8571161a0edc6688291175e038469743f3891602a4027875d0e96187c32f8bfb296a32f41f98607012a16f46228d8325d2189446187af1ace02bc06a818f173a022408f43f38c3e0fcc62a8b43058d0fce303809507aa16f42b785730ae2189445d88c3241646ec3d78d57084a359c05780d901aa063c2b186ff0906246459d848709120fcc8f7878b0bbe012491a8d1c890716f42b9847d0906120448f878b23de01242ef85e30bc248d45998b9118c60a349744cbda96a07b43a5857303b615c46a08c3d1aaa2d0c97483cd19b22c341db8cbd052203845ca8d2f81aa301a5fdc75d0e96187c32f80a9091652d45fd8d41180b07b42b981db0ae234fc07380d9180d2fee02785bd296a181c6978d4929ee011404a875d0e96187c32f94b5009e359c057818f180a176c11d811f011203545fd4d498c0e02541ea875d0e96187c32f804f0b7a15cc1f38cf7179a19ac31288bb23761f54212891908fa247a697c607012a333e2b78571106620b43d88cce93bf277c4154d298b7a35cc5998d07a42e338e22888bb2376355a602c04f0b7a1d743a58c430cba485c6028bfb1176230c8dd88311aae0f9c2288c35081230e2669c56f0ae21f7c3ed87af199f482c057862908af063c22b4cb7807a4a440904cad8bc6012c13a8244980f25e44c3847d1301301604a85bd242e4db42cd4bfb8b7a15bc2b98b95173a2e6c04a8607242e22ec46191bb0f5e355c2128d6708de2d1c23e8b5a97df1b449ed4ba5a96a35fc2b98575081234d46c78bbd08a2135c4e44b659a6a4b1c63a4b43836a15bc2b884d894b715bc2b887210ac6063c0579459012a322415b8c3c943f178c2f08971984e4b1c61c493b8cf230ea245cc07091630342288c0d0eba07b43a581db0aea25c23cfc8bb117a46e48d583fb09f217d2245cc070152013c602879f14b6300c24584411839122e2ba8573258e2fec2048b79009609d4014893b181e087404a83d5143e16f43038bef0f0a122c3ea4a5b980a013c01a85c107ce20ac8d585750ae64b1c5fd8a1f04de17e23cfcc0503b6078c3cf81b71686300c0278b6516f2016c52d92351842167c2d58b738e4a1a8a5b2c0350b8215d42b98c05258e2fec50f82750a211e7e602879f18062d0e2048b790eba07b43a581db0ae2110460680e30cba035c4c3479f809e02542e0803507ce20a48dd84250c0e1e7c60e4a5b806a013c2e08c1307ce20ac8d58a1f235d1e7e609804f0e9615bc3ac85710ac61c8461086db0d8e130c5a14511a89a0f9a054c1db03c6) (ReplayFast.packedGroup 6 0x2f5423f8761296a2f845b6875d03da1d2c2b981db0aca15c42ba85d925d22d0c9b1829117960f3432f82df01c20b0c586848329ea0ee41dd82e717b22a145448a8d0a2a144c22a47f388fe1d845f994b517c2013c3ae81ed0e9615cc0ed85710aea4b1c3f98bf725d22d0c14883cd0cbe0b7c0708b0d09060b9c5448a8708fa2a323f9c5750ae64b1c5df85bd296a2f841eb94c7114a1fcc465891f0d161b1c5f2491f8ade15c437f87050ac606d45e547f38bc608742de891e88ff013c0f4874b0eb22f2423f8329177e1fcc36e94ab17ed247e3ea86230c0e2f0ca7a8bd8914b12b45f247f3a96a2f842b9857123162f141878a9b153211f454b447f8aea15cc9638bd517921d845f9804f0eba1d2c0ed8759242a0a1432f847f051a4ba436e8bf70d9229ca23fc5e10b7a52d45f083d70ae615c45bb804d26f622bc8dc83fb08fe188c5e18b0d076e0ad45e5447fa96a2f842b8848708fe2d023b0c09708822f42311c21f0b7a523a004c007009e1d4c3a5857303c615d4004872d0ec21bfc394872f0bb24ba415a826124fa2f0c5f994f30c1216f45e28623117622f48cf91ab0fe62f244528bbf258e0a345ea8b770bc24dea452c5e319091fce2de936305222efc5d28b768ec31cb400480070ec21fcc3ae81ed0e9615bc2b88be917e61c0c3848bf71796176415a936323862f0c32f8bbf05962a3429a8a8e8fe71fcca7c869e8fe72fdc5f4870317e51fbe18383848ec300243ae874b28b51cb60038bb681532c4c54982e7132500260038bb7056e0aec3ae875303da1d2c2b981db03c615c41c194b517d22f0c5e58be12386039c33283cd001253cc5e28483161a0dac1738a7e8013076c0f181bd17961d4c3a5872d17ee12cc38384a6800f013c2b88575000e53d40548009087e184421e8439011a1fcc3b08c2b192a320c15d93b50fde31f23f9c75d03da1d2c2b781db03c615c401a8c3519fe33cc0738665057603644c3898b037a14dc49f47618ae215d43088439011a10f421f804f0ec2310c6b28cf305764ed466f87ef90661ec43d54761887a10fc02787ef0ec24ed23f7c1db03c630d467f82bb19ae06f40cf80d903da076c31e80e7127d1eae0cf80ae8f1f00d41f3876190661ec4006c0d929390026004800d1825122606b8482801b00240068007009e1d4c3a587590912308436d86c70ec2305c3948703097e2d423b0cc2129ea2ff42de843b180600d43b084c307d1122600394f500122ff4027800d0b7a1224a5b8c0f0876300c01a84ab0ec20fa2244c009091252dc60744898012305c25480090eba1d2c2b7865d0f1e3032004c00d0152001c027875d0e9615bc0048489189652d4623928d0cba310c3c7c579168d1e2e2a18b3e891353d461586090b7a10ec3c78c348013013c00685bd000e53d43f78009296a1fcc3d5804f000e00343f780090f16247c2de803507ce20ac8d594f50912327436388a50b2617d248fc04f14b600323f9d4f50b2e1fcc452c5bd0f1f00d4458478ba96a53d43c787f3114a1e2c64848a5a9ea19ac244878b19391fcea5a875303c633dc33586711a2632845a1838329e51e3ea5a85bd29ea1e3c3d5cc83179a33dc10f860907ae484a3c7d4f519261e2e01a85bd07ce1d863048093006a333a004c7ef009e16f4a7a878f0012325464183d1296a32442589263105e20ac45691ab0ec219ac17a4761a9ea013c64e876112e64ba217ac7030d15002610f87ef009e16f4a7a94b512761d843c58cf707ae0bd445d80088f17013c3f794b512761d8430485bd07a200d43f987ab0cd21e2c6c184b10ce247c465a83690fa51e2e2ec878b0d451d86a7a804f0ec21d740f681e90eb215c42ba85df0bc6178459985d90f161a8c2d886790872006c91a8c6323862ada3d5c03507a2182410f88a50faa47bc3d5882928b2151493147f3843e010c02785710aea1fcc6cd85d90f161a8c33485b1114a10e43d5891e9277182410f85bd14a60f4449d87f31af212dc33592b124c5294e304821f0b7a33dc5e68a5319fd1e3e3f7878e94a70f5c381866b23dd1e3ea7a804f0f1e1b1c6498cfb1b0e24ee1e884c917264834931478fa9ea013c3c78c9314b633ea3c7c6c1009e16f4a7a893b192a33fc6cd8609006a17648f68a530f1d24ee02786d10b7a53d449d85d925d22d946418c7b097a0f8c9b182911056315c5c191ab174b178c9bd4b658bb2013c36086a114a707b4a7a875d23861d840f487590ae215d42d586690b6219e421c801b156e48d45298a5b806a296a529c5bd19d62f3463083d30596294a52dc6090b7a22c645883e6927716f46898c9d006a0f9c30488b08fdf1fbc3ae87530e9610ec394865d087652d402785bd29ea49641308a5b193a24ec30486250bc6312252dca5b0c1216f431288bd235617e43f9870315c9296e6488c950e0612cc5a749998112104a49dcc9d1666182461f47ef8bb6010c0f481db0ae215d43f7400d8152001c02781e903b615c42ba8c1d18a6010c00685bb0b8216fc6868da50fdf4ba421d878b0d461a7c2d88439004204841ad943e8f171d4c3a5872f0742326408f448996860b0a006c04f0f16001ca7a8c9b0152314c0068001006a00a46868baf1ade4964130828d18ea0364151c2cb1a1100360278007183a02a462994b51afe53d464d821f00861e2c2b88575001a))))) (q (q (q (ReplayFast.packedGroup 6 0x285c0dc8107000e2ce42bc8bde94b712a426b856f0ae6296c29b8b38922b14c4a5b856f03b6078c5f080070336041c18881b9122a356a54cc45109ae2c9252dc5730ae2135c529c4a9166d12464308490943f0d2c0b44a1b94b213e452e49dda96e33da34ec6790d39275601b91d90461271ea4b8a1a93271dac982497196362d1c23789788d0f31b434388cb80a60fc42054687977e25c46328053000e0c4434388cb18dd1a1e343844118e91a1e003831112e2319402985730c3e1a1ca5b8c6b29ae135c59d468780a61d2c3ac85750db61a1c58e845118d125c602983f112e210ec2054971977e001c188810718de15bc0ed81e3177e06e40cd8c69122b15e450d48cb8ade15d463484510af22c62443c0ed0cda4724a4248078436227c91d88008d0f31dc3638c6c883b0a9493e4311883a52dc18884c5097235da188c41d296e0c4467b84af19f5107634380370622014c08885730ae215d44038c611a2612ec67b83df246212849448ca101d600842d586690b6210e4677841d171a221c4c3830d04f6325a443cd130e961d6436e94ab197110762e1821b07a601348d187d723721e143ea841d1ac11a1e1888687110d22962d1823a910f201c68984c719f5201e26784c51b251a1e3438311296e33dc2628d768d0f0c4402984b9097630d46308d13152e0fc4207431180a60c44220843b0d0e221c46584c7095e201ca5b88a49197170c6a28be51abe341c6c748078b862f846a08d5b1a0e35fa343c75d100e1d2c18884410cba10ec083805303d215bc2b981db0eb215d434394b7119612bc6358d5b136205a437091691a82114459a48cb952e31b2343c75d0e960c44220865d0876014c1e981110eb215d436d88a50b7e131c6a28be51abe363c22886071aae2cd4343891526c122966aa8bf71a523692443d28f188e311426394b718a90c4618894b7110e366c2638d86910f13342608d92900f014c3dbc3f108250c4618886e3898212d46bb43119af212bc6c340538dc61edc02983110011014e40386e30f6e00240298a5b020e221ca0588a513ba271a452c9d3028a27745294887900e014c20848078dc61edc004831100a610542ba8573258e041c52d875d03d21d2c2b781db16f6059c634814713a215e44e98c6f088219723dbc5730aea25c2188c31116f51b8e0298a5b005a2d0a2b2c0f7024514568eb8ab68623131c25786e280a72a6c18885750ae64b1c2b28c27081231845bd85150e5a13142e0803907d220ac8d580530b3e04442fc8261260d15962ba8573258e10246308b7b0a2a1cb426285c100720fa441591ab022211fa28ac10715350fd62b78575110e2d244ea808512f50c461888b5118710c4663180530b3e0a3498340538e961d641fa8c6300a6287c3db8a53062230e454b85648623014c50f87b714a60fd43a58759062233ac28a856591962cca28ac74b0eb2175c37093d28623014c50f87b714a609fc28a419581de12bc5d340b389761a42029c3f518c6016403388070eba07b40f485650eb2088417988a514a60c9c12e825f04c20a3461c91c30b8653d468b83d515322ccc54d80ed006e08c43eb87df01d21ebca5b8a8d0ce20bdc17c8311132602543c280af015605d40ca80b300a52a66529874b0eb21a14465c6c90dba2b8a452c3f518c6261c147932115322d9461c8c63152e2ccc2df8c630cda229407488cb28e62dea5b2ca9916a300dc5a1c111161b170c13d8bb4953304443ae81ed001230e42e191c3090653d423f8d351a2e22cc90592168f6f0fd43db4a97851a50ba53fc01d060d287e2b98575152d04462f085e302222dea4eecc6313630a2c92c46e38dc62cca452c30d0636328c07682f6900f15cc2ba8b71258e2dba088c5e10bc6044450f8b328f6f318c14780591a9504462f085e302221b8ea5b8a8c82232a642b7857302222b2c27d8ac6822326c42eb8a9913ba17842f185df100e296c58688a50012011c11d828b01de00ac1308c63022229fc37187b6961b178c2f08a5b0b1a177c016828104621f7c3d18a7f0825201e4ee85e10bc616542ef840918c6261c14780591a960c3492c8ca3114a03c417b88070f762a6c55bc037022126c65e68a99136216342ca856f01de00e452583e91052218424884fb15952a662f085e315322adc5994a998bc2178c25684c715322a3255bc5e10bc652dc54684af153527762f085e313ba2a6e0038992953352d43964a9799464b1c62c49dd83d2076c08381690bc2178c5bd8a5302921d643a586e10da215bc4f1857313ba13cc4ea4a8d8ae615d463592c71a3d2a162ba8aba94ff48d4024806e94b715cc2ba8b91258e2dfa50fc6850bc2178c50f4a538ae615d465d92c718b5287e3a587590db6319c5bd49cf8502524a4d8c007009e178c2f089938ae615d4a514987851e4a2a4b9d19f0f3524ee134828116fd247e0048007177522962b98575143d120e004800709062eea3b0c5d12941120e39694b5000e120c3b08bd1087a2fa45ec8be117ca12a44e747f38fe64fbc4d947f389f214144d844838906013c28ac5c30a2700eca284097812e2f42241c27b009d11fe2e1827b0bf111562e1803b07ce20cc3f091fa8777103c963829a8773345420540098012001c5db83b917ee013c3f98bd5296a2f843a585730eb21b6c5f286c709ae12b459e43b98fe6) (ReplayFast.packedGroup 6 0x7cc2be8899112e1f0c3e391eba3d6053a471c8e30e15194632a86509e673ccc2558f1ea8e709241a891fca8b70d6ca21545388821052a27c3df07b613a2a22c22907be1a042dc53a986924ea4467c249119d510e3a487570dc14e6e406939b27c5508e3a48757026e1b6c33b84eca5cb14040ff810925ca26e290dd21b2165506e77682631dbd35e6a0d8d78a83f4664277541b84f6098c8114c278cee1a8222ec45d184d162e108858aa803060425253ff8d121c2a9fdc08905394a3e277928f09d14fde3c393eaa7eb1b940bb93ef8e161f2e3e581a2a2d304b48b44a3d8d1228f21b8c6e706e14e2e9c5941e9a970cfc6a553dd84f6098c6f053cb8ece4d2a9e2d3c51f5a098c80a53c584f609bc7a953c3850e09b413c8f5a992f07fc5f986890e72325a9dcd4cb015d1f063e0814ca763474436953ab8a0a1dac2c046358c6a19829cfc14106554e5e13c8ede89c3455c13d8fb0825f04bc270537b940a042456653658e921d5c36d5345a68a4f8a959d2b308454d861a686dca6b748842be53539d621b2475a534d95be4f8c54e534180b6119a98cc7e923e14c163b3853f0af94c0e2a78582a5ff074c29552fd88fa138296dc33f06622bd296bc78702a54a962a1838f1a914a3e09d84a4a4fb49f4143827b1b954a360958316a4fb3eb413c8e1c8d4f1dbc981888489c71a9c271480d83fe2032931c12b029d20369f98505101948ee2f09486a46313ec59d522f87fa196a8f3cec523ce38f2909c18b030612923cec02d139e01343ce520d8f4601b25bacb751171480e2c98624a3fb050419451fb807608c25e9cbd30fad47c62f292a4a3df075427751ed83ee0e3c47041c3806602b40aad453046105460aa81c302a147ae0e381a2a3c7296c34f41a78a86318491081a6a3c34b1c91582d8a3b32b0c4b291d788de2b7a8e7c0a3088d4726142826b1eb5468e298844ca3432b8c54e83391369464e1a089c4a31f018412e517da2fa38041378dd4a2fb0a1c1368fe6a2eb268c5288331149145a60fe92fe93c7278c6ca8b4ca06f268c53984fd14cd40264d18a5f0a0229b2715c5550e513736032825a9b6337141378dd0863f018418f4da39b9a09b47ab4d9f850e178c6568d9d8fc617e257fcaff08de2c3a6cdc12d02562bba5b5cb6b1b2b2b7c28289b496d72dac4f285011699364e3548bf2925b364c6ca893109fe24b26cac5050a0625da6c9c935275626324c9c5051325362e06c8e529afb494c2264d799f7609bc7ab4d6b80b2015c1954d618ed607fc28285808bbb1a7c2ee483da34209123f4c7e9107a47a218fc31f04b934ee1028d3a9aa346e41fd4d4b83fa352a6a6d2e50b01352e2828d3a9a934b0c8fe88849a771dbc9b288849a5f084c90a4d2b8d9245c2694c2871bc531961248c6481631aa436a40ad8162000c0564d17805e01b491788da9a1b40b41368e2a9a13437438291569a0f030416c4cff85aa196a679c0fb060d25ce4b9806c99df08240db4ceb8b265182672c5e30bf222bc45b919f106246dc1f34cdf806a144266dc6c10d3d33662f185f894ff0c6c53f8d4a99af51346184469a45611a23aac5c90ea908d6338823499ab00cc6954cd3a84a4ec2667d271283532f63a893dc84a708a412945b58b6a480a609c6b7182520fe019883e8f57024c3d542f58b8a0bd265dc5c1268131e613c8c78995f00d41f34bf38eca2fca651c0291b3932762de937a993709eca224c9983f24ffa64bc7672785325627c91e0992350ac8e749e3a2d2278a642c033046131f601b823098ef170496d4c758bc64fea639c03507d131be2de921698db14dc9fa4c6b8a764bf25d3c13d174d31a613a8d3a98cb04d4a274c638d6e508a1b9c38d06e531860fc935a98b7155498c4c598aae4d32478c3d124c523961e888f0913f084c4724801843e200210dc21b113d22163b7888498af041c0044c558ae2464a343c68718e5312e82682cb202931260e981df01cd30ee2f085e3201130c62e088da984f4fdc13b82851ba1307604986090541305e02181b50245304e2db85b52332009420284ee980f472c0914c058a664e5a5fec42b018e119a5fdc6bf27892fe6105940097e713fc8ba43178d520c5a22dc4232796116a5e6c7710dc12f2e0c0852a978b10e42214bc383ba07540dc4bbf8c2a10e25dec05f03dd2e9e127832888bb0a0c9fb40bb8176191c22e4b9197222e9606d80d91b612e4670c80d51d592dfe07689d496e3178c1224b6f8bda097409992d696db19ec1844b698aea030c0f74b65844a0f6c2f7921c96bb222c4324b498a02150479b4b438712280a4ffc38913fd278e8c789e3231e13dc5ae4b33873e490a328c6510b7116262a78427276e16240e981d70a5a1d448e04b1d8ee21b6a54dc5712771296e3be948293bb08540734915895e131c26289dd1a25232e0fc81a48aff3554a7a8c9c8907014c0ed81e3119652dc2418be51aee001c08383110afe06e40038d8703361d743a58b691a8a10f432e8a1c8aff1d743a58575087611046a2865d0afe357a241c8cb296e014c3ae874b0aea24542418be11af2001c21d84410622350432e8d5b0aff114458d4483922a014c46584d70afe041c003848317d2535c21d8bd917be2ef4a5394dc8aff014c26b872d062215fa48ac053122a12a426b85310ade15cc0ed81e314b6)) (q (ReplayFast.packedGroup 6 0x55a61fe924d2acf079423551d59ace47546ab4c658d6a3192271c12d09fa138aab2c77d1a5d558e37786eb0e9e2c7434c928f08064872ab0c7710e51557e313936d0159557634b8b1caab71acc2774073893a14ba038c073000201c2aacc77b0b05555e51a894f05ce2942a8fd51f12f155563088438aaa717ac3b1555185224962aa7d2610371553608c8117076603240f7817d269d552ea1280250192016416f554984c609dc7f342e1844a0b82aa3c34f0b59551609a8164aa8719dc24f55418742190c39848478906013a3e8c211022b1dec315410f8ef21992002c115000a043a242c3d7075621244238011090a1f42526c28504de3f7a4f5c9eb14aa0e345264a2f871628baa9fc2d5291929c63b38b1293e329ac538853d13e127be2a089ee9e633cc4536553d84d60a147fa553b854e0b62a9cc5c1195d33fe2e38cae992b14cc64a46178c2e33faa95c5cf2a5551ce35a9472a51b0ce4946533b8c8e4ceaa9bc5c9190954d63bd9402a3fb1afc8fe4dcd8bde3732631c13b18c54a1e1cd9286a6171964985486981de21a2376c5610dd954ce3b5857caa6300ec58654c3a986477aa97c15b03dd54b61fe8bfaaa4b45e496084c509563cd2918d231168d32ee1348cbaa86b08bca1a8694a91b0164a9353dd8a8e4f0e445882ca48b4914a934dcf85c62a1a6d8cdcf1b620a0413390288bd317a412c5231a462274c27989daa46314049184f31961e0b8c5474a6589ee299267fc5e919fd389e04c948c9bbf12bc26091629ba3131c25f84ad1e61373e6ef8dcf04d2389a4f7c53313dd36c67e082751eb124969e193dd1b611e363c6822c9243172c7e348f791ee248427d8924949703bc25c8a4a9b8b170c8b94265aa5a09946e88dc504e6371a132d52504fe09946f05525aa4a3802a96d52d051209c413e8f5aaa5b54b47a482751ef954b614082671fcd54ae2e385c11f8954a62e185c90b9e4472a93c5e904b554961348dd4aa4709a4a43551789ca14baa8ac66d0d25543e33586929b93543c7068dc904d2375aa87d50f1f1209d47a5550f84ce0a047fa54e9a32a05b28f7c68123dd539e2e48230a947433c87590ed1d2620fc7c253e39e6212dc78d53b1938a539c5054b4982122d229d5c2a705814d16152817f072e0e0a3e5c6e702ea1f2a99bc2a507320afa3e5c7cb0e194c4607c8682a45f179c917524181120a6a8fbd32b0da5369e0ee81e5014a46526a6c75f0eba185c15994e9013607ba369c749266e1b4a68cc0890525232e40b80d90f92232a64cc2f306dd2b9e34484ff0a7e4b72369d32b0da529f674180d51bf125a69168d1892b7014412346d38e921b4c5fc950e91bb0e843a887490ac24d12369c7490da6543c1a483c9242a0f3c1c8839f03e226d45028ae315ca2b7c5548909121a191440648d98a8a4c42406c7650a0a4902369c6d32a1e0e7c57189b5153a0ce49d846d38da6491ca8746d38e921b4c19683c9136d1b4e56f86d313691e5695085b88da75454571880d0e92543c1e482910da6036406d811f26f6369a369c749079a074c3a886d3056e0e0c10193ab112a159c54e8a0514f62aa41d4812b016a528a369c2032756226446c880b112a1d241e681d30a0a1dac2b38751153a281453d83a90d5204ac9f1928d016a1b4c6a680d505e61e543428381032247dc64c480d95be2374573832d15c620344da80db0ed6545a406c9b5101a2a7246ed32912c62b9c196895b15c64ca446e495b86c22b9a46ec95b12511f1653e89688ccf1ef445c40b18256199c058823d11ba1f1414b551faa3e2c12a90c3cf15bd547e1738a86aa3b429c36390aaaa37428c8a686c92291546611c829ca66f4cdca875517940a4dcc566495b8e922fe43b5893912b604ac97289608c7f18fc2dc5515a6522592573c29d052a0164a684a7d94fa2b9a9a2c6430e5d20363b59345101932663b589b50a0a2b945548c99140947be08184a4a3a347bc31547c58f8a4742a89c5cf0a2554464b3838f1271543e994944a94fb0b9c53e51f78ea21d248fb550d93022a241738b0aaa17264458882e7152154264e2893305ce269aa83ce65059639caa82c1d506514e2e2a1938aa61b0854986550385220a341945501864e0a3c19554e9813e53a2a7fc03b006e3c62a7ec76d077d53ee08f8104a9f3179c20354f78cf20c1aa77c0c308cd53b6a6a8ab4a8cf1dac3b68b0e993305d464c49bb93760ccc4e252dba5b6519aa75c10309d953a630b82b2a9cf042458254df9626282c1c68af6a9bb2e9c2da541fa89e507a805c5e32015536616183810565069e0fc81a6a9ab28141c48aa8a9a31d7c3a8875d0e925342a69c3850745495e33c9256a9a317b412f54cb89722392a63c0f90235530e0a094450655520e08485450ece1404a4154a183aa52829adc33f0a0647aa8e8c06702a532662a1935b19311b568e886d4a7632a745028ae5159a1d940f9850302121a249d852b5a5ca071c08492b4a79f0f6c1ec840a86330c649e793ea90a3214441154bf84f2377232dc5ab0b62196aa55c54f0a5547ae08481fd071e1514470882110461f0c3e491eaa76304ac35493b0a94f075427654a382ea1e5209ec327064a04f412d54a183ca039aa4bc61f0cc14e6e3b5939aa7df15149f752e3a5c615f2a49c3fd09d1523e0ff8bf2a91708941148324a907) (q (ReplayFast.packedGroup 6 0x35ec5d88863106e21dc1fb91e90a0e177c63886cb26420a3c6664a8b95161e5420f813f16462bc42398b3f16af36242638c18967f109c1ec856b0ace011407c8b3f173e0ff4200891d004a1b549de4b3f81f201142ab8122960f0ff49d7875708c92a2e3ca8473151611cc6c44af1964604fc1ff8655084e1192545c4ad1af529ae0c28024944710b42dc44378932125c28f85b9086e00940228c111829275e4eb84c3097e12b467e851f19e9275e67c84b7099235d428f8d84839f1944232846b08660794abc85b8827f15b42b4856b0ace04fc0e78b5316563644386c4eb09d207943ab846a839f15a42b58477039e1c345ac48e9822a1acca53413f8ad215ac09f8a6b11d211dc5ac48e9827e15ac2b48a6b0e1b1e54386877b16ae1a2459b470d82de15ac2b48b070e7a1cdc2c192b70a62288c1c789d70f9223a4386861f0cc22d524ebc5690ad64b244eb81cb038a236459b4a6b827e073e23987950ada15a40e783fd157d11de3ba855b0b05073e0b7856d0ad211dc0ea81d704220834277955b0eae11ac58b8afd165e272c50881090a06073a23bc1150c561d1c3a4877509de559c23b492387fe195423544778ada15a423b8b16827f159c2b48b3f083e1e542b385690ada2cac6c893d9151615ac5a98bfb15e2248c1ef8bfd17c6079407e9199027e11ac25283ef29a210348bb803d14d608fc95f4be3aaf249343ab86b708ca2f3e21485b8975b1194233875703ca13c25cfc46508ce1d449d64b8b8f9e4baa5aec18b26712c8e2b3856d15811d062c48b2888ef15b42b484768dab1bcc37b85b8839f0cfc3a081c5039e1cdc36a4b198ad2159c56c4879818611aa42ac01900460472331c7730cc511de5978689166111ce3ca84730b7e15b42b384770d8e11c442b885d117a22dc286d2030be911de3ca847308ee33e42b685671a4211c46a18857087622f48ed8d8488ef16fc58c8d1110ae20ac91e803517c511ce3ca85bf08e611dc6858d111b1911de23987950a1a10fc23b885519f213246c248558b7e344425f8cfc8a1b16fc2b58567088a21543638d11179e33b42108845108221ec41b8857164614345b18bad098e12b40a18ce91716300467a803d298e155c2ae8d9088ef11cc3ca85bf08ee33e45f180d916b911de23987950b7e34445918bcf08ee21e242accf917c621646a1447388e6215421e8be31a861084420883710ae2eb45cf8409183d2eb62b685671b312e8e446854890ab3634239c7950ada159c5d18855097e365c21d8bf11a9e1084420883710ae2d8c2398d3301ae10245d64ba3888210f43ca856d0ace215425f8be71a8e1084420883710ae2d8c2398d2701ae10245d148558f2a15b42b388551645305660a84c71b09304625f84cd1821184630885b89b33035c2394859806a10848f983e688ef21642b6856701b211da6c8c56d0ad215ac2b38b5307fa2caa6a9c7750b0534de3f089ce9a4315b42b38d8108e2340e42b884098671de435986da983f2d8c6904b238ad6159c911441f87da107a42dd1bb27a1107e60f8b2310b6107c21f8cec883f1754619841f1a09216e5918c1f0f2a168c2b68567088e3414238885b10f633e42b585670d8e141c26384ad1802340c67a4c1f96463414591879519fa15b42b5856719f21b1c25f850710ab21e442c8470883f15b42b4856708e2215442e91bb116e107c2c9847e964716ec2b68567183e00d45914c1f983e1e52688c56b0ace130c36383e329b6141a60fc5bb0ada159c238885710560f8c2618be2884315b42b48420937b15a42b389bc97eb063ca634bb18ad215ac335848c96bb15b42b384732ae20f8a2a3c5690ad619ac259854716ba12322a3c5690ace1c0c259854690eb15a42b584b70cd621d41f549bd8e06151a43ad2f50919217e2b58567028e12bc284848f10c221d23cad5891a221e5460f856d0ad234dc5d88b1910aa217c8dd87b117ea035c4de84211aa526f621d89bd1b3136062b685690c0e107a69bcda1163221548dc95891a222d8c2048d3696c715b42b59478964755cc1f34421812a1082529c19b0a91123e2b4856b01de123a3cac7951aa6294c42a8b198ada159c2384a538ada15a48dd8421012a2fd23cad5891a2210ec3ca491381f200923cacd992b12344402283d90ada15ac2b38a53085e10b42138b6312262c6459191991b2212a46c0849707b20fb43ca4b63ab12344402285832afa4c6c2c28745298e4bfa529cd992b12344402285690ad62d8c6c885832afa4c6c2c28747298e07546c084ed14a52d8eac785690ace19845b1558fab1210f4688558d90b21f6aac4d58917e9562e3388494ab1300d42b6856701b211cc42b882b276a368217bc67105ed561e36885feaa831584aa055858eee0f229e8c607084901b6014806c9997178c02588291996467c9e84ae98ef62ba2ac1d3070b3e4c82353c2050d4d560634b86990ca118de1d886b50ec518be3178636aaff193c087557d84221612abdc1d708d555e635d84eea86f1734a1b55778d122b8aabac6b70ec619f42784edd8992133c76e42ed96be09ec3ed87fb05d955ce238957190b220b2ab7c6750ce61d8a664c5d90d452af62b985710aea2af455f847d1575331e6648cc703dd18fe35886af0b7118c6318863eaadb09249d382b7052955ae85690b7096e421a991c3532645) (ReplayFast.packedGroup 6 0x36474e8ec11cca17042f182b70bf239cc45c87ff177136265568d8701120a441468d85214640444fd82b720920b2c53b82db274e510c4db4d87a95227ea6c2c089052226ac280850309ee2acc5718aaf0ef6306635986e0982b022409049fb8cc22ad24b4c0c105bd241e09b88d78d6613b22f9c689216d094e1298ab486331584226425391ae55fc60c823d15c62acc0728067010e021451d89ab068214141298a9502561aa418c4253aafe2b8c60c8ab301ca02144d58505010e28ec1a0836700fe019c973877315721984a5490b30be6094c20490872a623de2129cae318322acc4d5850503fe235c97c80c1120e094c557812d27d61f0c44c9279101a27ea129cc1512d20ac41294d7b866e2a526bac135231d359635f939e9a9f0ab437c8384877b0aa48e94091aa6e1f6c3fd87df0f5e1f5c8cf85c9006603640e180ab05de0bc44e4800b011e024416781f7077a164c302824706260c549394d478bc64fb257ecafd258d1486290818c8fdb1fb43fc82ee9a8749fc2fd424384de178c2de8c7105961fb43f291ab0ff2090c2fb8333177134ce1648c1c9a5b175c3514d278cee147c2524d21842204d41a7943e9a231ad49914d0b86aa503a0d2c175071a069246cc77d11b125a64b491f899fb16842d886a299f303e434f855f02451e76140879c99eb4caca764ced8cee1a8a674c4c918e533361658cac9917147ca194c718596307262ccc9b0461307e423956e919715cc9b543738a8631840ba88cb06e5306606089dc982b050435f91f9065609241b344e789ce101a608d28707021bd43514c01a5b62792489c03d12250c0e010801b06120c0c91685ab23be471c20347cd875204ac3e64be997d22fc6174898a97d32c0c58484f7138521ae43584cd09823efa435cfc3098e3ee2269c57d09a621ac44b4be78df62d740c5932c8f031e041e44be3873e56125e9c59f0b561a8a5e7c34d0d6a1b825c5c5c9171528f651e8a4485ef03c417b4b5981e2322c17b4b578b8608ba5aac1b5058d2cfe9d080ac9663171c2e085cb22e524862e0892089cb016c9bb84e503dd2cbe25584c31d7924be49780ac965b421c85684b91e052ca619e91929643279419d8b10962f433c86c845121a50b8611382e095fb477c8c84afb8d6a0c9a578d377036d2846044816a941f181c4e449cb8062066405749c98b9220d4a9b493192623cec88a84b922bd24c679984c5095e4432440c1fd040224c2438cd650eba1d2c33281ed0ade15cc0ed8be901ce03644c5898112f213cc6c3483d8c121724312477fa746236a39ec66b09251cde41e82a08d372f4c1184553806e2ed22a8c54303f24b7220fc1d52429073e35984e88397220443841c58766195c3b1413f95e204fc2a981c50a9e15442eb85850b06074c3bd946b167d071609f85530bae2bc40e7873d0ada15a40e581c50e6e15ac590877f162e05bc57e86850ab615745988a111392107c315811513961d1c34d867724cd154e578816f039e04fc342873d0ada15a40e581c50e6e15ac2a98b2115fa1dfc2988a0f1662272408a8b2f162e1574508838f083e4fbc54589cb020e0cb409b929a941f156c57849c98422272c1068a11083e2c5a3bfc56d039e15a457885830efe2cb22a9caf10a9e04fc2a985d10899154e57885530aa205bc0e7813f0e7a15b40e581c50e6e15ac5aa8b5715f6272450745538aa64c6a4e4cb29162a1a1420f89c90fa21a7a5abc13f0ce619dc33a8af109da0774a554b5595e22d542a8c7750aa2160a5aac13f15e21a6c3bd9302967f14ac3a28582964700f40914af18ace15b40e78ac094d710ec2974189831229aa2c4c20702cd0f669e18548839f073c3a083d90b122bc258cc213078d2bc62b4856715b215ac0e7877f0ad22d543a081ce95a308542c24a8b8e164d44a7e4a23884e0ff45cf485587fe2e7a0e7c1cf10aa15a42b5858915a1275e33a8677179524460c58b5d0946244248bc18b12231bec1c048d986b2083c1e54855839e0f623cac6fb18b1107e1c7841e88e71acc92641cf88e62c640e7861183ae18aa239c473084e4e42239c1cf03ca1d5c23184ee883f15149d988d8839f04fc0e79395083e19dc21bc3fd0e19107e3ab83fd251d0f761ee8bce87bf0f742e88610839f073c35241e7aade19dc33981e709d9073e3a881cf03ba109ca8b8466839f1d5c926413f827e073c98183df039e04fc239841f0f2a15b43a38745289e245c545957d263616140e981d50a5a14ac95084ef092e101448889d7086e21545ab49119222288a545c13f0a9e073a3a0c7490e8e55a21efc1cf027e15b42b583df0e821dec2c48b268e83073c981813e87bf073c09f87950ada15ac1ef8a8b0d121d042c1862b0aa2075c3528b288e831e545458689039e04fc2b6856b0eea1d02545c56d0ad62c5448bc1cf0b1204fa1efc1cf027e1d2498143d98ad6159c56941cf8ad6159c59181cf07fa2b4a0e7cb230f2a04fc1ec81cf13ae15ac2b3846508ce1d5c0f2924d15a5073e591856b0ace2cfc0e78b230ad6159c5f141cf964604fc20f856b0ace0f7c0e78b230ad6159c59f43d9964604fc20f856b0ace2a2c5788b3f07b215ac2b381cf9672125c48b81ce95e32c8c2398a8b0f2a2bc45ac4be38e1a2ce25acc56b0ace104c59fc3fd16712bc62b6856b0ace10249ec8d891a5a)))) (q (q (ReplayFast.packedGroup 6 0x31bc7fd80a31f9a23a6304946090a31b443638fdf200e1f3e148942e8b4f0f6c02d8409047e02442de85a716be08c472f80270bc611fc45788b3233e482c8db8c6f05963a6448d8e6c8b4f16f40e1c7db19d61f62048c23f08120fc42d395290a2644048018d011a0a447474f80d9012254dc0e187df0fb61f3c42e87fb241611d417782f10c4e02ec42891ec8b4f08fc2048a81149a2d04474805b07b6169c111941491d31984223844d014623a4042808713ba402451a90230596414a474cc4b12b228d41f28089134e140c27b850115222a24547877b0d6623a469386da9897312ca248e67059639d25a0ca8108122d04a0985a69683102402d83db044600fca098024949b2a041ed8a4d018a169c111803f0191169e204805b07b63e5c7dd84ab098a130c7db8edf1f8e19dc01e8913044e169ca4f82be949b2a04204805b07b60b641138a4d1f2e3eec25584c51f6e3b7c1538912949b089c02d83db007e0a9c012450d873e4d6220dc0c92a750f967999148847f10241f288d51af24f147d2952b0a1a336c13582630d863d6c1f188330f62293401c823f0835246e11380a30049106e330805b07b6246c20d80d100fe009404680ab1cad08fe20488d51f4a29341f2952b1af2143466d826304d61b0c7ad80eb19c208fa543c4070b5210e220dc9790483036472b423f804203ac00b840911aa3e945268039278a0f94a958d790a1a336c131826b0d863d6c1f1882b10ae20cc10e83d10cc2098402d808b01a211e423a8577089e48c45b5813b11ae040c24c8d6516822bb411f8241150e0044060841b05be2efc7a84a4d881223547d293c507ca54ac6bc850d19b6098c13586c31eb60f8c415885710522184626804f0cc2098402d83db1dbe00f40b0808b01a211e42bb900d1f6e293407b8f69287a13549184a4d9dbe246c526811ca01b00f41ed80f9298e246c9188209017e13927adc4ab098a3edc7e98ede99b7143446a8f5b081251c47d2450d84de235413d8d7908123e941f2952b1eca14347af82850d8640341f1882b105a46ac90586250c4e164c66d500d895613147aa8ecf1fa703e4245c03d0915336e2fa86ff19b5143626186c70a1a0f8a7b2cf6504de09ec7ae4f659f8a098c8154f45a416189a286c82b105a46ac905850c9b9f3f5c3638fd28d271a4c2cb881297b703640cc80ac91ab102446a83e5150319845664365a60e167c01f805b07b605840458a8101f203d407980f706ca2f6c1b18d6513c52f6e46b840716d2084c1ae86b506552a06111926d149b02fc93c48d5807e098498385d911aa2a045ed900120064afc2568a4d02c250ec7ff4bdb84d609bc8459113095a131c8858f451e392a062ec91bf04de401a46acbdb11aa40b48138285095613147f5901f1e8a3bba46ac26b04de2354540916f02c212ac09080f922c92f6e26184b717b609ac13785991b9e45747a2c16128752f6e95f902320360a1407c848b1fc90f9620483e51e8a35e47d284ab097a130c7b2826f04c63edc7e08bdb1f8d3d967b2827b203a40a45ed902c9ecb3d7c7aa8bdb1eb13d1613094a89b9f130c2678f3895033d04262916e87cb0984a5483e492d71b1c80349579b9e2c12497c92f05ca0b8c4b5492f95020ba44ab436582de54d4a0183650e8e0caa1f2c92f04de40342048fa5278a395c01a83e510661ec47a28f89001a0ae47b24f4581b200d405580ad012a067c7a8843f1f8124be80684091f4a3d6c2e083e310661ec47a28f4b1eb64f142048fa51c8a00d406c892f0156067c04a8f59087e3d427a2d00d1eb60ae47a284091f4a17041f188330f624f14722800d806a00328c9c6650ef21a7a806c40918a23e967d28f4d04de3e5a7d2c27b04c6400a7a8cf5104f6098c8064f519f4a09bc7a8518f8b9652ba1dec5b1077942ee1378e56950742ec541517783ae0b7a85dc2e505c625b2541c95905d22a0a545d2011fc922ae1ed8403027622aa46ad0b3098642fa455c4ed093616e240dc5c10bc61442361c55d1e9209bc7be455d84f6552224bcf7712263b42229cf7d0d8e3e02222c16f160a274c27e81fd08ee2cec5a7840307fa2c6c8bb84530a621114226931b0b06161450e87470e9207540eb82150a7a13b4a8f8b410c82470c24b929888a7114c85c86c72175114e2b6876d074a15742a78a1d16820e3c8f686e510462094545881b0d861b1c46a88ab08a6429a8bbc477169e05bc582876d12361a148bb85310aba153c50e8b41071e1b945455177888a11342c1858522be1d1ca53515f8cee0f7a886c82b105a33ae8d5920b19d617e2497c5c101b224ba799c0d91d8133be06c847890d31d1c3ab86648ce712bc43444e780b60f6c9bb8cef15e2081c045443587b60c8c19281e5232e1d5c2f5867309ce16e421a91c09d7b37348c892f723f24b1a739d51321fd368614282771f75361e74390b305da3de264acc951b9a4bb44b24c959b9a361c2378ac307fa4bdc9898ad5054a2b6c5548c951599361e8c88dcd07e203440b780671b2e4d546c38ad50d7e477c0a0922d064e0d2c94b8d951b333ea413d91489b0f361c27c89b522920d2c14290a29b2f4cac5214d8d89fa04b496b84e29b0f13e41a0812d27ee138a5dccbb91b0d3616a9a87d101152ee65dc8d851559362632694f8977310246c38261010e0a344af8d8913f6) (ReplayFast.packedGroup 6 0x4ac0ff84fb0d5a21be437815292b30a4448dcdcd10b708fc310485189fe13cc534484d893223aa061c291260e16842cf80030042016c15a884d2942312491f92ed0426039c06187470e8a101ca7594d8909b05bc1d6805b246a000c0118021002e10241ed808b232a05840b193592596139c3a38749109a0acc0c181ef019e117c223484d85be48ac276874389321cf62b1844c8c4b000c0118021002e198411f805b07b6022caab919505b64bdc3ab84070db613b41af81031ac918863308a428b4f008c01080172669106e84284ad21190d9679084bf1e3502ee11f80bb06ca106c76184c51c8110d621a8f3b09863d0a21ac4c5099e45c220dc00301f23b0c2558eba86cb08fc05d800300420d942fc88af116e22cc8d9919f1062482c1f380390b4e213c8db82c9083603e407a80f7086a18842ec92e9056a0224a30811f0c0230441594621965e3adc25b8ec4886b541c2558e7088370f9c01c841b0d0a130c8f3441b883638ec2558e3c8837106c25e8e3c8837008431286010c0e390c71f8e311c6e176433b851f27024a621b2c23f0b260d9461485fe86cb102400185e30c42005c33086c108360f9c01c843509561b441b28089052236547f58ee519f23f8a21ac023002e016c775902725d203dc2ec808905223f9421a91a08c43130c25b92bf01f2406a2d3ce651c5e12ac07c8e62883708fc88640bb806a0f9c41591ab0bf217fc2f1910d0e864092048c003047e102405d841b012218846574091883602441f380391ca612ac72880f91c5915ee04380851345106e0758f991f1e3e4c7a685e30bf222bc45b88b310c21ebc42e920b1c96036423c80ad28c231bc31385770af213cc0c785971f1a1bfc7ca85630a1e147c24a8f908177000c01080eb047e10241f885a7083603644288f991f263d342f185f9115e22dc45c88b310c21ebc42e87ff241602b423c847505e20bbca308c6f0c4e150c2bd844f071e02ec30086051f1a3e544268439118e143c28f870b0e7a3e42428c3e30c43246c4158f5d235633622d3cf8f1ea60f8c2f1944c883708fc204809107c6392a048c82b105a46ac90585f90bfe164c2f186c11eae3d7436386211ebe1bfc34f4003847e024420d85c112b244341f1823f0122106c4ac891b0b82144c42885a7097a395420d8851098613142558959047e02442e085a70a26246c886923d0006391472d8e511c5a178c69394330bf23934287885b115d256604885a70836170411f89591eba178c2fc88b7106232bc72c49598122115420d48518b4e024420d85c1047e21447de90250076178c5da48518b8208fc289891b1ca5169e42885a707b6016c111803f004a106c048823f0812473c48d85c12a0e3394732491b8b82443465748518836214404883db00b6088c01f80250cc208fc204891b12b229cca098a81010a296c52682d92aad2a060459535201125662e0823f0bfe22dc41883e3104e32bc42e805b0112021c148895919ca0b245408a890a0213cc49989db08de0ff44e64a8995be15dc3bd84710dc2113c2f586b3080d2a065b5816f2a15256601f81211c5d246e2d3841b01221704330823f0da2246c0448087052225648868caf1cb925662e085e319ca17e416488b710620f8c2818d9502de542248dc0910d8e1b442d3841b07b6016c111803f004a1704330823f285e0d942f18ce50bf20b2c45b883107c6209c2818a4d13463bdc0b0903a86cb08fca1786c70da2170400f8feb06ca3bbc886882690a30244428891b20221b443638fe10f9e406248dc8510122169c1ed805b044600fc012841b0b8208fc2f185f9115e22dc48d91b3233e20c442789590da21b1c2628a4d1de6413ca4c9034949b10248e74959995e3ab2428c091047e106c1ed805b044600fc01284090b8217fc45b883110a232bc73048518b8217fc45b8831115e467c22380a307ce00d442891b6923722dc41880910836214e2e083e290a30b2c73745a78122106c2e0823f0b4e40943a185ff116e20c46578e688e871b443638fe90f9e40ba2d3c0910836170411f85e30bf222dc4188caf0b82178c2fc88b710623b0c01f83e3104e130c7208ecd182a4ba220dc0910812016c1ed85a7200a178c20d9043044e3a8423f87431f3111fe23f936716bd106e04884090b4e40142f1823f0596106c7cc9529104b11fc45788b9233e1f848db8230883710242d390050596440c330823f00b60f6c111803f004a3a8406c841b146a021c4ac4743807e473c01245a78b4e02442de8661047e102442885e30bf222dc459885d2416214c11387431f2620946378f8c8e87214c1138091047e16f42d388510bc617e4459920b0812016c1ed803f0e8600940518c6f21f9214e11f80910b4e21442de85e30bf222bc8d9919f109e10247b087432081213e165860916e2002c150482588123e3c02d83db1c96481c06c8f6108f2028c2bb80250102020c8044743812208fc2d388510812016c1f883db044600fc01285bd0bc617e4459920b115e46cc3a18e9b18e240fc051921721f51d0e04691cf0b7a178c2fc88b3241631bc45c87ff116e21743d788af233e518409f86050c0618247368c7f01b2189c23a80ab08f20bbc17880ad017600042bd838f10a6213c12388250e860c5444248518b7a102402d83db20023d34111803f004a21442ff88b32416)) (q (ReplayFast.packedGroup 6 0x4cbc06180bb07460b1a4dfc6e1132b1dc435148d58812111a3aac05b080e1b7c6e6919115fa47e408182a529e110be20483db002a008400185ef1b9a469c8e791c2878b1b7c05d8295047a211c2f7948108120f6c1e2842f0ee2110c37084310eae1ad4359846928f90f1605d82950bde520493586df07b60f142d08cfd0ee21b8435a86b328fa4c2c963473d995e395a2bdd5292a563e642de8f9688871a5c34c85b8885f1134223842f0ac50f1605d82950bde5204041840900b60f6c01283c50b7218fcaae94dd088651f4989873c878b0f6c02d80832902009436f80bb052a102434c83c508870f6c96386b3233213b424c856317890f1693583db07fa0f1422191c70ac651f40c291970a5e128c57d43c5884e1cf2061c0bb00b60f6c06180890106520414a85ef246a0f149fc877d03ae0f245e786e128fa1d5c35986af08d2470c96380a3004a082c0ea81d3023e0e441828105084e127a222c39d24ed0f160b780c3011219845b583c5081202ec0618261222644547c985bd045e1d543ec859329350f1605d80c304c254ac1e284450a2654ac6578e52888b54ac41987e123f654ac7dd910d1f790f160b780c3011219845b543739a5645b20b8d0871ef254ac28940c390b6464406181418efa2f3a061cdcd059246440b783b50176198406187470d7e485410783728187016c2f792352322030c1d680bb02820f2490a81d5041e0c9c0458017058254fc1bb8b6c8283016c6e683db0e92050400a802119a505066e682c92322030c0b783b5017619841d3808102e205041b9c9e31b0e0dbe6d08a4282e302ec06183a701020b0401e877723220c9c0b883c5058d05c61e382f300b617bc91a91911b9a030c0b783ad0176198414f82d306ee07bc0b8836f14860e7491691df13c64dec6d08f0286df0e1c49989bf13c2279c1b78817073a22741b98994874f016c2f792352322373411283db011600948cb820f240a05a2061c16f010e34bc3a387770efa030c9768dcc818701fc05d866108120f6c11f80030042008c99e80870af629cc5368a75149214140ff86a906722fcc7bc9343210d02ee33083db044600fc06180bb010e0e9c0b78b191a5e1d1c3be92ed1b9a08fc001857b14e629b451a80210a0a4cf45248339056a2a2a1d3c0bb010a19844da80bb010e030c33083a7260e17642cc86df088a08fc539850314bd11160438dcd01824c1c2ec86df0b32021433080e7042a2daa1d3c0871486235419d82531b9902ee1d38a8f051a000c01080c3007e088c330805b07b602ec8fe933d0bd6101c9df944a81772cbc54780890cc2468405d8a8f0112198459783a7051a000c061840907b611142018bb90eae1adc5a682db044608e49ae4b4d965e0e9c54780890cc22ed2222d1a113c62d344ed89e509ea11125a6c9e3234230a45b084f7169930a6281844497732ed411183db04720ef44554bb5aa1654245a0c5032a3d2cbe1d38a8f051a000c0108089018600fc111866100b60f6c36f8c15168202ec597813b11ae1acc33b86e10ee233225a0ca9d136a0cc45dc40bb851a0984061840901752cbe36f85d9044619841ed8799022a1dec0eb86e10eae17ac31f8407085247023cccad50b4f2b7c27d89b4874f030c111805b07b62d041d344e38852101a1d3ca8f051a030c02d8409007e09840448003074e05bc3308b6b0177421c85a90b30b82443405d83e2874f19844b289b502de0084111866107e20f6c56f8567165e46848fe93a90b4e4cf417d8747242a082c0fd8a0515c62aa456a8a7b074e05d409684e3016a1e62597c22307b61b7c935877d176a17641e486e109aa0ad43ab85eb165d305635a933c976b1df437086b315a92d0636f926b0efa17641e486e1056a1d5c2f586b3165f18fc20384290c392a3e061803f0cc2016c04593070b3e2a3ca07820f056a48543a48b1107b637346ba8ebd19a603dc0b44a8f8cc22a3a588c23f14852a3e4b28bb914d30ba4521484d909a29ca4acc2072a9a05a2426c99105d22c423c3c9fb05d225923a1c979109a297a312d38f0c4a3c342618f128c4b131426390ca8187016c01f82910f0e022c0b1816112b21f3c111840907b6189415a82a9054e0a94578802501861d0c22393bf07b6016c01f8223004a056c0b08291081210e4226851f260e167c2d18a6903be48ac08291df060929a616f91c50eae499ca7c4743854a0ecc33085ef05a648d49f294ed14861d0c4bc884d85d22c123a1d2c12539030e02d803f05221e1c045834b2322030a312c05b007e0a443c3808b02b605844ac840925ee0b0c983859f0b46101c312816f06964d541ce839f23220c1400182d903be1d0c082462580b6256497b8291260e167c20392350b4200fc3c3808b02b6058c3e782230812213416d87490c49213697b83db15fa111c4268025093210e2426c3b3018a02840f7478792b21f3c148808514d2464419092ed0f0e4c243a486db06cd1e1e53482912a7e256401f840900b60f6c15482a719a61e1c963884d15f91e1e01f895900b629a4148953f07b6334c91485ef063e312406080e7042a08240f8808507e2019c1fe94fb08f61e1a544ce9321b2431c87584750b8255c46574787865a19844da8adf15aa04b427d81530f0e137a534c959018202143e782911a0e0b7c15a87570e921b6c91f8366949b) (q (ReplayFast.packedGroup 6 0x401b8ee70bc636745b843e5a00a116c78f40278186009c130828f07c9116e2f1855287cb02c41648409017615ec1f285131ffa44042f1882487cb102405d857b01223eb2013c85b08b6030c02d8027002e022c0ad816301620ecc51a80bb08120f6c11e85ef2452261c46f832106960b1c16083e505a654fc0f793770746113438b871f0ec5116e061805b004e005c045832d017619842048a5b06a636148c882c7047e0e1c5288a6d23461a9a013c0b1018628d420480bb00b60f6c001823d0bde237c22d808b254e005401382c7092e0f042d386c10bba191c7d694712201191e36086610c8e3b5c7c784c50e85191e2bd827b04624d9c2ff45dda2963ea48a48ead19362d7a2d3c2c707820d9a24bc98706420c7c11e83b3058e0b0415482a505a654fc0f78497069a0e741cf83c3031a1d8c2ee86d4892f0b1c1b38497163a0e8c0d6844c892f1b642218637183e0e8c0c086fc88b702c451a80bb00b60f6c040836e885f19843c343e587b6060c15293371a9e4cc42ee85b882a7295c2378a6c81fb262c499850112f102c606180fd047e198405880b58112290a058c0c301fa08fc3308a430186198420483f1010e169c05889db134e542449983fd016a05bc1ab89cd13c22794323846f04061dac8d1845a8163030c1f2835702de169c217866116d6030c1ab816f01fa198456f815307fa2d840588aee82a7198454e8661010e125c06180fd065a0fc4033812b02a61efc42580b115222cd49ed933a8163030c1968661010e125c033812b02a61efc404823f081202ec2bd876b27e602c42f180910d572dd42fc43e5810e0f922d3c087085e030c196866107e2019c2d383572a121f1424b86ab09ee547a355c6ad025a4b5c35545a7810e10bc061832d0cc20fc403389b509aa04b424b8d8d2a162bd40b786ad13c621ba24bc1fd03fe07ec4c5816f12d910be06180fd00060cb433083f100ce05c448d808706920d44a86950b2a1236340fe81fb12d905c66b2810323bd03f61478dcc818719840618171010e512c46a80fd085e04ec0b8808901760a54a3f808707fa030c204844d00420b0416982a908722a6c2ab854f043110be1ed805b02e2020c51a802501764eaa0b8c0fd07fa216c57e919123f2373405d817124590dbe9d5802482e30a9416040fd81fa030c51a80bb0cc2102402d83db02e21d5ca7c86590da6373411f80032aae005c0108085267a0dba0b8c17101760a5442d436f8cc240dc5454171a58e05c48e3842f1b9905c605d86610812169c24b836f243605c224bd2c70b4e373497b80a308be113c07e8a35081202ec2bd866100b60f6c3aa873d11d6278c2bb89311ede3dd4238885710560f8c41384ab092d24c613d908b214e42f401d84712ae248f2475cdcd00b617bc91a80fd018628d405d866108120f6c0428d7512b2213499794ed11d609ec845907f217a00ec1d1923d0dfe3d1441648eb8cc2114ca768f6d07461c94226473d81fa030c330828504ee1cf4042884d067a27ea39ec0bb1f5a10247cb857b0cc2278c2bb847110ae20ac39e475581fa19845398a6709ea297a2d3c0fd0cc20984044842f0492169c571875513b613d44e9475589fa140c59d45a781fa030c05d8409136e05c2217c08701860f96330944a878b33f421c420d8ef64ada07ec42f081202ec04180fd07b6016c51a8025239e0b0207ec755081202ec36f842f04c202240418087132a030c51a805b07b600841e2937707ca040c07e8afb041a0ff435984990dc21dc467e88ea841b51f436f823d108e17bca3f8661245607bc1068acd0662169c0b84331953a26d41988ab487cb1984a258a4904c21b7c11e88470bde51fca2186c10cc2092491589312ade1dec1f24931a886470c52486c10cc22a040ea811507cb0f945768b0513a648c4198817087cb15ec33089310b4e259459794ff18b20f92597cf931f6612e476d45a78b4e276c547c50116b50f163aa86df085e265411e88470bde51fca21926b078a04543bd81d303aa075c370956f0c6e160c359947d08d2470ca588a81820a0a9418249e7804204823aac42f0106022436f8995047a211ca3f80bb023e048407c80f701e6292457d92c728fa033437482c6885f1b7c4ca823d108e17bca21926b018628d405d8661081237348c886370ef62a044f38017007a01fc16082d3054a23543aa842f07fa53c457d8bc31a4e18845478b2d92660ba44e24a8f8cc21d0c547850117d12a3e6d08b2c93cf2a044ca8dcd00b6022c0609279132a3734a21805b1502022c06086df047a211c4f34a818dbe265411e8847288649ac8c886370ef637342f78a3500b60f6c0408d75258a256466980f702d2075c2174995946a02ec02d83db00060a5400b80211b0a26545409195040e045c0b44a81881202ec0618295047e0f6c51a80030042005c60a8a8b00b61984540499587b628d40018021002e305405d8295047e030c204866100b62cbc0eb81ed03ca2a3c001802101760a5411f926b0dbe030c51a866100b60f6c04281692aae244c9df8907080e167c2d585eb132a0712597c42f146b08940118002885f0f1421785ef146910bea2183c5085e030c20480bb0cc2016c1ed823f00060b7caab8017010a3054547ca81151719848ba8170949304ec46b4a3580b648d4a2189e7a4d637348c886370ee2) (ReplayFast.packedGroup 6 0x1cf2407c20b27f10376107834b026a0374193480d8eae0b6a404c64518c11efe3c2879b00dd1e1e09b84ea837707740ea81ba8eab456c88884b722d5193632684648e670334399473da3064b32393d4f1245a03fc092471f869a0f2238bc34d0d6a0c9c0ea92188da7167c2d586488d871b9463587650d1221fc471464b8cfa127a323c353270d18be0ff880d101e4a32307d191277d177644a881506e1169e10393e08b0b0e3c4fc455d955627e22a9c38b15cd148e4f789f08a2755c423a44e783fe08144e244e59f1209bc7a5449b872e4b4a24bcfc704c640b2234d0ff229a133c793445b83f214dc959442f8aba472436143e587ca098c85d43e59cce09ec72243df8702343a1edc3db0806515c46b43a78c1a183c3b1431faa263a72048d2a5126d000e001863d01210c0e51d894105ce28c2048c091162103168bb83cc8177100c35f94c28123373405d9357232202440c68777179e031205dc0bb0c7a000a05dc0910176063210cc5d119d9063655a8a6912c902ee05d92c715fa46446e69355245a47e41a680c595c605bc64a8ade8177000c6e692f70572033432c932f238e0ff402d8091074e022c00b92a7295217bca3f823d044a10241ed9313087e0f040df84a101761a7c60f877d0db21d0c07e823f14863ed413b8ef88177016c04883a70116005c6e69313018a4a9c00191c7087e06fc0c680cd23220c7c05d86df069a556410c40bb81220e9c20492a7037e000ca54830302de02ea18fc091074e4a9c02d81bf000652a42f7923528fe07bc2c2831f0dbe02ea1d3c003232237340488225081202041d3834b02c20d4c1ef82a50572139c31e86430d3e0c0a1efc3db00b603141128081004a17bc6e6800325ee2bf4963849b0783190431985b8874f17bc6ba9191044a000c1ed83a71d7a0c9c30986b90c8216e21d3c3db00b608942f78dcd1aea031404080252322000c07b82ff02d2075c320836e860753b43128742829b362c7d440dd8e8e4852062c5ef00b6024400a808b1aea37340628021246a4644a3f80dd23860ac4051809f06060c2423481ef02c647e206ec3db000608946e680dd0c8249c206ecdcd0cb24b1c57e83db000608942f7875705aa193c3a4805b23220054048808b295235d4062923528fe102433b868128464ccc0a6816102c6213431584e503de061c15e83a30e4e03743a18a4309fe262c1748b0e81bb1d0c06e8a4286071ae406282b10146027c18181ef02c64cca1b7d2710b72184c8e1414d80b617bc91a91911b9a08941ed83ad0102083c6ba834b02d2256490a8747074e0314603402789fe009a05dc091254e37340a680bb070e0af415294ec829b2dac04892a71b9a0b241da814d047f4dec4da414d9c7a3ce41768eda81772dac3a1884d0176053411f93b102120ba44f9423f9e4e036471e414d965a268a05dd467126624fc4c5896d067e4ad2048c05b0bde0894001840907b6021403f80871b9a464406080b124f24bb462494a101ce08540a6802519a60a9c3ab87490c9e19640528afd22be1b6c048864301762dac0e1823f29520374190ca1d160a2d1c9528b4e847f0cb46d083270baa51120e1ca6d14be268c5a489f2829b021c6e694a125da016c112947f0bde48d48c88003010a070c0a68afd238e08fc1ef86b90cf255bc19386d906cd08fe043814d15fa113c8c880031b9a070c98482b90182039c10a83db044a17bc93c808501a2102411f832123be2a24918811f2a490c86973862f0e8e1d1417f8682847f021c8c8814d000637340e180c1265e528462492ed07b617bc93c8085023e089408282ff0c5e53b20a6c003010e37340e1930905720304997802125da0f6c02d82250bde49e42048913029a471c8af863d159a53b4312414d844a000c0438dcd232202c496386bf0299070e0438dcd044a000c05887570cb24b1c0a6c641115504768a68f2722623ea4403904881bb192c13d886b1db502ee28f8562816318343099308804f26742828a608007016c1ed80bb146a02c4001807f004e0dba061d1c715f9009e0138003010e030c08e85ef24520c7c06e8c490209037608e80c30bde261c190805b246a02c400180c1010e02141d98a3501760f6c9f2821304120d9c0a69309265e0b1c15480dd0745053616a82c0823b000c043885a81bb110c58e4091a4f20472013c0b100060214993811e8007037406180b1004e02440b0805b007a022c147800301ee070c079814d041a4adc1b087472a01053606183f3012103f6a6f80fd14120e3c57c40fd871228ba06ec0bb018602c40138091020e058402d803d01160a3c00181c3277e0cb4330806701fa03740a687c310422bfc11f838701760b1a120c66129d908fe196888515bd053611f846f13c20534096812b16b605c4579423f939a0534096812b164a05c457540fd92da262c499823f110a20843e180fd02a108fe1c382c683874efc330896502de198456f846f1585024605880c30176102402d809104c208fc2f7831f130e48d419081c30696022c00a801707664d5416382c1073a0f041e182d32a7e1d8c0f7818d0a4611320e1c42f012319840618091051e290a048c02701620b2420480bb0af6070c0488fc51dbe3e5c01c923d10661ffc12082ee83870b2428981c31e3a00dc11887db0ff60bbc06c8e9e8387144c1f281c30462)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x320ca058d01191e4b540f6875d05160b7c3a581db056a038449d4d01894e21c4220874b25aa1d7432f828b0d0e0b2c0f682df14f5323e3ae874b1a02197c0f681db01c226246474c83a5aa2e340f6875d05160b7c34381db01c22f4468380d512aa0b2c15b8c829a0f2e345e8875d03da1d2c0ed94649a0b19ac3114d01894e11044384cf98b561a82504c645141133de1ce836691a32e344688bb291cb09bc4724b858ae615c45c294b3173931de088944d18ed33c633c8cc899d7013c026811103d215bc2b981db0e5a059c60487f31a8533a6016804b04ce01ba472d44d11c91e46049821f00961e42660c29b24b11e463c88c7094df004c9dd47298ade15cc39489f110a321445374c1b98362b8a500ccc10a8614d45004ce589ae2fbca44943c99c30d641d14cdd822246ba607c5a926412fbe26b91e8951b00cca1b49898ade15d48ec493b879a512a3dbc5cd2a291d4e3de88c48e5315bc2b989f114c11b8e11e893b04ea2df2253cce1094e12a425a800717c9129e39494b7094e33dc25e8d76894f1ca4a5b84a713121b8c3a58c0f1aee047c3ae856f0eb215d46ad8753010a058402793850dc22fbc66247538e5252dc4c486e30ea6303c2eb8045024635dc6ad8579003a047c0f4856f0ae6076c2ba8b9d02da1edc68f8a8d29ae101c02785ab04ea1a841ad8a6c8dc71ca4a5b86e28ea7190c25347298e961d4c29884a70c861ca2253c98919ca33742534ce58ade15c44d38ce50a6614e45164ce58ae215bc4d38a290a7e289a670c9890ade15c429bcacb159214dc4fe4cdd8ade2b2c2b88cdb8a6a2b22669c0372a4512862b9857101d603bc2508d82995301e40124add8cd219ac336928919512b6629c8ad89313334c1d08cdb131214e456e856f15c126264c48add99b6334c2b8853f0a660e8456e4cdb8ae22b2466d8acf0742334a66dc56f0a6a2b2a4c4c56f0ae22b624bac9750a7e2622669c53103b6078c0de404d809601340294ca18cd619b467b94e51941333e27f89b8934b005400d809f0116058ca974027999e009c53085011349333e4d08a6f0a062972665d3d301ee462c688812098b3316409d84ea9983280c29e8ad8994b1bbc7154c9b89fa45a264acf3722f63c6a485d32b121532365a38166977b1bcc24e8bca80c7018c5de418b83161beca0484a3070131fe60a81b898d7032c0124c5989d22fec35b83068fdb1fb460e4c4d808a50ea3f4c7e910b517fe33c85d929e20c1400b8249047517f606d80710f4a22e42c6c5ff0b1a17f2604c02b1811312e2f395528397072c0974c418cf204121b7d3cf06dd110e9e7844287834f3c1e04631a79e18c2369d3cf0da530a69e793c0877b4f3c1de4913a79e244a36ad3cf0da906269e7818895e34f3c5784c1fa79e552a60ad3cf26ed302e9e795628c7f4f3c31f4bf3a79e55325f4d3cf26792f769e79580979f4f3ca744bc5a79e369a5e1d3cf26f119469e7865097734f3c66940bfa79e02fa5dad3cf199d2e669e7934e96eb4f3c9384b71a79e4e4a5b6d3cf234d2d9e9e791d296c34f3c91b41c1a79e07025a7d3cf24392d369e79196968f4f3c8ca4b3ba79e466203ad3cf00e900969e780248b734f3c2dc4b358fe62b8a596cc49014929a63369436913f153c44f49d383f229a2487c4bf13a515761da855c9203243c4804b11803e307a138c2711995079e2b981e694cf16dc53345b58b6e16d24fdc18313f51c7e3be871e912700cc44949218b9633a2440c5cf124108161028880961f0a34ac14073830a01ca582c6af2ab929c63b78a70827f04fc6054afd827e33c257cc13f17312bd609f8d6895e704fc6b14aef827e3292576c13f19812bae09f8c8c95cf04fc6204ab9827e2f72555c13f1ad92a6e09f8d3c952304fc6ac4a8b827e35c2544c13f1a352a0609f8d5c81934f3c16488d501911f2e1c687ca94d31d9c9c546ed87421bb2533c6b929b916d635c85b494c7131c6ef4a57a5ee478251acc492821243e46a82e3121d28c609f8cdc8d5b1ab44854a2f86ae21ba50ec20b26e91ab611182270d5924163a481d7242923564828225044e48e448542e189fe4c12066c0cd0cb20b820e5c1cb11e5107e19283230e8e107a3e0c1f30f82235250dc3590d3d28260fc85432a6527ee17d83848c934f3c3bc864893e34abc50d49ef8bc6170c13485fa93c3075c0ef843b0371276e35885f0904f4b048bc9525104d274e26184ad2211273625f84bd0952443a4d3c53b0a8a15045b34995871a2ae24c5ce9121b6066c787495b9506555a4accacf071e27f2498ca5d13da293c9528a6292370d5c5f146ad8c7a0afa097c6ad025d17761c585dc91d71dec37048df8d6a0ca246bc7670af91dde03380e4872b083c1a58777072a0f2a354c6a90672523a2a9c6e7040a154a097c47d025d23561c692ba910b14dc0fc876727e920d62579108900b12a478b441b8836130c25590ae85f319c417c480383ba05a23f2c35b142107de16382c107220aca0d1c1f702ee068a2c2c6b506490dae187836b05ed125636f8ae286d7200c3f2885a85f303c41b582f9100a49721d4c56b0ad212521a1c3a9074a0d0a2aec5850ab908c601685c9106a08c2437c77d079121ae6d18263297d216e2f2895a904f3cf425c9160904b1d3c395473d8a8607e43b384f318d64df42be43938726) (ReplayFast.packedGroup 6 0x46722acc27b2685129e277955b26bd04ee276926702760482250c4a1094e3cd42648f16894f12c42598f2089434f8c79f4489813e014a243c6b526c112162e4822e80c728dc57183331475001e00380628907001c9c6445b800e312a20cc00713490e9e00383a6881b001c2d341c5800e07121fac0072ae90f460038bf28797001cab74343800e18da188c007180d055e003815684e3001c5b74267800e19ea0f7c0070dd107b600393e483d3001c5b841e3800e4a120b9c0070bd904460038c9081c3001c5b04097800e472a037c0070ec5014e00381ee809f2144530404d874206042ac937e80231d949ff400d938613cc4e040098012003452e84fb14b100362808a64801326744cf84f31341001e0048007001200440068bb729922f92006c009176e003462b8bba801b3144008400980a6004401c84a710e2013c2e093b5105a482c004841729ea10fc037827304d2003400885c1009a025c9038da519a21f3c6294097809a15fc63d87cf185501be00484a710e210fc20b80110072013c9da882d24161704423806f1b4a481c2bf406f809e00242538871087e53d40088039276a20b490585c1001b00343638d8f240e324a006c0110072013c9da882b2356170408885f48013002400883e1088d002600480110072013c9da88330f620f840068097012a4a52006c0110072013c9da88330f6200340378c3c801b002400883e1056e025c0068c8880df2d440274053802200e402993b5009d014e41591ab0022013c08885c10bf100266af81731a3a013c02980110b82013407081e318860024037814900060a4466141e3997600420edc38f0d4d038600883e101c212aca5b8d5a82e700441f8810b87c2102a008c4a710e205cc2208173009a102425388710876076c0088d231b1e2f940f18d44802300440f484ad03b6042c026874b0eb2013c36d86c707e907a600881db02e6129c438843b009a1024085875d0e9615cc2ba8d391aaa135c228865d164900460ed8173094e21c421d804d0812042c0f48d391b4a2fdc6aa8d8307a6114404a94b529ca355c5428c21196a128442480310442013c0088051062107a60ed810b009a1d2c3ac81e9296a013c39686db0d8e131c1fa41e983b605cc2538871087601340338d7f1a82313c5f081e388a2181c6ab91bb1176518402741db82e6129c438843b021635cc6b78d3f1abe171430381e303b6356a0f1c10b02e635cc02684091a3a135c256804f021635cc3a585730eb21b1c36d8b3c83b701342048d1d07a652d4a728c0d15ba329c6af8221009e04442ce933e82e733ec08580e11a26328402785bf0d8e1a4446691ab19b9042e0858bd1000e041c0858cfb009a07a42b7857303b6013c4238173166a05a404487cf0e5209a461a41738216013c0888847009a1d2c3ac86c10dc2334c3e78c348217129c43894b7009a15d420484410876013c42394d70222087408580070062078c0b98d231b1e35146af80510c0e16f404a8451090a2c6a0f1c04d00ce313c6a08d5b1afe136c22887ad107105ce02684a710e252dc20484410876535c0858007020e019c0f4856f0ae6076c257817317fe34d45c58c3924621f3c0b44173809a129c43894b70812110421d94d70216001c257857309ae2b1a085c5730aea2f945ec8bdf17c22a645ea406f9496356ca5b94e51ae6463c653404d80de042c67d804d188e129c4388be502e610ec6a24173894e21c45c584411b1d042e5d0804d188e0f8420683f116f6099ca89406f80de042c5d98173009a2df4360804f108e078c08889ef290e22e401d87e104e22e32085c04d16fa07a42b7857303b6042c5bc8167098e00dc3f981ed0cda19ac5c241ed809a50dc5be410b809a2df42e68685296a2e7433584ad02161a4446987e103da09c60268b7d094e21c42208b7725d62eba0f6c04d16fa2e3401d88d0821752d45ce84ad0215078e026804f0dc6211a037c06f02e72b8c0b9810a832b05dc22d41738ade15cc0b2c4ff09ea2b4a085c56f0ae6038e56584f9158d038648a80e11a26308425594b51b05038648a84c3095a2ea4601406f8d8201340f4874b03b61d6402786db0222120ca5b86e301c2311448f8107028e059c03740e1805a521a05cc02d1781013602680e10e961d6402786dd18350136026804e80df12bc4d7404d81c2002462b81e3094e21c4a5b875d03da1d2c0ed8271009a331465c84411792330c071865d091101360ed81e901c2315c0b2800904e252dc0f68145009a2f8407194391ab50136241827500120514026802b00de1e843dc84a710e215bc2b880ef032a042c05c818f0b7a158c3908d8e817303bc1eb8145090609d4026802b043a044425388710e9615bc0ed857100de1e6c3d087a5233e1e143dc8811117231a465680b902160d0c2fd83130666063c0b986cf0ac6477439283cb138509c6070800918ae078c253887103da076c5c6844129ae038c4c48b9a83c7120ca5b83d10b8209d467581ed03d2076c0f18cc71aee09c4a6543d180722e1c5ce8ba118ea199c0ca40e1927652dc96a826100120a2c34380e1009e170401c83d1043a04440f6875d05be15cc2b88c77173a12e455e8ac9158e29e424382cb170653d45ca841925620fa263bc5c10222335a49dd2d504c20024070804f0b82044466b82611766133c2e08c7681c3)) (q (ReplayFast.packedGroup 6 0x11324cdcc351466022c60f87571ad524c625891608f9728cc61a8c1f12b503f6798893114e203f44f989eb133503f607e87ca933715049b98d4913351f2e4988f3114e22a4c6a487ca988f431ca388f849263255c498497d86ca51c476e897d1dc11c3e3b8870e8617089c081830b188b0aac0124c0da22251c47dc4a2b9b42486a50aca15127e11bc515415382a6253a589c65108d52bde5ba82de9527255c3e589c505c6151454949f7867e29ca4e2c9f305c627da3e5c9c514162c4c57b81f3021215143e5476d8eda3032621c409188610bc0138bd8988710245ec8c3da94250a48c080c113ba2cd25ecd0b3212617845ec42dda8560164a1480c105b9095612a85b8987326945ea4c35802e4a42616d0ef1e2213348744c2b8b72195c2f84c299b9a17bc52b48ff881223fa400c801234a51da610c5e107c5306e800826f2225304e1b1842f004d30460ea81b6981b0cfc64d436f92160dba603c6ad15e10f4610383d082231d1c08849c1898e27025ded42518510ef62d083bc976b242c5da4b6792162d9a452c04311492e565de8b94980707e492446f38ed6333a039c6f300e53006041807b121600920b9c23d02e50f6e1ed955a8eff00bc3bf4bff82fe3042361c53b0d8502ee05d8bfa85130a24ac34bc3840e553a592c22917850266828912b2042451c04c913a92df0d044b74a4fa3f20954a224a33802a49ba180c183060126ee25e8a3286cb293c4dd8364949f444488b84cd1e31106604d84189467130c592492f925e293c4a382e714652e6e33c8b9a97ef2b84559838f14052fce193948b16992d465a8822506452fa67c1827b21b92f967c28e9308fe43aa596c025017e2cb2452c8a50fa5232e25a88cb221d0dde1608377058d2f867ba934321052f7e13d90a697b342cc743847f1ef12f56a458be897a30ad4a6943018d5a0c041c14bc981fe014a5e0cd6726da485a5dec26b003d2e565ca801e8fdf00840c387ee977702f41594bb78006102a151c04b0bc60a8a5d9cfdd04de41fa5a1cab316862a9a5d7c2cb0fd90c061568301070126564ca8aa0975751f414b4b3b967613b204fc09f056522ae01188aa8d77494435d92b9094127ae2ae89ea975335341604ba1853a46425ced0872a263de227dc4fb00dd1b4e3bc86d293a70e344e94b9b8cee0412088c2250e9e2694088470f8c7e2c24387806e972b098c6164b8d9c4609e47dc4b878e0a38825c2c773270a18e458bc7510e5d2b1633c832a82e7007c0b949a184ae0bec01244058d5a06f40df803d1829100e20184051341280658b90e914022b124f6d3fd13d92e0e0ee80a516992df636383e296f7128c41342678706060c133837e93eb10fc5de955493bf150429f89f487eb0fd4abc85b887c717044ef83e296f32b8c1a0833d13552dde1d78052945314cc51447b984ea1ee2305c59f25b1144e289923c89b7114423a8d031c4d0266305809908a2530426d4b71968e009404b816896df11446ab8d0308e9018e0318ae3067a35ea5b0d57904bd2d464d28326967b153c92a490395c6141456548ff97f62cd247ecc131156318a47cc8fd120623fc4e988f8964b26ec79f4b1b85aa0a4a30ec74f0c392c2631f86da8c3b18744d24b038efa3062580c42b23812b761ab86dc8d933b043648ec4890f1df42434ad38042033a027c9f1009d06e610481b895930ecc16d91c300ba2a12563c05d04b92af61ae944295331dc41a14a8582e6097253ccf751ee211447b94a77a3ea31624bec4cb099e3f0a465c4cb09411aee25084cf24a113ee46586bb0b71003600689af160213ec581400d801a140427b8b0892eb25d4299853512f929960ff892a94c34cc41c286f90b711bee99883850df6127a52cc0d500e10dce9f883729497147c92a41ed83da4a0a4e1ce870d8e3a2a24ec49d0ac5270626784cd222126ee26284c70982446a4d2c6bd0d7216e24d0c6d5133f0624296499d87961a824c4c435222924ee36b86d900dd1c7608280c88e2b1c5438e806e8a230a1c288491f8136033a466c8cd123e43dc36590ea923f1b2436890ee922b081c0db46dd8c7e1b72468d3531d052336840907f0d8e41ea438ce9101b203547034301860216e2428c63f01c114462e08510908f170466f482b8426039a3dcc04b0bc62eaa3dad4690dbe174431f451b982a014a26fc0f70049137644c889510e621fc26e84df0e72071c28d47ad80aa4d023d0c5d719d91e6e4b08929021224e23b2c7651cb216f472b47658b861724764476386662b8a28ac51528391d760c4852a83d707640f580e68eb311243a5c0a305811cb6156861c8e531b54293449189221ed2116d46f04591c8696d89bb18011ba6384870722b11b8e17282e914ed1a462e68c7c8b1f425c7c08e8f08a2163a300c0d92a6e563423c458f82aa163c37144938b2e1804249850f0871055606c803302aa1a42371c0d9012a327c34844eb967613aa348c0331acd055e050809d02ad099e13383068c33186421c4687a14a41e438490a88cf73ebc7d587091f0510b6216861c8ccf1b54296463781ce312408280be8bfb061c2fdc183004917b646691ab0b19169e64094608b3b00a482c4139827204122bfc6c12aee13fc29f916a8aeb0ec409a80528ae74cac57240118a8a0042030c06100ba014a2b8c28902961b442fe456f8b7e) (q (ReplayFast.packedGroup 6 0x10f49ec81b8817b2edc92c807309b602f4986843d16522b4205ec4db176e496403984f125da20ac21e80bd037113c626d94a109e22edc204925900ee4cacaad879917b113c65db925909b601dc62188ff13ed136e5db80410812496403b80732656022c02c8bd9085e253c06c843b1d1232dc52f84c11c6507de99580fd03ee01641f694430dbe49ac54287710d4616ac33c8afb2515015e5db925900ee01040458059085e015c07e88df28611266391821883ef07dc07e43c59a4e147c01083c484274c1c2ec86de83ef237c19841b98582186c0fb40bfa7b2256a03fc0bf0d4501de039807700fe1df40dc821300064bb41e682170816496418ec43d0581085e1c89494817f196c1e5407f80ee0eb40398363000606e462494a100fe084c4158b69017a02fc10b9407248e1e0c240889f0c3210e45df806f0b6216cc18e94b10c6d085e00182170643496420542179056000c039932b081623fc21d8217023e0e7451a421793c2070c11f8f3904f63b6a104c39d143906e60dc80771526000c9ec8a3300e6102c020808b00aa11ac30a843d03ed06e603b807309b6501c9238783042e2cf40dc843f058106e661a8a33075a00fc2418bf90722148205fc82b017a4bb4a5086bf09e206e405f8225149506e624c81030872303c6b2407780ee365a073c2ff065501de995890100060d741d8836700e6039c3e786d908162fec02085d7087a06e462494a100ee54d43cc843b1af20c6c3ac8321023e082493c924501820f2c37686a2864301040128321020a109caa1432180820ec4012857d020a19dc292865283734cac61a899a81cf000c1b3835d0d6a0cb4039932b176e496402089f326ca2c7461e8bfb0f9621e421e8c490f3210ec0738c4d0a56495416040e798924cac0dc832101ce050235ed32b031915f630c8bbf068514b652289d313d1139e88295131f610f9606c83e489b74cac8ec44d188ce241423242ddaaee2b9212ac46523b1094e14282771f59039e060825301ce08244da8ae523d6281210ac15103fe4b8a0a0cab505c629ea09cc9ef0b8646a207ecb79132e28ec04cc33f15c501ce3d681eb18925284039821513ba500c98e953502de078c05e80c10e8e1dd407e800309de4cac1b3840b24b2010416383a3013210bc19488e7206e2f6207ec7ad00e6000c568844108150266112942913420c9a039c7ad01322ccc35e87ad176e01cc99584092942556c04c81412aca1df410983cd07220e741968067089214c411f87c0813301cc35e8bb724b202641638ac508921c9436f936515320d7204cc0730f5a528435e8bb70812556c92c932b05820b1c22480b114a24cac55e8f3114e214c4273857d113221b41f093210b52255c04c823f09a20e8c2b1847b16b902c69958798813349e41cb8bba80e71eb435e8bb708120104995807325da0504a148b330efa084c1e683870c3e5284aad925907220e74319811f013223dc6bc88f881331df42e994a1189202fc58487a1188230da039c64326561eb435e8bb70812174c48094a12ab64964624807301623cc404c8441282227143cc8d791346255c08f8b48813352842e9890101623cc492c82b901fa35e4220809912ae14fc53a40fda9421c52058c0c1016225a457b863f14d901ce99587ad0d7a2edc204861f2942556c02092591892019c02c84410f3209540398f312642255c2d58c3713e61b7c296832d0636127c09c9411070203f209cca71120253bc62480d1070e0ae45968139020e0b7426d89a302a207fc3e1882111320efc9828a5489b709ec625914885bb3e7c7d18fa909b63d8a039c6bd176e1024020932b0ba61eb412a94a12ab61e64220890124b24c9c16e82bd2a7e01ca12ad28b06ba16ac61b86de80e701645dc82bd054a4c9ca77825500e6094c2ae8a0085bb030402c82b90746470c16e8b2d0ea227ea562c71313e5194e112805907da05cc54293210ca616e2542c34315092af69938a73854a0e8a536d365158a2af23e0cae5140a26d45548d9b0f811c56aad87988d7b4cac5db92590d7a1c54528cd79148527de995800313ed1c5635e8bb724b2304a35ec7ad00062edc528925926560fb44fb92ed10564c84a469429017a16a42d586bd0d4207dc92c94ef03d6110438a8c5714be29cc536857f14e9315e6cc8c4b1f3e517c7d14c4b84f644b4a2f913c8e2b1c5492149f7a4b20d9c4fb8bd897bf2fec8c04a8f97be3dd2528c8ff14a1292e1148d648f5b4cac62987ac9337312c4cd47ad976e010404587ad00b20124549800312164cac65b8c5918ae292c00493c507ca2a3c06c893298b335e40a9914920223c9c7d48ead187600c42e1869b059226b262bc041011601645498c1298a705bc0c649ad948625941728a7a925326b48eb8928951f2a3c9184c4f88ce11949ec81d703ca35321bbc37706112a4e01f92591525304e47f8c1298970ddca784c3da6ca1dec36f89f306860d7219bc33713510fd698783f489cb139413d82631fe918c658286308c1f183c9ec425585520952594cb3d05812c86384819f2abd29460208059187a022a4fbcb21134627dc5284b2196522c82271c6bd0d7e138c4d24c1f88520ee2549d29f01152a3e27b8a8e92af255c52f4a4b8d66556ca0f94a1146527ce3a787450db527164e28a0a9337266c4ad40bf817e20aa4f5c4471496) (ReplayFast.packedGroup 6 0x242c3198615277e0b6c5de82a5057203e45248acd23b202f432d8a010c6d0b7624083de818b190c34f80c482e32ef44558a50818b105402b80c502de0a443218acd11fe0b744d440c5a896105402b828f05b60ae448583bd01062ef49df829104c205c40b780c50e8e19044558b3523b202f20b8c41500ae0a3c16f81e501062ef4485836102e229442f5940513f22dec56649e98a8a451a043d46d045d0216043808500ad148e29189e895af2d9c9988a7281cf039ca254a5785b629cc52b875711552b4e16d944a93a70a94a25496785b6256a4b1c57917ed25764b189671272274c4ae4ad18a8a2e3255ec0e310d52ace9df91d8954f52546274a9f93521a24a8f4a9389f22b5253ec02713bd270e4e18ae294eb505c07149df935a4d541a049a193be27a22a2c545134129ce06482d894db0b545dc497782a64b1c49245398a7225da481c903135d263e1258024930b09bc1438de48a73263c29c898494c30d245d54a5d9d5e035470d4a55a44e0c44569812294a348ac16f477b823e189230ac77b1611027e0de927b013d103e30a840e901b0adc406477f80161dfa525c975129928fe14b835128f902ee1ae80bb001128f614b834f28f928de23384650196549a51ac925148528a66148a28945b010c9b18a088f971f2c8ec4a2996ce16ac52b47cba5ee512a250c7cb0aba0dfc250432b86ba30a41954a1d884e493a50cc25f06a2096a38ec2d903be079438e480d86ce0d8411b828b01cf20340734a0985b62d9c16c87570ea2032407b9310940f55dc2b94a038192470a3adc13b0eb6243a4fcc9e702422d3407b832a81cf2d9c16c81e501ce03224cacf891f0a1b1c7c5446d9b9a095c2f4805d08d915762ae899513f1031e0638c6a94031d542798aaf154a0e2c56b49fb82b2014a0d8c1b10356014a4f3c01513cd25ae4b590028d37178c34d467fa78e01f433f93de8ddf430c9a18f828c971bbc32549f783323b1a498c8810b9a170c88f467d926219f24f7d1e51795273666d8ace93432b2c4fe85430c862b3a498c9cd126213244d04931939a24c488b49ed8a6628624f4c9ed14b9271610389c493c3241c8ef835e921f04dc27684fb8e8e13ea3f4d1df16691d563f48ab286ff52448f7837e8cfb1d54487911b0956458a2a2c5450a8214fc3218a068a8b280c2a2864315c10dfe1bf837d0cfa484a3a7ca2d0a72289a27dc74f0eae13ea4eec07d060e04c40b349bb937647ba4e2c1bf24f61f4a4e1cadf140a24345728aa9121228224ddd491245926ce8de885a935700d472749a99f7e51c488b49a38e9e1d5c3ad84fa81ff03fc18349a18966441a4cdcf871da6066c72446db940a2b941c68aa88bcf102c1d386db0ba20f6c2f38bd30771265e8c8840a871328e44f483891475252e36a852e929328f4571441b8096178c20d46c392a2254c49b8949128e1b0c4a5498d8d961b4476546658e9a19924c1c0d523a925fe6f880d51cf5026e003805301360092438c87101b2036c6d6448981361222482c44d120a111a34ace5b28e23a8a19dc33b0d2906563b381949287253449b895313a6250a048c945129a02444a9497baa22257a4b7d3bf24a925663048bc6926b07945c1492ba112544c7bd441ba50217e219ec41b2ad50cee19e833b12dd0cf6495833d126924068c6890112fe13d44c649578c9e2ef2197c32f28612416213856282cb11bc0b284ff09e62c9a480c4ff09e6260a0b2c97b08de13e458a40e395c6059407148ff95c613fc28189b291f311bc56548f7a13a1b1c84f48e7808a2f12465c0450621227e2798a3e90f304dc5fd957904b921b60eb92ee81c7038c57146458c8a300a41aca9f14f91a3e3478efb098e4232415c9a506511f8e3f1856e8d2b249c4a8833f12890c964d283248d1f130c2628f0a8187030c20945918d2a1644347482193863a3a197c82113560cbc4d4482186760cd454a48058ca211922fdce4503323b3a158c37f07020ac42fd4801934e14fc51447e9954e0e2c57047cb92b22ab23e0d17b0f82130440247c1a2f620d464a44b19e323cbc2588f3680e7502403947ad93760d923c1c4b5220d1dd688c8c511f811c3e26b87e88ddb3ed4a3890c91e1a12d486246bfa68e189a35ec4c1097e3cb235dc59f2515196ea388fa7096e3ec217cd141209644cc17c90688ca7412c40091328c63362432e45e78c62179c3874637a196130c25690c48c3b1964a7c451982ee14621eec3ff07b918660ee8c108c2b471c96341b3a38e0ee20d6c1b3035a014a2d9c7490b0514b60c4852e8a3f1b7c35981cf179a1e820c1c18314c1030e0618dcc87630ec428f93cc8a4b1d5c30e433795c60cdc5718a370672265a290d32b1359147e07d8bc889431aec25084cd119513c63bd87750d3d0bae3fd82ea868328e42968a40866f0d0419b44dba416204a13bc2c114e60b1a0fbd2550585070e04b8120837353dc33c80ff81fe03ec5bb830480e72f2c1d14057a656015c5db925903725284039843b15a2290c20493c517be1e646cc41b983722edc020925900ae01cc995808b058e01649e2843b196e1af40b7839d038506e65db843d00e502f67398fa880ef09dca894057976e496403b8073017a015c0dc92ed1632085c18e41b980ee2edc02b81eb294207da02bcbb70812496403b8073265628cc02b83cf23b2)))) (q (q (ReplayFast.packedGroup 6 0x190c25082b706760dfc0b7805728a61ae41e8c61f15a2277a1bfc33b0c8602a402b82dd023e294219dc37f07de128415b80a900ae514c321931d07a20b7422e802717220cec4a389530be62542250c0a9057a49641bfc0a906df015c20a40e7939a2b2a054c4a1087a0fbc1b780a9153e098415b80e702de0dfc148828b0d72047c5c8879b1dd636fc77a82a31e710dfe15b85d512160f1c0e981d503ae029431b86331056299c12883c081cf0dbc073837e894312840b7836f01522a7c02d83c7079207543a38ab10c6f468435c85452161128654f80a906de190c15b811f09421dec566436fa63a02a454f836f037e010c1e8c3ad0416070a1b7c0a9153e06fc15b86330c86010c8c491870baa242c0738637087a048400e80f716a20f441b78bb48c6f02a454f81bf008650ec33e8acc815302a432182bd0c6e05bc07389388c6f02a408f8a9f0a8a1ae431b90e88153242c05483ef153e06fc090801d152a082c98d843d01ce512c35c8a09238e476485140a981522a7c08f897d159902a602d8a9f263649dc35c86430151070e8c381c3037d196632c8171880205c254fc441087e016c557816f154a2a7c5714ab1aa061052557c44100b62abc98e837f95c629341bf4aaf8882016c21f8ae32896471c54fd1d913f102a60738261155e55b4a858a9f015124e649c8ae2955f1c845ce440188020312552c3c9078e1d24a0c4aa19b5e0a04758422d806608b2132c26502a52a5660a81bc94db3be483e819b1cf5294607e897a949b2824a25497b906a1e6c4bd8ef8947b036c06c8db29033206405747d3a4ee047a1b7d1870cfe0dbc8e180250eae1d44988440d926a0c9a03ec7d300fa04d42064903849247f235cc8ff120504f62d586b9027928de7c09513211928b60408ca8941303f4ab689b693471d1c4d149ff95c627e6a8d898faa3a1b2c3689156931709fc7c344b79c0a37cc25b8dfa92eb0a9c4c7493983c6233247bc8f72135203694d816b01022f123e5c04306210dfe4da944b023e2b3428190b71e061f2c25d82a506fe42b23e5d4ed20f51cce55a833f1369196e1ff865508c918de75f8f37033228121b7c17d01490b760aa836f05ba196c15d82b90c86016c21e84410f96512c16486370ae61af6566853f15bd196e0aa865b06df0dbcaac465b85ba0dbc0df805b0c86174c1f7865b13620adca2592f716ce29cc99885b38aba16ca32dc64300b60af416e836f037e078c21e944b238e16ce2a291d921b50dbe220805a823b047435e836e88db436486e86c721c105560aa818c86df454c363914e86cf4644399846c82ab0d9c0aa836f0576022414b436f80b605541b382dd088255f41b78ab328950dbe0df86430a8a2b34503915282ab0a3c1b382dd1216016c0aa82b9087a18cc1f7834f08260a2c14785d3147a17bc963932524c20dbc35b80a511f90d3e145828f069e471c51e85b282ab0a2c15e828f06ce098416e805b087a110432181bf2afa078c438880d0a8a055217fc2c91452196c45582fe86cf039c1b34931a38e373451b48818ca24702406c98b127105567c38e9521ea43542e681548b671194233805d29a10bfe2d98bb881cf016c2e980e7101a512a073c88100b6174c17f82b907de039c1b042ff80b622041f786330ba60af49eb890b052e0d84a2589a5054e079c5a6950105fe30aa440c361100f0924a25465b972214e432d47c5895e131c87346ef8dde00c401b8e4e8ddf3b5c0198e388cb745ac7dc8f3720a2201c89d4637a2663eac8259153100e3ca2312caa513fe2aba0e5caa115622a540e58aae8c1b3cdc8b584bb22b517ae04f82bc81232e4404842dd85ba06322bfc2d304ad0f46a8f950b0afe02a216ec2dd05720aec319805b087a242c2e9860d02c20a5c0ac8045082628f403283d1233617aa306c05b008a048400e82dd0ba6313415c8633087a242ca2585eba38e2824147824d082616e42f3840685bb18cc02d843d008a11042e985eb057a0b7462680f902c2512c14b824b14d917ae02d85d3056e28b4a25457f8afe2b7a16ec90b057a0b740b08297008a104c2f582d314790b763068297023e461ca258bb505ba0b7a30ac24b17711836022890b023e461c2f5453992ea14e22f5c28f082617bc2dc85e7258e471c8e08a3f23ed179e35b813a89172ee412f41e393a615720d7c1af0352078a240c93111023e6c2df8f9687bf43249a18f8685bb1d443ab82dc80b7016c20542dd82c200f4245943b01ee1a0a08ac9a513f10316063846a80b710540428415022a03143068757082a015c147864100b648bc45581e680b7031420a805b0c3a0b74321869f082a015c1ab944a831306244a542dd818a105402d861d082a015c9b291f683cf020c60081d9854e29ca062c415010a03120b8c025018e2c02062c415018a04560448002818b031448582dd0db21b5c0b881152ab207540eb81d9087e47042f341718c86031416e8171082a015c36c835106ae0fc4033832d186e079ca8487c515be2934a864171882a015c31986d70ba2020c1478bd302e10b7620a8057018a0d5c147829104c2242c32186410c66185416e944b277e0b6c16f82a50572509c2ae862523b21bba16ec0c5121627cc20a805701060d5c147829104c2016c32183df2a3e015c148811f2876279c2458c150cfa03dc16e43df8c82) (ReplayFast.packedGroup 6 0xaec22e863d14f9009e00680a9004e0ae448580c3073a18f402d82dd0ba61e8409e816113c2262c209413d840e11041f78bc300f231fa054c63b0151030e013800d0572242c31e805b01860fbc50d87610746499499881d3030e048c012811d80f23232061c63d00b6174c21e8027001a0ae415d838712160b741d683590696083c1e1863308820fbcabe8bc50186058409192df01ea03e4492875b0a52013c5c886c28187242c0b3840907ea030c8ec8931148635e41f2890081872b8c4d68acd05920472013c63d012e0034054843d00ae0ae44858027073a33dc16e835d0dae1e848ef83ef08261d8449a86790655009e31e8097001a02a421e85d300ae0aec4858441023e009c34f87a10db22f4c39480c30b062494079c33b0a460552013c00d012e18f431985d312160b741e18b09012e003431e80a908820b74a03811f07de18cc21e85d300ae0ae415d890b06c6269420980f3124a009c5c8833a81e7015c4858c291b9a019420186b905fd02a61cf872305b9025e31e805a801b190c0064091888618fc0e2400d8152024409e800d0112025c34f945b10da0a7415b91c2812f02240b5869f053649ac92d829d056e0e0ca7992c528fa104a006c13d012218f405485d10d0a242c19b83b32ada0d04437800d07c210f43d080f303f60a7414a926b2886471c03d8083081214b42458441039e0c04aac82bd05a606cc083809703e20854073879921d1085607387550a8a13ba0d9c1bf0b6503ce054800d0f4218f421e83410122242c19b85d1056e4bdc2208cfd186e2f4c0e086790e5223ac17c400d827a0d04048886f12160cdcab682610c7a02a42e880f303f60a7414a806700f6020c31983c10c7e19dc33a867911d60ac415e82a712ea2cec0d9875d0496041c0068799188d003616d8215076e003210ac0e704290b6e073892a8497092c30c8800849715741ef40f3827a0d04048890b066e02a42e882b7046e4bdc3198c370496047c09080f30baa0f6c1b7944305b508563aa8acd14e226d410a83b703950dbe146840e849702a4048813d066e0d0415b8237186e19e45e9821925ee55b438e828d0496510c1dd8a4909150d0634f80a8866f02a434f809110de0cbe31e944a85271ad4206413d8c7a02444fa813c836710fc0d9413d852604f4048863d01521744485805719fa086434f8c3717a60704437867906de10f422083ef0e52471c15e82a717e60cbc41a8337023e0484106801d0a7209746d8815321490cde0df897a8527024431e80a90d3e21bc4ad413d856e02a461b8679012250bc2e8923324b205ac09e869f0822510c75e82da827b02a42e8823b002650bc048863d0c3e242c5e9825b078219e409e895b10de1114925833722fa29f20fdc24d0529078e2558ed881bf07ec06f4115852a17bc20540bb81060a4a048c63d01521744342890b00b60f8421e87a119fa1a7c61b8bd3038211041f786750e525564048835b06ae02ec15e811527ae13a40f181070242279c08f83012972070c62781f10f320d022a2ca0115990d061a0875501ce13be538914709a625c20f1c1bf0f320af40f18340822b1b6411e828f1622104c16a8a3e817702a431e805b0d3e02441ab85d117a60fbc67e82b70f9e0a2c2098a572895024631e805b0152242c220869f2ab210f42e88bd30f421ca461b86790db20fbc67e81c124b20af42778545017604ec08a835d02c2057c209892501222a545ff80cb12ee25f44388a4b21b502ee054863d00b6110434f86d9186e19e421e9259057a13bc2a295590cea06fc4ad88ed277e157447e84e502a5024619689250a46024405d8a5f02aa278444f894c8a8b1a7c46c8057146913be11e89310c2e2c42202c5c10e9d0f46706826d1fe902a6321863d01510d065f290eb0bc63fca181c6e306050b8e4a0895f05c625520aaca3d14b902a64e380a913da1104abe843d13aa0554965820f0e8e1d241a0840900f2056c20284ef08ca476407189e88683271c05489d502aa4b2c3a48745041e0d2c2a289ed24b21104abe83ef0c8218cc30f92df0bd60d0453a83d08683242c09180f501f203dc1c0875b157a013c1a045eba30e0b7c2f549f5a81e06324f6c05b13ab271c054940f031a15164e386410c6602a44858d0b01120b744ea8237056e27b421e84412afa05ac436925b0a8a0294913812309be03e41be875b0a52157443889010a7243a24f6c9c70152277e044841493ab271c0548d0b05ba4fea4e3c63d138d273613d82871b71271e4e386df00b60b742e9877d24b20af4309890b1611271e36f83570c7a0b724c5ca2912b51dd6169891e85f3039c8ec82f8822b344408a44bba1de438c25d8f108ddb10fc4a585628a8b081c08c9189152a01e40b643df8a8a1bb43ba83df131641f24beca39148a0e2c51d493981de12d44ea48fd8a8a436a472c5c326d1213e08f922726665342073c0e713da2b64570482b812602548224801982a0412151c26d05451b4e137884e8307008c0c1451189461442065c0cb271115fe02e857e8b5f16bc36943bd92160ef23cdc08501c9137e11484de8f23168c47e477b8efa2b723a7c5e311c91bee01487908c6f54f45d945f3949e47f22eac02113e90dce19683728a23040437d44a1805e144217cc2f921b50dfe4e388010e9d0cee4a38937129a2d2449340a98152)) (q (ReplayFast.packedGroup 6 0x39e405580d920dd02ae83a81c320b60a1419b8def20ea41740e1905b196632c40558355051a0cec7ed87f70ffa1ffc1db85e3233e1ebc45c88c5048a091c12582cd059e0c4c18a9033056e41dc2de9461015a17dc3028193032d0d5619b8def20ba070c82d8057010a0edca07894481574174005800101561ea43fc833a832f065c3679272866f00a419b82b720ee0d5482e81c320b60edc14180d500522c8417890730ffa1ebc6b3843b20c90cde014905d20660354a4e87a90ff20cdc830925904c20cee0e1905b076e0bc219bd03300520354a4e87b1106630c483a42dd8f3600320e1c337063237bc73c80d520ea0a1c19d92591362070c7ed82b70bc6012c819824b0c7a0ed416e433b812e0cde19b8def20ee41d419d906124b226c41308fdb0bc6012c64e88b70f4632ac73c433ba0ee41d419b8def005f00bc19d4355a0ea0cec83043418b8e22c219dc5bd0942164c458433785220c8600183208633021400641f78b7a30ba0e1c29101c9061e4c28d0c82f700e401a8e4282e3190c026831880fb4e0c35081c10cee2cea026c643019e0e84163856108920e8402288dd0d5a01f4026811702e207da03ed5410ac2112402283a1230e01f48c4818726de175c46e8c4d0242070c62a84ed02f6082c19b8409058611ac92a433793ce5294974856108920e8446e938523124dbc356855f031e104c543844f08520f743758b05166a0cec1938721216a0cdc743433b85164efca6c4337866e0cec7118e09174a2c8219dc0d719461ea442b8474866f451c756914b21b22e44590407d8cf201f4a70432f83f6198a195c46523821024992431f8e8e2092181c00d058d033e1d080ce860300cca3d8c8485ff114c36886cb1f8d0be6941867c85d7168c2cf8a7e83c70bac26281e285d73e442578ed485630f5c682402380460ac2171cb99166905de0bb92fa85b7208c1df42bd8286015a158c3fd0e821844235402387fa1d243ab91d0803300640118120810f173404342158bca085214ac749162d0a4e147802684c700b4a0640cf8ac206fa02ac055019d0846108900b225904f60ef813c832b34a40ca425387a20a1c1378dd68497533416582eb0fcd08662c688b70f462174038850108f1085616580510e6d08462f085e5204508160d489fa83f71d243a8872a83e326fc36f418ba4aa062ca4a41c58b3e33e20d9cb310366447c2e2911c836716f42df9120832b38a4136902a830f1d349cc418395262b8a0b6c763153905562df815482cf170c2df85bd1f910556363868a829b05347e082632051053613d826f1eb102a610280a8827b079408280c682370c0c17141158ece160207ecbfb14ed030e12493be817b2bfc4b640a984062992050cabb11f2258202dc1a90235009e0b08056801b190c006401d80260074200400d804e098400682b905760e1c48580a900b6028414e93d500f6020c36f926b288611040879559087a267c23280c30592470c0f2955b2a8602f2061c00d0576009c02d80a1015210f448586df053a020c03d82950572030a050c05b004e02a4130800d05720aec1c383570c7a10f416e86d90f421d8433a80a10882149c16492f70b0602f68ec80e71f563abc8a08ae5228e194c56f8acd105608b425781948143009c0548357065d016e01380a9001a0ae415d890b0c7a18cc320805b0c7e0a7404180a103f64bdca21840b077222ac50140a1804e003415d80a90c7a016c14e808300f60a5415c890b017a045436f840b0b5619dca3e91df0b6a34540509314817b003401382bb015218f402d829d010601ec48586410c660a5415c80bd01871d845e986790526097a05ec90b0ef6512a054c69f001a0aec01380a927f6003415d8027015202f49ea863d087a098409e80fd0186293207ec0fd0b1e427a061c3cf018504f605489fe822b04541e040bd8152009c00682bb27f602a431e802704c2003415d861f017a04f4526839d07220f3c0a689a90d2a0364496414d95c61b2c4ae80d9063e053209ec0a90c7a009c130800d057603f451b40bd8152009c130800d057602f409e944109cd04f651b8be10986420a07eca07159902a634f863d05ba05bc006839d004e0d541c886b91385009e321800d0152015c31e8027057203f452d86df28862f4c3b08679258a4a2c4b340fd801a02a402b8081004e0ae4485813d079e55f496482110e9a18cc320931d087e11041d1880d081603f456b8a55024615941ff8182827b04f4054863d004e003415c8155081210f40b3815325ee13444ad41678d3e27fa0aacbb7015104f600680a900ae009c15c82bb12162e54217813d2afa4b243a3874902aa167c2d4844101f9055602b808100f24c8412e8d7514064ccc07b929a827b003415d802701e610bc5ca80a90c7a0ae448586330c8203f421e893123b103f602b840b132e373461485f3121d03ce1298a8e818713448ec40a9818602a4013800d0572242c107816b02da105421e88e6815302a4006839d018718f40c640a98c86009c00682bb08ba242c05480c3074618cc320863f11d61b7c20a87a10882502408f80f2818702a4013800d0576117430f890b07220f3c3be92151832074c31986410dba2f4c10c80090dda250c0aa89a1148102a6013800d0576117405480fd106a24dc4a9892712a225149ad894681530034013861f079e) (q (ReplayFast.packedGroup 6 0x321c2c982308a970bc49b395368a8b3c3c16e86610f36512471a453ba366467c3694539899200ba29ac2a515ad0aae15682ab187109c62f182708a6702549dc43038f360c0a294c79b2895149e50582e9127d0cbe31c832e8a4b12a4672452392de5252289ca59299e1672287c79b2656176c162850f09d22592287cdb72892387a27dc6f50de234b2277c9a3167504ce099838089bb012c60486c709b913b6a16801729e101b602586c700da137693f84dc83270ad4750911d208613b470982910f9e448401380571e3e000c0a1803121f244543638193200a09bc16587e323e1064e162859f0f9e448414881932516417c18691ac89db44742769005050e0a2c31044ed9d42447413a804b0052410c06a8973199913a606a80db1d65029e06a80a689cf19844a744dd84ea15ba268c4f92a65133606a8bc0896312c40ce819b1d2d12c64fb90f087830f0453184cd096a4582251c74312ae24ba250c36513821eb4265916a89271c142e28692891730b426384c121e90eb62de83ac88eb21dc284408b810a022a238c05702c618aa035c0d700521e943d8806b0016166a22bc29100ad114e06c8990800317846989487115e00046a843a78b722d3c1d3872e88a312b4a8740b38fba22b43ef80370cd619cc059440d8b6210320bbc53b02ed07fe29f81fe88870d4402b40a98aee02a2212c05d0ee90ebe530829c82cb28fc14e409b844e026a068c0d102c9099e1d78266881f175c4ce440d8b6e1e42200c7c109610fde37285350a2d0fd64d98b4a8413155c10441ff83fe140446b43e58d5a081c54a4307808a466a128d1850b72094418343df840e31fa1edc7790c610f469df85ef27b10f0e0c0842710aa199a1e0ca630c1909f601883e710661ef449e800f0219064e1759306805f3d0413e8f21005e370c0bd84551dc100be0c98f431e8209f401743bb8a1e4f420c9c27d1e42064c770951303263b8413d8f40832705ec0c943838b820e0a13ec27d1c850eb62288c6f06fa22f213ec3ad1b860eec7928409010a3c8c006827d1e850eee21e8f431e820eb46e1817b1dc209ec7a083ad1b8605ec770883f08123c8a1d9d32b12c90eb67218f41075a3d0c0338192875b16f406a8029050e019c9958bc11e4a3cb4072894f0f7210ec7778f3f1e7a15c42bc8f0b0c020a2c77043838efe345a017c02f1e410df62f088372356215c1fb85f509f211c213ec6071e823cb4671946084c7052c13e826285e3170c8e689c882f705ec16e8f4282f705ec7908e4306fa0ad478983831e8216f41308291051a3c2c77783b719b222e43ff82f101b23cb21c1c5db260d0df67218f410b7a3bdc90388bb23663074638837c82f73cb47a085c102f63d0c15b8ef70f1e390a0bdcf410b820f8430f8e4302f6036465788b10a264e9441486090c0e113c007808d10c23bdc79289eb1e6a209c249437d85922c3c7774155915a05521b7ce8303363c021b1c1e5064e2b1a1aac75117962efa17ed47d16c1017e02f841083d70bf40f583b3075a512a17ec75f0cc90b662e186aa85af13042a5427184ea46d4634423d854e0b543ab8b1b046e2f520d6d32b15bd04ce1d781d303be05fc3e54131808653cc2ec94e10aca01849e940fd8a1e47ba040c0fd0945007e18a82070c8e1f9436c83550742007c04093250b1204cc09881ad12160b64153841507de00920d6c7e5062a1e6c1ac895a81030c541ac87e50f360bf43cd890b010201e41038c7f0fca0c54a17815b06aa0e840068061035a08f449d8ba905ae0b0211ec67519fa155c37e401f803e2f4c945401f847a007c8c8820724c2104413886751a5906b6103890b010201e40ad81ad18fd0d56103833ba5460cde103890b122a4f9c516926083c7078c59743158fca1b7c0b5942f0f36242c103816901022d1c52d895b001a4eaa17ec3b312b507a621d832a80c30184103849a80c305fc1d782071216045c08c806102c205640f4809b082507a60308353072e0c52030c119022e05fc1d7820700c207a41aa8157066e4b1435a82fd03e21b7c2eb85d108950cde1d7817f040e045c08c81e9066e0cea1aac337040e0ebc0bf8117023207a42d6833b8dbe49ac93287ee866f081c1d7817f022e046415581e9921607a45e7406182fe06d4030926b0702462c36f431582fe19fc1be40618232045c0bf83af040e1e6c4858d110aea018406480c7123e49ac9ef405b81ea016a189c5fb1e950b3e2fe8380859b13cc23e853309ba4b0a059c66b0165092e9359443150902be97587df0f5e1f5c8dd80330c0e02542129317015e143c22b424789f613a2122c1d703ca05a20f0c9350a4a0ca2055c28f00ad0016260819d000901c60558f6b00e200cc73c407180e23f6c83a85e301563dac1348b8880e301c483780d91cf101c60558f6b20ea09ec99581e11bde273c07287df0fb61f643d187fb235601c483882ef05e2163416483b5168107860f0932b20ea0214147907120b61b7c368899083c34cac0558f6b20ea09ec0f08def010a253a0f0c0ab1ed641d413d89cf0f3a1f6c83187fb1b9a0b2417741c3801a19820cbc5c303c231f20c9c0e5001902ae05582bb056a41dc73c90330c12064c6f7802901aa52743d888c528c241d20c9c0ab057641dc15a90330c1239e40e1905b20ea090ca308fdb11762c3c8d98d328157) (ReplayFast.packedGroup 6 0x1524548814317ea04fa240c56b0ace1b1c28394db10a511c62b4856714a5116e417819b174510be490840f10661c1c3f08a31057610665af8ae6881f15a42b3892109924f721f3c42123e631ca1f1c7eb16c502ce2e680b2879716f405e85f887831c0c25f87b6876315143e284ba874f122c2a2411d955a2a8c1c58ace8037004c00d811c86ff242c06482a7168e014a1bbc79b0e85055e0ab891283d74dbc2f881ea86d30da41e08dd1005d0da61e0860d005e12cc797433f823e15120f5c1eb074d055e0f58156835f07ac0d7424783d6091a125c1eb049508160f58204866f07ac46541b183d606c2189c1eb14a9026e0f5809a862307ac20741ed83d607b217dc1eb16e10b960f5893a856307ac428400783d6001a150c1eb09050a0e0f5845a84fb07ac1e5426f83d60c420f7c1eb03dd03860f580e080df07ac037405383d6014a136c5c3288d09ae1bf8c6d134e1e2c5a241a58a8607e463092210349094e2658538848307ac24482b283e707cc9314015802a00840ed41d9802a076211ec5c30d35030619f94fc80eb030448593a704920ec4153896900ea08f210fc1eb040e146a0ecc02103b1076e30a8bbc832b150c0ed4017802e0bec5f9407f83d601fa089d3971b81043621d957c81df0f7444040bda656040c1308113021a087c60d80ef004e065405e911f098e2b3210fc26102260434aa88d7901de009c0818195017a125c26381c3a6562b320d9c79b0a4106561308f1d24b2506a0c9c4c3098a00ba0a6c5bb058a1202081c3e1020502f61308113176e09840898057021a1f3c6bc879b278a06540d98193277e02f43929357260205342bc81c2817b098408980570f3606cc0c993bf021a1f3c9e28d7900061e843c3821f017a13c423840bd84c202f40e182e90e8613cc4c0421f8c9e464a0e1cbf1017906ce089826100ae296c286869e832b043408987cf04c2015c03c85d70082058c013890b09ca2bc40ca935923c506563cd8193001a14d4120419383862a0a086c261085e4964089842f01de0984a54810d217a09ac815410d84c210bc08994a9285e06cc077810d04d6400c733902d006a0f9c4148833105a46cc3d8920b03260ad47ea8c1d05ca52720c9d2111fe90436130842f022652a4a1781b301de422c7f38e8b217e00d41f38829105a46cc9058c7120720ad4908863681df043413d826f01de3912081c26102050436130925902072edc08940ef85ba03bc137827b050a0984089800300ae050c0868103062606543e79259255a064c0cc8ee7005e3ba426186c71841064e7f68ff718ba3fbc62f81930a8906567ee81991dc9043616e80ef04de0a14130811300ae1e6c0b0842f281e3f949748feb0dbe1b1c330884c8207040c16e80ef04c2044c02b879b021a503c03c817b0cc2149a0bdc207180d04360f58261022603bc16e82c700ae1e6c16282c308320cdc31a8a0482070b74077826f04f609840898057028600f401f80411d9e0c4c6bc857b1f4a131413e40ef85ba09bc13d828504c2044c0018057028605ec7a48f651af23d3c01385bd0bc23b3c0778f5f098e1b1c2fa88b7116a21f4456850b290a3d547a3868102060dda077c11302f6098402b8143070e3d946bc826f04f6308c0018f4f184a0a147a480271d9e064c7d285d70062087c3609253184e06547ac8f550b2e066c26080ef28c21d4c086421f8bc216f42fa88b7116621f490586270dfe1e847aa84af0a1506562eb803124a6309c7ac8f550336130407784d7092204320c9c0310bc216f467f84c506820f8c41685810c06181436686c70d8a482c45388e30c4d05ee137828502f63fa40c982b51f95064e30489191fbe061e01a834082f7044c130942f04de000c15a8027058a49642dd8187043e05ec0c9900720023fe4304896b07a617842fa88af23661f5415894550cda3ffc1b4922d1fb105ee16285bb04c24964013826f032a4afc0bd84c5204d065601a809304de0fa4414883323661ec4a4e82e5183a0a8481790250b262df20c3cfcd1dc63f3c7eb8dcf0bc2133c1f14113924a163c2c480350b3609b4089826f030e0aec0ca8959056a374a0c3c11304de163c136859b0b1224941308253050606544788833105a1ec49059211030e4ba46dd8bdb1bb50a0e089828522fa124c2c7411384da166c2c4858f124a3784135917d0506044c6f1849387c2025a089c253006a098447888330f7a1ec4249818725d2370495489cb001e044a249c8f1105a482c41788ad09250a0e492826d1bc2166c2c4858f057606544788829236631c415a8dea84db166c2c78589006a2494141828701aa09b48be85b3050e09b406a85ad1dda0f841298199012e40ac59f88f08b670aec81588f110661ec4a4e82b51fa916b601a8261298a4ba4815818711e220cc41687b1241652747ea82b52422094a2cdc58f124a09842cd828704da16b477692e9030e130c81145ad898a408a2cdc58f124a166c2d68dc1098a38922d6c26125d2061c2618e248b37163c492826104de166c6dd92e9030e130c6ee459b898a37722c7c92504c2163c143826d24b2400a2c7c92504c2163c13792591bb1163e492826124b238422c4d2691b6a49a41378da88b03066c13e4227844e3112175c28b05d608ea155d47d23be4b1a127cb25049e0aaa2b8c565138a5382118c7d92356))))) (q (q (q (ReplayFast.packedGroup 6 0x1dbc3cd896504060dd444b88c7079a108e38586850dbd0f3698e86bc87070cb4222852886eb4c7456f8767084614fc5664101820250021b3c1471c710d369ec8aa685e31c0c86d42818456138475a803322ae08cc3ec91ab05e2456212dc17503a2205c1ba42598c5a1ed210dca5b00ad05ce3638d3081af3c040b98e331e0e54e4416920b01ae0c6478482591df2484401783191e120f8410d953910661f849758a971da1035e6de80d7050e0e0a12cd539105a482c4748ef1056a1154768421b9df63b942f18e33017a211a0b9c1731df50866140854a82e705cc6de8f011e0e10240428efd1e06086410d800d1e11086e69283ad116e3bfc42e843b1e0a38cc2bc8cee84333c1c130827b24b23b420b9c1730cc23c1c78080db050e019c3bb89791e0605ac10c8503126505ce7838f0101b60a1c21e8e331dfe02542ce85130f5246ac42b858d08f214147814113898e26ba03fc6d704361a5c34c8b748027098452d80570026121c1a687170e3e11741c884ec8027004c13080bd06ce01fc089839f0efa05cc1c88a1c8227004c05e8261232201fc32a877d2af60f3203fc261017a004c307825880271df423a807f069a004c13085af0b4a096405e40138026098452d80570efa2fe408f811280ff098452d805708ba004e130925908ea296c02b80bd002601fc12d848725c1096e92c8a5b00ae4d542ff871725c101fe3be92d1090e1c5c38f85d9045201fa009c77d0b5e197c2d2825b0bd2004ca168486822708fc4e6811288eb098452d805724120032238d1510e0a454a0f0c43b03c1116e09692fc887f1c4438c806e885f074c401442199c631ba20cc20f026a287a13ac27509b9103e0218cc902e2048a092c52b024a2f4c36a4403808a19e42b285611a590fae307825687d34c1c35d80bc87cf0ef461c43e3a1be3e0c74880af21a10f665ac848487531a6434b8b7515310e6e7d8925922090c261c394ed12b60a9415f40558ca20152114c72304521c94391844c84531c9433c82290bae0e6418483050e4e0084350839b08910dbe1b790a487371c6c389834317ba15f21b2c2c911aa2dd2011c0230f99074601181d084a7008c454421b8e361c4c03741e989be2fca0c4c7ad06ca12841298f36827f53cc33c85650ae253841cd80610d3d008e01181e91556171c1ec8189027e2ae401a821b247a21644148a9b10c20f9c57783a907c50f9e57a81e915562ae40118035247a20cc3f08189027e086c098841887c7322c54841e987b207a457a43d98046086c2b4856b07b22aac1f183e714621c8c15d849915ce2a44673882910c212343348c3687cf0f8c1ec8aab15e6008c55c80350ad2159c0cf8549112222343d8882f0f56339c57582b715cd0f8e5798023097a2a021ecc02307c24c7a0c4cab9004600d42b4856707b22aac0c48af30996116c1f5418980460f6455585c7043606245488677157215b42b48af507c62a2454084c507ce2a6c69394b107fa48921f1cab9004600d41f143d995ea008c55c85690ace17040f48af30996066c1ec8c7283d3008c2e08ab9087e216454d41899572008c25c848f10ca219c421888b105e23c455585690ace108454d843f14a62bca053c029014d032e12381cf17ad008e2078ab915fa04fc1f480cb15e6066c10d85d70ada15a42b5856707de008c50988fb144e28942138403173d008e579821b0bae15b42b5955908ee51ac54884b5141a008c50b40cb827e15b42b3842f158210ec10d85d701960ff42328bad121619dc32840cb8876032c32d83ef0436175c09f85690ad6159c59c8b53144a24740c481090cee276432881e8885f086c2b4856b0a9e10bc0118b372a862a442578a80885f15b42b48abe87d32a0409f821b07d22bcc2178af910be2a442b087a0885f086c2b685690ad6159c204931d0aae15845958b530f421c321f4c18f085e2be457a847111120fa2238d1b916c61024544442f8a624c6c09f84c10ace019c0a38bc313a1103e55c842f15fa102457c8af5150211c4579847515ce103c0c783e91a6e2242207c56b0ace103a23acaf3150215ac2b38481081f0c1c207811f1522218c0a184a908e9120610d931b009a36444eb8cc888e300a4220843b15562a6c6c08849108a1ec44338471081d10be5448afd15ea2d8c41d883910ce22344218421153610ec579840f031e0fa4540440f808a15a42b583070aca048c5488aef01d6562a1f4c21b0ad2159c2a4854d09521bfc3d08a90875319c407883a8878717041f4421b95722a2c10d8af3078612fc54043c3951610bc555821b15e61c0c2078afd09022b9c2ed82230ada15a44de888d11822e4c57582b514621cc40cf8b1f168a0f0c5104481950212fc4de88910fc2224a10dca8b085e2aac540821b15fa130c2408af484371224548856d0ad6159c21d8a9b0c0e355c42291bb10f622ec10d8ae7102628c4241813f098e141c28486cb028e2bb4aa88af8890703e460b421b8ada355c42487e10f6212245488033043651d4241813e8913122457e848b1536151c21d8af2891715b46ab884510ce2ec42568a80891300d443a4483831e0c1a238c18f28e90f8e1f1923c885f2a2c2388afd0b962ae442c8a9b087e2bcc2178af488e32a2c2b4856b0ace2ae4540843d08820fbc54d8af3084212fc422886710f622345d8850908e2) (ReplayFast.packedGroup 6 0x213a0fcc6df13fd071e13d82d8834309a411e414f82be0812066c0cd0cb104263b789b9021215040fc937301aa226444b87c30f8e053c0e381a084b3045426280d6830717040c14099956a02644da416d82da2ad2108c7d1023d07de01e80450829024634c809083e34cac0f6c79b0319074614e895a839f05c408f41bb931210d478f84c72241062e0c5803b00663a6a0c5c9ab1f1d05ee5e58a6f0eb90386231890b04fa0384351416382b2057c029415b8362113209fc11f02e233f209ec59f0b561ac40f840cbaa4e1972062c6b517a9025e2208096816b37342f4846a8143261c1a98ae2803b021400683ed00390136201813e803b0b1c330801d016a028420486ad260e022408f8c4d08aa013498e80cb0f3102d6050840921d6045414290eb21da436486785bd23fe22cc9058c6f21a622dc42e87af087643a474984230c4e476c06c8605015a154423c401d810a003400e85db0142102402080b521b2433c87590ed1d26031421d842121a5031687590ed219e045422480c503a23fca062c5bd0bc209cc0288cd903ee22bc81e91b9233e0fec46491f109aa113c164818a816b00742ed854508124c1c1308089265602d498e86190e2a2daa00ec17b081202840208455018a175c34f84770d5a056c09e843d26de0a5416d949308d60074122808b166a0984a51413d900a119c33b86790279056e05080c508aa058c204854502b61a7c23b82db02e211d20add0d9074a056a0b1cb850d3d03162a280a108121ab4360944302f655640ad80c5087a119412c8162818b1024050817b00821b7c2eb80c482b743747c190cd08b200dc91d40c5a8865084aac86df0d821ab4224815b02c611ac062842903be079431f8b9b03e1058e0df8545010a28544b8810914da266c258892904fe02240a9415ba1ba3e0c86684590dde48ea050c15b07e6554405084e502b602142a2800d016b198405a823e8143056caa880a106a61b0420480850082016414780ab0526261c12b83eb10f236140b185450b56177cabf817b001a0afc2bf81ed08ea43747c18be911c905ee22082c682b701040ad805901560a4c0bd415baaa2139416e8661016a056caa884e50142083420481cf0a8a06ecaad8799219e43ac0cb8f84839f554427280a10812073a0add55109ca05c4050820d081202142208661148602241ab821102b6073e7e981ce84231e840e7c1cf0f32528a0adc66126ca512ca1382de8143010420495510142056c04286ad06563f4c65b94a513ce047c14984eb04c20b8c10890eb05b23e12195c4092aa202840ad86ad0a8a0cbc2eb9383184e091c59a832a865f151420495510142056c57189950d7200dc8678b8121d5056e03382dd02de0d843308bfb15c626d455a876d15a9028604280890142162c62940a18142175c204815b094e05842a2955101c60cae86790eb1f0a07ee2f080371619028603c8161081202140208ae308da07ec1d886610812021421e84410c9a0e9c05041fb95c611b419791d9159a0e9c21d844103f60caa1d8c6ad23b22b341f68bfd07620e9c21d802502f612744024475810a2854872897088b343747c1827f20f1115646684948887510c4ed4423a19e43ac61f90ec86a70d4c221440f807e010c0b543cda5d250bc0b543a5a0f21b4486e43838cf208a4351437580521efc3c281430f4e2062013c291004d0dc6314879316ad0cfe130927d004e03ca199d3d523210b6e2eb8c26853f03e433b840e84b717649e941f5810a4a5a0c1cd47273a0f0a0bac13519e504b634f9577005d01564858b7500a9045616e81151ef204b48438455216504b63308174822b04540c1812d1bfa00fc2cc81d1851a08ea0c1d0b31fca178c05e8e8702ea211c8434115a92e04520bace87025a37f4851859901b205d43cd894f260e28aa0bac2611d0e428c06c90b3025a37f416e8409216a424c6928b6f116e22cc84d87af10ba482c21d80ad08f2189c2a190b0825b0b74851879b0cc22e3a08ac63d216903ee2138b06816f060c0fa8ae480eb4ea455a83a512062b5412489b503fa04b408a8a0500ea25949df80fb274e2b0c14f82a5016e2aa4a6a817504b6074439a82da83cf4dec19f411580ea03ec08a417982e22b9208ad3a9156a26d40fe824902e24e9c572829f054a2aa41c588e1103a20541b882f3279a079c14d40fb92ca030c56180b727522ad410093a7054a2aa44818ad5053e09241ba817115ca0e2c08a873306662b8c0bc858511be2b6c91680fb0aae27ba08ad31d23b204521bac96501862b0c05b93a9156a08049d382a51552240c56a829f04922814a6a817524820cce55a83a5136a1ccc0968ae303a2161440b8c9880eb233c03a41f586b6022436f886d160a1a645da418383061f4456f418383ea060c50241f58aee1e6c48581f523b2471c3f2945b003a10ac5cc41f586b60dd20c1c18318ca0d6c3cd8965121a24241c1833303ea2aa21c1c183156a0e3c2bb835b0f3647643f286df2626041c342888515b50cce55a838f0a861da43cd896518c2225444b89d31096231c97b8ac3016e108c39d86e508b22b6c20b8be68307083c9fc4115865a111455a879b12ca4c7456f820302e22b941c1837515c60ccc54e824912064e9c9558183053e0a9417981150bba2aa21bac445156a05c4572806115520e2c373931d15be)) (q (ReplayFast.packedGroup 6 0x497a0ddc04704460ad402b801d00f606ec0b7931d08ee157467884fb059d06ee2ed805700f60ad400e82dd0cc207d420482c5037a28bc935851f038e33c42c281bb17fe017c19881148377011c111855d0bfa06ea0e3c5db058a10240de81f50886015c15a8a2f28860b74330808504460ac41de944a837b015c15a82c5044606ac34f8b352b0a0622028c66100a106ee0ad8bd1070106c62de80290999064e554851d15b506269c1823927a60a4411c81f5032604520adc3a302b5053e0fb943a813b342c36f924b11fe49dc0d88d0b023e02749d4814f24960f241e395850e8e1d140e981d5064e0624040836914d6158a0c4c409075d02769d48d0b029e176c02383c9078e1d1c0ea809d065206241b4841308762a9415541b19a1604543c086df2341053e3e9814e835f1114a07811e83131ab419389bb049e48b20a7c4452496062458c878117c6158c1e483c70e92075c0a786a523b1053e234814f220a131c78a41ab8d424e0c33b824683531d1ca8241a1805a1e346744193864a26da09ac20b0efa203c90c9293026a290a0c1c11f047e035a0bfc357160505f67c18e071fe24374016804b0341022e27a808a82ef3134006830682b7157400e41598d8e15ba0a7c19308d105362af8587023d04d6009835c825b1bfc09640b5936a0cd454e405d8c1e095c02e80b482370b7422440cd8efa0332003c00708c6101a08cc1df03ae09141504117801a2c8a081c00d0629036e357868281a307dc2b2800d29c1022e3cd890101a22d6a00fc00d003d01c601e808b035e29ba01cc2811f6100be1908039005e0a4404486df079e0a3402884d523423fac74790bf0bc60f2c45788b7237220c48f48cff212e10248464051a342278c08a402f80a20224148828d083e1114a5e823f005d014602b9307041e0d2c06e84190b460f1c07b92f280774e9c15383e68073021401d8fc91d9a00e4890955104221b7c8ac932b08a500e68ac803b1f9200e401390c122e60a140428ecd006a036440d84e7051a40ba01cc03b1f9201440fa902f005e45c40389121037600e402b82912182060c8b94071a2e200ec7e48051005e554410886df2182052499589e480a300ec7e4808900a249648904051822e00bc01c917322e210d41e188292372467c06d811900e245cc81785e300f2022401d8fc9007e040c001912f00a22fbc42d94cd22ce0c341859054823310d41f0814d005e050c96740db80763f24017843507c205340a1803f05d64b3c038403b81b6430401d8161005e00dc8b98119224210245c0912e823345cc06d90c10076058421a855881b7036c03b912081b7102489791730bc2071a01dc085121600ec06d902f051e009201dd121007602ac81791730bc62c3206dc40922e244bc8b980db04d2046c01791ff115e46e46268118823745cc20481fb225d04665f79166822f084424a40db8b923712046c5db011a3a2c1628db501b63ac2046d25904c20cb408b8db5051a399c7608319081202249958ec91d4e046400e82b51cea182416582152632023426a84d718021e6475c8511079e11dc98e83a282330cb41db8acd136a2ad42809520822f3ac403380db81b603941d94101801a048a077c0ef162503fe19c81f281c3088c392925319fa1764066c63f0dc1009661a8a330082016401240c982ee1ce413f409f8c12518429d88ba813b540c02b409b857e16e204bc0e1080d018e27c93e9148e134200dc90b0035014e0068207073a0cea006c00d00a60b7a006c053022e0464103800d06fe06a4181400d801a018c15c8097292a1122031c207001a018c02982c680c7184c04f400d8f3600340298b5480bf280408e4053812e027408b8119263a081c11d94c525d2167c2d0805f088a014c04d81351aea04dc36f80bd009e018c08a40538232027411d85a30b42531492c8097022e014c06481a902fa040416182b3177a4efc1aa844a8193081c0de8117013a046402f844500a60ad4539879b0235014e02f8119013a08ec2cf8117040e242c6ba8b6d00a6087c0be8059179d017e08c809d0476167c92c81171216056402f8b6d117e087a02fc05f013a046408b879b0192128a02fc2070232045c04b809d298a08ec2d08159013605841ce805f07c903261038119022e025c3cd809d298a08ec2d081590136168c97488a524b20be433e8d65020212940b1820901920d7c619895a813706d40d882c30192090202fc09d24b2017c0ac809d298a49640ad4097813a045c08c820702fe0e5c066816102b2025c92c94c501360b0a04bc17f019a0e5c10381bd012e0b1a066c0ff088a033207fc39702fe045c08c820701924d1447a85750dea03fa066c79b001a02743cd866112b5026e04d8410813b045c08c80cd02b2053c0d5809d02c2081c04b82c30136104a0a7c09d019a081c16e93c9037a11248bf81810a460b0a063c4bf095a450204ec09d0f36242c08b8119019a053c0638161052e109416fc2dd0581027648580cd029e06a40b0820705be02745cc800708250b7e0da82bb08910b6655a838b155103364cc8089040e487c04495470536045c08c92c7019a51f2108d3f106e60452048c771012108361068210857f1be4396427f89ee116a139c029130509461a7893084531adc20641fd84521a7200bc021002d03060fe80c0847b089412842058eae) (q (ReplayFast.packedGroup 6 0xb8a025c039131e0114149805a8073011401c804b02ee0234006815f0246489c19b8ae300e2104a046c0450072012c02dc177023e5294090805b03de104c03887e9073a0d82038c5ef149248ac50c405b836a4c6a025c03905ba2b8c11286df0bae0e0c0bb841324d6016c48392c500964b1c15a92f728f9016e0bb8045023e220c09f94e302f6279c22481ef08be10e2025c383258a2e8201cc2dd00b20a4c01c8ae300e21b7c125800d02ba175c1c18747066e04f41b1403982ee0a4c0288225008a00e49358089023e0484441817b03de11240de82c0807307e434f8089039d006625680c708824512004c7d9235634c42049090800303cc04081c7000207e400c901500024064363800905ba05dc80784ad009605dc807866b05ba405c80a81611106404c2f682f480330064004800105ba059c2f1821d02ee00e4363805b1f4e3ebc1eb84ad0cd615bc45188b50c0e22b47d082f508763eaa02dc01900721b1c004800105ba059c2f193688097198414b8a4280730b7400480010071006616e91550002455c0048fad1d6200cca9b87d70fba218445681f902ee450c256801901a241aca1e83c109fa453c0d081b507e6387200cca6901a241aa004c00100a20aec15a81770cc2002400c8e1d011a45548268c7101261fc43d7859c8033014400c809f22b2387c274806d1d6500668278e6f1bd203540364009a032403c003c4ad1599000602285d7199605dc0008007001200646ed90151ea63f8415d82b50a1e3f447308609012651849b6859c8033002420980450bae332c0bb8001000e012c00c906b20ae3d9c16e850f056a027c8184009808a175c66581770002001c0288f7502c20022025c1772142450c7d382dd0a1e0ad404f90468033102402285d7199605dc000800707ae03c400c8f7500120b74006815f1216071200cc2bb056a069428780190bc6027c1e58e6f1bd222dc01480d50096483200cce1d011a1bec8264007865a06947d68f531ece3e9c368830f0e1e3e742048dcb05ba09c42de8fae800305dc2eb8045199607cc0008007081200640f09126800f001c00cc5e30da22392003ce1d02960682000c22b02ee175c0228009001a242c0919227004203d400082dd02c2057c0b18007082500061158009028607cc85385c30002102405c8df88003429c2e181772142175c0228ccb0312424492984d70d820002004c1770bae0114665805b023e220c09f94e30032279c98d812509de07bc0048b3502e21a8c33a81fb0312102414c41fb85ba0b942248461177d07ce0bb85d7008a40540f98fe105ba07ec02d8883023e04fca71801913ce049498d84ef03de398422487f3006610e4a43845f187507ee16e81770bae01140b0800d02be242c20981c58246489c19b802101ea001e003835b120e0f6c52140078d3e0714350807d0e36001c13e41f3808a40540bb832d0da22b8c935820d03e600344858123244e03d40fd843b0a5a13620fdd00f202614ac254853683e708340bb85d7008a016c08f8883003204940b880e72025071e04080f3038d07868a1836b20d5071e0e382dd229240447d4914b0bc60f2c45c87e12a6e3ab20e3c051056a45248088e1917220a8c82441bda4aa117c1cb834c835301140068564834b014466041899fc2045485090a520ae14948484141801a3382079c081010a098492c833e81d7387c5c38e06810b020448c927d04c20504040800300ae1e6c99580bd01e6016443c80eb1dae3e747d68fa903120c6c06e8f67010a3e9c26b8b0b05d226020c4c0f301d63ea47d680bd04c2015c995928b03da0d64286860b18ce3ec2075c0f3017a098402b805905ba4cac3cd8143008209ec7959155229206249458657177203ac0d4935502de0d64029850d0c1613842638cd5034906a6130818c83134cac02b879b063603740c641418102246413080bd265649f407980ab28520d2c0a0408581020c341a9888705b60e6a040d32b1d3602148808189220216f404041898352098416481bd1f1e062484181c705760ad4881903f0fda090c06a8ffd051a383a0e3d08321860edc55a93a910de342c8d041bd84c20b245af82ed0fb61f641da87fb23560bbc66c85f90b1a03547fe85df0d82383c12489872106022439041a98816000c52182871c1d0626148828b1c1e367c7fe40858a52021416e8189058106965548a0515ca069456f4189858e085c223408583121e6c29480850522383ca318e9a810b06ec0428e0f01aa3a6a042d083161e02146858a2f07920f1c0d491a083771e6c4b2418988163734070c0bd1485021658782bb056a3ff488191011d36090c81f408185ba440a028c5db058a021436f804705ba10241119307051a2664040814f023e538409089e709d64c749e68050810306242ed8409260e2664995828d058a021436f82dd01c2176c0238223159a02648d0841f03c202041b441898bb61024983899926560b1404286df022a060c98e8b6a81c302142ed82c5056e0ad433080e100ae1b7c5718acd136a02742818733022903860449258810b176c162808501120f32042c5db010a0b1411181f503764cac070869f19fa510c0668ad281c3176c99580e1037607d40428409058a2f8c0c4944315a506261628be3260e088c0d58b35031103860dd8477263a05bc2ed82c509e2056c351858301c2) (ReplayFast.packedGroup 6 0x494010804b24d60e1415281d08097489c2eb890b2886104c09e8407238203bc21e869704d60e8c2ae8f871c1643cc87882191d29008602282070246008400f85d703a6242c0bb8125120e489c2b2815d02be083c0eb8ae90286496416e8449133249ac54380ef0d2e09ac5e881330aba436c8748e0b21e643c474a907d0b7a01ac45c82888067006c0af86de8037012c00d8177120e0584006804506b649641ac8033258a007c57483e10f36104c8c880550bae1b5c36c826f244e077c04b83ff05062f4c189841d158a0b248ec804c80ab012c1ad8033258a006c0b08413232205dc006925906b20b7400f8ae907c21e6c48589f326ca558406d805500b60504039826b1b62054c1f683dd0cb6026a02dca431b9236c44b1886a80ab00640798a44809b03cc1c4817c8037012c1ad925906b20b7400f879b009a006c0df83090039013e1c491d90109006e00d804d00821e6c485801f07be012c1ad925906b20fb416e844912160b0430d863f12b60b7413b807f16390136025835b24b20b7400f890b07de1d64646404b809601340b580410036242c12282fb00a210f43a5404d8206007c3cd890b008a012c36f926b0bae013403c84090112055c3ae804f1216186c92a80cd017d013e081804500960134028831c809b21b4137404b803e046a019c1a90f36191c01985d70cf2012c16e94f7037251744ee802100aa0b941bc837b0585012e019867902ea05a2019c6df0c8e007c1ad835923ea0da41bb401f803e043c019835b06b207b200fd36526561d44019835b24b20d6448585d708761f441f7801f00961e845e9856316ba14b44a5815b244e4982025c725060500ce36f94430096003421d80330112266443691c127f60a7c09e9227120e101a019c6df0bae012c02d94430882508421d8033001a1f4493583e10f364ba4026800101e6256c1f188ed0711013636f804b25d200cc96294430882508421d87d1009a013a02dc6df12162364066872519f9013e3cd886d082647048c88264809b510c220942108761f443cd840904a9012e36f804b0aaa10ec935842f0f4214ba025d4430dbe1104a10810314221f443cd84d911b20632024c1f703d100ee11b8239049200ea01cccff11b636aa019c045009900b60b883e1003215ca014c87101ca259200cc0190dfe000404082dd005200cc34f80192ab21b0404080f300020b7401480390e1200cc2eb86ff008a00b436b914f02ee1a8c09d86790cea0124136867a80931c2434292e902664ca4517808c805b0064aac86c1010203cc00082dd005200e4384914700661a1437f8045005a04c49748cc9053e4ca40d786750bce04cc046402d8d0e1c2433d85c9045e1f648d5802d1c3610248a78d31224900b62e4822f0fba20443ef87a30e12052c0168263017252b41a280492026449418685ef27aa097201cd0db21b205dc86b84a9038500ce01c82f121c100a686f914b0072175c8a886ff02ee1a7c35191452ab212a456580e70a86275c4fe40198dfe000404080f3088200a4027914b003210ec7599137012a012c0199158809711048a590df008a100c2878cc9053e06bc33a85e70d3e04cc106805e80673acc0288e1f0bb613a4289806d0296405c9b190a880331104025802908823ebc2e1914b21be3acc019809500324564201906d06020e3411a8177228900662e18c850fb246ac3ef87af006601143638d31290e44a42ca8409151a387c00c8c79014e03e43c4404f8102000422082c7010203cc000805b008a10ec20186850dfe00a4038853125d2332414f93290cea179c34f820d145e04cc027808d8dfe041c380855d0eaa047402f800d0152134a02dc02900e210ec027870500b501c62208071011a03aa038c44100e2104c046c051058d01c6022843b080600a42de86ff0812381c6f68daf1c2a181c0388dcb00660c04057838d0a9e08d4a198e1680e338541ea822125d2332414f932b265219a42f3869f0d8228bc45185e31bb64b1c8e3944a805311048aa8d09005202342048e1c8053019c22091550dfe0114201843b08264374758906b226a00a411083d5012a01c47d68cc9053e16ac2f3914301e20dd40248407089e09ca038c5c900e1023604680510825023621d840321ba44d4758906b1f5a17240198071860202bc1c6854f046a50cc8a1405b9d6a06c489c404f9d2206c4868404b887644da01cc6e908e1000604080f3000200e402582dd13620a4c7d48e19229645242de8231172d012e04080f3000200e48a4804b009e01442048fa922460f4c2f082dd2296016c2eb838302ee419c89f867107b22394242830d0d821f5c046862329a20b54824405ba292448c2f08fa900b62392027c2dd010203cc00080391c3245248a581f90bae0e0c833804f056a41245c88ead0c1200a42d3404f807205dc89f84131c3245247d4802d04661f5c07482f7061a0cca025c05900ca104a01cc04b00721b04022804f00e24dc40bb85e680e304dc022800d02ee048c91391df01ea0bf44fc82dd1362058c16982c0809f0114025800d0aca00e4360812301ea013c9638071011a27e40b1845f04a1023634f871b062101c6963800d244e187423181630409013e02580390d82016c929957d1332013a02dc413052627e2025c0390d820894022804b24a61a7c9b8811f294a50ec4f38d530bce)))) (q (q (ReplayFast.packedGroup 6 0x10ec6fb8421012a31bc6fa88bb1186231445e91bb0f5e1ffc8d58d571396113c06b800f00de375405e8cd880df01942f792c723f2097c12e883505920984177401b80361b7a036d32b156901ae9958528809f006c16e831f1639006e009869900d6013c00d829716ca104a035c04f003601ac0098165082501ae035804f05ba1dc4397801b0d32024403f829d0171006e071817100de006c34c806d011a0e6438982dd0476246c07186970ee214a4048807f010e0d940ed83bd1832029a046c2dd0d3201b411d891b01c601ac0b88771011a1f9439786f1047e53b42a2406f8d3201b411d891b01c601ac3b8806f05ba1cbc93580bb0a51023634c806d047601ac0b88771023e0d6c16e926b0e5d01be391806b089901b616e806b008e1132027c04f2886013c34b869926560d9429483570435013e16e806b0d2e1a640b8877100de0b941f983530e261bc403683e1003a102423b808d197a0a3c02e802511b2013a036c06f05ca05c41f987cf00d60394036864b0f82078c2008c0d28e21e0a037c01301c601ac16e86970d3204f4037844b2532246c1608a9716ce14a2037c2dd00a2112494c82c080d71a5c34c809f002601ac392817100de047c11f854480df007c4ef406b8d321a5c035932b06ca004c48d852880d71c9438882e500d61dc41e4406b8e221dc4392806f0d3201aa037c55b0e220b943b8806f0d6605c431283430a6203945a184f3022a0edc2aa81ca81d30224207823a80d70d0c0378267055a01aa072cacd01c71a5c34c809e80c71dac031409f8c7a027a06dc5d728d5034616e8904819b140408440cb8286079a063c26107d10316410898d0d9102fe5728909121a28143228aa8814f09341828045176a029c0ef81e5020a127c37b842c81771b5c16e8b050d320d9421f844c802707c49958013148502e6a2186e115920aa403540b385b205e4a7640afa69a26d2055c1d916ce08a411b80ba80ab175c02a86e081531dcc2d280ca814f0b4c5da408d852a023204fc90b0c91013e3cd804e8077242c01d409b921606aa04cc79b0231025e48580cc804b1e6c485802480ff242c03f40938f36274a048c90b0751023648581ea810f242c048408592160c9203ec90b09c501de4858b3a80e71e6c8ec40719216244a036c90b181501ae485863e80bf1e6ca85405b8f364f6a02ac90b038101364858b4c80971e6c4994045921616e2021c41707ed00f61c39482806703e401e8117287500ae23d8518805310ec6fb4021a65600a2007c04301ee0404337400380960084727800f000636bc13c8d96801f003c0108e4f0b9e0f840c5826128a10086010802b1b5d00867588045051a39842f182911d0600fc130800f07c2022475686d124ea22bc99582dd00423acc29d80331cdd012e085800e8043011404482911d060a34010932b013246844f28be3083e495c46840459d62003c1f082dd0c420a1c5db8dae80433ac40228ead0a06008436386d11d6a3a0c3e7804b1b5e4ba41b3404b801e0a441458daf1d621014730402180960984727804d1d6a0084756404d85ba003c1f080450d8235f4181404b85ba393c15e8aa10c4101167568143001e0f840228eb500963a0c20a87cf001e0f840c58e4f1d6202ac05e81391cc1012e0228eb5001e052471c804b053e3aac25581c28097393c03b800e808b01143428494808b050c022826100ae36bc1438eb0808b050c0108e4f0056115c6d7402b801e0f8403384148043003c2619342801f3a6c0798ead005a38e40108eb50056393c2e686910fb246ac00781471b5e102475881731d49003e75680211d6a003c3638eb0801f0b74759802d1c72008475a80f30056393c34887df0f763ab42638ab701da39dc00787dd115a1f5c8dd80b31d563a6c2c887031d5e10ec75483bb23dd00ae74d80511b5e00b471c80211d6a3ab4015816b028e044a015ce9b00a236bc0108eb5005a38e475689b11d6209d47304021805a38e474d804500a200ac741816b0096510c026829b01ca043c010404d9d36011402385d70475012e7568eb10056012c741402b9d5a3a6c02280511b5e3ac40168e39028e00ac07982dd13623acc73085bd0835012e3688ae2808b0b7472782c71d36175c0168e391d5a0e0c73b80ed009612bc2608eab1d5e19dc5b9402d9d5a03cc74d80010032011416e86ad1d6601342eb802d1c9e172411787db241618a45f585930c0e39bc754843b01463ac447286c10d3e053403e80e2805b013400c8e9b01e60b7433085d71d663ab475885bd005a3a0c9b18e610d7e3362016c6d1005a2b8c00dc01b023d013600c8e9b01e6000416e8eb31d223ab475a85c5009a3a0c365805b00a236bc0a580550d1a234c3cb834680ab19ac02a405b80023a440268e831d5a1b2c00c80f305ba3acc2e28e4f045e021c3ed859709b5013600c8e9b01e60b7475985c51d5a0134727822f0fba22b4228805582ee3aaa026c0191d5a03cc74d85db26c63ac4730817702b23aac45a866b095a0552025c22b1d3600ac079804d1b5e0b74759876529ce1f648d5804a809b03cc28a81471d59012e75880f31d3610248ff8ea48057041c377802b00a236ba019c2b5088e3a0c43780a3018a0cc2010c23f026a201c198401b803605740af8045040e083c0eb81d3003e2ba43cd890b0066175c2b28177120e) (ReplayFast.packedGroup 6 0xdc01981710a7e15ca019c03315c6050c1da81ad05ba004c0359473008200bc3534033876a06b416e8d4b005f0e1c03d8027809a0b0a00dc6f30385003e08f807c8017109c62d8ca50aaa46c40c28a2329750026239843707fa079423d804308cd001e0b7806c800b0e7c0274001800200e4020877d00361b7c2bb8cfd00aa4a4c06840018386019c0048001022a12ac002803328e23dda002c2dd000e1f3c005942f00ce0004028844d000a111a005c02f001e1b0400385d90f9e00fc54b80e900720c8c042800b03ba07942d485b1055e009c052402f801e1b0412d8006801f003c57180070f9e006c678400f800e00fc007942c804f10c4022400f851a022400387cf001e009c20f8038804f00f401d89b6801f0a3404480070bb21f3c028858505ba111c0078041012e05fc2d484330771003e007806b077a4efc0ec8438801f025c0bf85a9183d001e003800f004d001e007800700a207d402b8457047201ac97b8b67015616ac1dc400f85ba001c161800f00a200bc1cf839d010607d422b86df00e2107c8fe8b7b0385020e0448a5b0105001e00782dd056a001c01780870112143446c80838832020a043c007056a015c22b809d0385001e0078051004e015c22b86df00d600ec00389b70d1e070a013c08903e1003e01381610112003c16e821303e22f8c06e802f0107031c4a44027804e014416e82c31106053c33e81c2804f07d40078051007e0ad4013814f13ce1b7c0d7800b136e0cf40e1408180ae008203fc079035901f602f812d0ae501c601c807080f74cac0594079a65602fa03bd32b015d01d6995819280e74cac05a4071a656060a037d32b05b100be995802e80cb4cac0b6405fa65608fa02ed32b0195016e99580b680b34cac03a404da656024a025d32b0e65012699586da808f4cac0394041a6560cc201ed32b00bd00e699591a0806f4cac5024035a6562a72016d32b155100a69958a7a804b4cac4da401fa6562b5200ed32b12110066995890c802b4cac56d400b809a0c8a004c2590001001e1b089b70229001699583e1082a02240038005263a060a003c1710305001620a80890816045400287990dbe510c04183fd02fe1acc1e28077002a14a2002c08916d60452000c001010239f406c8003a65606ea000c00700a2001c00f8001000a000c0058261022a102403d843b00323df47b880091a49006613080191d1639fc7448d25003a22ca00cc2610a960062001c00b04c204542048003005a3dca001c003141e3df42108f7080174cac0058057022a0094014813708122fec8c080e080531b0401489f108124f6403c8041085210ac1f680bd00ba4c8408881e90132248a012c10d00ad002e02b81150016009427892c8804b00942eb84090d82026c05e89f0804b24c40128059081221e436082dd0d3e11dc054802981162b32005c11505fe03145c588f6800b007c0038005001610240148f73213a423c74085e108fd00a6014886928d22b8a014c02900ae10ecabe801300b500a620493d90365002e003801f000a09840058029005b42742a58e808053001c00f800b04c2045421d807b003216342a588b31d120076905883d1cd6028c0e184c10952035c0388e848033098474590b90af21802005cf7d04c21634004c8b3241622dc42e87af0112391c313932b01b20c0c23c80ad009600f45664005822a181c0028f7d0b7a102420b8a791ee217841be85f5108222bc1d591b900162322002c11508122e2c001ce8b075a39fa000c0f300024264303800300323dd485385bd06e1000e7ba90a701ae10240cb90908003429c2de8f7501e6045401490ab0876429400080d706de000c00486c1000a1bfc06d89392141000ea9b800280130024853400581ae3dd436084c1006e175c853823316fe1f7c82b800503fa0072002c88f0f7613040ce800512722dfc28290a120ae03f416b40018876429420b8f75197e429c07981150002102400c9079212217840168b5711ca4c5c0cf87d70d8a1b343018605045a46e4129800b011e2fb41fc4029a14e16f47ba80f3022a1b1c21d90a50e0612fca1a401f800e0b7485e8f7f081242542f0847f1d19001e6fc8029000e0ad400f4007805200d46f982dd1c06379c3048007008e176c01c80d71b56496441a8261175e1fb42248dd5059238044748c3f118637d43d7947d00ca02b403e818f0f3e012201cc0071bfe00e446187af1b56066c018945880730b7470188e91c0100a614e845d1b2d007e01080071bfe0b74701807f1b55001e01a8df3005236ac00380d700620b747018e010b7a00e2003c007006a37cc03780211106007c929406f806a37cc21d8df71c0236ac16e8e0300de2e2c6e34007800e371c6d580351be60b747018b8b0051001e0438e05011a0084241932b1bf6001c08a408d9b5600d46f982dd1c0601bc700408781ae00d46f982dd1c0638142e28dab006210ec6fb8039906a2f0201ac03505ba380a01ac03907c2023415a8035004100e61f08086806b0f8404385c707c200e4416920b01224844702829f006902461f08087011a024415a80208123035c6f98dab012223c441987b117b637e2048c10704b237ca046cde71b5637cc3048186810f371ca388df2806b36ac0e18df3006a37ec25b84b901ae380497482610682164c423407f906a2c82037c5bd00a2)) (q (ReplayFast.packedGroup 5 0x1cfc6cb80c311de0724168802880030ed45718013000a011c0d6806b03e200cc1e880c3277e00840508000802706b400b806d00320e841cc8037005a004c57181c3257a00fa009c1ad002e01b41c38005008e000c10186c10026208c17494fd1b2e0194061806a802700641d08037002606b200cc017070e001402381ad0006080c2b9801915c6006c411889d05c2070a00dcae300da53f403581f10186019200cc573002e01b4019801700da0e1c0028047035a00940e185010a7e352403581f10186010200bc1ad07220e7c1ce8079002e2b8c52d80250a02070a00bc0450359004e44e801a800b00bc03681ad000a15cc0098017003228bc0118ae28033007400c8391073a00b44048036804706b4017806d000a15cc009801705ba342c0128505004601fc018803b00ed00c60d6802f00da00142b98013002e342c01285050006008c03f803700ce03544c981a7002a051448b82f30c5e00d41a4897e804706b4017806d000a15cc00980171a160094222832d192e070a00bc01d003206cc9aa802d101200dc029839d0101004e002802f00da0e1c0098ae3002e00940298d0b00924d540d94013945e004a00bc2dd070e0b0c002802f00da06b400182030a0a358444c88a10f86202c018806701a601a46cb8023006e01240219355055a0f1c1e4939b03a607543a38745006a0e045d38329002e546411e4023888a0cb41a4803502560c5c01182f306da0e4c0164031835a358444d87b3112a21fc44c87c30a0a050c16e8387000a15cc017806d003a00640018077007601240c7844504160cb49e58151039a04a4093810701be00c40df81b70a620604299807480770b0c9aa81b306920f243a382c7174e005c11b8226800b00bc03681ad0006080c5f180050a1a05c41968ae3004a00dc3b585051ac2226444d88a10f861ecc01d8043269605440e6819901bd010e00180d300d2365c1a4803501fe0644011403b82e200bc036850d004a0e7c02e402f876a00bc012804300d607c4026832d00ca00ec1248d18809b0ed4026857302e20b740138cf5006e06b435385410385009e1cc8026809b0ed416e804d006e01441c3802700dd01361da81f100d6010c00e8019035a0654404832d00ca00b402693a680a30ed40f88043005e00940d6800d040e0144353832d00ca0224aa240518a7e070a022c4ff0385010e017803f8066009201ec3b5070e013c2b9838f00de018401b4033876a004c02d806a805f06b41da800305ba050c01980b105d2365c01e802f1a7500f60a183b5065a010402c806a8067050c1da800305d2365c019832d008201641738028806706b40e18003019a) (q (ReplayFast.packedGroup 4 0xe3c0328ae3077e207c463957d0a9e070c00a86e5002100261a88058800b4c74000c1ad000a011c0098001001200d400581c3001e00dc2a086f3001a225407d8b07086e21fc00a84170055003e0e1800b001200d400086c1035a000c101805302e201946c98572801b007c0e184ff031e1bcc44c8873025e483c00a83f1084e24445cf855500f1002e0e18009006a009409580010d8200e40d6876b0d524b942b98171006d002600280472a5a070c00081ad001600dc379889510fe2264439854100121b04007811f00be009427f801f01923cdc2aa8014801700240d680010386001402380030406002c0b885730a7e1a24031952d003d002e1968445009500260e18001000a011c0d6952d001200dc029800d040e01b4067849b0ae6154c0164009831e06b400081c309fe004c002804705ba007c0048015084e244403c800b0aaa4eda004c001038606b4379889510fe150416e873d11e615cc0168395004d00060098ae3000201b438f801315c6000403688d9004a000c5178d9700d2013c2b981ad040600d4039812b038607fc28093488003004c571804f0ae6000c0d6800508de011c1da8001071e01bc1c5803d006e1e5401280150386039c3728c050a02226444a88730fea21fc004801f025e11f4166827f05d200d428b92f107ea) (ReplayFast.packedGroup 2 0x8007001a000423b8573000a00dc1c787690016050c0018201076a03041df81f100d62b8c0048040801b0004002803708ee15cc0058143001a00542a7955915c64d6c0e1400d90461f241c7853d00be068a005c005000608041da800108ee15cc0f8806b004a00dc3b48d2100b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34363 : (runProg 6 (evenMask 217) (s34363,get4 s34363 0) p34363).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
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
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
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
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [20, 33] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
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
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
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
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h56 h70 h86 h88 h90 h100 h102 h104 h106 h108 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34363 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,(R Z7357 u108 108),(R u1 Z3 1)⟩,⟨(R u15 Z766 15),(R (R Z5110 u26 26) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1798 100),Z6131,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2700,(R Z6826 u116 116),Z2700,Z2700⟩⟩,⟨⟨(R u100 Z182 100),Z3735,Z7642,(R u100 Z182 100)⟩,⟨Z986,(R Z5457 u106 106),Z986,Z986⟩,⟨Z2089,Z6310,Z2089,Z2089⟩,⟨(R u113 Z2958 113),(R Z6974 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4242 u56 56),(R (R Z7751 u104 104) u116 116),(R u65 Z450 65)⟩,⟨Z1280,(R Z5732 u106 106),Z1280,Z1280⟩,⟨Z2255,(R Z6557 u116 116),Z2255,Z2255⟩,⟨Z3192,(R Z7111 u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z648 79),(R Z4891 u56 56),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1496,Z5970,Z1496,Z1496⟩,⟨Z2479,Z6671,Z2479,Z2479⟩,⟨(R u127 Z3299 127),Z7237,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3616,(R Z7388 u108 108),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5177 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1893 u38 38),Z6168,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6868 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z238 65),Z3764,(R Z7667 u104 104),(R u65 Z238 65)⟩,⟨(R Z1046 u22 22),(R (R Z5521 u26 26) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2131 u106 106),Z6412,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6999 u70 70),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4682 u56 56),Z7768,(R (R Z509 u90 90) u106 106)⟩,⟨Z1376,Z5823,Z1376,Z1376⟩,⟨Z2330,(R Z6583 u108 108),Z2330,Z2330⟩,⟨Z3220,Z7136,Z3220,Z3220⟩⟩,⟨⟨Z693,Z4933,Z693,Z693⟩,⟨(R u86 Z1546 86),(R Z6012 u108 108),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2526 113),(R Z6707 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3355,(R Z7265 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,(R Z7448 u108 108),(R u65 Z65 65)⟩,⟨Z925,(R (R Z5231 u26 26) u90 90),Z925,Z925⟩,⟨(R u102 Z1967 102),(R Z6207 u104 104),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z6899 u70 70),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3814,Z7687,(R u79 Z334 79)⟩,⟨(R (R u86 (R Z1125 u70 70) 86) u88 88),(R (R Z5562 u26 26) u90 90),(R (R u86 (R Z1125 u70 70) 86) u88 88),(R (R u86 (R Z1125 u70 70) 86) u88 88)⟩,⟨Z2149,(R Z6467 u104 104),Z2149,Z2149⟩,⟨Z3071,(R (R (R Z7028 u70 70) u108 108) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4770 u26 26) u90 90),(R Z7819 u104 104),(R u79 Z557 79)⟩,⟨Z1414,(R (R Z5844 u56 56) u106 106),Z1414,Z1414⟩,⟨Z2361,Z6608,Z2361,Z2361⟩,⟨(R u63 Z3242 63),(R Z7171 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z723 u70 70),Z5006,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1644,(R Z6042 u70 70),Z1644,Z1644⟩,⟨(R u49 Z2544 49),(R Z6745 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3433,(R Z7287 u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3697,Z7596,(R u65 Z128 65)⟩,⟨Z970,(R Z5296 u106 106),Z970,Z970⟩,⟨Z2019,Z6256,Z2019,Z2019⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R Z6925 u70 70) u104 104),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3868,(R Z7717 u104 104),(R (R Z400 u70 70) u88 88)⟩,⟨Z1181,(R (R Z5583 u26 26) u90 90),Z1181,Z1181⟩,⟨Z2212,(R Z6522 u116 116),Z2212,Z2212⟩,⟨(R (R Z3122 u108 108) u116 116),Z7052,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z605,(R (R (R Z4819 u26 26) u90 90) u106 106),(R Z7836 u108 108),Z605⟩,⟨(R Z1443 u90 90),(R Z5860 u56 56),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u102 Z2394 102),(R Z6638 u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3262 127),Z7192,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z5051 u56 56),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1712,(R Z6080 u70 70),Z1712,Z1712⟩,⟨(R u49 Z2597 49),(R Z6776 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3496,(R Z7336 u104 104),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R Z7363 u104 104),(R u1 Z7 1)⟩,⟨(R u79 Z786 79),(R Z5135 u56 56),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1848 100),(R Z6142 u104 104),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2707 49),(R Z6834 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u100 Z187 100),Z3742,Z7648,(R u100 Z187 100)⟩,⟨Z990,(R Z5496 u56 56),Z990,Z990⟩,⟨Z2096,Z6320,Z2096,Z2096⟩,⟨Z2977,(R Z6978 u70 70),Z2977,Z2977⟩⟩,⟨⟨Z472,(R (R (R Z4409 u26 26) u56 56) u90 90),Z7755,Z472⟩,⟨(R Z1286 u90 90),Z5739,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2264 u36 36),Z6562,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3197,Z7116,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z659 79),Z4897,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1503,Z5990,Z1503,Z1503⟩,⟨(R Z2504 u104 104),(R (R Z6679 u108 108) u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3320,(R Z7245 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R Z7392 u116 116),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5186,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1900 102),Z6174,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6881 u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R Z269 u38 38),Z3771,(R Z7671 u104 104),(R Z269 u38 38)⟩,⟨(R u86 Z1053 86),(R (R (R Z5529 u26 26) u56 56) u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2137,Z6428,Z2137,Z2137⟩,⟨(R u63 Z3025 63),(R (R Z7009 u70 70) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4737 u26 26) u90 90),(R Z7780 u104 104),(R u15 Z517 15)⟩,⟨Z1392,Z5827,Z1392,Z1392⟩,⟨Z2343,Z6588,Z2343,Z2343⟩,⟨Z3224,(R Z7154 u104 104),Z3224,Z3224⟩⟩,⟨⟨Z703,(R (R Z4966 u26 26) u90 90),Z703,Z703⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6020 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6715 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3373,(R (R Z7273 u104 104) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3670,(R (R Z7469 u104 104) u108 108),Z88⟩,⟨Z948,(R Z5244 u56 56),Z948,Z948⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u104 104),Z6218,(R (R u102 (R Z1974 u70 70) 102) u104 104),(R (R u102 (R Z1974 u70 70) 102) u104 104)⟩,⟨(R u127 Z2834 127),(R Z6906 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3830,Z7693,(R u79 Z343 79)⟩,⟨Z1129,(R (R (R Z5567 u26 26) u90 90) u106 106),Z1129,Z1129⟩,⟨Z2153,(R Z6476 u108 108),Z2153,Z2153⟩,⟨Z3086,(R (R Z7034 u70 70) u116 116),Z3086,Z3086⟩⟩,⟨⟨Z581,Z4778,(R (R (R Z7824 u104 104) u108 108) u116 116),Z581⟩,⟨Z1425,(R Z5848 u106 106),Z1425,Z1425⟩,⟨(R Z2370 u38 38),Z6616,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3250 127),Z7176,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z732 15),Z5030,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1654 u88 88),(R Z6056 u70 70),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2548 49),Z6753,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3456,Z7292,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z158,Z3704,(R Z7614 u104 104),Z158⟩,⟨Z974,Z5301,Z974,Z974⟩,⟨(R Z2027 u104 104),(R Z6268 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2912,(R Z6930 u70 70),Z2912,Z2912⟩⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),Z3878,(R Z7723 u108 108),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨(R u24 Z1199 24),Z5606,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R Z2236 u108 108),Z6535,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3140 63),Z7059,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4835 u56 56),(R (R Z7843 u108 108) u116 116),(R Z614 u108 108)⟩,⟨Z1447,(R Z5867 u56 56),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6643 u104 104) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3268 63),(R Z7224 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5059 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1736 u36 36),(R Z6088 u70 70),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2633 113),(R Z6786 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3505,Z7341,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,(R (R Z7378 u104 104) u108 108),(R u1 Z18 1)⟩,⟨(R u79 Z791 79),Z5167,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z6151 u108 108),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u113 Z2732 113),(R Z6845 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3749,(R Z7653 u104 104),(R u1 Z199 1)⟩,⟨Z1010,(R Z5506 u56 56),Z1010,Z1010⟩,⟨Z2107,Z6328,Z2107,Z2107⟩,⟨(R Z2989 u26 26),(R (R Z6985 u70 70) u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4622 u106 106),(R Z7759 u108 108),(R Z483 u26 26)⟩,⟨Z1344,(R Z5750 u56 56),Z1344,Z1344⟩,⟨Z2300,Z6567,Z2300,Z2300⟩,⟨Z3209,(R Z7123 u108 108),Z3209,Z3209⟩⟩,⟨⟨Z677,(R Z4901 u56 56),Z677,Z677⟩,⟨(R u86 Z1528 86),Z5996,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2511 49),(R Z6687 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,Z7251,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,(R Z7416 u104 104),(R u1 Z40 1)⟩,⟨(R Z887 u22 22),(R (R Z5208 u26 26) u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u102 Z1907 102),Z6194,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u86 Z2788 86),(R Z6886 u70 70),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3794,(R Z7678 u108 108),(R (R Z273 u22 22) u38 38)⟩,⟨Z1063,(R (R Z5537 u26 26) u90 90),Z1063,Z1063⟩,⟨Z2141,Z6445,Z2141,Z2141⟩,⟨(R u127 Z3049 127),(R (R (R Z7019 u70 70) u104 104) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4747,(R (R Z7798 u104 104) u108 108),(R u79 Z539 79)⟩,⟨Z1400,Z5831,Z1400,Z1400⟩,⟨Z2348,Z6594,Z2348,Z2348⟩,⟨Z3228,Z7159,Z3228,Z3228⟩⟩,⟨⟨Z710,(R (R Z4973 u26 26) u90 90),Z710,Z710⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6027,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),(R (R Z6726 u70 70) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3380,(R Z7277 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3686,(R Z7479 u108 108),(R u1 Z104 1)⟩,⟨Z952,(R Z5265 u56 56),Z952,Z952⟩,⟨Z1978,Z6226,Z1978,Z1978⟩,⟨(R u127 Z2846 127),(R Z6911 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z353,Z3848,(R Z7705 u104 104),Z353⟩,⟨Z1155,(R (R Z5572 u26 26) u90 90),Z1155,Z1155⟩,⟨Z2158,Z6488,Z2158,Z2158⟩,⟨Z3091,Z7041,Z3091,Z3091⟩⟩,⟨⟨Z589,Z4782,(R Z7828 u104 104),Z589⟩,⟨Z1429,(R Z5852 u106 106),Z1429,Z1429⟩,⟨Z2377,Z6624,Z2377,Z2377⟩,⟨(R u127 Z3254 127),Z7180,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z5038 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6064 u70 70),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2572 113),(R Z6761 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3464,(R Z7300 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3718,(R Z7626 u108 108),(R Z166 u36 36)⟩,⟨Z978,Z5309,Z978,Z978⟩,⟨(R (R (R Z2051 u36 36) u38 38) u56 56),(R Z6283 u116 116),(R (R (R Z2051 u36 36) u38 38) u56 56),(R (R (R Z2051 u36 36) u38 38) u56 56)⟩,⟨(R u49 Z2932 49),(R Z6940 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3884,(R Z7727 u116 116),(R u1 Z426 1)⟩,⟨(R (R u24 (R Z1208 u22 22) 24) u56 56),Z5643,(R (R u24 (R Z1208 u22 22) 24) u56 56),(R (R u24 (R Z1208 u22 22) 24) u56 56)⟩,⟨Z2241,(R Z6543 u104 104),Z2241,Z2241⟩,⟨(R u127 Z3154 127),Z7070,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z618,(R Z4880 u56 56),(R Z7848 u108 108),Z618⟩,⟨Z1469,Z5918,Z1469,Z1469⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6651 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),Z7229,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z758,Z5069,Z758,Z758⟩,⟨Z1765,(R Z6095 u70 70),Z1765,Z1765⟩,⟨(R Z2645 u116 116),Z6818,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3524,(R Z7346 u104 104),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R Z7382 u104 104),(R u65 Z22 65)⟩,⟨Z810,(R Z5173 u106 106),Z810,Z810⟩,⟨Z1885,(R Z6159 u116 116),Z1885,Z1885⟩,⟨(R u113 Z2743 113),(R (R Z6864 u104 104) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3760,(R Z7660 u104 104),(R u1 Z213 1)⟩,⟨(R Z1020 u116 116),(R (R Z5515 u26 26) u90 90),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2122,(R Z6340 u116 116),Z2122,Z2122⟩,⟨Z3002,(R Z6993 u70 70),Z3002,Z3002⟩⟩,⟨⟨Z496,(R (R Z4661 u56 56) u106 106),(R Z7763 u116 116),Z496⟩,⟨Z1366,(R Z5819 u106 106),Z1366,Z1366⟩,⟨Z2317,(R Z6574 u104 104),Z2317,Z2317⟩,⟨Z3215,(R Z7132 u108 108),Z3215,Z3215⟩⟩,⟨⟨Z688,Z4924,Z688,Z688⟩,⟨(R u86 Z1535 86),(R Z6003 u104 104),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2521 49),Z6699,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3345,Z7255,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R Z7431 u116 116),(R u1 Z44 1)⟩,⟨(R u86 Z903 86),(R (R Z5223 u26 26) u90 90),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1923,Z6200,Z1923,Z1923⟩,⟨(R u102 Z2793 102),(R (R Z6894 u70 70) u104 104),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z314 15),Z3800,(R Z7682 u116 116),(R u15 Z314 15)⟩,⟨(R u86 Z1111 86),(R (R Z5541 u26 26) u90 90),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2145,Z6456,Z2145,Z2145⟩,⟨(R u127 Z3057 127),(R (R Z7024 u70 70) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4754 u26 26) u90 90),(R Z7802 u104 104),(R u79 Z550 79)⟩,⟨Z1404,(R Z5839 u106 106),Z1404,Z1404⟩,⟨Z2354,Z6600,Z2354,Z2354⟩,⟨(R u63 Z3237 63),(R (R Z7164 u108 108) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z719 u70 70),Z4980,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u24 Z1620 24),(R Z6034 u70 70),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u113 Z2540 113),Z6731,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3417,(R Z7283 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3691,(R Z7573 u108 108),(R u65 Z117 65)⟩,⟨Z965,(R Z5292 u106 106),Z965,Z965⟩,⟨Z2001,Z6244,Z2001,Z2001⟩,⟨(R u127 Z2852 127),(R Z6915 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u24 Z369 24),Z3860,(R (R Z7713 u104 104) u108 108),(R u24 Z369 24)⟩,⟨(R Z1176 u88 88),(R (R Z5577 u26 26) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2203,Z6504,Z2203,Z2203⟩,⟨Z3110,Z7047,Z3110,Z3110⟩⟩,⟨⟨Z594,(R Z4810 u56 56),(R Z7832 u104 104),Z594⟩,⟨Z1439,Z5856,Z1439,Z1439⟩,⟨Z2384,(R Z6631 u104 104),Z2384,Z2384⟩,⟨(R u127 Z3258 127),Z7184,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z745 79),Z5043,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6072 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2576 113),Z6769,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3489,Z7322,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3727,(R Z7636 u104 104),(R u100 Z176 100)⟩,⟨(R u24 Z982 24),(R (R (R Z5424 u26 26) u90 90) u106 106),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u56 56),Z6302,(R (R (R Z2056 u36 36) u38 38) u56 56),(R (R (R Z2056 u36 36) u38 38) u56 56)⟩,⟨(R u113 Z2947 113),(R Z6970 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4122,Z7739,(R u65 Z441 65)⟩,⟨(R Z1260 u26 26),(R Z5706 u56 56),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2248,(R Z6551 u108 108),Z2248,Z2248⟩,⟨(R u127 Z3165 127),Z7107,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4886 u56 56) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1480,Z5960,Z1480,Z1480⟩,⟨Z2465,Z6660,Z2465,Z2465⟩,⟨(R u127 Z3295 127),(R Z7233 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5103 u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1788 u36 36),Z6104,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z6822 u104 104),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3546,Z7353,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3555,(R Z7359 u116 116),(R u1 Z4 1)⟩,⟨(R u15 Z767 15),(R (R Z5111 u26 26) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1799 100),Z6132,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2701 49),Z6827,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3737,(R Z7645 u104 104),(R u100 Z183 100)⟩,⟨(R u24 Z987 24),(R Z5461 u56 56),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2090,Z6312,Z2090,Z2090⟩,⟨Z2961,(R (R Z6975 u70 70) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z452 65),Z4250,(R Z7752 u104 104),(R u65 Z452 65)⟩,⟨(R Z1282 u90 90),(R Z5734 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2258,(R Z6558 u116 116),Z2258,Z2258⟩,⟨Z3194,(R Z7113 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z656 79),Z4892,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1497,Z5972,Z1497,Z1497⟩,⟨(R (R Z2501 u104 104) u108 108),Z6672,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3300 127),(R Z7241 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,(R (R Z7389 u108 108) u116 116),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5178,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1894 u38 38),Z6169,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2775 u22 22) u56 56),(R Z6874 u108 108),(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩⟩,⟨⟨(R u65 Z239 65),Z3765,(R (R Z7668 u104 104) u108 108),(R u65 Z239 65)⟩,⟨(R Z1048 u22 22),(R (R (R Z5525 u26 26) u90 90) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2133 u106 106),Z6416,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7000 u70 70),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4694,(R (R Z7777 u104 104) u108 108),(R (R Z510 u90 90) u106 106)⟩,⟨Z1388,Z5824,Z1388,Z1388⟩,⟨Z2331,(R Z6584 u108 108),Z2331,Z2331⟩,⟨Z3221,Z7144,Z3221,Z3221⟩⟩,⟨⟨Z694,(R Z4934 u56 56),Z694,Z694⟩,⟨(R Z1549 u90 90),Z6015,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2527 113),(R Z6708 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,(R Z7267 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3665,Z7451,(R u65 Z69 65)⟩,⟨Z939,(R (R (R Z5232 u26 26) u56 56) u90 90),Z939,Z939⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6208 u104 104),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6900 u70 70),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3816,(R Z7690 u104 104),(R u79 Z335 79)⟩,⟨(R (R u86 (R Z1126 u70 70) 86) u88 88),(R (R (R Z5563 u26 26) u56 56) u90 90),(R (R u86 (R Z1126 u70 70) 86) u88 88),(R (R u86 (R Z1126 u70 70) 86) u88 88)⟩,⟨Z2150,(R Z6468 u104 104),Z2150,Z2150⟩,⟨Z3074,(R (R Z7029 u70 70) u108 108),Z3074,Z3074⟩⟩,⟨⟨Z565,Z4772,(R (R Z7820 u104 104) u116 116),Z565⟩,⟨(R Z1415 u26 26),(R Z5845 u106 106),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2364,(R Z6611 u108 108),Z2364,Z2364⟩,⟨(R u63 Z3247 63),Z7172,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z727 15),Z5008,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1645,(R Z6044 u70 70),Z1645,Z1645⟩,⟨(R u49 Z2545 49),Z6747,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3434,Z7289,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3699,Z7604,(R u65 Z129 65)⟩,⟨(R u24 Z971 24),(R Z5297 u106 106),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2022,Z6260,Z2022,Z2022⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6926 u70 70),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3873,(R Z7718 u108 108),(R (R Z401 u70 70) u104 104)⟩,⟨(R u24 Z1187 24),(R (R (R Z5584 u26 26) u56 56) u90 90),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2214,(R Z6524 u116 116),Z2214,Z2214⟩,⟨(R (R Z3123 u108 108) u116 116),Z7053,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z608,(R (R Z4822 u26 26) u90 90),Z7839,Z608⟩,⟨(R Z1444 u90 90),(R Z5863 u56 56),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R Z2397 u106 106),(R Z6639 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3263 127),(R Z7197 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z750 79),Z5052,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6083 u70 70) u108 108),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2598 49),Z6777,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3498,Z7337,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R Z7365 u108 108),(R u1 Z8 1)⟩,⟨(R u79 Z787 79),(R Z5145 u56 56),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R Z6143 u104 104),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨(R u49 Z2719 49),Z6835,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z188,Z3745,(R Z7649 u116 116),Z188⟩,⟨Z998,Z5499,Z998,Z998⟩,⟨Z2102,(R Z6322 u104 104),Z2102,Z2102⟩,⟨Z2986,(R (R Z6979 u70 70) u116 116),Z2986,Z2986⟩⟩,⟨⟨(R Z480 u26 26),(R (R (R Z4410 u26 26) u56 56) u90 90),(R Z7756 u116 116),(R Z480 u26 26)⟩,⟨Z1287,(R Z5740 u56 56),Z1287,Z1287⟩,⟨(R Z2266 u36 36),Z6563,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3200,Z7117,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z660 79),(R Z4898 u56 56),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1504,Z5991,Z1504,Z1504⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6680 u108 108) u116 116),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3321,Z7247,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R Z7395 u116 116),(R u1 Z37 1)⟩,⟨Z864,(R Z5187 u56 56),Z864,Z864⟩,⟨(R u102 Z1901 102),Z6176,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6882 u116 116),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3773,(R Z7672 u104 104),(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 Z1057 86),(R (R Z5531 u26 26) u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2138,(R Z6438 u116 116),Z2138,Z2138⟩,⟨(R u63 Z3036 63),(R (R Z7016 u70 70) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4740,(R Z7787 u108 108),(R u15 Z518 15)⟩,⟨Z1393,Z5828,Z1393,Z1393⟩,⟨Z2344,(R Z6590 u116 116),Z2344,Z2344⟩,⟨Z3225,(R (R Z7155 u104 104) u116 116),Z3225,Z3225⟩⟩,⟨⟨Z704,(R (R Z4968 u26 26) u90 90),Z704,Z704⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6022,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6719 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3375,(R Z7274 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,(R Z7470 u104 104),(R u1 Z91 1)⟩,⟨Z949,Z5245,Z949,Z949⟩,⟨(R u102 (R Z1975 u70 70) 102),Z6220,(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,⟨(R u127 Z2837 127),(R Z6907 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3842,Z7696,(R u79 Z344 79)⟩,⟨(R u24 Z1130 24),(R (R (R Z5568 u26 26) u90 90) u106 106),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2154,(R Z6482 u116 116),Z2154,Z2154⟩,⟨Z3087,(R (R Z7035 u70 70) u116 116),Z3087,Z3087⟩⟩,⟨⟨Z585,Z4779,(R (R Z7825 u104 104) u108 108),Z585⟩,⟨Z1426,(R Z5849 u106 106),Z1426,Z1426⟩,⟨Z2371,(R Z6618 u116 116),Z2371,Z2371⟩,⟨(R u127 Z3251 127),Z7177,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z734 15),Z5031,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1655,(R Z6060 u70 70),Z1655,Z1655⟩,⟨(R u49 Z2549 49),(R Z6757 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3458,Z7295,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3708,(R (R Z7615 u104 104) u116 116),(R Z163 u36 36)⟩,⟨(R u24 Z975 24),Z5303,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z2028 u104 104),Z6272,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2920 49),(R Z6934 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z406,Z3879,(R (R Z7724 u108 108) u116 116),Z406⟩,⟨(R u24 (R Z1203 u22 22) 24),(R Z5629 u56 56),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨(R Z2237 u108 108),Z6536,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3151 127),(R Z7063 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4852 u106 106),(R Z7845 u108 108),(R Z615 u108 108)⟩,⟨Z1452,(R Z5869 u56 56),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6644 u104 104) u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3270 63),Z7226,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z754 79),Z5062,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1737 u38 38),(R (R Z6090 u70 70) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2634 113),(R Z6790 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,Z7342,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3587,(R Z7379 u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z792 79),Z5168,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R Z6152 u108 108),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2733 113),Z6846,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3756,(R Z7655 u108 108),(R u1 Z200 1)⟩,⟨(R Z1017 u88 88),(R Z5507 u56 56),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2108,(R Z6332 u108 108),Z2108,Z2108⟩,⟨(R Z2990 u26 26),(R (R Z6987 u70 70) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z484 u26 26),Z4634,(R (R Z7760 u108 108) u116 116),(R Z484 u26 26)⟩,⟨Z1349,(R Z5751 u56 56),Z1349,Z1349⟩,⟨Z2312,Z6568,Z2312,Z2312⟩,⟨Z3210,Z7127,Z3210,Z3210⟩⟩,⟨⟨Z679,(R Z4902 u56 56),Z679,Z679⟩,⟨Z1529,Z5998,Z1529,Z1529⟩,⟨(R u49 Z2514 49),(R Z6688 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,(R Z7252 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,Z7422,(R u1 Z41 1)⟩,⟨(R Z888 u26 26),(R Z5215 u106 106),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1911,Z6195,Z1911,Z1911⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6889 u70 70),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3795,(R (R Z7679 u108 108) u116 116),(R u15 Z305 15)⟩,⟨Z1075,(R (R Z5538 u26 26) u90 90),Z1075,Z1075⟩,⟨Z2142,Z6447,Z2142,Z2142⟩,⟨(R u127 Z3050 127),(R (R Z7020 u70 70) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4748 u56 56),(R Z7799 u104 104),(R u79 Z543 79)⟩,⟨Z1401,Z5834,Z1401,Z1401⟩,⟨Z2349,Z6595,Z2349,Z2349⟩,⟨Z3229,Z7161,Z3229,Z3229⟩⟩,⟨⟨Z713,(R (R Z4975 u26 26) u90 90),Z713,Z713⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6028,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2536 113),(R Z6727 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3395,(R Z7278 u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z113,Z3688,(R (R Z7480 u108 108) u116 116),Z113⟩,⟨Z960,Z5266,Z960,Z960⟩,⟨Z1980,Z6228,Z1980,Z1980⟩,⟨(R u127 Z2847 127),(R (R Z6912 u70 70) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u24 Z359 24),Z3849,(R Z7707 u108 108),(R u24 Z359 24)⟩,⟨Z1167,(R (R Z5573 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2162,Z6492,Z2162,Z2162⟩,⟨Z3094,Z7042,Z3094,Z3094⟩⟩,⟨⟨Z590,Z4783,(R Z7829 u104 104),Z590⟩,⟨Z1430,Z5853,Z1430,Z1430⟩,⟨Z2378,Z6627,Z2378,Z2378⟩,⟨(R u127 Z3255 127),(R Z7181 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5039 u56 56) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6066 u70 70),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2573 113),Z6764,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3465,(R Z7302 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3719,Z7629,(R Z167 u36 36)⟩,⟨Z979,(R Z5310 u56 56),Z979,Z979⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6284 u116 116),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2940 113),(R (R Z6941 u70 70) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3885,Z7728,(R u65 Z434 65)⟩,⟨Z1235,(R Z5647 u56 56),Z1235,Z1235⟩,⟨Z2243,(R Z6544 u104 104),Z2243,Z2243⟩,⟨(R u127 Z3162 127),(R Z7075 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4883 u106 106),(R Z7852 u116 116),(R u15 Z620 15)⟩,⟨Z1470,(R Z5942 u116 116),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6652 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),Z7230,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z5070 u56 56),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1783,(R Z6096 u70 70),Z1783,Z1783⟩,⟨Z2656,Z6819,Z2656,Z2656⟩,⟨Z3525,(R Z7348 u108 108),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R Z7383 u108 108),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5174 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1886,(R Z6160 u116 116),Z1886,Z1886⟩,⟨(R u113 Z2745 113),(R Z6865 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R Z7662 u108 108),(R u65 Z232 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5516 u26 26) u90 90),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2125,Z6344,Z2125,Z2125⟩,⟨(R Z3012 u106 106),(R (R Z6994 u70 70) u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4662 u56 56) u106 106),Z7765,(R Z506 u90 90)⟩,⟨Z1369,(R (R Z5820 u56 56) u106 106),Z1369,Z1369⟩,⟨Z2318,(R Z6575 u104 104),Z2318,Z2318⟩,⟨Z3216,Z7133,Z3216,Z3216⟩⟩,⟨⟨Z689,Z4926,Z689,Z689⟩,⟨Z1536,(R Z6004 u104 104),Z1536,Z1536⟩,⟨(R u49 Z2522 49),Z6700,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3351,Z7256,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,Z7433,(R u1 Z45 1)⟩,⟨(R Z914 u90 90),(R (R Z5224 u26 26) u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u102 Z1955 102),Z6202,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u86 Z2794 86),(R Z6895 u70 70),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u15 Z320 15),Z3810,Z7684,(R u15 Z320 15)⟩,⟨(R u86 Z1120 86),(R (R (R Z5559 u26 26) u90 90) u106 106),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2146,Z6460,Z2146,Z2146⟩,⟨(R u127 Z3061 127),(R Z7025 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4761 u106 106),(R Z7808 u108 108),(R u79 Z551 79)⟩,⟨Z1411,(R (R Z5840 u56 56) u106 106),Z1411,Z1411⟩,⟨Z2355,(R Z6602 u104 104),Z2355,Z2355⟩,⟨(R u63 Z3238 63),(R Z7165 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z720,(R Z4988 u56 56),Z720,Z720⟩,⟨(R u24 Z1621 24),(R Z6036 u70 70),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2541,Z6732,Z2541,Z2541⟩,⟨Z3418,(R (R Z7284 u108 108) u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3692,Z7577,(R u65 Z118 65)⟩,⟨Z966,(R Z5293 u106 106),Z966,Z966⟩,⟨Z2002,Z6248,Z2002,Z2002⟩,⟨Z2855,(R Z6916 u70 70),Z2855,Z2855⟩⟩,⟨⟨(R u24 Z372 24),Z3861,(R Z7714 u104 104),(R u24 Z372 24)⟩,⟨(R Z1177 u88 88),(R (R (R Z5578 u26 26) u56 56) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2204,(R Z6506 u104 104),Z2204,Z2204⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7048 u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z599,(R (R Z4813 u26 26) u90 90),(R Z7833 u108 108),Z599⟩,⟨Z1440,(R Z5857 u56 56),Z1440,Z1440⟩,⟨(R u102 Z2388 102),(R Z6632 u104 104),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3259 127),(R Z7185 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z5044 u56 56),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6074 u70 70) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2577 113),(R Z6772 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3491,Z7331,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3729,(R Z7638 u108 108),(R u100 Z177 100)⟩,⟨(R u24 Z983 24),(R (R (R Z5428 u26 26) u56 56) u90 90),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2083,Z6304,Z2083,Z2083⟩,⟨(R u113 Z2953 113),(R Z6971 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4174,(R Z7741 u104 104),(R u65 Z446 65)⟩,⟨Z1273,Z5726,Z1273,Z1273⟩,⟨Z2249,(R Z6552 u108 108),Z2249,Z2249⟩,⟨(R u127 Z3166 127),Z7108,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4887 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1491,Z5962,Z1491,Z1491⟩,⟨Z2471,(R Z6663 u116 116),Z2471,Z2471⟩,⟨(R u127 Z3296 127),Z7234,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5104 u26 26) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1789 u36 36),Z6108,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2671 u36 36),Z6823,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3547,Z7354,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3557,Z7360,(R u1 Z5 1)⟩,⟨(R u15 Z768 15),(R (R (R Z5112 u26 26) u56 56) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1800 100),Z6136,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2705 49),Z6828,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3739,Z7646,(R u100 Z185 100)⟩,⟨(R u24 Z988 24),(R Z5485 u56 56),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2093,Z6314,Z2093,Z2093⟩,⟨Z2965,(R Z6976 u70 70),Z2965,Z2965⟩⟩,⟨⟨Z455,(R (R Z4314 u26 26) u90 90),(R Z7753 u104 104),Z455⟩,⟨(R Z1283 u90 90),(R (R Z5735 u56 56) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2261,(R Z6559 u116 116),Z2261,Z2261⟩,⟨Z3195,Z7114,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z657 79),Z4894,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1499,Z5980,Z1499,Z1499⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6675 u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3317,(R Z7243 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R Z7390 u108 108),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5179,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1896 u38 38),Z6171,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R Z6875 u108 108) u116 116),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R Z244 u70 70),Z3767,(R Z7669 u104 104),(R Z244 u70 70)⟩,⟨(R u86 Z1051 86),(R (R Z5526 u26 26) u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2134 u106 106),(R Z6423 u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z7002 u70 70) u104 104),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4710 u56 56),(R Z7778 u104 104),(R (R Z511 u90 90) u106 106)⟩,⟨Z1389,(R Z5825 u56 56),Z1389,Z1389⟩,⟨Z2338,Z6586,Z2338,Z2338⟩,⟨Z3222,Z7151,Z3222,Z3222⟩⟩,⟨⟨Z695,Z4935,Z695,Z695⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6016,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),Z6712,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,(R Z7269 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3666,Z7464,(R u65 Z70 65)⟩,⟨Z940,(R (R Z5234 u26 26) u90 90),Z940,Z940⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u104 104),Z6212,(R (R u102 (R Z1972 u70 70) 102) u104 104),(R (R u102 (R Z1972 u70 70) 102) u104 104)⟩,⟨(R u63 Z2824 63),(R Z6901 u70 70),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3817,Z7691,(R u79 Z340 79)⟩,⟨(R u86 (R Z1127 u70 70) 86),(R (R Z5565 u26 26) u90 90),(R u86 (R Z1127 u70 70) 86),(R u86 (R Z1127 u70 70) 86)⟩,⟨Z2151,Z6472,Z2151,Z2151⟩,⟨Z3079,(R (R Z7030 u70 70) u108 108),Z3079,Z3079⟩⟩,⟨⟨Z579,Z4773,(R Z7821 u104 104),Z579⟩,⟨(R Z1418 u26 26),(R Z5846 u106 106),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2367,(R Z6612 u108 108),Z2367,Z2367⟩,⟨(R u127 Z3248 127),Z7173,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z5009 u56 56),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1648,(R Z6052 u70 70),Z1648,Z1648⟩,⟨(R u49 Z2546 49),Z6748,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3437,(R Z7290 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3701,Z7611,(R u65 Z130 65)⟩,⟨Z972,Z5299,Z972,Z972⟩,⟨(R Z2024 u104 104),Z6264,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R Z6927 u70 70) u108 108),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),Z3874,Z7719,(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨(R u24 Z1188 24),(R (R (R Z5585 u26 26) u56 56) u90 90),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2230,Z6528,Z2230,Z2230⟩,⟨(R u63 Z3127 63),Z7056,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z612,(R (R (R Z4823 u26 26) u56 56) u90 90),(R Z7841 u116 116),Z612⟩,⟨Z1445,Z5864,Z1445,Z1445⟩,⟨Z2401,(R Z6640 u104 104),Z2401,Z2401⟩,⟨(R u63 Z3265 63),(R Z7199 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z5054 u56 56),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6084 u70 70) u108 108),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2610 49),Z6778,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3500,(R Z7338 u108 108),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3578,(R Z7374 u116 116),(R u1 Z9 1)⟩,⟨(R u79 Z788 79),(R Z5165 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z6144 u104 104),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u113 Z2727 113),(R Z6836 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z194,Z3746,Z7651,Z194⟩,⟨Z999,(R Z5500 u56 56),Z999,Z999⟩,⟨Z2104,(R Z6323 u104 104),Z2104,Z2104⟩,⟨(R Z2987 u26 26),(R Z6980 u70 70),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z481,(R (R (R Z4411 u26 26) u56 56) u90 90),Z7757,Z481⟩,⟨Z1341,(R Z5744 u56 56),Z1341,Z1341⟩,⟨(R Z2267 u36 36),Z6564,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3201,Z7118,Z3201,Z3201⟩⟩,⟨⟨Z669,Z4899,Z669,Z669⟩,⟨Z1510,Z5992,Z1510,Z1510⟩,⟨(R u49 Z2509 49),(R Z6683 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3322,Z7249,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R Z7396 u116 116),(R u1 Z38 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z5189,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u102 Z1905 102),Z6186,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2782 102),(R Z6884 u70 70),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3774,(R Z7673 u108 108),(R (R Z271 u22 22) u38 38)⟩,⟨(R u86 Z1058 86),(R (R (R Z5535 u26 26) u90 90) u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2139,(R Z6440 u116 116),Z2139,Z2139⟩,⟨(R u63 Z3037 63),(R (R (R Z7017 u70 70) u104 104) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4744 u106 106),(R (R Z7788 u108 108) u116 116),(R u15 Z519 15)⟩,⟨Z1394,(R Z5829 u56 56),Z1394,Z1394⟩,⟨Z2345,(R Z6591 u116 116),Z2345,Z2345⟩,⟨Z3226,(R Z7157 u104 104),Z3226,Z3226⟩⟩,⟨⟨Z707,(R (R Z4971 u26 26) u90 90),Z707,Z707⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6023,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2532 113),(R Z6720 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3376,(R (R Z7275 u104 104) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3682,(R (R Z7471 u104 104) u116 116),(R u1 Z92 1)⟩,⟨Z950,Z5247,Z950,Z950⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u104 104),(R Z6222 u116 116),(R (R u102 (R Z1976 u70 70) 102) u104 104),(R (R u102 (R Z1976 u70 70) 102) u104 104)⟩,⟨(R u127 Z2840 127),(R Z6909 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3843,(R Z7698 u104 104),(R u79 Z346 79)⟩,⟨(R u24 Z1135 24),(R (R (R (R Z5569 u26 26) u56 56) u90 90) u106 106),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2155,(R Z6483 u116 116),Z2155,Z2155⟩,⟨Z3088,(R Z7036 u70 70),Z3088,Z3088⟩⟩,⟨⟨Z586,Z4780,(R (R Z7826 u104 104) u108 108),Z586⟩,⟨Z1427,(R (R Z5850 u56 56) u106 106),Z1427,Z1427⟩,⟨(R Z2372 u38 38),(R Z6620 u116 116),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3252 127),Z7178,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z5033 u56 56),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1656 u88 88),(R Z6062 u70 70),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2550 49),(R Z6759 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3460,Z7297,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3710,(R Z7616 u104 104),(R Z164 u36 36)⟩,⟨(R u24 Z976 24),(R Z5307 u56 56),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2029,(R Z6276 u108 108),Z2029,Z2029⟩,⟨(R u49 Z2921 49),(R Z6936 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3880,(R Z7725 u108 108),(R u1 Z414 1)⟩,⟨(R (R u24 (R Z1204 u22 22) 24) u56 56),(R (R Z5635 u56 56) u106 106),(R (R u24 (R Z1204 u22 22) 24) u56 56),(R (R u24 (R Z1204 u22 22) 24) u56 56)⟩,⟨(R Z2238 u108 108),Z6539,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3152 127),(R Z7065 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4856 u56 56),(R (R Z7846 u108 108) u116 116),(R Z616 u108 108)⟩,⟨Z1453,(R Z5878 u70 70),Z1453,Z1453⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6647 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3271 63),Z7227,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z5066 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z6092 u70 70) u116 116),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2635 113),(R Z6811 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3519,Z7343,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R (R Z7380 u104 104) u116 116),(R u65 Z20 65)⟩,⟨(R u79 Z793 79),(R Z5169 u56 56),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),Z6155,(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2738 113),(R Z6856 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3758,Z7658,(R u1 Z201 1)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z5510 u26 26) u90 90),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2109,Z6336,Z2109,Z2109⟩,⟨(R Z2991 u26 26),(R Z6988 u70 70),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4637 u56 56),(R Z7761 u108 108),(R Z485 u26 26)⟩,⟨Z1350,(R Z5817 u106 106),Z1350,Z1350⟩,⟨Z2313,Z6570,Z2313,Z2313⟩,⟨Z3212,(R Z7130 u104 104),Z3212,Z3212⟩⟩,⟨⟨Z682,(R Z4918 u56 56),Z682,Z682⟩,⟨Z1530,Z6000,Z1530,Z1530⟩,⟨(R u49 Z2515 49),(R Z6692 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,Z7253,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,(R Z7427 u104 104),(R u1 Z42 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5219 u56 56),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1913,Z6196,Z1913,Z1913⟩,⟨(R u102 Z2791 102),(R Z6890 u70 70),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3797,(R Z7680 u108 108),(R u15 Z308 15)⟩,⟨(R u86 Z1107 86),(R (R (R Z5539 u26 26) u56 56) u90 90),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2143,Z6448,Z2143,Z2143⟩,⟨(R u127 Z3051 127),(R (R Z7021 u70 70) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4749,(R (R Z7800 u104 104) u116 116),(R u79 Z544 79)⟩,⟨Z1402,(R Z5835 u56 56),Z1402,Z1402⟩,⟨Z2351,Z6596,Z2351,Z2351⟩,⟨(R u63 Z3232 63),Z7162,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z716,(R (R (R Z4976 u26 26) u56 56) u90 90),Z716,Z716⟩,⟨Z1606,(R Z6030 u70 70),Z1606,Z1606⟩,⟨(R u113 Z2537 113),(R (R Z6728 u70 70) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3412,Z7279,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3689,Z7488,(R u65 Z115 65)⟩,⟨Z961,Z5267,Z961,Z961⟩,⟨Z1989,Z6232,Z1989,Z1989⟩,⟨(R u127 Z2849 127),(R Z6913 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u24 Z365 24),Z3854,Z7708,(R u24 Z365 24)⟩,⟨Z1168,(R (R (R Z5574 u26 26) u56 56) u90 90),Z1168,Z1168⟩,⟨Z2189,Z6494,Z2189,Z2189⟩,⟨Z3096,Z7043,Z3096,Z3096⟩⟩,⟨⟨Z591,(R (R Z4799 u26 26) u90 90),(R (R Z7830 u104 104) u116 116),Z591⟩,⟨Z1437,(R Z5854 u56 56),Z1437,Z1437⟩,⟨(R u102 Z2382 102),Z6628,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3256 127),Z7182,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5040 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6068 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2574 113),Z6767,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3467,(R Z7304 u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z173,Z3725,(R Z7631 u116 116),Z173⟩,⟨Z980,(R Z5311 u56 56),Z980,Z980⟩,⟨(R (R (R Z2053 u36 36) u38 38) u56 56),Z6288,(R (R (R Z2053 u36 36) u38 38) u56 56),(R (R (R Z2053 u36 36) u38 38) u56 56)⟩,⟨(R u113 Z2943 113),(R (R Z6943 u70 70) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3886,Z7729,(R u65 Z437 65)⟩,⟨(R Z1257 u26 26),(R Z5650 u56 56),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2245,Z6547,Z2245,Z2245⟩,⟨(R u127 Z3163 127),(R Z7077 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4884 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1471,(R Z5954 u70 70),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6655 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),(R Z7231 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z760 15),Z5072,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1785,(R Z6099 u70 70),Z1785,Z1785⟩,⟨(R (R Z2668 u36 36) u56 56),Z6820,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3536,(R Z7350 u116 116),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R Z7385 u116 116),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5175 u56 56) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1887,Z6164,Z1887,Z1887⟩,⟨Z2750,(R (R Z6866 u104 104) u116 116),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z233 65),Z3762,(R Z7664 u116 116),(R u65 Z233 65)⟩,⟨(R (R Z1022 u88 88) u116 116),(R (R (R Z5518 u26 26) u56 56) u90 90),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2128,Z6348,Z2128,Z2128⟩,⟨(R Z3013 u90 90),(R (R Z6996 u70 70) u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z507 u106 106),Z4678,(R Z7766 u116 116),(R Z507 u106 106)⟩,⟨Z1371,(R Z5821 u106 106),Z1371,Z1371⟩,⟨Z2319,(R Z6576 u104 104),Z2319,Z2319⟩,⟨Z3218,(R Z7134 u116 116),Z3218,Z3218⟩⟩,⟨⟨Z690,(R Z4930 u106 106),Z690,Z690⟩,⟨(R u86 Z1540 86),Z6008,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2524 49),(R Z6702 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,(R Z7258 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R Z7439 u108 108),(R u65 Z63 65)⟩,⟨Z917,(R (R (R Z5228 u26 26) u90 90) u106 106),Z917,Z917⟩,⟨(R u102 Z1956 102),Z6204,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R (R Z6896 u70 70) u108 108),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3811,(R Z7685 u116 116),(R u79 Z328 79)⟩,⟨(R (R u86 (R Z1123 u70 70) 86) u88 88),(R (R Z5560 u26 26) u90 90),(R (R u86 (R Z1123 u70 70) 86) u88 88),(R (R u86 (R Z1123 u70 70) 86) u88 88)⟩,⟨Z2147,Z6464,Z2147,Z2147⟩,⟨(R u127 Z3062 127),(R Z7026 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4763,(R (R Z7809 u108 108) u116 116),(R u79 Z555 79)⟩,⟨Z1412,(R Z5841 u106 106),Z1412,Z1412⟩,⟨Z2358,(R Z6603 u104 104),Z2358,Z2358⟩,⟨(R u63 Z3239 63),(R Z7166 u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z721 u70 70),Z4989,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u24 Z1624 24),(R Z6038 u70 70),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2542 49),Z6736,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,(R Z7285 u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3694,Z7587,(R u65 Z126 65)⟩,⟨Z967,(R Z5294 u106 106),Z967,Z967⟩,⟨Z2003,Z6249,Z2003,Z2003⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6920 u70 70),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u24 Z373 24),Z3863,(R (R Z7715 u104 104) u116 116),(R u24 Z373 24)⟩,⟨(R Z1179 u88 88),(R (R Z5580 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2210,(R Z6507 u104 104),Z2210,Z2210⟩,⟨(R Z3119 u116 116),Z7049,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z602,(R (R Z4814 u26 26) u90 90),(R (R Z7834 u108 108) u116 116),Z602⟩,⟨(R Z1441 u90 90),Z5858,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u102 Z2389 102),(R (R Z6635 u104 104) u108 108),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3260 127),Z7186,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z747 79),Z5045,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6075 u70 70) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2593 u116 116),(R Z6774 u108 108),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3493,Z7332,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z179,Z3730,Z7639,Z179⟩,⟨Z984,(R Z5440 u56 56),Z984,Z984⟩,⟨Z2084,Z6308,Z2084,Z2084⟩,⟨(R u113 Z2955 113),(R Z6972 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4206,(R Z7743 u108 108),(R u65 Z447 65)⟩,⟨Z1274,Z5727,Z1274,Z1274⟩,⟨Z2252,Z6555,Z2252,Z2252⟩,⟨Z3175,Z7109,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z646 79),(R Z4888 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1494,Z5964,Z1494,Z1494⟩,⟨Z2477,(R Z6664 u116 116),Z2477,Z2477⟩,⟨(R u127 Z3297 127),(R Z7235 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5108 u26 26) u90 90) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1796 100),Z6112,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z6824 u108 108),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3550,(R Z7355 u104 104),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3560,Z7361,(R u1 Z6 1)⟩,⟨(R u79 Z785 79),(R (R Z5114 u26 26) u90 90),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1817,Z6140,Z1817,Z1817⟩,⟨(R u49 Z2706 49),(R Z6832 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3741,(R Z7647 u108 108),(R u100 Z186 100)⟩,⟨(R u24 Z989 24),(R (R Z5491 u56 56) u106 106),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2095,Z6318,Z2095,Z2095⟩,⟨Z2968,(R (R Z6977 u70 70) u108 108),Z2968,Z2968⟩⟩,⟨⟨Z459,(R (R Z4380 u26 26) u90 90),(R Z7754 u108 108),Z459⟩,⟨(R Z1285 u90 90),Z5738,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2263 u36 36),(R Z6560 u116 116),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3196,(R Z7115 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z658 79),(R Z4895 u56 56),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1500,Z5984,Z1500,Z1500⟩,⟨(R Z2503 u108 108),(R Z6676 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3318,Z7244,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3620,(R Z7391 u108 108),Z35⟩,⟨(R u113 (R u65 Z856 65) 113),Z5183,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1899 102),Z6172,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z6878 u116 116),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R Z268 u22 22),Z3769,(R (R Z7670 u104 104) u116 116),(R Z268 u22 22)⟩,⟨(R u86 Z1052 86),(R (R Z5528 u26 26) u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2135,(R Z6424 u104 104),Z2135,Z2135⟩,⟨(R u63 Z3024 63),(R (R Z7006 u70 70) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4734,(R (R Z7779 u104 104) u116 116),(R u15 Z513 15)⟩,⟨Z1390,Z5826,Z1390,Z1390⟩,⟨Z2342,Z6587,Z2342,Z2342⟩,⟨Z3223,(R (R Z7153 u104 104) u108 108),Z3223,Z3223⟩⟩,⟨⟨Z697,(R Z4963 u56 56),Z697,Z697⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6018 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),(R Z6713 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3372,(R Z7272 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3668,(R Z7468 u104 104),(R u65 Z71 65)⟩,⟨Z941,Z5236,Z941,Z941⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),(R Z6216 u108 108),(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,⟨(R u63 Z2826 63),(R Z6905 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3823,(R Z7692 u108 108),(R u79 Z341 79)⟩,⟨(R (R u86 (R Z1128 u70 70) 86) u88 88),(R (R (R Z5566 u26 26) u90 90) u106 106),(R (R u86 (R Z1128 u70 70) 86) u88 88),(R (R u86 (R Z1128 u70 70) 86) u88 88)⟩,⟨Z2152,(R Z6474 u108 108),Z2152,Z2152⟩,⟨Z3085,(R (R Z7031 u70 70) u116 116),Z3085,Z3085⟩⟩,⟨⟨Z580,(R Z4777 u106 106),(R (R Z7823 u104 104) u108 108),Z580⟩,⟨(R Z1420 u26 26),(R (R Z5847 u56 56) u106 106),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R Z2369 u38 38),Z6615,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3249 127),Z7175,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z731 15),Z5010,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1653 u88 88),(R Z6054 u70 70),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2547 49),Z6752,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,(R Z7291 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3703,(R (R Z7613 u104 104) u108 108),Z141⟩,⟨Z973,(R Z5300 u56 56),Z973,Z973⟩,⟨(R Z2025 u104 104),(R Z6266 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R Z6929 u70 70) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),Z3875,Z7722,(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨(R u24 Z1190 24),(R Z5605 u56 56),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2235,Z6534,Z2235,Z2235⟩,⟨(R u63 Z3128 63),Z7058,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4825 u26 26) u90 90),Z7842,(R Z613 u108 108)⟩,⟨(R Z1446 u90 90),Z5865,(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6642 u104 104) u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3267 63),(R Z7220 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z5055 u56 56),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6087 u70 70),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2632 113),Z6781,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3501,(R Z7340 u116 116),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3579,(R Z7377 u104 104),(R u1 Z12 1)⟩,⟨(R u79 Z790 79),Z5166,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6148,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u113 Z2731 113),(R Z6841 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3747,Z7652,(R u1 Z195 1)⟩,⟨Z1004,(R Z5503 u56 56),Z1004,Z1004⟩,⟨Z2105,(R Z6324 u104 104),Z2105,Z2105⟩,⟨(R Z2988 u26 26),(R Z6981 u70 70),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4542 u56 56),Z7758,(R Z482 u26 26)⟩,⟨Z1343,(R Z5747 u56 56),Z1343,Z1343⟩,⟨Z2295,Z6566,Z2295,Z2295⟩,⟨Z3208,(R Z7121 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z671,Z4900,Z671,Z671⟩,⟨Z1516,Z5994,Z1516,Z1516⟩,⟨(R u49 Z2510 49),(R Z6684 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,(R Z7250 u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,Z7397,(R u1 Z39 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z5191 u56 56),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u102 Z1906 102),Z6190,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u86 Z2783 86),(R Z6885 u70 70),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3793,Z7677,(R (R Z272 u22 22) u38 38)⟩,⟨(R u86 Z1059 86),(R (R Z5536 u26 26) u90 90),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2140,Z6444,Z2140,Z2140⟩,⟨(R u127 Z3045 127),(R (R Z7018 u70 70) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4745,Z7796,(R u15 Z531 15)⟩,⟨Z1399,Z5830,Z1399,Z1399⟩,⟨Z2347,(R Z6592 u116 116),Z2347,Z2347⟩,⟨Z3227,(R Z7158 u108 108),Z3227,Z3227⟩⟩,⟨⟨Z709,(R (R (R Z4972 u26 26) u90 90) u106 106),Z709,Z709⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6024,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2533 113),(R (R Z6724 u70 70) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3378,(R Z7276 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,(R Z7473 u104 104),(R u1 Z100 1)⟩,⟨Z951,(R Z5261 u106 106),Z951,Z951⟩,⟨Z1977,(R Z6224 u116 116),Z1977,Z1977⟩,⟨(R u127 Z2841 127),(R (R Z6910 u70 70) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z349,Z3847,(R Z7700 u108 108),Z349⟩,⟨(R u24 Z1136 24),(R (R (R Z5571 u26 26) u90 90) u106 106),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2156,Z6486,Z2156,Z2156⟩,⟨Z3089,Z7037,Z3089,Z3089⟩⟩,⟨⟨Z588,(R Z4781 u56 56),(R (R Z7827 u104 104) u116 116),Z588⟩,⟨Z1428,(R (R Z5851 u56 56) u106 106),Z1428,Z1428⟩,⟨(R u102 Z2376 102),Z6623,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3253 127),Z7179,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z5037 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1657 u88 88),(R Z6063 u70 70),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2551 49),Z6760,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3463,Z7298,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3716,(R Z7617 u104 104),(R Z165 u36 36)⟩,⟨(R u24 Z977 24),Z5308,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2039,Z6280,Z2039,Z2039⟩,⟨(R u49 Z2930 49),(R (R Z6939 u70 70) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3881,(R Z7726 u108 108),(R u1 Z415 1)⟩,⟨(R (R u24 (R Z1205 u22 22) 24) u56 56),(R Z5640 u56 56),(R (R u24 (R Z1205 u22 22) 24) u56 56),(R (R u24 (R Z1205 u22 22) 24) u56 56)⟩,⟨(R Z2240 u108 108),Z6540,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3153 127),Z7067,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z617 u108 108),Z4857,(R (R Z7847 u108 108) u116 116),(R Z617 u108 108)⟩,⟨Z1468,Z5890,Z1468,Z1468⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6648 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3274 63),Z7228,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z757 79),Z5068,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z6094 u70 70),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2636 113),Z6817,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3521,Z7344,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R Z7381 u104 104),(R u65 Z21 65)⟩,⟨(R u79 Z794 79),(R Z5172 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1871,Z6156,Z1871,Z1871⟩,⟨(R u113 Z2739 113),(R Z6863 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3759,Z7659,(R u1 Z206 1)⟩,⟨(R (R Z1019 u88 88) u116 116),(R (R (R Z5514 u26 26) u90 90) u106 106),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2121,(R Z6338 u116 116),Z2121,Z2121⟩,⟨Z2992,(R (R Z6989 u70 70) u116 116),Z2992,Z2992⟩⟩,⟨⟨Z486,(R Z4658 u106 106),(R Z7762 u108 108),Z486⟩,⟨Z1364,(R Z5818 u106 106),Z1364,Z1364⟩,⟨Z2316,Z6572,Z2316,Z2316⟩,⟨Z3213,Z7131,Z3213,Z3213⟩⟩,⟨⟨Z685,(R (R Z4923 u26 26) u90 90),Z685,Z685⟩,⟨(R u86 Z1534 86),(R Z6002 u104 104),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2518 49),Z6695,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3328,(R Z7254 u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R Z7429 u108 108),(R u1 Z43 1)⟩,⟨(R u86 Z902 86),(R (R Z5222 u26 26) u90 90),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z1917,Z6198,Z1917,Z1917⟩,⟨(R u86 Z2792 86),(R Z6893 u70 70),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u15 Z309 15),Z3799,(R Z7681 u108 108),(R u15 Z309 15)⟩,⟨(R u86 Z1109 86),(R (R Z5540 u26 26) u90 90),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2144,Z6454,Z2144,Z2144⟩,⟨(R u127 Z3056 127),(R (R Z7022 u70 70) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4751,(R Z7801 u104 104),(R u79 Z545 79)⟩,⟨Z1403,(R Z5838 u106 106),Z1403,Z1403⟩,⟨Z2352,Z6599,Z2352,Z2352⟩,⟨(R u63 Z3235 63),(R Z7163 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z4977 u26 26) u90 90),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u24 Z1617 24),(R Z6032 u70 70),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2538 113),(R Z6729 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3413,(R Z7280 u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3690,(R Z7571 u104 104),(R u65 Z116 65)⟩,⟨Z964,(R Z5289 u56 56),Z964,Z964⟩,⟨Z1990,Z6236,Z1990,Z1990⟩,⟨(R u127 Z2850 127),(R (R Z6914 u70 70) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z366,Z3858,(R Z7712 u104 104),Z366⟩,⟨Z1171,(R (R Z5576 u26 26) u90 90),Z1171,Z1171⟩,⟨Z2191,Z6496,Z2191,Z2191⟩,⟨Z3101,(R Z7046 u104 104),Z3101,Z3101⟩⟩,⟨⟨Z593,(R Z4806 u106 106),(R (R Z7831 u104 104) u116 116),Z593⟩,⟨Z1438,Z5855,Z1438,Z1438⟩,⟨(R u102 Z2383 102),(R Z6630 u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3257 127),(R Z7183 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z744 79),Z5042,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6070 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2575 113),Z6768,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3488,Z7306,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3726,Z7632,(R u100 Z174 100)⟩,⟨(R u24 Z981 24),(R (R Z5420 u26 26) u90 90),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R (R Z2055 u36 36) u56 56),Z6292,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u113 Z2946 113),(R (R Z6964 u70 70) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4110 u56 56),(R Z7731 u116 116),(R u65 Z440 65)⟩,⟨(R Z1259 u26 26),(R Z5660 u56 56),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2246,Z6548,Z2246,Z2246⟩,⟨(R u127 Z3164 127),Z7081,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4885 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1478,(R Z5956 u70 70),Z1478,Z1478⟩,⟨Z2454,(R Z6656 u108 108),Z2454,Z2454⟩,⟨(R u127 Z3294 127),Z7232,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z5099 u56 56),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1786 u36 36),(R Z6100 u70 70),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2669 u56 56),Z6821,(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3545,Z7351,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,Z7387,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5176 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1892 u38 38),Z6167,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2753,(R Z6867 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z237 65),Z3763,Z7666,(R u65 Z237 65)⟩,⟨Z1023,(R (R Z5519 u26 26) u90 90),Z1023,Z1023⟩,⟨(R Z2130 u106 106),Z6410,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z6998 u70 70) u116 116),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4681 u56 56),(R Z7767 u116 116),(R (R Z508 u90 90) u106 106)⟩,⟨Z1375,(R Z5822 u106 106),Z1375,Z1375⟩,⟨Z2326,Z6580,Z2326,Z2326⟩,⟨Z3219,Z7135,Z3219,Z3219⟩⟩,⟨⟨Z691,Z4931,Z691,Z691⟩,⟨(R u86 Z1541 86),(R Z6011 u108 108),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2525 113),(R Z6704 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3353,(R Z7260 u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,(R Z7446 u104 104),(R u65 Z64 65)⟩,⟨Z922,(R (R Z5229 u26 26) u90 90),Z922,Z922⟩,⟨(R u102 Z1958 102),(R Z6206 u104 104),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u86 Z2797 86),(R Z6897 u70 70),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u79 Z331 79),Z3813,(R Z7686 u116 116),(R u79 Z331 79)⟩,⟨(R (R u86 Z1124 86) u88 88),(R (R Z5561 u26 26) u90 90),(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨Z2148,(R Z6465 u104 104),Z2148,Z2148⟩,⟨(R u127 Z3063 127),(R (R Z7027 u70 70) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4765 u56 56),(R (R Z7818 u104 104) u108 108),(R u79 Z556 79)⟩,⟨Z1413,(R Z5843 u106 106),Z1413,Z1413⟩,⟨Z2360,(R Z6604 u104 104),Z2360,Z2360⟩,⟨(R u63 Z3241 63),Z7169,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z722 u70 70),(R Z4999 u56 56),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1629,(R Z6040 u70 70),Z1629,Z1629⟩,⟨(R u49 Z2543 49),(R Z6743 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3432,(R Z7286 u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3696,Z7595,(R u65 Z127 65)⟩,⟨Z969,(R (R Z5295 u56 56) u106 106),Z969,Z969⟩,⟨Z2016,Z6251,Z2016,Z2016⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6922 u70 70),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z375,Z3866,(R Z7716 u104 104),Z375⟩,⟨(R Z1180 u88 88),(R (R (R Z5581 u26 26) u56 56) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2211,(R Z6508 u104 104),Z2211,Z2211⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7050 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z603,(R (R Z4815 u26 26) u90 90),(R Z7835 u108 108),Z603⟩,⟨(R Z1442 u90 90),Z5859,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2390,(R (R Z6636 u104 104) u108 108),Z2390,Z2390⟩,⟨(R u127 Z3261 127),Z7187,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z748 79),Z5047,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6076 u70 70) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,Z6775,Z2594,Z2594⟩,⟨Z3495,Z7333,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3733,(R Z7640 u116 116),(R u100 Z180 100)⟩,⟨Z985,(R Z5451 u56 56),Z985,Z985⟩,⟨Z2086,Z6309,Z2086,Z2086⟩,⟨(R u113 Z2956 113),(R Z6973 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4238,(R (R Z7749 u104 104) u108 108),(R u65 Z449 65)⟩,⟨Z1277,(R Z5729 u56 56),Z1277,Z1277⟩,⟨Z2254,Z6556,Z2254,Z2254⟩,⟨Z3177,Z7110,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z647 79),Z4890,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1495,Z5968,Z1495,Z1495⟩,⟨Z2478,Z6668,Z2478,Z2478⟩,⟨(R u127 Z3298 127),Z7236,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5109 u26 26) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1797 100),Z6128,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6825,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3551,Z7356,Z3551,Z3551⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34363 ok34363)
