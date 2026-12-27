import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s39142 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 891806189405683724) (lf 57349)) (node (lf 100617059360903) (lf 963877535123947578) (lf 9003002007648207601732) (lf 100617059360903)) (node (lf 98531217785703672605851654) (lf 8265105214304626065460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 1004411580500721714) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3375425) (lf 891794094777925652) (lf 1138699)) (node (lf 11745419407) (lf 98965710602256) (lf 11745419407) (lf 11745419407)) (node (lf 131405532717255) (lf 7896134315027861192776) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135039063399415980) (lf 1004423676336767044) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 7748434236364146507923) (lf 3309923) (lf 8560181054193896308774) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 9298059818845317169180) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 945830694914506760) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724936101522781667380) (lf 1062977068226936936) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 85837127663781805736280084) (lf 1008913529384468508) (lf 7305793459875714990136) (lf 85837127663781805736280084)) (node (lf 68723570860077) (lf 963864884029325356) (lf 68723570860077) (lf 68723570860077)) (node (lf 138553499295962) (lf 909808494965243924) (lf 138553499295962) (lf 138553499295962)) (node (lf 114852675792889672121417788) (lf 7748461248061741924360) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1204363) (lf 3490065) (lf 127550328635404) (lf 1204363)) (node (lf 860169) (lf 1135012670153392192) (lf 9003002015344788996178) (lf 860169)) (node (lf 1646665) (lf 123157516910646) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 882806688410271800) (lf 1908841) (lf 1908841))) (node (node (lf 9887652997286160605194) (lf 3260743) (lf 891794095985967124) (lf 9887652997286160605194)) (node (lf 16174817425) (lf 131951059927056) (lf 16174817425) (lf 16174817425)) (node (lf 131956429406352) (lf 16107044948) (lf 131956429406352) (lf 131956429406352)) (node (lf 16040943791) (lf 1004423676470984774) (lf 16040943791) (lf 16040943791))) (node (node (lf 1237015) (lf 3539313) (lf 8707691958588081111082) (lf 1237015)) (node (lf 101717107859607) (lf 7379481350381815316524) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691792317210438565960) (lf 105013292728332) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2023655) (lf 74772696367112) (lf 2023655) (lf 2023655))) (node (node (lf 188431) (lf 927836092177694764) (lf 1062950674377670712) (lf 188431)) (node (lf 532543) (lf 7379562416274619760686) (lf 532543) (lf 532543)) (node (lf 12986944728738600517664) (lf 860280998456541222) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1056863) (lf 7453367386077380771848) (lf 1056863) (lf 1056863)))) (node (node (node (lf 10000343173) (lf 3227941) (lf 1044956066809085964) (lf 10000343173)) (node (lf 129204227498123) (lf 14631067738) (lf 129204227498123) (lf 129204227498123)) (node (lf 128106595147913) (lf 138550948364346) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742763) (lf 107764957872188) (lf 7315742763) (lf 7315742763))) (node (node (lf 11745222791) (lf 3227987) (lf 9003056024455457079316) (lf 11745222791)) (node (lf 11289920813158069854226) (lf 7084333436405832597532) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 133605092909203) (lf 1008926169741606996) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175194345) (lf 1044957722653294666) (lf 16175194345) (lf 16175194345))) (node (node (lf 10805747849) (lf 3473791) (lf 828760191998033970) (lf 10805747849)) (node (lf 12953526455) (lf 7084369473998944649260) (lf 12953526455) (lf 12953526455)) (node (lf 138003542139083) (lf 107758515421196) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153056760913526968) (lf 6272640657369000624136) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1826959) (lf 864790095440904244) (lf 1062958370958917692) (lf 1826959)) (node (lf 17248559289) (lf 102266661453876) (lf 17248559289) (lf 17248559289)) (node (lf 1990885) (lf 91265841168422) (lf 1990885) (lf 1990885)) (node (lf 2056383) (lf 8117513223126915891208) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13355835527) (lf 3522863) (lf 7231925398996240449556) (lf 13355835527)) (node (lf 4094009357) (lf 1008923975214694486) (lf 4094009357) (lf 4094009357)) (node (lf 129206509461643) (lf 131954281152576) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727060930661) (lf 129749620613180) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1204243) (lf 3539291) (lf 8707691956389057855526) (lf 1204243)) (node (lf 33538661834773) (lf 7084387479601361141788) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135158293) (lf 860280996443275272) (lf 64327135158293) (lf 64327135158293)) (node (lf 7718199347) (lf 120959097602136) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537361555) (lf 810737553593761820) (lf 8560181060790966075442) (lf 10537361555)) (node (lf 138001260109995) (lf 8265006130714777223212) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718605909) (lf 129755190755340) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315739) (lf 8117333079141820743688) (lf 16846315739) (lf 16846315739))) (node (node (lf 15100813457) (lf 900827140072210486) (lf 1062977062656868412) (lf 15100813457)) (node (lf 97926681115941660810297348) (lf 8265042163909842763828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 1004411579963850794) (lf 7852597349) (lf 7852597349)) (node (lf 17249050865) (lf 882786895388639244) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 155655) (lf 3211529) (lf 97860561813516) (lf 155655)) (node (lf 1035927981531652258) (lf 1135009371618508858) (lf 945864779305205830) (lf 1035927981531652258)) (node (lf 127007486189767) (lf 8855446060660679245876) (lf 127007486189767) (lf 127007486189767)) (node (lf 7986798663) (lf 97862910935090) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476787339) (lf 3506497) (lf 990873288056471572) (lf 11476787339)) (node (lf 131403384971431) (lf 9297969740255699828752) (lf 131403384971431) (lf 131403384971431)) (node (lf 16174932169) (lf 1135017065582329928) (lf 16174932169) (lf 16174932169)) (node (lf 7584211051) (lf 1062957277017636932) (lf 7584211051) (lf 7584211051))) (node (node (lf 10182836931262867980292) (lf 3178861) (lf 990883183661350950) (lf 10182836931262867980292)) (node (lf 134152768102548) (lf 119857237147676) (lf 134152768102548) (lf 134152768102548)) (node (lf 135804116164759) (lf 122604674023432) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980549875) (lf 1099005860212703327) (lf 16980549875) (lf 16980549875))) (node (node (lf 87971467575444) (lf 878300894926897196) (lf 8117450199120411656248) (lf 87971467575444)) (node (lf 68723839311925) (lf 9298122878036193493036) (lf 68723839311925) (lf 68723839311925)) (node (lf 138553297944732) (lf 105013293285396) (lf 138553297944732) (lf 138553297944732)) (node (lf 141304224719085) (lf 8707691939896383438856) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597587) (lf 3293461) (lf 107758045659148) (lf 1597587)) (node (lf 32438747504683) (lf 963880284506996808) (lf 1062977062656868440) (lf 32438747504683)) (node (lf 57730333745223) (lf 105565599039546) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282160193960349040712) (lf 1004413779926663224) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1140973579) (lf 3195211) (lf 9002920916466635718676) (lf 1140973579)) (node (lf 1080969475363537040) (lf 6715389547731715719196) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 50033618231379) (lf 131955757547606) (lf 50033618231379) (lf 50033618231379)) (node (lf 8855513644349823500462) (lf 1062958370959122502) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1237139) (lf 3309941) (lf 1044928579018129450) (lf 1237139)) (node (lf 9076653869361651925158) (lf 6715425585324827770924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549291054346960968) (lf 122606686879756) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 16577880247) (lf 1098953083653816328) (lf 16577880247) (lf 16577880247))) (node (node (lf 1319063) (lf 981891932693938220) (lf 8707908139066776682552) (lf 1319063)) (node (lf 1581247) (lf 8265042160611307880494) (lf 1581247) (lf 1581247)) (node (lf 17248821469) (lf 1004403883113906214) (lf 17248821469) (lf 17248821469)) (node (lf 974959) (lf 8707745983091911983112) (lf 974959) (lf 974959)))) (node (node (node (lf 1105927) (lf 3375401) (lf 6789149498030877360148) (lf 1105927)) (node (lf 6862972516324592599178) (lf 16107462768) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638012041) (lf 9298239979323086733370) (lf 15638012041) (lf 15638012041)) (node (lf 16040960235) (lf 111057050353724) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187857) (lf 3359063) (lf 7453250308979743342630) (lf 1187857)) (node (lf 133602945179827) (lf 7084360458003596869660) (lf 133602945179827) (lf 133602945179827)) (node (lf 1089988771729391762) (lf 1135030259721961556) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248952557) (lf 115461539430482) (lf 17248952557) (lf 17248952557))) (node (node (lf 828750302433935496) (lf 734172510832263184) (lf 9002839868166017318962) (lf 828750302433935496)) (node (lf 12953526453) (lf 8264961094718503436332) (lf 12953526453) (lf 12953526453)) (node (lf 120410684874907) (lf 111057050353676) (lf 120410684874907) (lf 120410684874907)) (node (lf 140753864818872) (lf 7453232278088559411208) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 6509830173) (lf 13087703092) (lf 115454627168316) (lf 6509830173)) (node (lf 581699) (lf 9297996781644673400884) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 1044926379995160614) (lf 1990887) (lf 1990887)) (node (lf 1958111) (lf 1044909887320686600) (lf 1958111) (lf 1958111)))) (node (node (node (lf 7305658333200028598407) (lf 3326259) (lf 9002812830075578630164) (lf 7305658333200028598407)) (node (lf 15906218155) (lf 1080987066810892384) (lf 15906218155) (lf 15906218155)) (node (lf 1053962173196812426) (lf 1008911876090396736) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13429788191944845590572) (lf 891820484734795844) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3422740499) (lf 3342685) (lf 909818389160493094) (lf 3422740499)) (node (lf 64324987412501) (lf 7896044218846057807900) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327403610181) (lf 74771019038728) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662515) (lf 127550328922200) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550627475) (lf 878304192388087836) (lf 1098976173398622258) (lf 12550627475)) (node (lf 1126004372998078634) (lf 900814489111822380) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332555767837) (lf 134155384815628) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846119099) (lf 6789203534629336137736) (lf 16846119099) (lf 16846119099))) (node (node (lf 1466531) (lf 981884785264377910) (lf 8707755023276515573828) (lf 1466531)) (node (lf 109964384813188) (lf 117659824472116) (lf 109964384813188) (lf 109964384813188)) (node (lf 7315693637) (lf 990885382885965866) (lf 7315693637) (lf 7315693637)) (node (lf 2105569) (lf 1062930883167813644) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 945857082320945164) (lf 1138821)) (node (lf 466983) (lf 12885450816) (lf 1062958370959065158) (lf 466983)) (node (lf 127007083520135) (lf 9297996782744185028662) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638257863) (lf 1044957721042681906) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624500363) (lf 3195205) (lf 7305793440084505690132) (lf 13624500363)) (node (lf 11745468561) (lf 105562780467216) (lf 11745468561) (lf 11745468561)) (node (lf 16174932113) (lf 13825114190) (lf 16174932113) (lf 16174932113)) (node (lf 7449960495) (lf 1098986069003329604) (lf 7449960495) (lf 7449960495))) (node (node (lf 83418980840616371454885892) (lf 3342701) (lf 8707908129171172032550) (lf 83418980840616371454885892)) (node (lf 30239992635415) (lf 981870486714220572) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951382) (lf 1044909887320743944) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549813) (lf 666607512983797768) (lf 16980549813) (lf 16980549813))) (node (node (lf 120956816408724) (lf 878304193461829676) (lf 891813887195267128) (lf 120956816408724)) (node (lf 33538661785629) (lf 7084360467899201519662) (lf 33538661785629) (lf 33538661785629)) (node (lf 778327) (lf 1004423673115541524) (lf 778327) (lf 778327)) (node (lf 9445872513900345131228) (lf 909801896486076424) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 73733) (lf 3490077) (lf 1044943972181000204) (lf 73733)) (node (lf 10994736874783114616842) (lf 1135017070347386952) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 48933166948361) (lf 109963645616186) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175145189) (lf 122607895248952) (lf 16175145189) (lf 16175145189))) (node (node (lf 3154239495) (lf 3342667) (lf 8707809040083765051412) (lf 3154239495)) (node (lf 32439284441139) (lf 94568469331996) (lf 32439284441139) (lf 32439284441139)) (node (lf 63228026183699) (lf 131956428636256) (lf 63228026183699) (lf 63228026183699)) (node (lf 13577380161132323242088) (lf 1004418179181199434) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12282159251) (lf 3187075) (lf 882798991359115306) (lf 12282159251)) (node (lf 1515577) (lf 98967589650476) (lf 1515577) (lf 1515577)) (node (lf 51133398212635) (lf 122607492284428) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577896681) (lf 666607515668217864) (lf 16577896681) (lf 16577896681))) (node (node (lf 1269911) (lf 11678277678) (lf 107758045659196) (lf 1269911)) (node (lf 1581121) (lf 131953073193006) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 882796792805621798) (lf 876645) (lf 876645)) (node (lf 2105595) (lf 891787498916200456) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4764852231) (lf 3260715) (lf 747678907909849108) (lf 4764852231)) (node (lf 8633913991695749628042) (lf 963883583041880142) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033081278475) (lf 8043681241621995257920) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943819) (lf 6376063036) (lf 16040943819) (lf 16040943819))) (node (node (lf 1224988445433233416) (lf 3211609) (lf 801731999043043366) (lf 1224988445433233416)) (node (lf 6863008549520194945170) (lf 810733700471226396) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972369477) (lf 12818571352) (lf 48933972369477) (lf 48933972369477)) (node (lf 1974505) (lf 1044950575089516626) (lf 1974505) (lf 1974505))) (node (node (lf 101165808402568) (lf 10939924496) (lf 990889780730888242) (lf 101165808402568)) (node (lf 33539064487979) (lf 102266124582956) (lf 33539064487979) (lf 33539064487979)) (node (lf 8191345281055680184474) (lf 12818513932) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615707) (lf 8560036922513145774088) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319069) (lf 1008913530995081268) (lf 1098993765584617532) (lf 1319069)) (node (lf 1630403) (lf 7896071253637961613364) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 1099000915765919782) (lf 1925315) (lf 1925315)) (node (lf 2105473) (lf 8707854069482969071624) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4899086345) (lf 3506487) (lf 7453313349478921994260) (lf 4899086345)) (node (lf 61026049810471) (lf 7084252365015470014480) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322920488879339945998) (lf 113263120072776) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104127639725) (lf 1004413780731969604) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10403094675) (lf 3440993) (lf 1044926379994873894) (lf 10403094675)) (node (lf 64325255864341) (lf 7379562406379015110684) (lf 64325255864341) (lf 64325255864341)) (node (lf 51132995510293) (lf 882810539452432392) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315699) (lf 134153237332056) (lf 16846315699) (lf 16846315699))) (node (node (lf 14698373275) (lf 10469531676) (lf 882806686598266936) (lf 14698373275)) (node (lf 35738222026805) (lf 113261241024556) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839366271999406669852) (lf 1004396185324437524) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889558077) (lf 7748434226463977652232) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1368103) (lf 1080971125167358006) (lf 945863679793578052) (lf 1368103)) (node (lf 1630279) (lf 138550545711156) (lf 1630279) (lf 1630279)) (node (lf 827461) (lf 1044957720505810986) (lf 827461) (lf 827461)) (node (lf 17248821441) (lf 828753594659684364) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1138823) (lf 3375377) (lf 1062950674377408524) (lf 1138823)) (node (lf 7046897703) (lf 963875884313002048) (lf 990907372917162066) (lf 7046897703)) (node (lf 7896134315035445444742) (lf 109963377180726) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781959) (lf 1099000916571226162) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957921293) (lf 3342661) (lf 8560172037099036901396) (lf 24740957921293)) (node (lf 16174669969) (lf 900799095949033488) (lf 16174669969) (lf 16174669969)) (node (lf 16175079569) (lf 138552290541646) (lf 16175079569) (lf 16175079569)) (node (lf 16175194343) (lf 1004418178912763974) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537312389) (lf 3441009) (lf 828755793951522858) (lf 10537312389)) (node (lf 93696104730989123407757334) (lf 6641611587432091074604) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106603593) (lf 1062972116733624328) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023543) (lf 74770817318920) (lf 2023543) (lf 2023543))) (node (node (lf 778273) (lf 900827139401121836) (lf 8117513249515194957880) (lf 778273)) (node (lf 95507501207548606221221916) (lf 810743596075876398) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1827031) (lf 1062930883168428052) (lf 1827031) (lf 1827031)) (node (lf 1139548161054703836) (lf 1044909887320457224) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 120952453791756) (lf 4630618117)) (node (lf 96218878664843) (lf 688195) (lf 96218878664843) (lf 96218878664843)) (node (lf 13490512069) (lf 12482936890) (lf 13490512069) (lf 13490512069)) (node (lf 1080992019110461640) (lf 1044957721445335096) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11745239183) (lf 3490127) (lf 1062930883168370708) (lf 11745239183)) (node (lf 63225878454323) (lf 8264916049926136627228) (lf 63225878454323) (lf 63225878454323)) (node (lf 102158438020455122562727954) (lf 8043744299713359953998) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1657395039200706664) (lf 990902975072010314) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 14429905047) (lf 3506557) (lf 8707755008982864412714) (lf 14429905047)) (node (lf 4362543157) (lf 8264952087519248678956) (lf 4362543157) (lf 4362543157)) (node (lf 104576584825607806998102042) (lf 12818284556) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17248985273) (lf 8117233999950018412552) (lf 17248985273) (lf 17248985273))) (node (node (lf 1237135) (lf 819754099167117364) (lf 1098986069003108412) (lf 1237135)) (node (lf 96718788228421268288241696) (lf 819754093865517108) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942187) (lf 1004413778718703654) (lf 942187) (lf 942187)) (node (lf 2105535) (lf 909801897425715208) (lf 2105535) (lf 2105535)))) (node (node (node (lf 10134560903) (lf 3408175) (lf 765693304540315668) (lf 10134560903)) (node (lf 7315234859) (lf 119857706909780) (lf 7315234859) (lf 7315234859)) (node (lf 12175328519691862294538) (lf 12885590080) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15772246187) (lf 122610311200828) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956873) (lf 3342681) (lf 7748461264554416341030) (lf 9731956873)) (node (lf 8929061901273685835922) (lf 9297969746852769595420) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045651) (lf 860268901815189512) (lf 64327672045651) (lf 64327672045651)) (node (lf 7852679251) (lf 1062972121699680338) (lf 7852679251) (lf 7852679251))) (node (node (lf 3959660571) (lf 1008913528579162128) (lf 7305793456577180106802) (lf 3959660571)) (node (lf 67623924949035) (lf 7379562415175108132908) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810525) (lf 122610311200780) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 765686707470549000) (lf 16980599027) (lf 16980599027))) (node (node (lf 1319057) (lf 1135014320561684532) (lf 134148203937852) (lf 1319057)) (node (lf 55531042054213) (lf 109963242962996) (lf 55531042054213) (lf 55531042054213)) (node (lf 1597603) (lf 882810541734133802) (lf 1597603) (lf 1597603)) (node (lf 8657969249) (lf 747678904554258444) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9731907717) (lf 3506491) (lf 8560117993903508357140) (lf 9731907717)) (node (lf 11142328850567594819598) (lf 94567664025616) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13893197967) (lf 123158724870216) (lf 13893197967) (lf 13893197967)) (node (lf 139104127590573) (lf 107764958036036) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161207443) (lf 3539297) (lf 7748515307749944885286) (lf 14161207443)) (node (lf 7852171285) (lf 8043645193033766928412) (lf 7852171285) (lf 7852171285)) (node (lf 48934106587207) (lf 891787499385962504) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329415221) (lf 1044957723861254236) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 51129237020685) (lf 107212853379100) (lf 990893079265771576) (lf 51129237020685)) (node (lf 33539064504365) (lf 123156845821996) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103322218715) (lf 882786897200971796) (lf 139103322218715) (lf 139103322218715)) (node (lf 68726792364093) (lf 828737102253850632) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 30239724199943) (lf 900827140340645946) (lf 990899676335767620) (lf 30239724199943)) (node (lf 47834057990151) (lf 981883680853753908) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443613413) (lf 122607492366386) (lf 16443613413) (lf 16443613413)) (node (lf 3219847) (lf 1098969576328445964) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 93464394285068) (lf 90117)) (node (lf 127005875364007) (lf 1008908582051905594) (lf 8707908145663846449220) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 8855401024664405458996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 1004413779524010034) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885787659) (lf 3408193) (lf 909808493555843092) (lf 2885787659)) (node (lf 16040452263) (lf 810727103401459728) (lf 16040452263) (lf 16040452263)) (node (lf 113813078204559) (lf 963880277192114248) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135037413930598572) (lf 1044942878508122180) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1220629) (lf 3342691) (lf 8117513239619590307878) (lf 1220629)) (node (lf 101167217918100) (lf 113260167282716) (lf 101167217918100) (lf 101167217918100)) (node (lf 103367511432038939215052822) (lf 1004418174752014344) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724904574675183108148) (lf 1062977062656868447) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 85837127663781805736280076) (lf 1080953531236483100) (lf 7453367412465659838520) (lf 85837127663781805736280076)) (node (lf 68723570860061) (lf 1008900880974118956) (lf 68723570860061) (lf 68723570860061)) (node (lf 123160135155868) (lf 1004413777510744084) (lf 123160135155868) (lf 123160135155868)) (node (lf 139105067245805) (lf 828737104132898824) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1335435) (lf 3522833) (lf 129749620326412) (lf 1335435)) (node (lf 7046897673) (lf 13423108168) (lf 9003056058540317540434) (lf 7046897673)) (node (lf 48933166964805) (lf 1008906378532257846) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584161895) (lf 1004410481391730744) (lf 7584161895) (lf 7584161895))) (node (node (lf 9887652997285959254020) (lf 3342663) (lf 8560181044298291658772) (lf 9887652997285959254020)) (node (lf 105564794618000) (lf 8265105194513416765456) (lf 105564794618000) (lf 105564794618000)) (node (lf 1080987069697294480) (lf 16912449620) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16040911055) (lf 1044943978019749958) (lf 16040911055) (lf 16040911055))) (node (node (lf 3691175955) (lf 3178869) (lf 882798990016872490) (lf 3691175955)) (node (lf 135802102669479) (lf 95669054717996) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549291054346977364) (lf 81370235961356) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2023639) (lf 990866690986311688) (lf 2023639) (lf 2023639))) (node (node (lf 778255) (lf 927848737165393964) (lf 1098979471933505592) (lf 778255)) (node (lf 516155) (lf 105564793733166) (lf 516155) (lf 516155)) (node (lf 106390194929471084095537184) (lf 860285396503117862) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1007735) (lf 7748515291257270468616) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13221568645) (lf 3260709) (lf 1062977062656868364) (lf 13221568645)) (node (lf 102816082649227) (lf 14631329882) (lf 102816082649227) (lf 102816082649227)) (node (lf 15638012101) (lf 1008908577555513402) (lf 15638012101) (lf 15638012101)) (node (lf 7449960491) (lf 107758515421244) (lf 7449960491) (lf 7449960491))) (node (node (lf 13892706439) (lf 3277139) (lf 9003074038853966594068) (lf 13892706439)) (node (lf 11289920815357093109778) (lf 95667980976156) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 133605361344659) (lf 1080983764853276756) (lf 133605361344659) (lf 133605361344659)) (node (lf 1974511) (lf 1062960569982378058) (lf 1974511) (lf 1974511))) (node (node (lf 12416458901) (lf 3506559) (lf 7748461271151486107698) (lf 12416458901)) (node (lf 12953526455) (lf 7379517379178834346028) (lf 12953526455) (lf 12953526455)) (node (lf 121510733373595) (lf 122608700391436) (lf 121510733373595) (lf 121510733373595)) (node (lf 140753999134904) (lf 6789149491433807593480) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 8191210140627507527822) (lf 900827139937992756) (lf 1098987168514752572) (lf 8191210140627507527822)) (node (lf 1153027620231119008) (lf 837768492375031860) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876163) (lf 122606687289382) (lf 1876163) (lf 1876163)) (node (lf 2023663) (lf 8560235080896750436360) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208417415) (lf 3162419) (lf 7305712375291212873748) (lf 11208417415)) (node (lf 7315365933) (lf 1008923977362178134) (lf 7315365933) (lf 7315365933)) (node (lf 1053962173398212802) (lf 138551351017536) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727060930605) (lf 129757338239036) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1543675923) (lf 3178845) (lf 9002839861568947552294) (lf 1543675923)) (node (lf 64325524299827) (lf 7379535384781250838556) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133264076869) (lf 860285394489851912) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577896691) (lf 120952655151192) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537361547) (lf 878300893853155356) (lf 9002902918560800620594) (lf 10537361547)) (node (lf 138001260109979) (lf 9298023798844391161900) (lf 138001260109979) (lf 138001260109979)) (node (lf 51133398294557) (lf 129749620613132) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315707) (lf 8560054936911655288840) (lf 16846315707) (lf 16846315707))) (node (node (lf 15101075617) (lf 12215148598) (lf 1099005860212703292) (lf 15101075617)) (node (lf 11953940565910645915652) (lf 9298059832039456702516) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 909820589593149482) (lf 7047258181) (lf 7047258181)) (node (lf 17249050849) (lf 945837291111350284) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 155659) (lf 3227913) (lf 1098976173398310924) (lf 155659)) (node (lf 1035923583015338118) (lf 1135014320964337722) (lf 8560235114981610897478) (lf 1035923583015338118)) (node (lf 113812943986823) (lf 9298167918430513791028) (lf 113812943986823) (lf 113812943986823)) (node (lf 6912794663) (lf 122607492595762) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 3522881) (lf 1044916484390223892) (lf 13624270987)) (node (lf 131403384971407) (lf 8264961079325340647440) (lf 131403384971407) (lf 131403384971407)) (node (lf 13893181585) (lf 8043744296414825070664) (lf 13893181585) (lf 13893181585)) (node (lf 7584211047) (lf 1062957271447494724) (lf 7584211047) (lf 7584211047))) (node (node (lf 10182981046450943836164) (lf 3244397) (lf 1044926379995103270) (lf 10182981046450943836164)) (node (lf 1499191) (lf 123155772080156) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 990866691188293640) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662517) (lf 1099005867393450088) (lf 16443662517) (lf 16443662517))) (node (node (lf 990879889489084564) (lf 819749701120606252) (lf 8560172056890246201400) (lf 990879889489084564)) (node (lf 35738221912093) (lf 9298140892434703007788) (lf 35738221912093) (lf 35738221912093)) (node (lf 138553499295900) (lf 81370236518420) (lf 138553499295900) (lf 138553499295900)) (node (lf 141304224719069) (lf 9002839845076273135624) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 7158066364012550996100) (lf 3326229) (lf 1044942872669356044) (lf 7158066364012550996100)) (node (lf 32438747488267) (lf 981894683016511560) (lf 1099005860212703320) (lf 32438747488267)) (node (lf 48933166964745) (lf 864793388674187322) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175145191) (lf 1004418177973239864) (lf 16175145191) (lf 16175145191))) (node (node (lf 1140973575) (lf 3244363) (lf 945837291514511380) (lf 1140973575)) (node (lf 131954281660560) (lf 6862963500321660567580) (lf 131954281660560) (lf 131954281660560)) (node (lf 63227757764691) (lf 138552827412566) (lf 63227757764691) (lf 63227757764691)) (node (lf 1974385) (lf 1098987168514957382) (lf 1974385) (lf 1974385))) (node (node (lf 1237127) (lf 3342709) (lf 1062942977796046890) (lf 1237127)) (node (lf 9076653869361651925142) (lf 6862999537914772619308) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 105014769303564) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 6124985639985762959368) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319055) (lf 1008900885470511148) (lf 9003056044246666379320) (lf 1319055)) (node (lf 1564859) (lf 11677630510) (lf 1564859) (lf 1564859)) (node (lf 15101304993) (lf 105014501015590) (lf 15101304993) (lf 15101304993)) (node (lf 909407) (lf 9002893888271801679880) (lf 909407) (lf 909407)))) (node (node (node (lf 1543577607) (lf 3424553) (lf 747678906030800916) (lf 1543577607)) (node (lf 8633913991695816810658) (lf 16107724912) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1044945627757707400) (lf 109964048269376) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16846266603) (lf 122609103093820) (lf 16846266603) (lf 16846266603))) (node (node (lf 9346855575561) (lf 3408215) (lf 8560054953404329705510) (lf 9346855575561)) (node (lf 133603213615283) (lf 7379508363183486566428) (lf 133603213615283) (lf 133603213615283)) (node (lf 1089990970752647314) (lf 1135039055815114836) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 17248952557) (lf 115455096979538) (lf 17248952557) (lf 17248952557))) (node (node (lf 87970997764232) (lf 878301992559493136) (lf 882803388063383602) (lf 87970997764232)) (node (lf 1515701) (lf 9297978762848117375020) (lf 1515701) (lf 1515701)) (node (lf 138003407855771) (lf 115461539381260) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056315) (lf 7748380183268449107976) (lf 2056315) (lf 2056315))) (node (node (lf 4362346513) (lf 107214463991860) (lf 990907372917112892) (lf 4362346513)) (node (lf 614467) (lf 7379562419573154644020) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 1062954526560845862) (lf 1892547) (lf 1892547)) (node (lf 1958079) (lf 1062924286098604040) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1122313) (lf 3359031) (lf 828743699323617300) (lf 1122313)) (node (lf 15839109290) (lf 1080987068958376032) (lf 15839109290) (lf 15839109290)) (node (lf 8634058124478159274122) (lf 1135012667535818816) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314358828) (lf 1004411581708681284) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 3422773267) (lf 3318163) (lf 945847186716327974) (lf 3422773267)) (node (lf 4094107701) (lf 8264979100320919928860) (lf 4094107701) (lf 4094107701)) (node (lf 48933972254741) (lf 105012487749640) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880275) (lf 127558314950744) (lf 16577880275) (lf 16577880275))) (node (node (lf 14698111123) (lf 864780749122306076) (lf 9003001997752602951730) (lf 14698111123)) (node (lf 1126004372998078618) (lf 7896107278036934131756) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725987057693) (lf 860278798225293332) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298289549712696230074) (lf 801715504489578504) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 434221) (lf 1008906383028650038) (lf 9002902928456405270596) (lf 434221)) (node (lf 1026930679425286276) (lf 119858847760436) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893029) (lf 1004423674591936554) (lf 893029) (lf 893029)) (node (lf 2105537) (lf 1098959680723648524) (lf 2105537) (lf 2105537))))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 101160975794188) (lf 1204357)) (node (lf 319497) (lf 13087801408) (lf 1098987168514900038) (lf 319497)) (node (lf 127008023109831) (lf 7379562420672666271798) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257831) (lf 1062947375842844722) (lf 15638257831) (lf 15638257831))) (node (node (lf 909820593553129611) (lf 3227973) (lf 7748515297854340235284) (lf 909820593553129611)) (node (lf 16174669997) (lf 8265006115321614434320) (lf 16174669997) (lf 16174669997)) (node (lf 16175079625) (lf 117661569302606) (lf 16175079625) (lf 16175079625)) (node (lf 7449927727) (lf 1099000917779185732) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182981059645553156100) (lf 3285391) (lf 9003056034351061729318) (lf 10182981059645553156100)) (node (lf 65424633258023) (lf 1134992876326518812) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553853078) (lf 1044957718224109576) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443547829) (lf 747672307484426248) (lf 16443547829) (lf 16443547829))) (node (node (lf 120957017759892) (lf 864785697394393132) (lf 8560181064089500958776) (lf 120957017759892)) (node (lf 68723570810925) (lf 7379508373079091216430) (lf 68723570810925) (lf 68723570810925)) (node (lf 778319) (lf 1044940126843371540) (lf 778319) (lf 778319)) (node (lf 1153060609606975724) (lf 945830694041911304) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 4630585349) (lf 3522845) (lf 1062958370958917644) (lf 4630585349)) (node (lf 10994736881380184383498) (lf 13825761358) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 57729259970569) (lf 900822185693216826) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388489) (lf 1004423675531460664) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5301985295) (lf 3359055) (lf 9002956945263654748180) (lf 5301985295)) (node (lf 30240126951443) (lf 774704903452196892) (lf 30240126951443) (lf 30240126951443)) (node (lf 102158438020456222141603906) (lf 138553498501216) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1657386792662171752) (lf 111063492919370) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14429642899) (lf 3219847) (lf 8560172049193664806954) (lf 14429642899)) (node (lf 35737953558581) (lf 7600869300864496861228) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608357357961290) (lf 105015708942348) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577896633) (lf 7231790284410349322248) (lf 16577896633) (lf 16577896633))) (node (node (lf 1269903) (lf 13087653934) (lf 990899676335603772) (lf 1269903)) (node (lf 70922862567457) (lf 6863008549512073887796) (lf 70922862567457) (lf 70922862567457)) (node (lf 942181) (lf 1004410480183771174) (lf 942181) (lf 942181)) (node (lf 2105591) (lf 8560181037701221892104) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4765048839) (lf 3309867) (lf 8560036929110215540756) (lf 4765048839)) (node (lf 1417261) (lf 1008919579315667022) (lf 1417261) (lf 1417261)) (node (lf 12175328519692063694914) (lf 8265042170506912530496) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943787) (lf 14965997628) (lf 16040943787) (lf 16040943787))) (node (node (lf 1224996691971784716) (lf 3227993) (lf 9002812839971183280166) (lf 1224996691971784716)) (node (lf 8929061901273753084066) (lf 7896017197248293535772) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327403610195) (lf 105012487356424) (lf 64327403610195) (lf 64327403610195)) (node (lf 2105585) (lf 1044950569250971730) (lf 2105585) (lf 2105585))) (node (node (lf 101165808386184) (lf 13087408144) (lf 1044932977064640562) (lf 101165808386184)) (node (lf 67624059232307) (lf 837764094328520748) (lf 67624059232307) (lf 67624059232307)) (node (lf 9224371956933029675162) (lf 6376062988) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 8707610875103090622472) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805813393) (lf 1080962877555081268) (lf 120952453791804) (lf 10805813393)) (node (lf 1663171) (lf 8265006135112823734324) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 1004400584847409194) (lf 1925283) (lf 1925283)) (node (lf 8658067569) (lf 8707908112678497615880) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9740205138888510980100) (lf 3359035) (lf 7748461254658811691028) (lf 9740205138888510980100)) (node (lf 61026049810447) (lf 85771570872336) (lf 61026049810447) (lf 61026049810447)) (node (lf 12322920488879339913230) (lf 13422461000) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104396091621) (lf 945863686705791044) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12013707411) (lf 3473761) (lf 1062940778772791334) (lf 12013707411)) (node (lf 4094074901) (lf 105563585773596) (lf 4094074901) (lf 4094074901)) (node (lf 64327672045589) (lf 882780300131205128) (lf 64327672045589) (lf 64327672045589)) (node (lf 16309182643) (lf 134148203995224) (lf 16309182643) (lf 16309182643))) (node (node (lf 8043618171440365453450) (lf 13087506460) (lf 891813885987225656) (lf 8043618171440365453450)) (node (lf 35738222026797) (lf 11543412780) (lf 35738222026797) (lf 35738222026797)) (node (lf 105181121531399715726983196) (lf 1004403881905946644) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 68727329366109) (lf 801715506368626696) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691372583) (lf 1135007172595253302) (lf 8117513256112264724548) (lf 3691372583)) (node (lf 47834058006599) (lf 927840484922605620) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906709733) (lf 1062972119015325738) (lf 15906709733) (lf 15906709733)) (node (lf 3162371) (lf 91263491948556) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204359) (lf 3408145) (lf 115454224334860) (lf 1204359)) (node (lf 7046750217) (lf 981890282822516800) (lf 1044950569250914386) (lf 7046750217)) (node (lf 8486430125394151096454) (lf 900819986669961270) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 101161445589048) (lf 16577781927) (lf 16577781927))) (node (node (lf 80999653353768227677749252) (lf 3162439) (lf 8707745989688981749780) (lf 80999653353768227677749252)) (node (lf 12953428113) (lf 8265042144118633463824) (lf 12953428113) (lf 12953428113)) (node (lf 131956429406408) (lf 14362001492) (lf 131956429406408) (lf 131956429406408)) (node (lf 16175194319) (lf 108858027212870) (lf 16175194319) (lf 16175194319))) (node (node (lf 12147990677) (lf 3457393) (lf 7231952432688632627242) (lf 12147990677)) (node (lf 101717107957927) (lf 6715398563727063498796) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348809) (lf 1098983321566609416) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986798647) (lf 882780298318807048) (lf 7986798647) (lf 7986798647))) (node (node (lf 221207) (lf 11544059948) (lf 9002956965054864048184) (lf 221207)) (node (lf 95509714830349899919687724) (lf 8264952088618760306734) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1827023) (lf 1062972117538930708) (lf 1827023) (lf 1827023)) (node (lf 1153060609204256988) (lf 1062924286098374664) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 172037) (lf 3522847) (lf 127550328864780) (lf 172037)) (node (lf 129204361732267) (lf 1597524) (lf 129204361732267) (lf 129204361732267)) (node (lf 110514274869385) (lf 117660227125306) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 1062972119954849848) (lf 1925227) (lf 1925227))) (node (node (lf 13892722831) (lf 3539279) (lf 1098959680724205588) (lf 13892722831)) (node (lf 32439284424723) (lf 9297933718055750565916) (lf 32439284424723) (lf 32439284424723)) (node (lf 102158438020456222074355730) (lf 8265105228598277226574) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 132507192107241) (lf 1004423676739420234) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10134659209) (lf 3539325) (lf 990885382684606506) (lf 10134659209)) (node (lf 106115288719541) (lf 8855247897879028072492) (lf 106115288719541) (lf 106115288719541)) (node (lf 121510733439179) (lf 6375833612) (lf 121510733439179) (lf 121510733439179)) (node (lf 16443580601) (lf 8559955857719852957704) (lf 16443580601) (lf 16443580601))) (node (node (lf 1564823) (lf 878301994975412276) (lf 909835981346619452) (lf 1564823)) (node (lf 11806492703664705601568) (lf 9297978767246163886132) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13060808272824844976194) (lf 945860936248999974) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2056439) (lf 8560199052099731406856) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11208302727) (lf 3440943) (lf 9002776801278559600660) (lf 11208302727)) (node (lf 33538124898317) (lf 123156241842260) (lf 33538124898317) (lf 33538124898317)) (node (lf 99740291233317385788735498) (lf 117660629778496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234301610) (lf 127550328660028) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187983) (lf 3359067) (lf 828753596807315494) (lf 1187983)) (node (lf 1482805) (lf 6863008536317934354460) (lf 1482805) (lf 1482805)) (node (lf 51132995624981) (lf 666607518017028104) (lf 51132995624981) (lf 51132995624981)) (node (lf 7852679219) (lf 1098993770618060882) (lf 7852679219) (lf 7852679219))) (node (node (lf 6107144219) (lf 1080971122617221136) (lf 882803389405626418) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 105564659515436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555817045) (lf 127556167467020) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599019) (lf 7231889363602151653384) (lf 16980599019) (lf 16980599019))) (node (node (lf 1581217) (lf 837769597188259894) (lf 1044956066809086012) (lf 1581217)) (node (lf 11953940565910847266882) (lf 900818887158333492) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8929278100447367282850) (lf 882798991828877354) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969217) (lf 765693303332175884) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13490004101) (lf 3244349) (lf 8707691946493453205524) (lf 13490004101)) (node (lf 11745452199) (lf 8264916043329066860560) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 131954818023496) (lf 16040714439) (lf 16040714439)) (node (lf 1135039063399416036) (lf 107758515585092) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12013756563) (lf 3162467) (lf 882796792335859750) (lf 12013756563)) (node (lf 101716973740181) (lf 8265006121918684200988) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254343) (lf 1004411577682149384) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329169461) (lf 1062970465587028060) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 51131384569877) (lf 963877533110681628) (lf 1044936275599523896) (lf 51131384569877)) (node (lf 33539064504349) (lf 131952938975276) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890977949) (lf 1004410478975811604) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658419804) (lf 7231952413996934955016) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 56628540203047) (lf 12483584058) (lf 1044942872669519940) (lf 56628540203047)) (node (lf 56630687883271) (lf 1008905279020630068) (lf 56630687883271) (lf 56630687883271)) (node (lf 15906676933) (lf 882810542271004722) (lf 15906676933) (lf 15906676933)) (node (lf 3227907) (lf 828755793682972684) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 155653) (lf 3326211) (lf 1044928579017981964) (lf 155653)) (node (lf 127005338427527) (lf 1008913531397734458) (lf 9003056050843736145988) (lf 127005338427527)) (node (lf 98531217821735768159698950) (lf 9298122882434240004148) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274535) (lf 1004418177570586674) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033271307) (lf 3440961) (lf 945837291111677972) (lf 5033271307)) (node (lf 16040452239) (lf 7896017190651223769104) (lf 16040452239) (lf 16040452239)) (node (lf 8781650092016033906830) (lf 981894675970031688) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135039063399366828) (lf 1044942872669577284) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 29139004465171) (lf 3178857) (lf 8560235097389424853030) (lf 29139004465171)) (node (lf 134152768102578) (lf 10469670940) (lf 134152768102578) (lf 134152768102578)) (node (lf 135804116164807) (lf 105012487979016) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434676543674628493180980) (lf 1062977070374420584) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 121506572230805) (lf 1134996726765027356) (lf 7748515317645549535288) (lf 121506572230805)) (node (lf 35738221977645) (lf 1135001672419541036) (lf 35738221977645) (lf 35738221977645)) (node (lf 1135030266232520860) (lf 945837291984273428) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067245789) (lf 8117396129536604045320) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1597579) (lf 3178773) (lf 134148203708428) (lf 1597579)) (node (lf 1333122668064718856) (lf 13423370312) (lf 1044956066809086040) (lf 1333122668064718856)) (node (lf 57729259987013) (lf 1135007169977679926) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161893) (lf 1004411580903374904) (lf 7584161893) (lf 7584161893))) (node (node (lf 9887652997286160605188) (lf 3375433) (lf 9002902902068126203924) (lf 9887652997286160605188)) (node (lf 131954281660588) (lf 9298167898639304491024) (lf 131954281660588) (lf 131954281660588)) (node (lf 131956429357200) (lf 119861129461846) (lf 131956429357200) (lf 131956429357200)) (node (lf 16040911023) (lf 1044943972181205062) (lf 16040911023) (lf 16040911023))) (node (node (lf 5838659591) (lf 3195253) (lf 93464394432554) (lf 5838659591)) (node (lf 100617327796375) (lf 783720898799976492) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549287205854937160) (lf 122605478772748) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 2023607) (lf 1044909887320064008) (lf 2023607) (lf 2023607))) (node (node (lf 86441664369572614215221262) (lf 107213927120940) (lf 8560280143281303289912) (lf 86441664369572614215221262)) (node (lf 516151) (lf 9298023799943902789678) (lf 516151) (lf 516151)) (node (lf 12987084341976450695200) (lf 1004400584578973734) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007727) (lf 882780299661443080) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13221666949) (lf 3309861) (lf 1099005860212703244) (lf 13221666949)) (node (lf 129205167055019) (lf 15033720928) (lf 129205167055019) (lf 129205167055019)) (node (lf 13490495625) (lf 1135009369000935482) (lf 13490495625) (lf 13490495625)) (node (lf 8255266859) (lf 122608700391484) (lf 8255266859) (lf 8255266859))) (node (node (lf 13892968591) (lf 3293523) (lf 765703200144965670) (lf 13892968591)) (node (lf 102816619602099) (lf 6715425576528734748700) (lf 102816619602099) (lf 102816619602099)) (node (lf 1089990970954113218) (lf 1135026961187029076) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16175177961) (lf 1098989367538212938) (lf 16175177961) (lf 16175177961))) (node (node (lf 12416360585) (lf 3539327) (lf 828760193877082162) (lf 12416360585)) (node (lf 1515703) (lf 100067101294636) (lf 1515703) (lf 1515703)) (node (lf 138003542139035) (lf 108858027065356) (lf 138003542139035) (lf 138003542139035)) (node (lf 135256306679992) (lf 747672308961034248) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 2214830097) (lf 12080930868) (lf 111056580591676) (lf 2214830097)) (node (lf 1597507) (lf 7896044232040197341236) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 1004423674323501094) (lf 1876131) (lf 1876131)) (node (lf 2023647) (lf 9002956938666584981512) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13355901063) (lf 3277107) (lf 801722103438393364) (lf 13355901063)) (node (lf 7315234829) (lf 1135024766928781398) (lf 7315234829) (lf 7315234829)) (node (lf 981897982089117834) (lf 963875879145603136) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13429734148749317144620) (lf 134148203995196) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 3422724115) (lf 3244381) (lf 882796790993616934) (lf 3422724115)) (node (lf 3557187605) (lf 102265050841116) (lf 3557187605) (lf 3557187605)) (node (lf 64327672078421) (lf 860288693024784392) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846332147) (lf 122610311200856) (lf 16846332147) (lf 16846332147))) (node (node (lf 12550643867) (lf 819744752848519196) (lf 990889780731117618) (lf 12550643867)) (node (lf 138001260044443) (lf 109962706092076) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718605853) (lf 134153237331980) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 8707628889501600137224) (lf 16846250203) (lf 16846250203))) (node (node (lf 1368227) (lf 13087719478) (lf 891820484265033796) (lf 1368227)) (node (lf 125907571875973) (lf 113261777895476) (lf 125907571875973) (lf 125907571875973)) (node (lf 860261) (lf 105014769680426) (lf 860261) (lf 860261)) (node (lf 17249050817) (lf 81369766199308) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 9518817189505810874372) (lf 3293449) (lf 101159096745996) (lf 9518817189505810874372)) (node (lf 1035927981061849222) (lf 900827140743299136) (lf 9002956972751445442630) (lf 1035927981061849222)) (node (lf 127008023060679) (lf 7084387493895012302902) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 1004423675128807474) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476885643) (lf 3547567) (lf 1062930883168141332) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 7084387473004291375120) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16175079631) (lf 8265105225299742343240) (lf 16175079631) (lf 16175079631)) (node (lf 7584211023) (lf 1062972120760156228) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182981059645553156114) (lf 3260781) (lf 1098969576328855590) (lf 10182981059645553156114)) (node (lf 31339772796967) (lf 131951865233436) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951430) (lf 1004423672310235144) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664576181) (lf 1099008059235991647) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 990879889489084564) (lf 878301994438541356) (lf 8707746009480191049784) (lf 990879889489084564)) (node (lf 68723839311917) (lf 9298167914032467279916) (lf 68723839311917) (lf 68723839311917)) (node (lf 794719) (lf 122605479329812) (lf 794719) (lf 794719)) (node (lf 141304224653533) (lf 882780298319200264) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1089541) (lf 3375389) (lf 1062957271447273484) (lf 1089541)) (node (lf 10994520702001000833034) (lf 1008916280780783688) (lf 9003074085033454960744) (lf 10994520702001000833034)) (node (lf 57729259986953) (lf 8265006138411358617658) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404873) (lf 101160975851576) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3154255887) (lf 3260747) (lf 8117513229723985657876) (lf 3154255887)) (node (lf 131954281644176) (lf 7084324429206577840156) (lf 131954281644176) (lf 131954281644176)) (node (lf 63228026216531) (lf 123159932829786) (lf 63228026216531) (lf 63228026216531)) (node (lf 62129856946281) (lf 1099000917913403462) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1499287) (lf 3252619) (lf 1098971775351881770) (lf 1499287)) (node (lf 9076653869361651826838) (lf 7084360466799689891884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398278219) (lf 93464864047116) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781943) (lf 6567707497755597504520) (lf 16577781943) (lf 16577781943))) (node (node (lf 1564833) (lf 1135001675037114412) (lf 891820483057057852) (lf 1564833)) (node (lf 1564855) (lf 117659421818926) (lf 1564855) (lf 1564855)) (node (lf 1153045214564941984) (lf 122606687060006) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 909375) (lf 7453376393276635529224) (lf 909375) (lf 909375)))) (node (node (node (lf 2617319431) (lf 3162411) (lf 7231871355800711905300) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 16912769148) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663051) (lf 900825484228100160) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 122609640030268) (lf 15906726091) (lf 15906726091))) (node (node (lf 18143082815497) (lf 3424599) (lf 801731997163995174) (lf 18143082815497)) (node (lf 102816619585683) (lf 98966515908636) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206034056095482002) (lf 8265123247394833252438) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1974509) (lf 122609640079442) (lf 1974509) (lf 1974509))) (node (node (lf 101165808402580) (lf 878304191582781456) (lf 945853783786094642) (lf 101165808402580)) (node (lf 1581241) (lf 7084387488397454164012) (lf 1581241) (lf 1581241)) (node (lf 138003407790235) (lf 115455096930316) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615731) (lf 747672310840082440) (lf 8389615731) (lf 8389615731))) (node (node (lf 6509830161) (lf 963877534721294388) (lf 1044950569250865212) (lf 6509830161)) (node (lf 680003) (lf 105565196386356) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1098983323579875366) (lf 1892515) (lf 1892515)) (node (lf 1827007) (lf 1098953083654438920) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1140924423) (lf 3424567) (lf 7231952420594004721684) (lf 1140924423)) (node (lf 1433647) (lf 1135030264486920288) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 8265123235300205346880) (lf 1695823) (lf 1695823)) (node (lf 139104396091627) (lf 909834889686761540) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5570453523) (lf 3375457) (lf 91265371176998) (lf 5570453523)) (node (lf 3825639445) (lf 8855274910680699322396) (lf 3825639445) (lf 3825639445)) (node (lf 64327403610133) (lf 74773166522376) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880243) (lf 129755190755416) (lf 16577880243) (lf 16577880243))) (node (node (lf 12550627467) (lf 900827138327379996) (lf 9003056040948131495986) (lf 12550627467)) (node (lf 1126004372998013082) (lf 8265042159511796252716) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 68725718556701) (lf 1004393986301149204) (lf 68725718556701) (lf 68725718556701)) (node (lf 2072701) (lf 7231925392399170682888) (lf 2072701) (lf 2072701))) (node (node (lf 434181) (lf 1008913531129298998) (lf 909834882774548548) (lf 434181)) (node (lf 1026930679425286276) (lf 123157382692916) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852564549) (lf 1044940128319766570) (lf 7852564549) (lf 7852564549)) (node (lf 17248952545) (lf 765703198936973324) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 990893079265738764) (lf 1335429)) (node (lf 860199) (lf 927847087293972544) (lf 8707908146763358076998) (lf 860199)) (node (lf 127007486173319) (lf 105565330604086) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040911047) (lf 1062972119552196658) (lf 16040911047) (lf 16040911047))) (node (node (lf 15944059559947) (lf 3260741) (lf 882786896731209748) (lf 15944059559947)) (node (lf 12953444497) (lf 9298023783451228373008) (lf 12953444497) (lf 12953444497)) (node (lf 15101141137) (lf 119860592590926) (lf 15101141137) (lf 15101141137)) (node (lf 7449731119) (lf 909835982755938374) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537312403) (lf 3375473) (lf 801734196187250730) (lf 10537312403)) (node (lf 65424633258007) (lf 9298167905236374257692) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798001593970114710) (lf 1062954524547579912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461493) (lf 765686706262343688) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 270363) (lf 900814494413422636) (lf 909828285704781880) (lf 270363)) (node (lf 68723570810909) (lf 98967723868206) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843423) (lf 1044916484390510612) (lf 1843423) (lf 1843423)) (node (lf 1153060609606975708) (lf 74772696760328) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 115454627168268) (lf 1409392645)) (node (lf 10994736881380318601226) (lf 13826023502) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 57730333745161) (lf 9298059835337991585850) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241481) (lf 1044940129259290680) (lf 15638241481) (lf 15638241481))) (node (node (lf 9731956875) (lf 3440975) (lf 990873288056700948) (lf 9731956875)) (node (lf 63225610018867) (lf 7895981168451274506268) (lf 63225610018867) (lf 63225610018867)) (node (lf 102157552558725185994768402) (lf 138554572243056) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1657395039200723052) (lf 111057050468426) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 12282159239) (lf 3391869) (lf 8707746001783609655338) (lf 12282159239)) (node (lf 3825655861) (lf 810742496564248620) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825608357357961242) (lf 101161445556236) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577798329) (lf 7305577260705321746440) (lf 16577798329) (lf 16577798329))) (node (node (lf 1564827) (lf 927848737299611694) (lf 1044942872669356092) (lf 1564827)) (node (lf 11806208975238779568160) (lf 7084369478396991160372) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 876647) (lf 891817740720455718) (lf 876647) (lf 876647)) (node (lf 2105583) (lf 8707754990291166740488) (lf 2105583) (lf 2105583)))) (node (node (node (lf 79187223900077411688054791) (lf 3326251) (lf 9002758786880050085908) (lf 79187223900077411688054791)) (node (lf 4094009387) (lf 117658683621460) (lf 4094009387) (lf 4094009387)) (node (lf 12175256455500754599946) (lf 9298059838636526469184) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250187) (lf 120959097602108) (lf 16846250187) (lf 16846250187))) (node (node (lf 1224996691971784712) (lf 3277145) (lf 828753594928267302) (lf 1224996691971784712)) (node (lf 8929043885775664726162) (lf 8043591149838238384156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972369429) (lf 74773166129160) (lf 48933972369429) (lf 48933972369429)) (node (lf 1990771) (lf 1044957723190165586) (lf 1990771) (lf 1990771))) (node (node (lf 1269787) (lf 927848735286345744) (lf 1062947375842558002) (lf 1269787)) (node (lf 67624059232299) (lf 8264979109117012951084) (lf 67624059232299) (lf 67624059232299)) (node (lf 9224371956933029609626) (lf 14965997580) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255266907) (lf 9002758780282980319240) (lf 8255266907) (lf 8255266907))) (node (node (lf 12953329821) (lf 1080971125033140276) (lf 127550328864828) (lf 12953329821)) (node (lf 1728707) (lf 8855301945472603127860) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 93464864194602) (lf 1990851) (lf 1990851)) (node (lf 8658067553) (lf 9003056017858387312648) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9731907719) (lf 3391803) (lf 828743701202665492) (lf 9731907719)) (node (lf 11142112669538808283150) (lf 8264843985735028801552) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13893198023) (lf 117661166649416) (lf 13893198023) (lf 13893198023)) (node (lf 132507057823917) (lf 945863680263340100) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161191059) (lf 3490145) (lf 1098969576328626214) (lf 14161191059)) (node (lf 7852236853) (lf 864776895999770652) (lf 7852236853) (lf 7852236853)) (node (lf 64327135043605) (lf 1004410478170505224) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 134155384815704) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1286173) (lf 927831143905607708) (lf 945857082320977976) (lf 1286173)) (node (lf 35738222026781) (lf 117659287601196) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839492374438441861148) (lf 122605479100436) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329366077) (lf 8560090965708674318344) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3691307015) (lf 1135014320695902262) (lf 8707809066472044118084) (lf 3691307015)) (node (lf 56630151028807) (lf 7896134304032744914996) (lf 56630151028807) (lf 56630151028807)) (node (lf 16443580645) (lf 1099000916034355242) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 909818389160312844) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 3440913) (lf 5906071564) (lf 1335431)) (node (lf 466953) (lf 1008911880586788928) (lf 1062964968028831826) (lf 466953)) (node (lf 8486466154191170060422) (lf 8265042165009354391606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 122607895019576) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887580933094851559428) (lf 3211591) (lf 9002893894868871446548) (lf 9887580933094851559428)) (node (lf 16174817453) (lf 9664364560) (lf 16174817453) (lf 16174817453)) (node (lf 123159128375440) (lf 14630469716) (lf 123159128375440) (lf 123159128375440)) (node (lf 16175194287) (lf 122608834773062) (lf 16175194287) (lf 16175194287))) (node (node (lf 12147925125) (lf 3482023) (lf 828755795830571050) (lf 12147925125)) (node (lf 101717107957911) (lf 6862972516317008347180) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332425) (lf 1098953083654496264) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986667575) (lf 891787497707765768) (lf 7986667575) (lf 7986667575))) (node (node (lf 221199) (lf 11543273516) (lf 990893079266000952) (lf 221199)) (node (lf 95509714816837451367415836) (lf 9297969756748374245422) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1843297) (lf 1098983322371915796) (lf 1843297) (lf 1843297)) (node (lf 1056891) (lf 1098953083654209544) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4630683653) (lf 3178789) (lf 129749620555788) (lf 4630683653)) (node (lf 102815948431499) (lf 14362632278) (lf 102815948431499) (lf 102815948431499)) (node (lf 15638012103) (lf 123157785346106) (lf 15638012103) (lf 15638012103)) (node (lf 7449976939) (lf 1098979471933562936) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745222795) (lf 3162451) (lf 9003001981259928535060) (lf 11745222795)) (node (lf 63225878470707) (lf 6641611578635998052380) (lf 63225878470707) (lf 63225878470707)) (node (lf 133605361377491) (lf 981902372551442516) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194349) (lf 1044946177043005514) (lf 16175194349) (lf 16175194349))) (node (node (lf 12416376981) (lf 3359103) (lf 1062942977796276266) (lf 12416376981)) (node (lf 12416639157) (lf 9297969755648862617644) (lf 12416639157) (lf 12416639157)) (node (lf 138003542139091) (lf 14965768204) (lf 138003542139091) (lf 138003542139091)) (node (lf 17248886969) (lf 8707529810309797806088) (lf 17248886969) (lf 17248886969))) (node (node (lf 1826967) (lf 837768497676632116) (lf 108857557303356) (lf 1826967)) (node (lf 11806492703664705568800) (lf 7084387492795500675124) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892581) (lf 1004418176765280294) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 8707773004689676255240) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13355786375) (lf 3457327) (lf 6789203541226405904404) (lf 13355786375)) (node (lf 59927477723179) (lf 123158389325908) (lf 59927477723179) (lf 59927477723179)) (node (lf 129207314800843) (lf 119859653066816) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941613) (lf 127556167467068) (lf 1941613) (lf 1941613))) (node (node (lf 1187977) (lf 3391835) (lf 8117396146029278461990) (lf 1187977)) (node (lf 3825639475) (lf 7084369465202851627036) (lf 3825639475) (lf 3825639475)) (node (lf 64327135158341) (lf 860278797419986952) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896947) (lf 1098993765584724050) (lf 7986896947) (lf 7986896947))) (node (node (lf 6107127827) (lf 774708756574732316) (lf 9002893911361545863218) (lf 6107127827)) (node (lf 94905178124558541550600218) (lf 864785692092792876) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057755) (lf 127550328922124) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 7305676339897124077576) (lf 16980599003) (lf 16980599003))) (node (node (lf 1843361) (lf 878304194132918326) (lf 1062970465587003452) (lf 1843361)) (node (lf 11953868501719538221060) (lf 7896107282434980642868) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1876069) (lf 1004410480452206634) (lf 1876069) (lf 1876069)) (node (lf 8657838145) (lf 828743699054886924) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13490069641) (lf 3277117) (lf 9002839851673342902292) (lf 13490069641)) (node (lf 11745452175) (lf 6641611572038928285712) (lf 11745452175) (lf 11745452175)) (node (lf 13893165199) (lf 138551887888456) (lf 13893165199) (lf 13893165199)) (node (lf 9298240007368016167084) (lf 122608700555332) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161240211) (lf 3228003) (lf 8560172046994641551398) (lf 14161240211)) (node (lf 134702591025331) (lf 9298023790048298139676) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215151174) (lf 909832137216704520) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13724936101522781798484) (lf 1098999263142862940) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 51131384569869) (lf 981874339434151964) (lf 1062950674377441336) (lf 51131384569869)) (node (lf 68723570860085) (lf 138550008840236) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053766813) (lf 891794096455729172) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419772) (lf 7305739390291907379208) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 56628003266567) (lf 13087752250) (lf 1062957271447437380) (lf 56628003266567)) (node (lf 98531217821735768226848834) (lf 1080962874132299828) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443547845) (lf 882803389875388466) (lf 16443547845) (lf 16443547845)) (node (lf 3252619) (lf 93462515236876) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 90119) (lf 3408135) (lf 1062942977795899404) (lf 90119)) (node (lf 819750800901554310) (lf 1080966176089964602) (lf 9003074065242245660740) (lf 819750800901554310)) (node (lf 118211393167559) (lf 8265123228703135580212) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449927751) (lf 105015306551346) (lf 7449927751) (lf 7449927751))) (node (node (lf 5033517067) (lf 3473729) (lf 81369766526996) (lf 5033517067)) (node (lf 96218744414351) (lf 8264952072126085890064) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101190345) (lf 1008916274136907848) (lf 15101190345) (lf 15101190345)) (node (lf 1957999) (lf 1044957722250641476) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 3211625) (lf 9002956955159259398182) (lf 46732801187861)) (node (lf 134152566751380) (lf 117658213859356) (lf 134152566751380) (lf 134152566751380)) (node (lf 118211661586583) (lf 74773166751752) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724936101521842143284) (lf 1099005865245966440) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 121506840682645) (lf 810742501865848876) (lf 882806687940509752) (lf 121506840682645)) (node (lf 35738221977629) (lf 8265105209906579554348) (lf 35738221977629) (lf 35738221977629)) (node (lf 1135030266232520860) (lf 1004418175557320724) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067180253) (lf 8560117987306438590472) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1335443) (lf 3277077) (lf 891820483057057804) (lf 1335443)) (node (lf 1400875) (lf 109964249694280) (lf 1098999263142838360) (lf 1400875)) (node (lf 40136939708425) (lf 7379562422871689527354) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161865) (lf 909828286174543928) (lf 7584161865) (lf 7584161865))) (node (node (lf 1171471) (lf 3162443) (lf 909808494495481876) (lf 1171471)) (node (lf 131953073684624) (lf 6641602571436743295004) (lf 131953073684624) (lf 131953073684624)) (node (lf 1728595) (lf 123159664394326) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 1044957722384859206) (lf 16040714415) (lf 16040714415))) (node (node (lf 5838921751) (lf 3277173) (lf 990885382684377130) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 8264925065921484406828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549291054346977352) (lf 105014500835340) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16577880279) (lf 1062924286097981448) (lf 16577880279) (lf 16577880279))) (node (node (lf 1319067) (lf 963877534184423468) (lf 9003002001051137835064) (lf 1319067)) (node (lf 516143) (lf 109962840309806) (lf 516143) (lf 516143)) (node (lf 12987084341976450662432) (lf 860288695038050342) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1007711) (lf 8560172030501967134728) (lf 1007711) (lf 1007711)))) (node (node (node (lf 107762072748165) (lf 3326245) (lf 6567788569145960087572) (lf 107762072748165)) (node (lf 129204361715851) (lf 15033983072) (lf 129204361715851) (lf 129204361715851)) (node (lf 128106595131529) (lf 9298167921729048674362) (lf 128106595131529) (lf 128106595131529)) (node (lf 7181262891) (lf 122608834625596) (lf 7181262891) (lf 7181262891))) (node (node (lf 7600842263877932630150) (lf 3342675) (lf 7231889380094826070054) (lf 7600842263877932630150)) (node (lf 100617462112403) (lf 6862999529118679597084) (lf 100617462112403) (lf 100617462112403)) (node (lf 981902380672499858) (lf 1080987063388209236) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175177961) (lf 1099000918181838922) (lf 16175177961) (lf 16175177961))) (node (node (lf 12416458889) (lf 1335363) (lf 8560118010396182773810) (lf 12416458889)) (node (lf 12953526453) (lf 819749695819005996) (lf 12953526453) (lf 12953526453)) (node (lf 138003407855819) (lf 122608834625548) (lf 138003407855819) (lf 138003407855819)) (node (lf 140753999036600) (lf 7231871349203642138632) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 4362346525) (lf 12080144436) (lf 1044946171204288572) (lf 4362346525)) (node (lf 565315) (lf 8264979113515059462196) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1044940128051331110) (lf 1925351) (lf 1925351)) (node (lf 2023615) (lf 990866690986934280) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13356032135) (lf 3309875) (lf 8560090972305744085012) (lf 13356032135)) (node (lf 59927477723149) (lf 1008926176385433690) (lf 59927477723149) (lf 59927477723149)) (node (lf 1053955576127045770) (lf 981890277923520576) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13429788193594314407980) (lf 134155384815676) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5570207763) (lf 3277149) (lf 891803990382575654) (lf 5570207763)) (node (lf 7852171315) (lf 837755298235498524) (lf 7852171315) (lf 7852171315)) (node (lf 51133264076821) (lf 1004403881100640264) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443662547) (lf 127556167467096) (lf 16443662547) (lf 16443662547))) (node (node (lf 14698127515) (lf 837759151358033948) (lf 1044932977064869938) (lf 14698127515)) (node (lf 855786745484361882) (lf 7600959372857044434988) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 68725987057749) (lf 134148203995148) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250171) (lf 9002776794681489833992) (lf 16846250171) (lf 16846250171))) (node (node (lf 1400995) (lf 963877534855512118) (lf 8560181070686570725444) (lf 1400995)) (node (lf 125357748953282) (lf 12080283700) (lf 125357748953282) (lf 125357748953282)) (node (lf 7852630117) (lf 93464864423978) (lf 7852630117) (lf 7852630117)) (node (lf 2105585) (lf 1044916484389896204) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 882806686598234124) (lf 1106053)) (node (lf 8486322024707295297670) (lf 12886237248) (lf 1044943972181147718) (lf 8486322024707295297670)) (node (lf 118210990497927) (lf 102266795671606) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 1044940128856637490) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624369291) (lf 3178821) (lf 1098959680723976212) (lf 13624369291)) (node (lf 12953444525) (lf 8264979093723850162192) (lf 12953444525) (lf 12953444525)) (node (lf 15101190289) (lf 8265123239698251857992) (lf 15101190289) (lf 15101190289)) (node (lf 7584210991) (lf 1098986074036666436) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182981059645083369476) (lf 3309933) (lf 8560280133385698639910) (lf 10182981059645083369476)) (node (lf 31339772796951) (lf 138548935098396) (lf 31339772796951) (lf 31339772796951)) (node (lf 999917328870719638) (lf 1044940126038065160) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980549861) (lf 1099008066416705644) (lf 16980549861) (lf 16980549861))) (node (node (lf 120957017759898) (lf 837764099630121004) (lf 9002893914660080746552) (lf 120957017759898)) (node (lf 68723839311901) (lf 6862999539014284247086) (lf 68723839311901) (lf 68723839311901)) (node (lf 778331) (lf 990873288258060308) (lf 778331) (lf 778331)) (node (lf 139104664527069) (lf 891787497708158984) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 872488965) (lf 3391773) (lf 108857557303308) (lf 872488965)) (node (lf 10994736881380318609451) (lf 1080973874818842696) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 57730333745221) (lf 9298023806540972556346) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257865) (lf 105015709204536) (lf 15638257865) (lf 15638257865))) (node (node (lf 5301739535) (lf 3293515) (lf 8560235087493820203028) (lf 5301739535)) (node (lf 1466419) (lf 7379472334386467536924) (lf 1466419) (lf 1466419)) (node (lf 50033618214931) (lf 138553095848026) (lf 50033618214931) (lf 50033618214931)) (node (lf 70926084186217) (lf 945866978798223434) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1761431) (lf 3449251) (lf 7305793452179133595690) (lf 1761431)) (node (lf 9076653868811560468630) (lf 7379508371979579588652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626206978123) (lf 105015306240012) (lf 67626206978123) (lf 67626206978123)) (node (lf 16577650871) (lf 6789068426640514777096) (lf 16577650871) (lf 16577650871))) (node (node (lf 1826977) (lf 1135014320024813612) (lf 945863679390810172) (lf 1826977)) (node (lf 1564847) (lf 123156980039726) (lf 1564847) (lf 1564847)) (node (lf 843877) (lf 882810541465698342) (lf 843877) (lf 843877)) (node (lf 115457138689183988937637950) (lf 7748524298456525225992) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4764803079) (lf 3244331) (lf 7748380189865518874644) (lf 4764803079)) (node (lf 8633913990596238000266) (lf 16913031292) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 58829979639883) (lf 7896107289032050409536) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726059) (lf 12818513980) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035172900632860393480) (lf 3178841) (lf 7453286337776762372134) (lf 10035172900632860393480)) (node (lf 133603213631667) (lf 7600869292068403839004) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133264076883) (lf 9298167939321234718810) (lf 51133264076883) (lf 51133264076883)) (node (lf 17248952553) (lf 1004423677276291154) (lf 17248952553) (lf 17248952553))) (node (node (lf 101165137297544) (lf 864780748316999696) (lf 97862440943666) (lf 101165137297544)) (node (lf 1531963) (lf 7379535393577343860780) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 122609640030220) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615723) (lf 8117315064743311228936) (lf 8389615723) (lf 8389615723))) (node (node (lf 6510092321) (lf 1008905283517022260) (lf 1062964968028782652) (lf 6510092321)) (node (lf 1614019) (lf 864790090139303988) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 1098969576328912934) (lf 1990891) (lf 1990891)) (node (lf 9445859000902036996286) (lf 8560280116893024223240) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1140924421) (lf 3473719) (lf 7305739396888977145876) (lf 1140924421)) (node (lf 25841409253391) (lf 6641530507245635469328) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322848423038629232654) (lf 9298167925027583557696) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 132507057873069) (lf 909834883244310596) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10134659219) (lf 3408225) (lf 990883183661121574) (lf 10134659219)) (node (lf 7852204085) (lf 9297996768450533867548) (lf 7852204085) (lf 7852204085)) (node (lf 64327672045637) (lf 122604673794056) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315731) (lf 129749620613208) (lf 16846315731) (lf 16846315731))) (node (node (lf 14698111115) (lf 10940022812) (lf 9003074055346641010738) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 9298059827641410191404) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12839492374438441861204) (lf 765693306889125908) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727732019261) (lf 7305712368694143107080) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1315106070263595012) (lf 1080963977066709046) (lf 8560199085085080240196) (lf 1315106070263595012)) (node (lf 125357547602052) (lf 131953475846196) (lf 125357547602052) (lf 125357547602052)) (node (lf 958565) (lf 1044928579018416170) (lf 958565) (lf 958565)) (node (lf 17248952513) (lf 801731996492808204) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 1044936275599491084) (lf 1597573)) (node (lf 3825524745) (lf 105564055699520) (lf 9003056051943247773766) (lf 3825524745)) (node (lf 8486466157489772093634) (lf 864791189650931766) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911015) (lf 1098983324385181746) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944059559941) (lf 3293509) (lf 8117450179329202356244) (lf 15944059559941)) (node (lf 16174817455) (lf 109960827043856) (lf 16174817455) (lf 16174817455)) (node (lf 16174882961) (lf 123159127523406) (lf 16174882961) (lf 16174882961)) (node (lf 16175194347) (lf 945864779774967878) (lf 16175194347) (lf 16175194347))) (node (node (lf 12147925139) (lf 3408241) (lf 9002812842170206535722) (lf 12147925139)) (node (lf 93696104730989123407855638) (lf 9298239962830412316700) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 1062924286098661384) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041812513980596) (lf 828737101985054728) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 270351) (lf 900814488306475052) (lf 945857082723811384) (lf 270351)) (node (lf 68723570745373) (lf 7600869301964008489006) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827035) (lf 1044957719029415956) (lf 1827035) (lf 1827035)) (node (lf 1153060609606910172) (lf 990866690986704904) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 106501) (lf 3473695) (lf 1098993765584617484) (lf 106501)) (node (lf 102816082665643) (lf 1335380) (lf 102816082665643) (lf 102816082665643)) (node (lf 12101532535098123534344) (lf 113262180548666) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16175145161) (lf 1044936275599810616) (lf 16175145161) (lf 16175145161))) (node (node (lf 9731956871) (lf 3457359) (lf 1044916484390453268) (lf 9731956871)) (node (lf 32439150206995) (lf 8043555121041219354652) (lf 32439150206995) (lf 32439150206995)) (node (lf 102158438002440724053245970) (lf 1008919572671791182) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1657395039200723048) (lf 122609103208522) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 14429642887) (lf 3416479) (lf 8560181056392919564330) (lf 14429642887)) (node (lf 4362543159) (lf 7896017206044386557996) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825608357357895706) (lf 122607894986764) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17248985321) (lf 666607517547266056) (lf 17248985321) (lf 17248985321))) (node (node (lf 1826971) (lf 1008913530592428078) (lf 1062957271447273532) (lf 1826971)) (node (lf 11806492703664705601592) (lf 100067638165556) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942183) (lf 1004411579695415334) (lf 942183) (lf 942183)) (node (lf 2105567) (lf 9002902895471056437256) (lf 2105567) (lf 2105567)))) (node (node (node (lf 9597689991) (lf 3359023) (lf 6789167512429386874900) (lf 9597689991)) (node (lf 3020251149) (lf 117660831105108) (lf 3020251149) (lf 3020251149)) (node (lf 12175328513094792527882) (lf 113262583201856) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250155) (lf 120952655151164) (lf 16846250155) (lf 16846250155))) (node (node (lf 1224996691971768328) (lf 3293529) (lf 7231952430489609371686) (lf 1224996691971768328)) (node (lf 8929061900174174208146) (lf 8264952078723155656732) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51132995625029) (lf 122604673400840) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255348851) (lf 1062964968028889170) (lf 8255348851) (lf 8255348851))) (node (node (lf 1946378259) (lf 963877532305375248) (lf 1098976173398392882) (lf 1946378259)) (node (lf 32439015923739) (lf 9297996777246626889772) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956382669815962) (lf 120952655151116) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 6789167505832317108232) (lf 8255135803) (lf 8255135803))) (node (node (lf 15100813469) (lf 1135006070465912884) (lf 129749620555836) (lf 15100813469)) (node (lf 1613893) (lf 9298023803242437673012) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 122606955495466) (lf 1990819) (lf 1990819)) (node (lf 8658067521) (lf 9003074032256896827400) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13490004103) (lf 3440955) (lf 8117396136133673811988) (lf 13490004103)) (node (lf 11142328850567594852366) (lf 6641602564839673528336) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040714443) (lf 119860189937736) (lf 16040714443) (lf 16040714443)) (node (lf 139104396091565) (lf 1004418178778546244) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12013723795) (lf 3514795) (lf 7305793449980110340134) (lf 12013723795)) (node (lf 64325524299797) (lf 7896071240443822080028) (lf 64325524299797) (lf 64325524299797)) (node (lf 1761367) (lf 891817738707189768) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 1044956066809110620) (lf 2007157) (lf 2007157))) (node (node (lf 33537050976269) (lf 89620667334684) (lf 101160975827000) (lf 33537050976269)) (node (lf 68723839311931) (lf 119858310889516) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441811996) (lf 882810540257738772) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 68727329235005) (lf 9002812823478508863496) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6912663591) (lf 864793393975787578) (lf 9002956971651933814852) (lf 6912663591)) (node (lf 56630687948871) (lf 963869282075836468) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638241477) (lf 1004403883919212594) (lf 15638241477) (lf 15638241477)) (node (lf 3195139) (lf 1044926379994693644) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597575) (lf 3457297) (lf 120952453562380) (lf 1597575)) (node (lf 860217) (lf 1080969474624847936) (lf 1098993765584666706) (lf 860217)) (node (lf 8486466157489704943750) (lf 12214501430) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266164902) (lf 882810542673657912) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887652990688889487364) (lf 3227975) (lf 7748524305053594992660) (lf 9887652990688889487364)) (node (lf 16174653585) (lf 123154966773776) (lf 16174653585) (lf 16174653585)) (node (lf 131955221397648) (lf 15033172052) (lf 131955221397648) (lf 131955221397648)) (node (lf 16040943823) (lf 990900776048754758) (lf 16040943823) (lf 16040943823))) (node (node (lf 810733704834072708) (lf 3506545) (lf 8560118005998136262698) (lf 810733704834072708)) (node (lf 135802102669491) (lf 7084333445201925619756) (lf 135802102669491) (lf 135802102669491)) (node (lf 12691792317210438565960) (lf 1099000913752653832) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2023667) (lf 909801896485683208) (lf 2023667) (lf 2023667))) (node (node (lf 778267) (lf 13087637548) (lf 1044936275599753272) (lf 778267)) (node (lf 1564735) (lf 9297996778346138517550) (lf 1564735) (lf 1564735)) (node (lf 53332555800609) (lf 1099000914557960212) (lf 53332555800609) (lf 53332555800609)) (node (lf 1056879) (lf 7305793433487435923464) (lf 1056879) (lf 1056879)))) (node (node (node (lf 565253) (lf 3195173) (lf 134148203937804) (lf 565253)) (node (lf 129205167038635) (lf 14362894422) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490512009) (lf 131953878499386) (lf 13490512009) (lf 13490512009)) (node (lf 7315742795) (lf 1099000916973879352) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892706443) (lf 3195219) (lf 8707908119275567382548) (lf 13892706443)) (node (lf 11289920815357227335731) (lf 6862972507520915324956) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 120410953375891) (lf 1008923970718318676) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194349) (lf 1044946171204460618) (lf 16175194349) (lf 16175194349))) (node (node (lf 12416376969) (lf 3383707) (lf 8707908131370195288106) (lf 12416376969)) (node (lf 12416639157) (lf 6863008545114027376684) (lf 12416639157) (lf 12416639157)) (node (lf 121510733439131) (lf 107764957872140) (lf 121510733439131) (lf 121510733439131)) (node (lf 140753999134952) (lf 9002677715489687502856) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1564815) (lf 878304193998700596) (lf 1044943972181000252) (lf 1564815)) (node (lf 12953526433) (lf 7379535397975390371892) (lf 12953526433) (lf 12953526433)) (node (lf 1925349) (lf 105014501244966) (lf 1925349) (lf 1925349)) (node (lf 2056415) (lf 945830694444744712) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11208351879) (lf 3506479) (lf 801722101559345172) (lf 11208351879)) (node (lf 59926403964941) (lf 981902379597906006) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410416439435) (lf 123158187999296) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930667) (lf 127558314950716) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1319057) (lf 3490139) (lf 8560118003799113007142) (lf 1319057)) (node (lf 4094074931) (lf 100066027552796) (lf 4094074931) (lf 4094074931)) (node (lf 46734814781461) (lf 1004393985495842824) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255332403) (lf 1099000918718709842) (lf 8255332403) (lf 8255332403))) (node (node (lf 6107389979) (lf 878296495806578716) (lf 891810588660383794) (lf 6107389979)) (node (lf 102816351084699) (lf 7896071249239915102252) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555816989) (lf 127558314950668) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980598971) (lf 7453250292487068925960) (lf 16980598971) (lf 16980598971))) (node (node (lf 12953329809) (lf 864791194952532022) (lf 1098999263142838332) (lf 12953329809)) (node (lf 11953940559313576148996) (lf 8043681235024925491252) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315726437) (lf 891806191083634730) (lf 7315726437) (lf 7315726437)) (node (lf 2105597) (lf 81367887151116) (lf 2105597) (lf 2105597)))) (node (node (node (lf 900799099506311300) (lf 3350935) (lf 882786895388966932) (lf 900799099506311300)) (node (lf 16040452267) (lf 7084360451406527102992) (lf 16040452267) (lf 16040452267)) (node (lf 16040714383) (lf 927851480038883400) (lf 16040714383) (lf 16040714383)) (node (lf 1080994218402152620) (lf 990899676537126980) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14161436819) (lf 3260771) (lf 9002893904764476096550) (lf 14161436819)) (node (lf 134702322573461) (lf 109961632350236) (lf 134702322573461) (lf 134702322573461)) (node (lf 103366625961301253300994070) (lf 909801897895477256) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13724936101522781798452) (lf 1099000919389798492) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 85837127537679366701088780) (lf 1008895937198424092) (lf 1098979471933276216) (lf 85837127537679366701088780)) (node (lf 33539064438813) (lf 927836086876094508) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218653) (lf 1004411578487455764) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658288700) (lf 7453313342881852227592) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 56628540137479) (lf 107214866645050) (lf 1098986069003272260) (lf 56628540137479)) (node (lf 98530627489893313900199942) (lf 1135006070466052148) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099008067021611204) (lf 1004410480989077554) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3285391) (lf 882798990016725004) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p39142 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeac3b487ce87d701141f541938de603fc16a41918322069c0c9490b8c16014c201480983b20542401c08d0b9a172c2e3825102d200aa1fac93310110fa62ee83e9233e17cc8d085f5234617dc8c3803f07ea45dc3fec2f504c607ba1fad177108a200c44b88410ffa242c1f4919f0bee461c1e3803f0bea468c2f991a10bba1dd413183e30cd20fd431f91948df31be48d143e987d24a961108f82a53b05d429588c38eda16223a4c75f0f9d1d163a487b30e89229e3f08790909b4b1c42043f589ea13bc26e9075233a465c07a83f48fff1dcc33447f59136223a1fac5c30b82137495c43e987d2468480985dd253a468c3ff85fb230e0fd44618897100621149668019254a4654959888f0fea213404080190b8a16f412b8647042a08c445390daa54b38bc7188091011e022c88e825725424a9c83a48c3878e4afc1ef43e98cba1ffc94e86210bfe11141f448a784da082a3ffd2c3253a468c96285c50b864b549529187008600ac96f88c320ea00ec2fd91a10bba16fc2de92b104164474136864104b207bc41e88430fea1ffc4268231010e229c8ca52df8db21b6c8cb80ff22894b763b984f30e09229e453846891874b142e285bd1c5e38c410a90db04160a0446152db806e09940f752d98c7e199296ac5c50b860be41739075228a0104079802aa54b00fc1e392c5253a468c96a8041202641d4952889710062114950825725654b5601f92c5253a468c2ee85c50b8600ac96a889710062114959803f22ee4b5e17a825503dd4b561e392a507c641d426e80f5232d4b4e320825f0cc94b463ba8666a59f07440a652cd8bf600fc8c352cb87be19a4964c893258f24b448552c580b64b0e10a90daa57b0bd4957c7750e094ab606e849ea53b17742fe9187078e00fc957929d108a200c44b83dea53b4a742fe9187007e17742e285bd1c5e38c495681ef042a088486d8f8300b6082c14088c320ea0bcc8bb52b5a56a2132461c5c50b86010446152ad8bf24ab48d052af8bfa461c1e385f9234217742e185bd0842109421991911f06017420d846d08ea465495792b3a23a4ac62e285bd042a4aca957c63f010e096495e529d8bfa461c01f83c70bba4a741ef83f588420fd294ec5f923424ab404080190b8a16f444787f5109a085486d820b04f609b4940911c918700ac0a080ee914f229c27984e1233a14ec8cb48a79186249c94e87050ee6467237cc2f522ed141e397813906550fd61fa919501224474809825707ea465495888930ffa204480992bf01024abc04f43f5a57e0f1c2ee85bd0102009400c8507111e224c44b87f50ffa200c45388fb12162114961919f0be617d48d091a3255a18fc33481ef08ae1be423685bb08360fd48c852c3803200442198f832583037403f52bf8072404a283c3c70bba16f404080250032141c8d185f90bea46848cf863f084a4ab48c8841b08da4af622b88a70fea242495dc6270cc9141e1e385dd07c617040128021254a13bc26e9075233a465c265850723224aec8094507804a170401084cb02de14ac26483c70bba16f40408019002238bc718841b0a0e11b405f81c308aa061c453811f0fea050416d883d1f0610cc8cf85f323424ab40f752bb8a560f1c0408425084e467c7c192ab0be603248d092ad0c7e027c94b8458a5630f1c2ee85c1004a0084809803907c64ac48c88425233e17d48d184ef09ba467495cd1970a76132a958c5bd004a006495852b7914e4ad6498888ea567436c13d820aa56311d420d52af81920064008807100fe3e0a956c26520250fa6012801107d14aae00c801100fd4aa6453893110794a9e0a0813b03854a962f6803d09ea0f8a951c4e101ce0442950c5ef05f207ba94fc72f0272144294ec52b0a76465c1e686d901ce12e294dc1112533210c413c913104d4a5e4538931101d4a5639887370f9d4a3e3ae85528cd70f4c94746678cd616c43335293828604f40e152918c7e19a2947c6590122119a946c5db0d521b943e740ef81e203bc0e1528b8b361a9c242479b879e0fa23ccc7990f621e6a927c1e905fe493a944c7af0d6e24f4943c93f12294a1649888a691371fd444d527b800a0b8c93d5283926221321f7c5fb07dd4a063208230a4ff04bc0e1527d8ffe230a483c60308011fe63fc8906a4f70d4436d82c290cb1ffc432489d8ff2227293cc3cf07d949de1e783eea4eb115c457c8af10a549ce3349271914e24c4484526f8fa61ada936c5f7079e110c1f5526b879e17f41f752698da218e2933c0f3023d22be40188ae909f24b4427526581ea047a931c0d724c323cc40fc91d103d1a16099813700551a0634285bf0d01497e09a81310055497609581290055496e05680d4a4b3019c10643bb87420eea92bc08904fa094292ac2fb01e60b52929c3791855494692884cf09c64612928d18709ae465a927c0f30dd20b52926c1a90362063a925c1d1025a0542924c16302ce11a2923c7b90f6e49160c281870385490e0d581b3031d469e17a91a6a4831094219842f1f6148ee0f285c9059e083a91cd23b248248e2812d00905ce4092920c2ef05ba455a91dc2eb247548fe1ea91d11476290c2548a3ea47b14b45215239a47248ee17a82df229148e68a082e722fd48de02f8063038548d626884e3215948ce1e384eb07b948c6018803b006e3c42917c1cf0771) (ReplayFast.packedGroup 6 0x1dfc476893f10e60ba41ad47fd8bce1ff29f0c04524ed0d6e1d1835a86bb0e8c1ae45398b1e14e229ac58f0a6913f62c884fc8a03164428044ff8b2213fa281c5910a0511be2c9846e88e7164c23944558796115222cc3cb08b1114e1e5845289730f3425c45a38b1a168a2d0c58d0b4148d62759234a797079c9e543ef879e0fba9e1c59727854ee60e793b8a7570eac9d543ed879e0fb2947c597251d0f0e1d483c2a70b16549c2537983ca4de29a6c59926994e360f3938ca6db0eac9b6537d87aa4df29efc347250d4c2630e9308a7bb073499253bf8fba4b7a9a2c64726894cb6060932ca60f0f4c98353118de64c4296dc5eb25b54b161d192c492170f2448543eb879e0faa146c3af051912162cd84848493079c124424d83ce0932125c1e70495153e2cb854e87cf0f3c1f3446b87a611aa232c3d308c9118e1e98462a4ab07a492a4329875a0ca2196c3ad06590cbe1d6832e898b0f54262436f87560dba1b4c3ab06d10d9e1d58366841b0794106420983ca0822107c1e5041d093e0f3824ea4af079c92b42d183d20b4216ac1e905a913361ea84cc898f0f54263420783ca081a20ec3d1083914562cc85148a27166428945118b321442193c3ad064d0cae1d6832a85b307a416c42d383d20b4a16bc1e905ad09460f38250883f0f4420f441b87a2106a20bc3d1082d10661e8841888cf0f4c233446987a611a2265c3d5099514362cc850c8a1f166428745ad8b2a16b22abc5970aad154e2cb85528aa3165c2a845558b2e1552924c3d324914eee1e893bea7170d149dd537787aa4dda9afc1e726bd17662ec938aa53f166494f419383d2064a283c3ad0a0d4f6e022926aa7b3496410686130895082e30e820aa09b413482a910d09d643fa9ebc03d07c14cde99b83e0909724bc425486d925e21b29eac16503114f4e38193d187c24f3e44b8928a79b03949cd53cb84fa022412653c980be02f497853c783ba05429e2c66d0ce6176a9e1c16f251d4f0602d806708954efe033861d083d02f606080bd00550f861e383e0a77b172c00f92f0a7770eb4392812d06554ee62c687dd0b454ede9db84d309da13a484953b586ea4ed29dbd3b709c2137484a53b7a15613d48f844c987aa1322826d04d21f613d4828504d89da13a482653b58ad24e3a9cac12f27294ece0e38375276305640c053af839223e40c08833911a20ca9c7c1cf271d4eb60af8757095214d29d5c75f06d14ea612283688b4f16342d343ed80860fb29d3c6990d2e176a9d2c3ad025a0c9a9d1c58d039215a42d153a19f323c940bb8f3a9e734e8479c817b02fa3c4279ccf3902ee3c8a9d0cf311e3205e47cb539f84f6092a9ced09d23fe13548fb539b878e00f4087933707c1132637984c8a733058c0c453978fc219dc3c953958b321cac2068512a727367c76f84df1d254e460ee814c899303fc264538f8b1a1f742d192e307754e361e986590bb54e2e2e5801f04194e262ca81dd0fc616b21b5c3ab06d54e1e0d381b102914e160ee85aca707190404185bb0462240c42ac87f10a94e067a28f2b02ee3c4a9bfc1d1036206329bec0f509954dee9ba937980b608329bbc5970b3213129bac61b0c2e1f3a9b9c23706d14dc60e88148a6df0f5407a84c8a6db1d7c1b552b38fc24aca1e1c7e507854dae1ea84c8901b23ac40652458f8e1f149225369825a0cb29b3c1e50c260822943c3a903b60f0a42bd28710ad4d96056827886db0eac1b6536387561d7c1b6536182ca063a9afc6590122093a9aec57f09494d6e041822ca6b31a9435085daa6af13e429243dd878e0f729aac08304654d4e225847b083d4d4654b8aff01322d92907d20f23f610b48f2534184be4d02907c433084e483a407d283101d4d3e3dd87b10e8d4d360978510a6970eac37286e906dd49d61e5864724ea4d129a4c03926854d1e0d381b102954d160438232a68717a41f153418bd219041e38083007208cc95a83e2912f23ac44b533f834e06c40a8533d81ce00ec17c84e125424cee94c810e905323ac41446cf8d9e1b043e7533983d204ac07b820d0b920b5299bc899105721fc41553358b8e17243b553338b7e17043b552598c3a4962998c10703014cbe2f9861325e54cb63e087bd040a0a32995c3a90fe2078c1e153298fca1e5a993c935126e245a1dcc7d707714c962c687d90b494c8e2f387750cd14c862f5864101064b6c118928310794c7e97987df0f9d4c761e8859b0b32107a98dc7350e7a1f3a98cc28d011603142335317810e08c2431c93110c54c565bc866319654c4e10e821321ad481e2f785eb240d054e2ed87090cf5053e0a781a902a54c4607f84cc862f0e9418b530f80660f7c03983f587ea224296fc3a125bd4c3601983dea6170f4403080c5083d082e0f280670506082a984c31b24b14c1e0b3816308c94c164409303927e215a0bfc58d0b4a05fc980c8ef25ff24dc41752fd83b64bee0978150a5f31f642c6868d08e64bde35b92f5a50e22ca979c75b0eb2176a978c1e5041549660f29258a5df0ea41e152ed833a034a975c68f0d6d4ba634781f304f14b9e2f9864d0cfd4b962c681cf25be1694971c88911eb23dc47a52e1874a0cdc96fc1cf07794b561d281f30d1e09e40d08318a59b04b40ed834102a14b163ab815f06b54ae61d5876725671a5c3e752b18b2e)) (q (ReplayFast.packedGroup 6 0x73c11483730eae057ca02835d29b721d444154d98c9e0932a6bd30504ed53560e79404a9a705949b6548991fa5222976c1c5104220c497654d1a4c2034aa67c23706d95336a66816b05a153360c994cd05a5517e0e4945e8f031d443c0487990f20602a66c6f10aa522de45b88f2a9970ac496254c981e60b42a63c1390a2553160978512a7b31f549ec54c387aa0f4c2a854c18e3a0c5aa5fc7d3038a198c9b9c09926e552f6093871d26f552ee0b581c2a97320c40c054b780d603520c1c833030521e64188878905f15ac41754b582b614d2a59c09f2963205c44c54af9002214a98bc105262d52b63fc8890a9571f043cb54a98ece08fc1b65471875651c2a53c04100b200aaa52d1d9210e13d48d854a39f2e084c87754a180861e6aa4fc61908395276096814ca92308f4a48549b91ba23baa4cd407277d525e4188888a92b02bc0695493a8960f82a48c2cd0055523e11b9362a8b70564a2d48578d1e4ba442b86b4a91b05840b1802aa8b70e0ca2d548b8dce4dba192c32505a9522648a86b4a90f189c0389368a90b05949b1548387e21884035844aa9030fc4239547f8f661eec3cb547d814619a4a3dc817122151e6128826aa8ef51749ee54758e4e1f3aa39c69508e151c63b1836b28df1bb43e7546d8d2a09daa35c88911ea169aa34c0390145519e3b3836ca8cb1d742bc8796a8c7040c0a65461815a1a3c9b95423871e508a349c3830d25517e2b587d50b495176479891b103e23b498180ad0d1e4bac49f821b01a950fe1c7943ea8b71d4c1ae54598c9e092aa2bc5fd24f149fe2cc927ea8ab1f5ca29c3bb0f0251464898882a89f046408a802aa89b073c9e4544b908e2262a24d2610b4d511e9818818a88b08ec32d5443a4be0cb2a20c0b308e550fe0e3856b279150f63b48556a62f055c0c05301839202649ee930111e6067440f80d28ceb19d42ed471b8e3a049c28146938ea605641d1856b0faa07242c688ed11de21cc97f891306ba0d6c0c081830f021dfc98b80830c821b6c072866512124a0c431883b04620b0438d869311f950ee096832aa8071a34a0154398776501c06954378d1e502ca1ad3f90d6920ce419893aa867057c3ab835ca863400c132913ca85f06ac0dc814aa85b184ca15c05b25e14f669ec85a4a853184c97854278bf60f9aa12d4070775508e3eb83baa843059c2aa541f8d1a11c2a0ec07101a9506e30e841ca833056c2b294178ea214daa0ac0af0d1a035411086b6a82717aca08c26525b62134334530183924c02a07c82b11b150360b887690aa91ae63e185128d671ae43cf86b2a817071ca04c7db0775501e4108888a80b1f741dd5301a7ba4c040c153c98fba4f22a01c0af08e14fde34693f70d6d500648d86b6a7ff1d742aa53fd8d1a4fee1f98472a7f3222c49053f7a7da169a9fac05900fd4fce0ad8751095214d29f8c6270d1a1ada9f7c5a527db23d448f53eb916620629f4c69504f14f9e3099378a6d303549b486b6a7cb49f444a53e3837205429ecc781122623ba9e9d3dd24c203529e4c3bb275b222447a85a4a753225c41b539f90aa20e202cc05700b2070a9cec801106d4bb69768182a4c7498c9ee537b834a23fa9b9c0d30d6a4da64118920a6cb17b49e95343880e144a99cc0af01a94cbe113835ca64303fc37982d6a633003c00d811ea62f1dfc2f3878082a717e40a952cb878e4b2a987c1e527b14c361d69368a5cb07949bd417f839205fa970c3c7261d4b761e99318a5af07949e452bda76e4e72959c5e725b94a862f792bc8fff179c3ff527587424b92919c58f275948be1d793a8928b1d6c9594943810e49d24a0c1e5273d24fe1d39364927b0ebc9b94937825a4ce249ac1e5265d0ee61d083b892670f1c9a1493184ca4c82497c3c7261924b63239316920f0f24483492780764a8248ec5ef25ad23de3ee92e0877b0e841de4277874e09da22dc3cb08b523ae0e5925a8b4b16342d243fd87920ff2201c3c908050c661d2831884f30e9c13c4275874e09d222bc3cb08ad237e1d0922e876f0e841db43b587420ed21efc3c707bd223601e923287b70f1c1ed43e3878e0f8a25bc3cd096d0ffe1e483fe88030f24200440587921012259c3cd096512ee1e684ba896b0f3425a45378b1e14da238c59308e114ce2c78532900f2234403488b911a222a430c88d10c1208e4468822834b23dc0d2483191ee20c245cc8f7117121fe47b88de904323dc410400d90fe0032423c87f108d205e43f881690d321fc434480191d6200246bc8eb11ad20564758814918b23ac462491b923a246a45bc91d116d217648e885c919b24bc4664913926e24d246ec93711b921d649b887491fb24fc47e4805927e201246dc93f11b5232649f88c8916724fc4594873927e21ca435c93f10d5240e489892691cf244c47348d59226235243ec91310f9239649688e4915724b4455487b925a21ea408c92d1021234649988d0907724c441d47f392621fca45ec93111791ebe4a087ae920325143d748ff92861eba47ec93d0f5d16ee47f85ba91f723f42dd483b91f616ea41cc9030b7520de48085ba834b20e40d24835906e0692403c83b0349201641a81a480ab201c02a400d900a0032400c80100191fee3fd800c8fef1fdc00647f38fe60032417c1c90b1a16944778937105e05640c089350ea6) (q (ReplayFast.packedGroup 6 0x10cc4974cfd807e0f1c1d583ad075e088410382092a265544abe80190b8e338c12886db19c2560c41e889b1076191c67e558387560ebc1288ce1123a33aaabdcdb52af63372ac0c3092a760c12abcc5cf0cf554ee1d583ad279b03cc16c52bb82ea162a6c9cd932a313b4627a93cc9b27364c08195132a35364eabf8daf2b024aec035953b084e08846c981bb0f8e144c2258ee717ba13e4a458ed0aa7736bc1108ea2a57736bca9d92bb2af154eea898d0ea577560495d8daf07560eb41d784252a76081c10495130032171c128844b19c20d445df5581aaf63a0aabfc2db25760b7ca9dd5131cba088467552bba57654ec70748fb91f61bdca8c557baa2655de1108cf0aaa30eac1d683af2aee081a607c89707bd23ee1d583ad075e23ec607953b2aa255de00d82d90b920822aa8c3ad075e081aa9dc3ad075e081c02d822119c54aee1d583ad075e0b4c16885c9041f006c1074f0787560eb4747953b1bf5303e1d583ad1d063c1c7808e0f007e551c37482d305b20bfc76882db01c2364c72e84df04c6554247dcdaf07560eb41d788fb1d063a8c78083c72a26343c2138d5b125e223c44c884725b6303c10382090032171c3008251107619046f64d158106027a47dc22111f6544c67848fb91f6544c68a48fb91f600fc6d7951319fa33dc44d8425111e0f7a67ecdaf075a0ebc10382092a26012400c85c719ee33f4233842508da241a47dc03f078e55f4226863f2aee55ec607883711f6225c96392bb07bd55f66d783ad075e1804301820f00b633daabbc7c107561f2c1d683af04a655dc2e3865b041e0064124557b807e36bc0f78845112e0f7c2129579aa2633da607c3ab075a0ae415a8c0eaaef0eac1d7825304b2092ca898ce0aaeb0b7c720557387560ebcab8c659012209426daccdd075a0ebc6da85bd041155b6320883aaa9f191c22b5541802649daa4bc5c708cd37362968b089b6b36d466e4dbf8bc20ba46df47f7913a1fda6e3c46d01921aac24f4dbf8db6553a6ddc4f907f9231646288449b6b0eb41d79277001e081a6d7c3ad075e1874033820e9b430eb41d793669ad718dc39f4d27a92e060266ecda11a4e35ac66e82db2a82371ca928daf0be200fc0f78845112e55b46da803f0be2349c6b581bb0f8e36fc289842307c213442748dbb29163732ab6d5411b8e10f43088d271ad654946d78dbf2ada13a46e6956f8bea49a2ab6d5411b8e349c6b58da119ba0b6ca928daf2ad700fc2f8956983de211444b83e2aacf1b4424d5565810a558e4229561902a028aaadc11b0b055506aa08dbb0c4236846938d6b19ba0b6c3dc87c71b7e556c6d7955fa7b61cfaaadc5e5007e1344217949303dd55062f28da11a4e35ac66e82db2a824f84aad555d8c060ff2aa0cd271ad617946d08cdd05b617049b795412ab736bc01f81ef108a225c6df803f0bca556621783deaa8306ec3e380450f3610e42894da380ba1072693cda319ba0b6c01d9541108a20a46938108aaaf0214051555586ea0e3c62255419b4200ec66e82db03de17742f885e51b5e55046e355538d8e1a02aa8d33b03dd553e27687029b57210c48186fe9b4336846d5554d88860f9aaa0c103037606b4aa0814a9a4f349c0bb8daa9b47039c0728dbb2a8e368aaa5c03b021d55262fb83e6aa8f0eac1d6954581fe1bcc16c55438c9a19eaaa0c44307d954fe36382a4aa7b54c404f4da184a6098c12a8da09b9709a4a2c4da19b963684a2cc3ab075e5162a9dc6e905a554e61ba8bc8aa6f51ec05155358106028aa99c3510c824d52a98c811108154be5648ac706ee2b62a96c42d0c06013c20155218c221072a8bc6e101da12daa8ac1ef0e06240c4214da79052043a223c4472a4133766d38dbf19ba05146b5952d2a2a17942f79516aa5b13ac2768daf1b9a54a62fe9527808649daa8acda719ba05146b59527007654540878827108654a40f7552b8db61c0aa94c25319ba0ebc1d480dd0545549e1d583ad01c203941688da299bb36fc1d683a91b4e54540dd83ab035a0ebc66e814b006253246d182211b8e1cec6e685ef0db6549c381892b108e07bc12986d10549549e2748daf2a4b17dc9f05523866e2f3aa90c5f707d9369e6d3821f043a371c66e83af07520374a8fc6d105555476373937caa3706ec0d6814aaa331ee43e3873eaa2b54546d182df1b5554561d583ad2a29545e6e3873b1b99545616994c90dd235ac17c8dccaa270eb41d7951180b6081aa87c389077154361d1875311f9542ea858bcb06ee2efaa85c37d0712309a435c377024e1c741588333062e0ee44358880a873072ca1c550989821452a37c6f128dd541e0ee812f0b5a1ecc28954b78c4252dc22555058c9e19eaa39c0b328e5540e097814aaa03067406a54ff87ea0f722a9c1710ed2154aa7ec7e90e8553ee05a80b7005553e63f494f2a9ef058c0b0807900ea00aaa03d407077953d60ac875306b553ce0eb85aca9e31f74a775495839a5252a77c1cd0b4d53b638e8127063121de4368876a9d71a3435a5315a62a32c25c5c17b02fa3f9255bcab71716157c55d4ab78aba15ac55b54e982721452a73c1610311539607e80f90385538e242849aa9c3063c9b08163049d537e22294a0a9bb0eac0b281c2a47705941b64325a4760c929e7d3cf0df9530609394c0a80b0b6ca64923882bf) (ReplayFast.packedGroup 6 0x193c33f529d8db20f941f38825105222f449484b90e0a14ac3b686810926160285fcf67124e095c13082f90bde138436c8215217e4a8c41489290e0542fe12990bea537124c2c550bfa7023d6413d94d89ecf17bc17c84e10db2039c94e48c38086230c26a8fcc9187010c4618fd50222039c1f283e7005a0054009800f079e10e47db8fcd09f23d9c94d883d1f3a098485f4f679f6e180c2f283cd094e18ec2e7864f1ece095c85f883d250620ec9aa8c9b0dc20d3ca7482d91eed4a6e7e68fb709f2129c45e84b719361b54286872b0bb542fe2f281ef05ca0bb410a8f771f163d5418d90bf2453172410650458d9a19fa7e8c2f302ee4a6c0f748c58c9a119a461c3e52a9904461f283e70886010c0168011001e044427086d901ce0be42f788c51fa64b6c41e8845108622f4414890309724a8c95987050a5605d44618fce918b17bc17c84e10db2039c46290451fa248a494ec83d108a210c45e8829120612e4951929d0e0948a6493825304ae08547b28f5304f609342e392f0a08b0be427086d901ce05e49518825104e22f442184b9124e14ac29682571f7a3d947ebc65908d1231617c84e101ce4cea088c0431fae010c073802d1f9a1354914811087cb010c02285fd0bf60f942fb88c52b4a135427090451f9956b613d92f0a08b569427082212089371e31f95b31b8e56e2822d22d208a56b4ada55b9810a027aadad2db108a20a4073802d23c605dc08455a5ab6a569485b55b584423cfcad5c4d31e6d4a862c081670b153cf62c0858b1e53059c2ab4f2383a206226e3cdc70cc923164628f2304423cf479f8f110db23ca496d884312064a847984f2985ea3cc2791c5bf0bba16f40168011001e3ca411086d901ce0f3417c95ab1e4e56d425b84b909ee14ac20e84691e3a3c7c301863f0a5a16ec7918903104e1c14951876d2b6f05d42c455b585f256d2ad5c2f90db256acadac8bd12461c0aad5d5ab0db2039c25b84f7083a3ed427c8fcaab67021431f84569b4f039c6d352af85ee4abc0bb892910524a8aad8c64104be4d52ad7c31b04193ca6ad782211e5156bead782211fad56be01682212452039c088d2db108a20a408881771f3948a61798f9ca17f0b6c17682d506363e2a7f3c31b05a923162e085bd005a004c0078fe7118a42fc9169045245256b617991e2a453039c01692db108a20a4088817723c542fe07385dd005a1b64914903b04ca0be4ad6892709722114421852b1052240c9518705256605d43b6858924493f9e85f90c11e763f9cad784f7083a428c27c90b6ab5f42dcad7841d190610ac85155af8db2129c94f95af25b6210c48192a1211556be16d82e705aa419a462c4a7118a107427b929f2b6656c4ad7922cab6756bc82255b181ce56bcad8933ba6764b6aad8c2db05ca0b548b655af81ce1b6425b95ad918e20ac17c810e918b23148189215242e56ae132933c918b039c27c95ab08563f4c7ea8f250db2099425b88c5124d56ae27c84a72b53320cad3c12f0a1d569626a84d32181568e38a8792a9d31cbca7455a18b7e16f423a841b2b3f0064233559d807e07ba939c0850c7e49cc22b487b83de0e7443d8840ab2700dc0188f1aaaf708f40b683669ab703b416f82c32b2607ba69cc03b06a2039411988512506219441e82c30b6607ba697c8fb042a084c0a2873b1a1d34ae6978d2b05be34e2695cd390be200fc69581ef108a225cabd8d5107be10bc39d8d5aab371b9caccc53b26f9565e01f85f107c556563ee85a4ab27218c41e41f583ea07dc9ce4d219a4234e2ac8c78f1ac317e438b4d219a6634fc6978d21007e17c416f8d2b03de211444b83e309d635420fcc8fb07560ebc0fd81f910721fcc31d808104a134ae129825504c634aca2c8d60ab1f1db4334558d908a20a40844bb386ee2cb25c7cb8f03e62eca434c2c310d220e2ac5c1f315b5562659f8b1d83e62c72608c38f16ad2ed61d583ad07523034608838f15b52b161d583ad07522ecc5da8375158956161c18c2aa95f52bc496557f8c8219926d7c3e3259219926a5c3e127ca12da699cd4b1a6535960708dae9a97084447d4d339a7e55fc76d8d21007e551c6ad8d4b1a665624ac38d6505f25614493558787560eb4ac35589875e0ea412982a50d8e35841318d38ab0f1ba417e82d2ab0b1384073933aa55f138436c92aeab070a7c31c557f875a0eaca6482fb2af723ec1088d32aaef1b442524edb842a23ea75ec4dd0e053a8e76480e7021d39761d783a90555383e32087fe9bdb14b422c484d909a1992678c08508ad3386320863f1bda55cc75e4cd399a600cc6704cd399e200e46694da1a8f64a4266ec6e726d523ee66e8da111f536d62e782509b5f039c1d583ad2a8e0b643748eda87eb0fd41f04d93810602146ec95731cd933860178d3e91f736d447d8cd98bca17c474148fb9b6a337447d957f19b2544c6d78ea31d06343c213804f007e0eb41d783a9040e0824aa880190b8e18047078ce119fb1b341524ce187560ebc1288ded04a607bc72e883d06a24a0c44d934508023af4236846699b333746da8d9319b23382675c5c70cf5338610f82212a26339266cccdd1b6a33f46d783ab075a0ebca8982070412554400c85c704a255ec1108d1b19ee338c6708301084a34142258cd919d613ac1a88c3299fb544c67e9576aafb)))) (q (q (ReplayFast.packedGroup 6 0x339a0e0c09d038226a410a8221028a337a67ec1cf0fba0ef497193b899cf39f477a8ecd09ba0f8a4d4c09d043e08546d441c1806e17940798d1303d257a40e08599036e165c2cd93bb19fa024c10f822129b2388c7158e291c4a339c1e38425010a010402d83df0056223c4d489a3263a269aa6cc2fb0f7e06dc18d836d299133f63db81af04f6536400c820706364bbc67e55c1a9620f7a258c7f3096220eaaced5e50a5951f60c48584a89316642cd86050c0635b49dd8d7ea63b12bc1fc87f2a5bf02bc0e68f0ba8920352772c5990b3618143018ebb9b664eec7354ead80b60c6c13d82068a63571473b452f8a6214bc9bd4e9d8b32166c6e193bb1d393a1e2cc859b1ba24eec7564d8381e60b5a588c2e71bf114b6af38b1127b63aec2968e81007202742f195c31d9e02141e585990b2e166c6c18c9b193a32441f184ad095e113c44787f3107601241fc8e869b07570c76784d11dc914b675d87bf0a5a3c2c96f8d829ebf16542cb85631ebd4b7eae184e31d993d7e2b48cac9e17135c7af452dab861efc2ca81af036e165c73b852d1ebe32b42b4818f16113be61308e449dab193c33e4ebbab863ac475d8e7109ae360e2ca81af036e165c64e8c9f0abe063c5824b11ab8606bc0db85971b22360c0c58d870a5a3b5458884cf1b193b566c8817d1ae93b062f28ea7806e07ba743c601263a3a82701c6e901e60bfc16b4db99c960b7c6dc8e291c06397e18d924e9c2317c4ace4df18b2a06bc0db859727b657026e6c0530c1610023fdc7fb1b2f22acad94cc5a56e24ca04ec09d1d0e331477c8d971daa135c6f88ec11b9a17a431f803f1266224c9638e5f0ef2098c3344d97998a3be46e6809d1d0e16642cb83d526223844ae28d97007a13c40728933113220ac085817b1cbd357e02e931c998b357c2cb85950b0616046e6809d1d0e17a46f88ec10c7e197404280392baa51f204ecdcd0cba1efc3db85950b2e02747538cc49dd71efc3db85950b2e3a9e3c98580998b3a9c76a809d1e16373432e8df11d821efc3db85971df21e4426c852d0ee63312753d5c5037a16640d78597098e4ddc00985c124f2202e222814a813b202c77585fd013a06f40d784f91d4e57b40a5804525bd57b62cc859b2bd937366e68d5e9e0b1e3c2c04dcd9e0a37c476085972bce57ac77c8dcd1d0e570c76a852d09ae3272af6c05d087610626e6d5eb0bf237c47608ef90b3206bc0db859724ee4f6c0098d970316131c0bc8dcd1da957ae3c79450abd317ec9f055e78f6e1f1439f55e58b2a06bc0db85972b81383e12f8e0eabc716642cb859b08ca118c01085cf099937c66af95e11be2020cadd8f050c8216542cb85eb04ca00dc13595e32bca160ca3ec76d1e0a05d4a3e55e59e0a0994a2895e39cbe3c143df87b7035e06dc77c8797031e1de40be8abaabc3165c2cd95df8122196423554d78dd20b5aa36c5950b2e160aa28c5950b2e160296fc43924f138e62df92768efb51443be4d138b32165cade4be9816651b204ec5950b324b7c04e8ca71df216642cb855b1949027696f809d29ae3a1c68985970b2a160c71c87b70b3206bc08d92ef17d20ce462d54d7837a06bca6f8150a5bf166464d4d139a26365a65ec521175b2344448409d813a32f419886cd0b32166c6498595194e3c1414f82a105322dd46af8c5b175a097c3ee92df01661a54a6b4cbd8b3232f4aaf8c9b1dd61edc3e295c51daa1cfc26893db1d0d557e0de81af029532f62cd8595093a10840a284451dd6365c743888d09d6225446a8524813b16542cd84a10b2a166c04e849b00fa165c2cc81bd035e3bac0a5955f1d0e571465e84d11da9557e3db87c52abd02762ca8599013a329a689c4f509be3c2c405d5c31da902762ca859b093601f468984212bbe03242cc8d5f19261f642cc81af036e1a3435b891f11ea02742d285590abe063c583409d8fb21a3435b891f117200bc0cb81c925f211c4027808500e60274408880aabbf166465455dd8fb61a340e595dba8020ef2aecc7d927ba4fb69f686b6abaf027c40887faabab099c72f55d38fb60edaa00d401110d5746a28877eab9f10cc2168e7d1d3a106420b95cd801e16f493c55cb89a25726ae28d4eab8f03d426655c58b32165cadf55c38dce4ddaae0c1890b0556fe07a84c6ab7b0f549884d479a8e4eec69455bb8b2e166cadac64d08c556ae02e8418ab4b2df45bc855d16ed514e3f1857f29e5506e03e82aca7431da40b8836ca58b16bc1f052a38fae1d44a294daf8bd236ba6f6c06728351d263f3874689731f843a443fb8c2656ba0fec0851bd90496132892680ab020c941935504620f3445e87f3097212dc09280b103fa0fec962887500a93d9612b8f64a53b0b9c17c8f2ca17f184420d4fd184c23f42412c31b05a10446021804502223cfc4128043008a56aa412c6d910493d7e25385591ebd20960218045104a3cc2461c2f504c207ba412c5ef005a0bd413095148223044441288c29ecf0bdc0bb92a29ec31d742a74f5f8a9e14b464e482589c21b6407383e5008600b417c85ef1ece42fc9518825104e20a445e8843125212e4493870504a6095c3b686830c9e19347b0852d1ebd42fe7b38043008a3ce27b3c5ef05f2138407383e50086011401680111ece249c129826104ae42fc94e92a327423d649c0c6c72567) (q (ReplayFast.packedGroup 6 0x13e4a8b480b8c42149469281c11016493c18d821f1a6d14962928dbc9be70bf416a4dbd88d636cc2f18d471ba636f46ee8e0a9b7b36cc2358d471ba6178c6898ecd01ce4e6c1798e5290cf16542cd8ebc8a4b202c6d9846b1a8e374c2f1803d07c2225446a81030a4a13e46de88672b8638146eec0e505ca4e6a6dec1bd035e0532292c46b0a4936ce6d98db7ab8639da6d9cdb708d6039c2f2803b1b66350a6dbc6211a4a36dc1108cf49b6f051410f8e229b673f44722486785fa219a6d2c2e505e637e2433c7bf036e1ba418d82d505a6006c4334d2985e60bb470e480b9016370a607d5231771202e0de81af0c42202c6d28db31a52040c607814a9b4b18846d28d29838234a26d2c03f0bc6202c6a384290b3211ac1f08895120636946de8da989f2320a6d2c5990b2e369266fc00107c1202e694880b1b66178c6a386210b32165c0e080352ab211ac44a890319be36f46d2c3d52622570c6d28dbf1ba1337e27c8c9a901734a40de81af0c420704081880a981f010c3db87c50c42515c39f4867840e16ee13d836c88d736dc2f28da91a8e0f2466f85990b2e166c4338db31d260be42708e7707aa4c4426393771bfe0384010801b0b921b542e7846b1ce2088467a937906164bc416088650b7609ec3238ddc90cf00ec2f28da90206351c2cc859709ea10949c98dd107aa4c4426393771c32038400d85c90daa0b9443382c106160832433cc0f10cd378600d92289b6f36dc6d495c31cee570c2758ecc9b6f36a426f84d51cf936a66db85c126ee17f46d485fb1dd536dea9385990b2e36dcaa084c69b6f088468184d51a1136a66d48eff09c23b3a6d4c4f309b63b7a6a3c6211a8e3ac26afc5990b363aea6a3cd470206557a6a3cda91c8e351c6af85c90c4217940e08db705e600ec13081772b1a07ba6dbc5990b2e038407384cd1c7536a621f8df29abf357c7318eb71c95357e6af8db700b606f43e282af1b520cac1064da99abe36dc9bc942b1b521794172826d1b6e09ec6f08d470076095c04181ef107a4a0c43182310b7238026d4c6211dc9337e30086050c06389474c8cdf1abe36a474e8e629b53180430286031d32337c6af8eb71d0e36a275bcd5f1d6d3a7616f8e469d3301ac77c4e638b32166c7314e879c4a180c1758e469c4b180c3028e251d393806185831b1c0203941604e258c06181474c8e251d0d3ade6db805b2b5d3a6630186051d32570c71d4e999d8e3a6475b8ef98c0a180c1108cde9d6f3adc30186050b6e180431095ed1b6e4de402d95af0616380407682c110ce20a4aa58ee5828a3492763cee5085e3a6430186050c423ac42d780e727353a6630186051d323b1c7434e998c06181431084d309da3a6471d4ec78c06181431095c31c7613547584eb78c061814725c6211c963ac60e08d469d3357146924e639c024eec6d24e4b837a06bca314e3b8b32166c6de93bb1d31337e2cc859b19f64eec66f4e258dee1edc3e286210e7d36a62cc859b1c4a4eec6d44e2b86d6093a6a3c5990b36351a714c2150442337a6f9c5990b3656aa6f8cdf105ba0bac6fc4df19c3a0b7c6fb4deb86360b4a6e9c429084a39f26cdc1cd24c535fe2ef956c9ae30b541b74d25838234926b6c25b19cf05f40514b77a95a0f7a1fcc3c709de383c96493488383027467381c11b36088410f8d19028a38ea0e0cd71038257846738e29013a374c5bb8deb0b361664a248d87042a35b49dd8d7f0c82020c01b85e507f137aeaf0826a96ef578c0e043f9879a16642cb859b16ee2dc45ba84af07f212b49ce4dd39ae219040e095e119ce38a401b809d0bca16542cb859b08ca118c00c85c70b7e088410f82151ba64f846f886650d56189c25083df0192375e44c88171a29374e0418909250608c413692f119be05146d44d71838257846738e291ae237cc6e9826b1bae5784558946d02fa37aa6e9c175006e57843df81b706da375c715884525b61ff416f8df51c06374a715c8150b2e166c2328081014538a613282571be5339eadd81c09353098417a8ec0904b0f8ca5880a28a5b4a14ad941c18a5a165cace8595038226a46738825006e021431f809d0bbe38a43b68669121e205405181750b0538a6a28852c9be333d40a28e22904b00dc04e8ce71c5237c441292da9be357147588845112e38ac6f88e709c570f349a484d11d6d38a604e8ec71c96571475886d90bbe1dd43fe82f51086240c38284d31d6d339e6738d191b73088404e4ce78f6e1f140a287469623046c2c249a9838209941308e628383567429681c1006e57ac1308b11013a57a42f295c51352399c44a8903013a339c110814519dd339e04e85e52b8a39346738e1c962357a477c41c18a5a5674ae285950b2e3c140e04825843e08546dc41c1813a070410f82211c7e051468f41c1806e02742f281c12bd220944d48899108e3b044a0c2f51621209604e85e5038257a47388e771dca37fc1e580ed0dc20b9c760883d10c620ec161863b0c8e0d3c6ee8269128208546d941c1abd202743df81b71a2603cc71481c104d20db42f28037104a20f44228897135239c47498e771dca37741e586d90c8e20ea4d4c9a9013920967608e2b043e085416d8e3f104a374275ec0dd093938ae760821f042a0b6c17a82d11c3a0c6c6d64e298dd20bfcac84ce78db20bbc75e49a9aab2) (ReplayFast.packedGroup 6 0x309ab4cc6530d515a5e3de87b50f2d5a562459618a8031f6ca00940aad2730b41bf8b60ad23157c64e4b4fad220e2c1ba8b4ead232abc1b98ae2ad1f09948105023a046095c895568d86ea0e2c5a8568b86fe30a2b44d4e5098d5a1e3ed83bcad0b1f6c35a546ba8d64efab41c42720615a060e7967f8fba169c97194d4acf359e45758373157159f63888740acf71c443a1567987160dd45aa567787a20f3c2254b15962a0ddc1c78aea962b311c1ba8b14aceb08dc91d56598f865962b39c1cf10d559c60d881b901264972b37c65108ee118ab28c7cb0f92194c12896510112070a1adc19b06b559b61be8c28acd70dec1be8afcacd3192433d5667a0d60b948a05665839e169ab31c6492cc319e42ed565f81fe132a9b8c11b26e1589e162962706d510160298404acbb194c946565b884e484ab2cc47b2989102e2058068ac031ef43e1960090f30ac443c5657a322467c2129186acab0dec61355e58f961f2407b95e4aca708f40495651811a58f2b27c5cd0ba61aa2b26cafb185a0e0c637564b86ee2b92b24c37715c5591e30a841eac8b1ba416a5643816e01a2b20d641085e10d47c65641a36a10c47cc563fa3aa46c42198f94ac7b194c1284c6d8ac631b2b1dc615082d58e60f085acac6b16f4b1a563786e20e1c1c48aeea6a74d4c30a844aac6b16fc35456198b965862b19c65108cd2836506896d070e270ab18c00f0022031ab17c653049958b615894c0ac5702340e152378f6a1f0ca6285ad0c2a48dab0dd25d2c3600aab14c2c526da589e0d8832aac4b10cc790562382b60692b10c55d17d5587e0f994ecac3b22e444453ad8c1a18e291bd3ad246d586e08b8148ac130cf4b044aab8b92173c35449a787aa0f44a7489a686530ca4553837516550ca61c38371155504d61958329026a4bc2a8bc3692a2e0daa419c56d106558662e886a8ac2f07940f48328ac2b1ef43da879290f352b41c1815910f142c6324867e9d0f1a8c74342cb85960daa84dd0b109a2426ab09c39515595846a62953327bd583e0f483d50de6176a164c2c906554ff645c93fcac1b1ed43e1812f0e7e1b9c288560b825a0d144045609859250ea91bd533082e106ca81801b246e061408f560782ce132a538c1c914e158162b38b7cabdf144caf7850cac07022412656018aae06c428a55ff8ea2056c419c77f10660602afec38f157150862be9420abf7008400d80c6abf304e419755f78ad21682280c1270a0157d63da87c30e7d4ebe9d785a4abe70b9c7ba55f18faa159c2d155ef8266132aaf6d0952142109485b55eb83620cba9d6c00f0835153e2aa854f02d64daa46fc7dd275a237a920c7d90b4d2d2e436831895532aa41c78b4aa41f483c92055e78f961f243e1832f06be070aaf2c0fb03855566aac883c880b182c202521582e205a4265521182720cb28f4cfd32406109c90a4781a9ca132a0c1c15b03061e027e5d1e91f963ed42118fa8a3d348448f4842b23f94846213843124214a7694e8f3f05ca3ddaad1c7bd0f6a568aaf1c2f909ea55aa417c7d5105d5786031820cabb3198c63e55d582e20dbaae5c06725e15676031959ca4833f249208fa4ab773edc7ea84251f5556b69648932ab3b0c8410640a5839e0292ac9c8852b1b21b4a76557d902e56e2452c8c9114955b61f98502aad303cc16a555f885a10cc8f440a58fba51ac46f40a18042119a001c0a500060282aacc0e70fe5552e220805d217d550614486a896af55041c4837116ad55065a6837d16c5074e0e98188aa67017420d552380320932a8bc08d0499544e00d82d89ab71b846ad533b806e4cea69cc2e11a714e0e12f9382a59717a496554498e4e5122831c1cb20c534ae6998d2a9adb020c6b65509807255627e8c0371fa14abe2f392ae864b018c19254378fb650da417c37d105d4b96a8992e4a5bb0ebc96e545789d2515a93ac60d24e9352e2f18d4a89730eac25c4f67806a3d9aa7ac03907c54a462f49290a9b30974a9953c9839a4f229f9c56327e54ba61d392e8a8db17c4a36528184be4a02a63c03f2b2552ee3939508a95b0e0ca7a5423838e508a9efc1dd25f548be3b3922ea6930f1c9a448df8fba237a3f2c7e527bd51b601f83dea8c7178cabe4e3b8be213c471d528181064a02a2bc5ed08620f82a28c53b08d151262eb85d50d0a00ac2078512a7af03bc08f539d8e5e531a9c9c60d0c1e1f3a9bbc6132b594c7611b93a0916f169445b8472a623019420c52758c9217cc2ed52638c2a106a91bc7cb0f86166409b8513245301840e1515985e60b7c8325063876a4c1449f4f059e0a0b9c17290a49e0b418c17c91629df33be48b682f920cd3be617382e521813bae8f582e722b138d647d8215042238d2695cd2b1a7d3b969ba923704193b1ea3782d69d77166c05d81c29d6f3dcc16f8f949d6312a42b190ac9d3b0dc41ba8ad69d330dc41ba8ad29d0f1a7c2ed4e718fba49d2731c6630fa61ad2725c0af0d1a11ca723c1e30fe216b2722c08f0a8611a271dc03f2ad138963ef873e9c47165ca5d4e0583aa4bba700c68d2bb136f61a5814c9b6f135427684eb1b6e3a4a6d9c6db0581352e21293d68a4b1494405c5fd27b606f40d795270295149631085250382355440586210a4a3494ae281c11b66178c6a38dd31a62353cae586e101da13e401f8d4a9a6f))) (q (ReplayFast.packedGroup 6 0x1d4404575f8c7e1162baec7e927095bae05996ea91bf073c46f575b8e121c3c7435759875a1c943e746758cde19d2babc7db2e393f5e0488fd6aeab019cbaa512f8c6218ac2ed506185f20b9c8304f5ba25e44cc2168f5aa05f40a4817842520755d5630e841aaea71cac2895751823e052aba7d46f05a554562f79514ae9b3dcc7b784231ed95d2e37786eb0f9d5d2639387cf0dde1452ba3cc7319220fcc64d57458c260832ba1c6e50dc61f3aa0ec7510ac21dea9b9c1c526e54fa60e5941c9c6302cc9f44e2f9c6238bc0e157418d2a07cc49f546b8fba073ca35573f8e421c7c2ed56618ce25982b9ec57b27094f163f393c50e3e1c243a054078396501ab9dd197234613748c35739825a0774392938b068a053470194fca6d3072c05787db0d1a4da2b9bc34526195cd631b8748ae6756e494b95b2a80f501c06a42b385660c5ab95c62f2e555cc63ae87590f76389438795ef081a4bcab97c7d929dd5cb622f8484ae5718d497957298fbe1e42b93c72303c60d3409794c527be05340209725887e5bd2011c02308d15c8e3848e24ae431c8c289571f8986155ab8ec68f015a521ab8dc5f724f15c6620b963b2e2f18643e75703aa165c0ab8ad34703155c4e2fd9278acb747fcb2d8fccae231fa42d6570f823204541d780bd0386058ca27570d83ca0a32b85c015003a01fab84c37d071230aab83c1cb07755c1608d8190ae0731541b88c34add71a54a3996eb04f15c06a0380d2829304b40a452538dce13125a9d2532e022cd41b88b52ae030e141b98bc2a4a72d749298bceadff5bfc5e5838d17c55bfe1c2839318a95096a1280d682271a340894995932a266401556fd9c8e0ab2b7dd31102955be637482d8adef16f42e3867c97672cac5d98b3cadeb017403f4183838a0e5c04c8182ade701143cd56f18caa118ab77c64b0cf90d6e442888110da21cc1ad8316addb076c1e154098e221e6243ac7bb0f0a389242cc6310c564bca0cac859260621d4440835d032a5022b75c8b910bd50d6292809c82271f6ca1a83b6821b044c002810cadd30d3415656e78c22110431c56e58c964c6ab5cc26925655936915842d2425074e95081d30b1546961e891a4962f0ddc58b4b15962a593257cc5690ab62be2b3bc1d9023653dc0c455098bc65422957c035255d0c9607b8324aa83194caa056098d7a5ae2a20c6952881515e0199456ab971ca4b0454218eba5082908c72f242152ee30e95ca8b6f04cca5d40558b6e0152297c58f0a5d12c61e684b090af0e9c42b5353acee4d4ab71c6a70d360a92961d2c3233d498e23d9262ad531aecb5456e1843e084488556df842243ea8d2c6150bb5375e6eb83dea1bb437410a91a4a0475b748114b47968e07cc5924fff84ca09647ff4c3f98c230fc1ba8b0cadbb098cb6e568d96b65a34558513fa27e410ab6ec26504b23ff2879d0f3042a4782b6dc13f03851aa6b1c849a8c1b183435456d9880e4e72b6bd2bd276e13ac26890b2adab408412b9128ada7475410a90ecad9731a457a855f18cd5a5602183eeacc717ec1f644818c2a1204a99565d80b65ac2b27c8e511250b2606e82c8ac3331641c58b04a863478c10a90f4a7a3439410a91b4a27b481410a90fe8e2b17b401e84f527a21c1a164c6c305911c36a18913c8c2f5ad488842c98e2a0b24148848f2c6a2aacb2796190696185c24a93ad1e85185e30b96630e191f260e396c085931ef43da96cb0e2a0a443e587bd0f921ed4324834b0592122cb4a86a91556593c93a93751e850b261a587150cf20a44b54849b1e864ef416455a386ea30f27a7cf4f0442084c887470d8f7a1ed43c9870d2b460a44b5896d100c65972164c6a70f860794b5896d11d0e018c16456d18c2e0822b2ec7cb0f921ed43e19617065a3a1c30b965d04d55b3e87682131f294fbe86a82131ef14e7e323939f12591ad63ec93ef0d695b06b609686ad9b4d1c0e955418c2e550238ac7150f7a1ed4b6556b5ad6a3c52b65c7110f255b261309006968b2d6c19b8b44a1c315643cb4f53a1c208741088f52a1c33e2410990e0a243406412b9120ad273f2410a8f4c9e2b099478a513da27a095c81e5111ad2644441098fd2ad27088410a8f52acf359e4b49563fac8258fab63d6c128115b1678e84251e495b0e2198427242d1c5685887150f8617cc71256c1a7f25a12aa7c0872a9d5afe26a84e7244142b627684e509a642b2b5ec4ed1e655aee5ae8ab306ea2d4a9e1d01d04ae44927e7d3c311893d3e7a782151f9d3fde1098ff6a1c7087410990e2ad7317ec8584f41ad6e095c7a056b79e26085479256b5a196084c11082571fed524e70885f1007e524aa25d33d1f854e6e07384df273548b6708944b28d9437e184831b060d3d462f2922c9e87437c7a1821f04223d427a1cf431f0d437e10e82210426437ab59c5e50bd617c490156b18c2e4bc27a1c2151e853dc636c86db1ee14b8602792e09e833d8c10a8f40ad5f1b6438256adad5a3e6410a8f44ad5b084c11090f0ad570c040a556a98c1a5a9e2f98638ad4b3e0c10990daad471c4471250cb8442084c8654f1584b23c5289fc257227d3d967b28f26a8630964a1856a18f6a1f0cb3d5135a26a09548db569fa4ba0542b4ec4d109d23f12b4dc03d09ea4d92b2fc6f32cbd5a4eb498afa969f2d3c5788b5906fe) (q (ReplayFast.packedGroup 6 0xeac1d692db05b60b9c908547587560eb412c956b05b60be41738d892423532470351f589ba13bc764853b1dc144d61589140a0c31664a3a5037a8de0b62803c5c10cf53ffe14092f0918717bc46140d780825da2068c0d1032e035a29bc5a5293614da165c7630595077e3f581df25dd3c1e2de85c90e2d3bfe10482070b8e548a747c1b103113a2636686808f030314ba587809d070924044962a9cf307cc056868f127e511c06a42bf8db60d4415f4e738e221d12736c3431c831c943a34e1f8fb24fb4b974dfb8a7a13126ecca13141e00aa160c0ed0581364e3e1965d065935de32684689a7f174c2e286829a5f09548034d2183ce09aa5dad06122ba0b9484e4b8f8be217948c54b3f89a213a481b409b806e07bca98809a963f57040014b1da30e465c26f90749637174c2e2867a9633079cb864771a73a52ec908430d8e4a0caa15ed48d031108b67ff9134832b390415e82db032a094c47d83ab075e08b46ec957104d239b47448d3f0c7e17ac96d8d93006e5044422876d0eea205474794b1014635dc0ba838306020bfc5da830d1c3d08b647d822d06a237ec3b88e8f2b0e5f623b8c195045a0d446fd8d33006e0eb41d595451ce60af416d8253123a21144148f671aee03cc8fa8e78845b0af41d583ad045a37ecaa28d331ce600dc3b882fb2b0e2c646bb8e8f108a20a47b34771afb223ea1ccc39d01360e643b881cb26f508b647d97d9045a2c6401b8d3e96330af416d819504a607bc48e8cd90e763a3a116c2bd05b6065412988fb107a4a0c43182111c3e2c642dc82c3057e002c0f9822c9633218c94182bd05b6065412993550466348400583011dfe0b0a15ec8fb07560eb41d782bd1632390416f8b8e96330af469f80372aea0af40ca825307560ebc72083511bb255c41348e6d1d1234fc31f85eb25b6364ca0888450706558215ec19504a60eac1d68dfb1e0e5514a648e73267a35da0cacb1d2f4e065458c8d77057a37ec78382f9167d0af647d83ad05ca0af40f98b2896335e9c0ca8b1d11f60eac1d694c91bf60af40f98b2905ce0b747478d2f1c3d0af61d683af16320ac458d41959a7e0b6c1d783a9006e065496d81ef1d1254fc66c41959b260ea41d682bd16820ebc58d82db163a0eac41e8841250a4b1c58f8dd926be51641258e6d1d1218ec2f595b328225d7c3328be906ee1d440ca4b1f9d0637ec58e83511c810af67418dfb05b6390458e82bd05760eac1d783a906a237649af9459049639b47448d3f0c760f2c2f592db006e504441e884706ee07e458f4e8391f63a0c6bb82fb2fb3084470f4e8385b62cfe1d683ab2a8a39cc0738d3311f60ebc1d48215054a39e474186c709aa4cec7444b1d967e23ec1d583af2f4e2c7259fc3ad07562cfcbd3ce4104c6095474494591bb1562e47d83ab075a562aa59c4752a9552c601a8177014548761c18c28a3eb0eac1d6954505a20bfca9d8e731d1e1b542699514a1370eac1d682fb05a13bfe36d8e8e861b0c346fd4ecf80824f5c0c292a69d433a8485c91fd09be4872750d09b09d613548fa4e818e225e9a72cc6410cd138365828ca30ad6327a6e2d47b2a693566a5883dc9a1b020c3f9446b9c1a356401b8dc51a1a11ac2248dc510ce3432719d4b3125d37167198eff0bde356401b8e0d08d6084c6e286131d9e3a04750892f1132211c70882f51cb13b3e2fb844324d138ce6ac80371c1a11ac10e873b1c653a8621085990b3610cc213809d2f9e3a82706ce5904c235626c8c5f30d8e19f2235c09d043e088410a8e331a1a50d477f8e0d1b2211ac17c95149b2305146c84e0d8db61b647068d131d9d5f5e1f491a3232e1374270918727c241d2beac5fb2a854b8eb9792e32d0d5f4e0b381d70af60632919c561246552d62b194b491bb0d3497748cb91ba232a1a4c34925dd5f461d786a50f9d5f3e3088416af9b1b9c9a657ad82de5eb2be5c08b08cd5f2609797c783a2052ab27d64f0ae15f1644d83fcaf8717e433d57c18b222c1abdec171287a1324bde57bf82e25ef63b4836aa50f0d34943493b9276222c1dd57bb9dae137c74557b98c22368abdbc72326855ed62fe83e6af1f0f4c2fc978eaf675d0c37386e303761442bd8c34d05555ebe77484ed1b295eb60b5802aaf275e44bc957abaf5613a427284d31cfe14ec73a57ab9cf613742778ecb0a763b8abd4c34b029d5e9e3ef97a586961d0abd0d7a11dd15e8e34d93ac8047008c2ed57a189d23a1228ac1b90a295e7e0d98556a87b05c4a1e579d8ec21d942ed577f8bda5dfabcdc60f0e4e176abccc27b29755e5e2778ee2aee75dccbbe57959a0e13b466d57939b1e13b4771579189ca13cc6c5578f8c9a176abc6c03908aa4adc1ef46bf8d7e1f3abc5c5930b1e021c323845aaf13171c33f57878fce5e16391873eaf07226caae8e9aaf03010c21d96f4a5a3099c96844558b26163c22a577b8b1e1634bbd577f89ba0f849f2977d8b1e164436c84b2aef3163c2c884dd0db25de4499577b8ee615babbcd3e509655dde44d83feaeeb16442c684d50a425dacbb9c8bd119d114e2c9858f0c7e114aaaec5930b225572bb8c8d50a4111560428454aedf00f426f83dd27ca5daabb6c1790ae15dae2c7859101ce12d2bb4c0f500555d9e02783fe85831b8416057658a7e132c263872729895d8e26b956aaec3) (ReplayFast.packedGroup 6 0x7c01280171bb1588e35383d107a6031424255f983560a32adbd21923f2137491355a187a20f54ad3558b9c0e298aa61c16729854a2e062928a861b0b1418655898dde1312abac6372f0d52761a2949caac30744a6e5547871e0632a9cc18d2c6e54e2a9fc56d1615516e637945b185954ee3ae84ca8a8f1f3c2a38b9caa631e343c387ceaa5f15140b955238e261d12a52c48d2a6551d630c872f1b4551661a093a4a84b4a9c0c5541182da594aa05c1c90abe4eba9ecc56b03924f629adc6190e46368a99bc6490c961f3a993c5f9255f1b9c38b5065a1760b9c8324c4985de0bac8ec4b178fbe1d1a576cb1715da0e3c6244b1786ea2c5a943c7df0e2d484637384caa3eb0224045865aa07f1f0c3da8746a06b1c2438785da9fa3155c264830c9cdb1fac7364f6783560532778d4a51de241fc274908e9de313ac27691b89ddb0e546174ee7a30a134c8c74ee1a13a139484b4b3f967e40d426e903e9d930934124865706d53ace30c8723083d3a8e84c84ed2409393e29d85869c7700f41ef44c187a2103409985110982176a6d3c4d51b4d22beaa788af125938be3c797c287cb1e6c1f283e69c0f04bc6f2c7230a2107fe0ad81fe9b9707242af85a49b671fd4a36477b9c4a5d6c387931e8d631dec99386b09b1304b4af04d65a66e04326a8c72f2bf108fe11f876706dd21de1be82b1299621dca604d3385b64b6a682c4752621339e32a854108d1334623a9754977718c4b9f4b9f85860aaa5ced74b09952b16bb888a0957f022c23c846493af1504b784839ab4211d493c800f0022525c20d481388ea106a382c5fd0e2d1bfe37386458a76132a321c2e705ea0be482f46058c0a0b9417991568c0b423c16f906881a702bc0e383a10b265a1caee88892c46034a238c7252e6d034e443891b111222e441087db039653ac34680af0bbe11c4069863f01320254334839fa4e25d7a1cec5691ce10e660e5838b01325092189d73906230b149c542e186ea502a161c7eb250d07fe0e4855f264a526c29a41fb8b7e173c38b41f9ac82483a075c0eb1c9d04262fb954c81d706b40da80eb1b12062408481771aa1042608481f9158a23ec1d781f3157907e607582f31b110636a9796372cd62b82075c0eb032a4f6c07581951de217bc1d58109075a532470386db05be1f043dc83af2bd23bb43c98d510eea2f2401b88c305c2275c5dd8b9d057620f442381f91bc90426727818d1de2042470395471d9203ac0ca8d5103f63bb4af48d89006a3d9c4138843118507ee0c68ef10212381caa38ec901d606549578d892a7617049f0418d8212381c075819507560eb437482d9002649aa084ce4f055e07ec12981ff1bca04240c68d89060e00ec6a88083058616c469c418d81d60654af4826a82130c4477081ad1c9e07fc6f28351075606d41d78d89031a05ec084431181d606549ed831100623414157814506090c4677081ad0f7216b472781ff1bca0d440fd825305b623ec0dd87c1075606fc0da82111c5e0c0477887950db624742f787771086311c481887d0e0a15a41ce41ff83fe00dc6a841ff875e0eacab88eb306223bb431f81fe862309a40fd42bf810a339a0ffc3cb03f6094c72782af05b603ac0ca88fb0bd607bc4228847102a07fc77883070db620e430295251dcd07fe2f58d51010a52c40ff8d8883f7393c16d80eb032a0eac1d781fb1bca516412582491dda18ec6a880110bd650443ba926b1de107ee72781fb11f60eac1d683af06a256220fdc26304aa3bb4a2c8de48213562c55f40eb81d607ec703803f0be204247768e4f1aa20c4415f82c385be09840f7883d10c64a0c04183510466356c9a285b91d923acc16186e70a76038426543119dc207ec70382df01d600fc2f887c1036a09840f797631c7621147648d89102a54746b685552ae63792075c1fb1c0e00fc2f88ef105ce1b6c6a88e4f1186210c48180eb0eda1bfa075c03f1186211444b85f129ea042477680eb057f372c6f240eb8be200fc4618845112e0b8c770884310fa205441e8863250609840fd8e070db60b9c66888fb073e020c1a882bf26aa4d6c9a282c306220c4c321864504de3acc075839923ea56da295c6c50cf50b8e27794f483f7551c76482e31de20f5c69983ab075a0ebc0fd94c905a60b446c485cf004209446f28257267907ee17187b90f8e07ec17d874283f7551c76482e31de213741eb8d330be2362407381fa85c7551c76483d71a6617c41d586f71c0636246b284df03f73f44727410987ae0eac1d681fb1de2042470395471a66380c3748ec91b120b4c13284df05b655aa084c1091bca354472782e1a9b20b7c941883d25b5042608480391aa1042672783af075655c475981fb1de217a40848d5103ff0214133863f05be4b6ca08883d108a4a1440a8459014614ac1c1951d1ab63b22084ce4f075e0eacab88eb31b1203941708d5104ce02140bb80a31026209c08441fb9c9e00fc0ff84dd1d92551c70382e30db61bdc2f4865d078e23ec3e083ab0f720ebc3ba82630ffa1e4c41e884110c64b1c9488eb32ae637943208351057e20ec0fd8b9e85c70b8c72741ff8bd20f1c1d583af28ea3794ab88eb31aa200e49a48085111e226441592111b1207fc17b8e4e83ff18fc47d81ff1c0e551c75141ff90c61b6c072883b0fe607fc6d95211908e))))) (q (q (q (ReplayFast.packedGroup 6 0xe1c1c58a011396376451d838f06ea05d41e983d5140a282ca1e8588940b146418987e90e2223743a287bb0c421e4c36289e5144a292c24a848712a628d419b95dc94030d2c01483cf002e0f544e5c9cb023e27644df89890a325b5c506878f092a124c1358237055527c60ba89a7147600a400b83d513e127fe0ba95a10ab200a400b83d5140227fc4d38a0513e327c426884e9229a42148e882ff023d281652e82c3289a37624ffc17507a60f5450282c31bb20dd451589fe940b05d41e983d50a2e0b0c6ec837514562812500c1750ab20f4c1ea8a5714c60b0c6ec8a2906ea2804515d43d0b0528a61618dd90fba27c45148a5f02b6502a514c1c907a60f54a1e8a0102b24eba4f8c3cf07aa26d626a84eb235d26ce1309492934f0f3c1e883d5235e268e27c91ac933f071c0ad818093331d443eb877e932b536ca56495793020e644ac492d853201fa41bc1b70f9d175636682ac8ba305941b344bba37a10948ea44af85d63842256c5910b1e12ea255c29927790096012842106a60374227c353003e005c03f43f7aa8e54e21e2c5d50b861c5a012c025078a0f3c8d8946d11264b1c1ea91c907ee476426e8a3a87ef17542e1871707aa47241e991c5079e46c43b6929123ae1e3c8e9965324790f1601289c9078a0bcc17580250baa00a41fb915920ea0d1416a43f78052005c08f43c586a60f3c1e983f7078a47b4a368899108e384417582f3232a051485343f786a60f3c1ea91f128da22644238e1105d60bcc8cb814521550f1601289c90baa00a41e283cf07a20f4c1ea82eb05ea0bcc1fb909522b241d485085f128da0b5c16a888f112e50f4a74831b1136290c51f9051095a182c6e6844f106d0fde1a985d50b860f4c0a295a11476468c51f8717095250845214025804a0b6c9164025895e17441e780250bd617942f791fd23f647fc3888d90804b0f541e791f107a647b41e891e5078a009487d85d9277a09ec4d3826d2c4644c44d183f7273e12ac4d24025804a00a400f8017132a0f3c1a98215089247ea257c3cf05b612bc41e892d03de00dc814492d879e0d4c2e185cb0bd617948fe91fb0d8e12c62248638895f0f3c1e991ed095e4a0c25885eb0bca17bc8fe91fb23fe09a481491310e760214118918704da4ef4b6f44b1879e0f4c8f684af07aa47c41e891e5078a12c49de90fb2dbe182c8c3883b0db21b848ff82fd22b512c69429283095e09b4496913104f643ec81480530c1600dc04284b108b112be31f864723fa09a4898445181ba0d4e1a985c3079e172c1e8845124d2483a228c3530b86172c22885d9095e49a44a6c2210426442a257c94d2d2511462578451129a087c7e4494d86a6170c2e5926888a3114419e8f82895f114419e8353043a170c2e5822124d2467a228c353079e270c2288fa5095e0f3c0f582211332267c8fd44af879e270c2ea802913c20b548ad82e705ca0ac48ff9095095e27e2228c35308a2270c4a689b312ae0b7c0f589990442267c8ea49b386a611444a689c303d6088410e82131332267c8cf831b2215267e2e185cb0c720a4c9de847092af270c2e185cb03d60884109899922ce434431c8293277925362ea802905aa253410985d921a125364e182df05ca421c4e182df05ce25348ec49558fae57fa4a6c9e113860ac44fc85d500520b54257c5d50052170c00b871729a6047a228c35313861754014845105aa3ada228c94d1f0617c401f835313863adc1a983d107aa53a451483d31f723efc7d885d500520f1418d82d71e9a0d3c0298a2b095e12a41f0888f11361fcc2288dcc929b0f547df83531386175401483d105ba3dcc16a82d729d20d3c5148a2b0952289a4a5c68f0d1a24f64d99623146924863fa83e092331eec3d8874291bb1f7cb3d4353936a0d4c6ec87f183c61fc446e4353936a0d4c19893c7025a0cdc4f24353936a121c52895a113e21f6c1d083b1092a0f441e7844b0c421b449fb899f05562754535895512ae252c346871d0d6e4a2448c89210e9621b444594c12ba60abc1a9893d129929aeaee8a3493e30f441e7844b0da2292a4eac12d068a4f1a4daca1307a20f3c22586d1136a29ac3ee966511f2222c9df833129aa23dc19c89f113aa1c94a1d924b1d020b1457649b587a20f3c225862127ee267c4da936909160a6c1488a531bb24ef44db80b30fb64bac48a930325d211c44f65369936a284c1d8895907a20f3c22586d10c420aacb118a5326d20874aee49b58fb226d4b328a12936b1f641e883cf0896188436893f7133e23cc48d86b70d1e1a34bf2848b052226d2bf2c4a12c4626ca9f6c7d927da5cba9fbc3d1079e112c36885c3004a1744129867f27ee093438653f784a6284c1d896230da218841568495146a291c52581cf0fba4fda9f6c68d27d95f8e15683b11425534685d84df243d526e3dd8792a7e70734a6885a48b4715ac0e487d50a2e4fcca4d85a2afc315e4b2957df8c861812beec32304195f6e0e686b48787076c1a083c2afb30a5c2504a5187a20f542c885932b4e2942515c3d307aa27e4a1e8a2aaf4f0d1c9954ff784423fdabb4c1a725dd284e1618a12aec744447a787792d595cde0ea83c2ae1b208406a565387a60f547b04693a8be20bc349497992f215b42b58a5c92f325e42b38980ac6f041c37d8832ac5715eca614dd98052) (ReplayFast.packedGroup 6 0xd3405d82a292b711e449e81b30aaa12342c54959802e17fc151973f0cb608fc113881d12ae256406a8819103e4c0c43988f3110e256ca2d85a528be1e7c13b8ba492b70fdc1da495992ae25647388aa3150e2a94545886b151d25665498a95151a20bc53f49578392071c0e28a92903b0634539881d039a072c57d481d81aa207440f886d110e0ed45608af71592281456e493d8d361f9c05d80c3037e06e40d581b30b361d742ab87cf2e961c8c9b5936f0026052c244807e8bb307a40f3876906dd172e05d80c5069a170e0f382a308a31b34135444f8aae15443ae858a87ab0f541c4838716250f565ff838f15a100a63ed95da804b17cc33d40178052005c01243d38bda0f8200bc253002e1aac4fc4353869a5cda00fc42d2301005e1a9844f002e007c2e5820d0bb1005e227801f06a600a400b84511386124414c849907a6170c4f643d387aa07cc1e943d58b8626da1e9c5c3136e0f4c1ea8a531c62216c43694ed2b1511466ec801f0052005c15089c2889f113c228895a889f007c1a985cb041a032422789a70bb21124014802504a60f4cb74897a8bb30f4c31b849312f60d346ec85c3148d113e064844e8b870f4c014946a89571f9c6b543d19efa10947c343cf884e10cc8c943538e4a00a400f8017068a11c450983cf06a65cd4255807e879f00a41d889a7079e28bc012825328350f3e1a283d107a600a42e183cf0b96108431c965687a700a449e896307a628944fc8a130bb21084198801f002e257c5008339066e27444f68471025a4ef414c807f12b24dc4038895692c70f4c4fc8a130bb2108400f83cf002e0f441ea8e0712be298c19c833713a227b43888471277a2974b11829914a601fc4ac83f300e23e7c7db84dd1f5d257e014801f002e12644e143d394260cc401489af13c20f4c4d28339066e26244c687110e4a0c24b14811b13224ed44af43d394260e2c1c28373066e26bc4b489af0ebe0f541e9943d0b3a27e419889bf1376258c2388a29290926fe3f387110f2a556c1844969937e27744b4871108e2046c86f49af9426073c1988029135e289c19c83372cfe27644fa8373025a0c345054a279426073c014838d2cfd26be5098331005226944d78339066e159c4c4898d271e04b41868377132127e622897e293c3284c014968092db065c9fe45d9866200a4518896d0fd2113c1a984490e8e5b8439285d8889f00a422749c380fe0d4a4b6ca31003e005c528807f145a284c0148a2706620ce419b89c313c24e2c09682c526e227e49da896c94a3294431b83310052007c2e597350e4a0834b704a5180520094129835314260ec4a0d4a3194ae28c419889e103b20cdc6ec87eb25dd28c619885c30b961c9451887e9092a126431c87469463294439283310052170c2e58a57145a4e2c2388339039e4ef44e182c513f20a6431c8a4f2cfe0ddc5184a57805201f41a94a518662077c6ec4a4f8fbe59f2525c1a925dd290e0578f0a947f3c547b24a3b91d6511c49f4a35886644da515d26111d528a613d93bc944b00a401249ff8ace33f24e6c75f272d232e3dd87948a03140446592328a0312a42804451805211424d3c02906a52606162830292f700a496149798fde381249ec25300490f161c193b0805356841e2975d13fe00a449e8a6c805327fc1e2975d14ba27344c0897b00520f3c00b83d52ca6299c254856323e62894274811f0e22488249ec3c52eba27fc52e89cd130225ec1ea8979127a269c26891ca940b0cd4b0f49ff93fe25ee52b83c512f65d74531497b939a25ec1e28029079e005c1ea8569144a047c51491f309d2488417f8a05239528a600b89cd005225ec2b48a25023e0f141e784d109a6480417f8a05236528961e283cf07aa279a4e6c3c5079e0f54a6194f9144a297c52b8a630ab627344f3d235212e13548f949cd878a53e45128a632986297c52b855b1452279c08d89cd066a28ac1a68e711bb128ae1e283cf07aa4664268918894530744a4e811b1426273419c8e70944b0f14a7c94c3144a046c51d83c5079e0f5428b8a6713a212a4514834514260ce4928919894530f1400f85cb07aa27b4106833514524664881814504263f02514c3cf07aa138c92890f9028a084c7d14a25878a53e4a6183cf07aa28ec28b923514ce12a484984e723e52836267909294031f743eb8a6c93fb3b9c27484d1233527c60e889e5831227260d8814c92e707449ea49538a522eb41ee494b8fae501a49ec38f142520d61f99440900f1f6c35b43c5878a28044f843c5900e27c45068493149e2724157849512a6292c4a587d3106a13dc1e28588906b20d42c883d307aa50f4b1589fd12e60e8c0ac8753038a4e2ca5e89e4906b02bc056893c900f27c450684950926272415794532fc2121c2c88a4b12a6290c4b98a3b146a252c0e2815b095202bc9c589e5074a049c41a8807103e246c47094b50f3a0f3c1e894b70d6d28364f88a250a3228ea502c2c31bb20e3c1c38a65139a1c441a58304939356844e48a3e9397474426891b89393272cad089c91403291c4ffc517147527264e4945312e527265278973078b0b0c6ec81dd147627fc1e2834b02363a3c9c843c5ac560f144e48389247d27fe1e783d5276e1bec08d89c893e3568451f49cbab4228fc4ff817500520f3c00b83d513e20b0c6ec8375071e)) (q (ReplayFast.packedGroup 6 0x5b84052894f142a07345218a3d0fb2287a4dcd6e12585078e16189b1125a14bc0f481e5145a1f74b3288f91116078c35593bf06620ce450b93a51371078e0f481e5277e23dc1988339274a26e44f783030236078a516c9b10a5e28044a78a15039a28b4517ca1f0fb25cbc479881f12365052516c9b1125a27dc0f482930da2264c4e1837913821c441828307028a289e0f281e7144d14be518852e944f245c7a0825b2195286e50d8a27131e0e444b34a2786f20dec4ae4a1b930e26f41bf896094330cf40f481e52749285e0f481e506620cdc18193a513de0a4c08d8a268a5f283c4d8852f003a28040f481e503ce128434e8293051a289c0d981ab0372490c0c485591ce20cc41938339023626e619b89b88a5f163400e89b1140207945168a2f039a28c450a80af148e128c50f87d90d1a285c528806b087e4ce440c881f08e2294c45988f313be2864a0f93dd074a049c38e844d0ab2201447e852f02aa1d2c2aa8a1a942f10f45298a190a2e285a529c12f2e4129460f296ac948f28b45188a3d83ce26c4149899314671b348114a319362280400e97d8945f28b4161894e945b00744d88a01094253544448821039e26c40f281e70d3a0a4c36686d1051a029c4a880d500d607940f391112d6a266a515c0af280d28a64bf83751405289e4968a25132625ac1bf89f6944b28944ae8375131d28961b9838b12cd282e0f38a3e939b072cb4349c3932628841c089f6925b07a40f3836706d206cc3de8b18922f079447fcff72d6d0d2634687c883c70cdc4e140279fe2084c78b401d936217142e981e50b9a079c00e8299052219fc4cd849501ba18e430b401d9362009c5118951003a079c00a81e3125a0a4c4cd80711e2a1b347b241e39402127a013c951136223fc505896f1362175c01385c50ba6079c00a86ab122e29343f189cd0fb6283c723828f03c628dc93b85790cfe266c1a4822d09960264386811f09d613447f149cd92de245c52689b1140228cc34680af03ce27344cd96dd26e527364d88a0114661a340e281e7051e273450789fb06ea5b1c509c65d04d5245e4d88a0114661a3435580af03ce1db4a5f8b1b142523fe4a88a011466175c01385c5002a53e42bd857f1482293451b927709961d442498a4916361a343e98917051e283c0e588fe922f1f4c0f3899b0cc6398c116870d122e13a4489941c91ff28cc34680af0b2600740f285cd1c0e11c451e841f13c61c741d2928911fe2084a5b4a1384d6266a505c4931491280606286a71631140638e850093f3085481049f58cee09aa4f6d1df05ce45424f0c75d0f29276e0f4833113b52776445942293b7046c18149d98fde4bba4e8d0f504263e722ecc1710bb127360f481e72755270e4ed82e112c926fe350828c93771c8ca62812f03b60a841a692fd029a26de02096f4935f1eec3d9976906d523261f988b3119211cc3d4956c934f28aca7849a5802e59da4c8c1cf0d1a00a24c4c27b0549256635e86c92e851dee390861e8ceb32146198c89190621dc60d45a3a76e4af4b6b94d08317168c24680c5018602ec05f8675091211f43bd8017068a0d3419881ab0366029c511944f285e01ac0c5895918a62a6c60e8ba9280e07cc3cf8a3a92b315647388c4a92ab39c45e5477b835606cc3bd96f303112076021807e8ef706ac0d9877b028a06223c8c7d72ba20eda3bdc1b90356005c0a5944f0ef61b44907477b8ef6298428c8a5a8ef7147428d8a548ceb06e433a45a38372168c33ac47d2e41172e3ee94068b47005c3bd86d108fa122424685cb0d361f9c06283450186081c1a6834b066202ec05f81b9035606cc2cd879128e225640a2925506d64db41b387bb0ece161c40e8955049a187c2d186752ec632ca4acc7e728e20d341a583450662052c03f801305aa4db44aa85a318be0e1c5f6495595e62b3449ec389161d1e463bd8489091a172c34d80c5018602ec2cd8791069a0d2c198814500fe004c49e84b90e662734151493d8b0e131c49e85a317da327c6568ca7020e3ac249ecb0515fe2bcc585851d01491e463bd86d108fa122424685cb0d360d3419880bb037206ac2cd87910dee1ccc0a584b902064f6c49e8b0515fe2c2c28e920e927b255c2d18c5f193e32cc656893d12a9168e2d18e71073a383240eca4d148a25bc507856b1ce11e463bd86d10d36166c3f38991068a06fc0dc81ab03661f3c38f814b24aa0daa3bdc6d108f211f4244848d0b961a6c3f380c5068a030c1a6834b017606fc0dc81ab0366029c2cd974f0ef61f3c399881d028a1b342c187912de626240fc895917b126261fb85a3162925666258c7918ea31f4618967318312076399834d06960d14198814b00d65c2c03f80430d9a160c3f38791103a256449e8e0c8ef70d1434d86d108fa122406280c3040e1eec30f89a5002e0d2c05d81bf037206ac2cd89890ef526962cd81bf06961f9c34d86d1091a172c99989912e861c5a4c8c7bb0e7d168e62e8c6315e631642d18c5a931b005c3b18767225d262600a80272e165d424bdcf711eee1b847e2496385ce54524afc0332595256e27484d323e5133e27284e3099e47da49ec5630ada15a466745cb802e11e42e5893d12b61eec3b28761225e257c1a58769018a02fc12887e70e7e162c4b1496987062f5a4b1c26b03664c9c2a8495f818a) (q (ReplayFast.packedGroup 6 0x9dc1d981cf03320e9c0f481e5140627ac1aa812d065e1c64a4442e193b602c213cd453143909c60e58819103e4c0c443893f0f3e0ef20f1c1210586007413685c282430b0c0f140b192de0b0c00e80b1024214bc13c40b184f20a7c14d80b1004607a40f393ab03ca00541358271061e15642bc83ef0f1e283c52489fb148228dc170837511124f44a18883109ea267a187c1e5076e079406e891702fa3d3a13cc99b004607a40f393ab2dba27ec00e85c50ba6079c114837f2256214433f42738fc651920f1c01d024309b415540b183d2079c01193ab0162078c0908a030bae25fa090c27303c6048405881e903ce008c9d58a0713060dec13c427390fe1f6400e868f0c8e23840f183b10162197435a82bb12de05f4a3041e3941e0484058864703c607a40f38023275600741d38a290b1a1f74135865d04e6259c4c1835506e21a3c4b094890e323a02139c37513f504862978646816304844f188650c8e2914470858d03c6008c00e83a703d207940f38691219a0d5c15880b10d1e09cc18a94d51112069418790d513ea0d2c4e94315804614bc50f82798fca274a058c1e903ca1a4486682b103c60d641ab801d0c8e2914470858d074e02c44a3827910be0c540d28539061e0a7486a834b13810c5642f885d034a0c543d749478c8e007405682bb941e0a6c4a840b183d2079434890cd0576078c00e822b148a191c4a480ad016207941298ff3006e251caeb4949a9aa4c1413c48e1839e07340e4896b0536252229cc7dd0fb20b0c50f426fa4ee4392090ca45024207a40f38023275627ec0ac896e824326f4507812129aa22043ee858d03ca078c00e826f03d2433413981e700464eac1d389fb06b214e447e41218b1a26f40f481e5003a0e9c50781cf29aa22240d281210e4a0cba43fcd210c8f266c0f1801d045221922ebc37b0fca273a0f1c2c3141e078c0f3802313ea21942eb837506e225840f181e71306284c00e868f12fe073cb608337143225922ebc64703ce07a488a81e5218a261c10882151eb2446489484470e763ff4891912d006e449417386db09d254520f1c64703d2079c01193ab003a09b44c989ab05460a9451287dd03c6220498185d690cb07a40f38023275627ea323c1e903ce008c9d582530c8e0b0c4fb8a25003a094c13688648c8f191c1bf8253003a09b41618865854a21460f381e5218a08544d891288d2307cc00e46478c8e094c0f481e700464eac4bf869106e6286c3f2896a8d230074348825304da07940f390c5054a07cc50589648d23094c0f481e700464eac00e82a112d62894a6a888126062fa434846478c8e25ba3a5c1e72d91191e0f3837f1ffa02644a840238046191c12981e7129d1a4624889748c8f191c0118253058607a40f3838d072e270c2e8896a8c8f008c16181e903ce288432383730716261450446478046007412985d303ce191c0f989f3140228241148215225236448114647804607940f390c504ae3fca2ecc889076916c61b8833322690ede06e96ac80470b0c00e826d00460edc155852f83ce1142295c6d12d590ede14f852e84e317142e684952b05008e01182c3003a09b415184990549008e01182c3003a09b41db8993135a263c4d587d706ee535444093030a560a8c1388e310b6109c6981801d04e2175e5f485b189222682138c1e903ca00740f9898b13561634138950d0a731c64096832e876f0b0c2e285d303ce09ac1db801d04da1b3415543b7853e19ea0f1c1e903ca0edca6a833103c514ae00e826d0549008e5268017058607a40f3836702ca21fc5008977142a25ac19b801d0bb225740f9815506d21d2c1a785d70b8a174c2e6826b004625ac1c4896103d207940f3852b1fde3fb47fa89e91fe2191c0438851250634e4432883d1fb20c047fc927b123914ae4b58389003a25f40f481e503ce14ac01b8a2d2192433c04193550b621a446ad809b0a7224fc43088e0945b00dc0f281e7268a021451690c72ac63842295ca2d250620f42e285d303ca3844760852b21f928b600a83ee942f00e4a9a4a15858621fc1c78a0e93d307940f38fed268a3fd24bbc9df071e259243fc2c3003a25dc0f9887e92ef07a40f3836702ca0da43a58a010bb2277c4c589e912ca071c2b28a1328a921fe161834f0bb207a40f3836702ca07948628155003a28544b5897d0fae0cdc1db8889110221fc9818e3112ee250ca0b49778ac225da50ac5d9142a15b42b28a58942b079487785d903d2079c1b381650b11282e0f281e7218a08441a19118940307a40f281e706d20d9c3dd95ea93df0564b1b49bd83d20794a2c49858ba226124d8c6c72045261e0f281e7042643124a7cd3f204524b636882a68a5f17142e981e70cf609aa0f1c337274a27aa00ec1e3003a2912164c2930941078e4d881e301720a4458c82950a5e24b44a7899313ee270c1bc82c91381253e4a78373071a0e1450482c91379253e4c7837706e226b416489868a5f26c40f182911336078c4d88295141e26c40f180b91632037414882990b8a14bc8588a0a8a5f26c40f194d5110e246c3ee80b916321a1c14c82210d6e29220f1c52f03c60b0c4f786210da25a0429789b11402253c50a93ed143d27be29781e3058607944f78f43066202944a781cd1362280450a8a3d145d27be29781e3058626c450081e500d6) (ReplayFast.packedGroup 6 0x28cc50f95150e0624a4406821304a6357c0278a5694671cec31b87bf0bde00c419683dd29264d9444a82530db61b6448187070eda296c13186811465296e7268d131bf11efe1968e9329261efc73345319b6e14c47498d9f09a2571476f45319b6e13a426985311af514963db87c5013a1cfc517852494b3292c51e832d0b2a16641a589e294af0d3403980c905592956196834b17b529362ca859b2acd292e2ca859b084210d4524d5670139291e2f68a48947b06f40d78150946f1b646bf49c1865a33d49b28d1e8b7710842dd809d147a33ec2188e6a8b7710842178a36865b16ec1968941a86a085404e47cd83823552196c5bb0e760cb22ddc32d0f9a399c1798d9f028a16ec68f47bf84a6098c12a8f0f1bea17cc9c045bb8f9a399c4e082f31b3e250470c832d05b61efc0db82130b7637424e0c2f3038235a23e6c2f505f235d4196814505ea0be46ba87cd19de25046fc832d05b61efc0db82130b7636b23e6c2f914a916ee18d93670b765322196ca4b065a38fc17a8e1c865b292c4a08df7037a1f143e6943503e20cb49278a468f9b06f40d7814d0bea292c4a08df70dd207a416d87cd0f7e06f43db81b70f8a493c70189c10659250616f82af1b4a0abc4a08a4d14ab070469e4a4d94961cec70e4a4b949a0cc40de81af0f8a292c0f8832d14a9292e5268331286a17d45238a4d06620b6c3e687bf037a1edc0db87c51496585c195832d0dd2380c4e0c9c10bb62864122836c94ab292c0a64a518082047a526c2ef05d6399a525c331249e37c2524c2e91da12806500856b0aba2b52523cd291ae60bac6ba49419282399c16f8e189487184c31c4a419b420afa51ec5990b365f3a51bcdd30b32166c73e8e6b086a56ac67a490b89f2242a519c5990b2e3854ade8ed8899b00842664a0f941e2c02518ce672a5637e2517c1f11c5125260e08d4e816702cc34a8948945b07c42384561945215846564a1d945a28722b0ccb30ac2327a516c559035e06dc0c74a299452159c2ad8cae944f289c6598cad0aca2c2a513ca27161e15745844a299946157464e4a278abe15ac6574a0394062fc250ec597143a289651285692d212896584855b160928862e785c10cfd287e36c86db1cee344c6ff4a1d8b2a2c2c2ca8f5f193d286e5029441117221c250cc3450e4a11c43a3861328564bc40a7924b26311e06353859b075e1e0237dc6fb0ada1dfa50ac7c30f6a1a8c34f8a138e161d0a507d64915e126be19d89af2c4e0cac3d88a4a8d7f1b2c35f4a0b811a051cb6d470b8e261c2c2ed4a09a7420b62503c1932879280eb108bec94032b5c2b28c0693f70be482e49f78e461d0a4fac06b029d27ce056810e8453071411449ef884640c24f5c691029527a62fa871693c72f745f0851717b5277e032922893b718d431785da830715940c149d382e21da42a984c906d5273e0488659049927160e893870311270e16b9238938307c49ba86132869030e061802a937b1d4c4f749b183a23a3a29bc15b039214da087c1cd27a500060008009021d26b69af82932ae126ae0d5805725f526862e686130c22267e034802a933725f41b2817293271d743c9498f8f861ed43a0498b8a2e5a024c3c61303ca17d439b92952e86195c2ed44b18c2612c24c2c6152e2d005e00b90349307005cb30497f802e2eea06bc01701ad25f600b979c92ef005cbcd4975802e5eb215ec017057925ae00b948c92cf005cb954965802e5cc242cc01710b1258e00b93c492c3005cb9f495d802e5c3a4adc0172885254600b975a929f005c8974947802e5a7a49ac0172ce1245e00b9490922b005cb0d48e1802e3a1a461c01724e921fe00b94f690d3005ca7d4865802e513a42bc01726b1214600b94a69073005c96b4837802e4e9a403c01712691ebe00b931e82a7005c0a9474b802e4bca38cc01725191ad600b925e8d23005c92e4685802e1a12015c0170055176e00b85da8c8f1dcc33345d78076174e36d89628b8717142e692688a73085483c40e581ca1b6c434452f8c6e102e391874887ef3fc410a901687df06d441b43b789ca256a1d9c68f100d0e9e1d883f686b31664bd94357839e4b8a1aac1cb2ead0ace09182b2862b02bc9f441e383ba078a186c33f06190c3e3ee966485c71bbc6fd42e1806e230a15dc5ed05c509e6095976082d705acb8f42778e3e5c8a137c439107108ae079909a817b005c136801d017901562da805484531594aff41e3acb248da0cbc4ed2d7d04861b8966a8163030c205402383ce008c0cb8a330161008e058802303ce27d44cd40b18162278c0f284708163219400e81e3045608a409080c9032e02c40ba81e90b8a079400a81f3219a3fcc158809b0be209ba0f1c197003a07940f381e284530b0c00e826d04a60a920f1c1f32189065e0cb899b03c61aac0cb801d0b8a174c43282290cfe079cb6e874a83c7065c0f18a4901ba1b44513899a832f065c0f1802303ce09ac32e829f019207a49d5801d13f60aec52483710d1e5b0417089c4832f00740f1829b053e09dc50f819703ce09ac32e81e504f21f6442b847113bd09e60f1829b016209e40114277803a073c187868f04ed0c3e05881e3053e07a40f380232756281c53483710afe5c144e942778766065c058802303ce09ac32e81e92756007442b9453032e0074b4289152606)))) (q (q (ReplayFast.packedGroup 6 0xcb2525c1d1149535ce32785da9ad71c6492a4aa580ca2a926b4c089018d35968b8842f22ed357e23a93069ab7356c8da84292359356e211842f237d355691a91d309e2421a6a7d1e92abe3ea42128fb4946b3d6c6a78a351eb9353e21284271ec5351e4b087409a8740ecb1290289a7f292451986829a7b34843dd8a4e9a730f241e591ba9a63186cbee4d299a0619f2692c44f0b0534863888d1f8fbe1e4a667cd1f199e2bc268fc38d07162c0268cc4b925621602689c1d124fd34268bf82f920d5340e4b0859499f71e244954cf5890a1282677c5fb0cfd335e49585da999f0e5c62a4cbf828e04fc0e14caf9556230a3d1c7490e8a17e44b0453592d6070a27ec0f30055066e47888ed119a236c27e84ff0f46066c29a4c538bfa4aba60ec68d2801301e34892ce98071f042aa46858d0a143a600c0372b712fd63e387b90e85270613289c097d3023c04587c497bf1c6416a4bdd97ba40cc12b913897bb0964132900097771b049d6454b8a960fba5d4c365049d2e961388314973b25f42aa4b1b86ca0942560cac1165d2c661d5898d06592c5604289c09623098c57bc26120792bb683282f905ca45a256ec16d02d200aa56bc7430e3e0b520afcb2f17962f7c5c98bbf02be2f82560cb390a362cda552c50b293d2a8e7ca842723792a6e0478468952b17ccaa14271866e07cc1384a93875a04b40e14a8f868a1c943ef8b170e8618bc31a80170b2a1a8450c4a8da742597a545c117023a02f2543c1d90172070a542c45d0eca5e7c24249af858a26ba53fc6c50be65b9a536c4e30a4129ae3f185790b5929a6b55815094cb141429e853f14c9299ea5096f302952996196809d24c5298e0ee812f0299273e05e828c8de709ec4e7406380c6017c0e140ff81fe1bcc7f34a618da20374b744a5f8be23772406c3af075a203447d4a5d811a070a52dc0af0d1a521a52cd5d918f5201e403802485130a24b1e4a578be6201cb7746e38bf235840fd86e30dca1afc33e4a558e461d1a4efc43f0a25027604e89de930f02744c34985813a2612505c09d14151afe04e86be92b302744ac4a4d813a5d3a525c09d2849292604e93368a8f02742a34a47813a2e7251ec09d2ac128ce04e9530946302747414a2f813a40da50ec09d2fa126a604e8ece92bb0274b444955813a5d224a4c09d1d8d251604e895c92830274ba5492b813a5d0a433c09d2e31214604e93f490170274b7247cf813a5d623e6c09d27ad1f1604e92a68f6f027477247af813a4e4a367c09d0d9d12e604e84b88e330274a374715813a5372381c09d29c91b5e04e885080b3027402c45bb813a25122cdc09d26e9166604e92e48b2f027498d4595813a1eba298c09d252914a604e92b88a4b0274949446b813a1c62077c09d01dd0cb604e87ce838702740e141c183a24dfc0a641bd92c21d0a0dbc09d13be106a0d7c7e92f09027604e842110cd02760d781b70a4a0cb44338449013a178c0de8ecd27361f320dec1af2b8a36340db95c31a263bd45238e0a835f06f429287c50f6e28740db8597084611ac27c81c12b861d0c1988449065a06bc405834d12a907062928449036e0f5c19685950b3214a46c381c10a6216ec4f145298a4a11240db83d71b6e070619681af17b506f62cb846b09f206f469281c12b9106f60db859708d613e40de8941013a352c44a89030b3614a468981b70b2e108c19689b3036e165c6a588951206178c1968a308a5306dc04e85971a96225446a8899108e00f4211846b09f225042f1832d1dbe5a6c38a89a90dae4b6c29493d91ac9166e6a795c31a2635a46df8d308b2f165c04e82151a8d165e2cd85250892165475e446b836e14942ca8599084611ac64684490b2a16640de8cbe88d706dc211846b0a4a0cb450e85990f8a06bc5ee807d150a1c0c601892b2e6911ae19685990b3606bc5fa41bd836e0f5c29884d11b6e570c4a441af943a11ac0de8595035e1f142cb8e810696161408d814c836f06dc29285950b36111475e41b7836e39f250fc17704c2026a4e0d2db006e54f2433c8670a4924ae1a683311ce22f42494c5c90b8218e2406cc1d03e62ea2405c32d0f6e16543e297a517c11c0e292806b143a202a0dbc1b70f6e1f14381873e901702bc0874703836e14c4292832d0b32166caa58e6b08921c0c405880d06962fda406c5950b36146c1f98cb6901706dc3db87c50e851c0e3db87c514aa1d0a0dbc80b1a86202c0db8d7b0382202c73e95c31cee166c292954b1cd613e419685950b3216ec600870317ee14744f14703889214922ddca1d08d616542cb8711162106de4058a1d08d6040c2ca81af036e165c38185bb1d191c0e4058e7d1b6e570c73b80e7065a4cea2ddc78f28f9149651e85250e0634242dd8e7d088636e22ddc7030b76342401885990b360f5c1098dc32776112c39d8ef51aaa2034422889707ba137427a8ecd2b8a3632406c2e11ca51c0e68485950b36088452445bb9a1216642cd84210e06573c04e4525947a14942dd8d1f0e7620322ddc1bd035e16ec0a54703884229322ddc5ef0dee0cb4ae28d030db2134c381892b108e270467a85bb1251270619695e919ae4b6c68c492999ea00fc4e045bb87ae108c2dd480d813a28bca1a4525947a149452c47bf84f609aa292ca4b065a149439d86370062110c29887bf0bde) (q (ReplayFast.packedGroup 6 0x25a45de412182423bb25d0c37518692e262b38c62970f008c42c873b272d2e165d081f318252dfe42c8ede96df02341284b478b3a2d1a5b3cacb17960e3c5f146758cea2f6a5aac703148d2d1e70685670ad22c3a595ca53025e552c0a84b278e462c5a592d19f23220fa4b2b842d2a4e3e0a0afcb5902be4062590cddd06592aa659e8aa916592aee5ab8bb2956f2aecb098b62956757941684a879b1207640318a8725e127fe3f08796934b368417981f889333c142118bb4892f258473587830659124604784648543059c5bf429f8046269214cc33128d501d624c807482bf2abc1c38b2e8293071c1de407580ea0a7c0af82a116b503661c18b4c81670dd460840758da2057c14f80b300ea008c06c814920ca125c24887e7053228644ff4491892239342488387156614745574491a12e2cba0a4c34b12c501d63f381d900ea424c2488ab7068a4e2c39281490e8204543618d1929ad2ade14f815f16f227fea358339066e2ca2248c15f053e02cc3f38075212612440ec82992c16125c4ff833106724bec56049ff93fe425c1b88ab7164e2e0c5aa8b470a3205948018b86956f14749df9305164927fe5b68b2116862d9c9df81f3206503663f380b302be0a7c01182a1092e03645a48b2b13fd2aa61c78aa693ff27fc19883370e8e1c9455449ff9712073c3ee89ff19fa4efc1a588890e8e23d43918ab69657057c14f80b317121f9c28d8ab50e461d1c1a5909a81b3076403a80d9212627fc1988339066e2cf45948377271605240968b2b059a046476c49ff93fe2e345c2960519f927fe1c48b3913fe2cd206cc9a521362dba03ac1d901b201d284dd09707122e3428e8b84a12f2ce428e8b3496df2dbc1c48b2e934b2694849c11b2f51346668c9360a0cb2ce4726c3871571258e4b18d3c971357f45c64ab5956a0e3c5c4494d929a5a4a5bfc1b507de05947264b4996de0e3c5574abb87120e1c55d4ab78ab22adc4e996bb274657c455d4b47875a23ec0f98b48964b2c945bf8b471c61418610e82111e8902ce36880b301ba40ee81d9051843e40f610e8f98a07745ec1108f789ff33fe410f821121e140de7988213209540d608e8117005502ce1508299053e057c248849709320374368834501653cd67cc84291f1d02ce059963f1e6a5ab2059cb5916422d0c5b680b316cd40ce9828e3099cb23ec10888fb04263392818d3131ef540a6952919e9e9b08741088f4c949f2d645b68b6b13162da24b1c9630e42293a813c1f10412166e47d859aa0471c3c41b501996b202945b6500381b6344a800c9851c313ff63f386c10e6a2c627fcd0d5042a45ea601c1b518053fde7cb822123b53fd657c96ca9fe73b44564838d15b10dfe1bf8ac89fe30dcc1c58ae49fdf13242d14fb98e663ee27f6c36301f60b62563c37307162b1a7f1d00d04ae4462365c6730cda1b2c36389611a8e1e0c35f4fd986da05a45ef83689f834f0c1308255200521fe4ba8a9a80f300844624075804601d403c887f057a063c0a2813b248a1d1a5bbc5e316ee18a27dcca490e153ed60f98e30858b0b146fd4f71944a32b464f8563161537462e78dd082bf1b340af4f419e822e9a4aac9552ea6176a395c72b0c3d3d9686b8215231502ce0f980b29ebf0eac0e14f5d8046005c3c94f5b84c60964894406580ca04bc20f4d2fa04609846974b11962240724fcc9f91fe53d060f98c189dcb2bbc8114afd98960cdc2388c1895df3b945778ae107022bf257bcaf723ad3c2e78b82651f112f7613090188c2f098c132900c82bf2f7414c86d10c2e126424b80dd05421b0c3f387cf04a63c2c7a090232dfe1d7c3ae815f06f20e146134f41947e5b7489f84350e193c2e392833f0e8d2f7630b87e704a60a6436187cf0cae092c1b0938a8c2f125c24880c91e160a6406e86d10c2e5d5479a8bdc9ccf0eac1af8e669a9f5b7489f4bdd845a5acc51f8bdd1a9e4b8279ac2092b9a081a787d12104ca09647fd4f0b8da2037414c82531e16171c1268019040e3bd2785c2091deb5ab413191109dd731e463e8aff0ad63b9e63c944d1895353e6a782651bed2bbe1b9838d15dd3b961c5839706fe30ba76fc7e10f253b6643487149da30e141c8839315f93b3e64f8e7118b13b36218842b1dd53b1e5768bb508624a7275ecd9f28753ade0dc8f669d630114b894e93835606e40608151029a010403f4e8f8a0a0cb22dbc08d049d1306a2484c10b6d1d9e3b3876313b53a362f9867e9d0f36b485e4915823a2452741c7c30f6a1d0a73ec6112ea537c61d5832d0a5237c273bc7c70376144a735c9610e7d399e0e18e6381ee2f7a729c7692ba93936524876a92b317e44ac87169c7f1fac52a4e29813a107a70ec94126d5386604e841c9c2b00840634e0b80c6081a107c20f05a938166cf832c9bef37dcb6284332d0537fe3ef87ce9bf70cf4a1d4df98b3608326fbd027205610b478d4df58c9637c63b185da9bbb418439585da9bb315ac5664dd38b9e093a4f7c9ef204e10a481549ef885e27ba6e8c5c10d05370e24493ba9b7f25046dcc70326d536de27a84f323f136b627584ed09ce48026d2c985083536866d090991e76109c8514da19b4210cc2128f349b433ccc21690909b3f1cb439485da8aab25d42aa4d8d8fbe09b400e87331b0f287400b4d7b8caa0cb26bac7330e72) (ReplayFast.packedGroup 6 0x6ac319828d1b3e4f4c122802b023a360a013cf5304ca009a9ebc2111e8d4f4e123828ca02f088480b53c5a78a185a86cc21321b14e7e9169186a71f51345ad4f4d9e9a5a92989d2b321620a3280cc6a7203140a6814821f273d4066062828c935f09ec77f82a3135e092c80c82489b87370c2254f0fa71e3c3a977c24526253bfe13d8efea1ef00640b98062842f085c215843121ed077e9d387eb03be4bbcafc82a6a70f34bc9c393c5a78a3d4a9c3c98904f64e1a09ac13526cd4f16108821d04ca3c4a039c03300e54f0e2f185e923514ef60bb810ca76f13a4275907ca677276c5eec6530cae14c230bc61717ba4cea9dac1b305194ec60b9809ca75f0114b8d48dd91ba1f7c388949aa74f0ab415180db05191c1eaf085128e031c1c2d98700a5eb53ac97a8e4a8307198c3e98182a7470a5ca5d539f843a3f229cdd73705594e4e13f962ea71f087451f538783be0a9a9c0c06328514dfe92c95e12e414dc639b873126e11b96372878513d1143694f92590a1a143c30d95e0a6eb40c49b9c43108463df29b8c595125627a29b4c3a9075e0a8a33ecce50bea1cdc39893ad0c720cb4309867d1ea504de3b882072976082409b9752a6bf1fac9af53658c2218e29afc7e705594d6607b82d6a68b1b44156533ba01a09948be5337945e0b642e09668a46b1254620c4930559302eb368c62978f2f1c1bb8c0a985b0dc41c48c40854b30b462a839515e10a8e1518075054944863668ceb22420aaa506c711226e34824f3d23513ce139c50652f38e7224ac97944d7a12a42ac26b90b49aab35548d84e879d0e36b2999c6710cf247ea993c4db23e14c7e1309042a57b5a3c8f0522398fa312c1c78afe98df31046318375161d2c4e9118b132b0a31aa616c389070e2c025f1d2bd083928266bb8a092a850df6616837d18dd2c46a85970317c52bde57b826516214c6e7388aeaa447555458950afa15e488c26a90c0a15f134c27690aea09f134c276904ea62702f44df4b838e7e25044ed4b5d96ba39c45c14d2fadba34ba982c5c726f226fa97ec21523b524f649e8bcd159a0e3c5f852f38ed635d2975d1bb0c2a125a974c2f525cb0b7c8ae51a38ce2468a971d1b925c313a426991ae927b24f4631839515e524f61c3893ca5af13ac268908485430a840c452cf9fc207ba95ed335130938163c487831c0928262e08a08a5731934722497592ea155a957c2f31c2137762e78b6e81ef03dc6ee52a792fa0cb294ac7830b36054a720c7e91c814a4e3af87aea50f16f42e49286893312645764b25a3262c9233ec5f914921e0c33e528d9af6118a93dc5cf08c52f865f0946b17951916a2885cf0c8949d62a58b54a4d31f7c3d75261ac8a1ba47afc0fb01ee3d7c169525f90ea1c5a92ecd7b08d1491654e8ca118b232443ed8a2aa47f189ca3647418fbe1d0291ec2ef2ad548de555892a9af719446bd5233a4223792915c53b098d48a60fd97c2a3fb1f3c6fc51fb84ee215c24b51f9804616521cbc39707162f5a8fbc6570ca635d2872c3ad0e4a2922675c5bd19d5255634087df21ca1cfa35cc6b912a9464e8fb918b0846464a8fbc429085e46027f0c03f1fc147ce8a68024a3db1e94a2a51e98fbe351a8f2c96111b9472e8a68e8c96932d245ac51c588ea525ca9951bd8fd21cfa3cac7df0f2939de73b8b209c0b0eb470251bb84ee260a8d1c679092d1196b19846708ca1d946ba519ba07205dc85a5197a6d6168a8bfd63319ce0cb28adc80b1d1936d61af8db505b11cb6396942aa29b171c2df8638a27f47ec85b84f524553f8601b803b1fc144e60b28b6ea26f1eec3d8873ea25b44b4ab8513589361214897cfd72f7e55c2470c7c30f7a1bd4470512daf7e577a892c4d7243d448e1c78c26a243008cbc7910ba516128224bc7df092d2c4e5738b1306ee2bd27dcc7391f71440e91691f8a1f31eec3de861ea1cb17e43c48a490cfd435e2de9788a00f173c8035067a1ae0bcc16f9066a1af454c172908a905f2df45bc8b31156220bc5a84ed185ea48b258cc7e716312a3e1d68a8e943f0bcc50f45378abe14da4dec37d13791bee1ca86fa9cc7124ca524ac78eb254ea15ec023057925160e8894486532b1c1944ab79da22ada563c385158d36de2768db6995f06ec73146bb8d7632ba403c64b100d2a163ed93f092cb259c4b2469f8d3e2a126f9c6e91be50f7601f83dc9fdb1bc47f650d188825ee20b5c76102d5433e29d85bf08d200842e084ca8ce719cc33690cb8046176a2cdc1f10b3543263e986b09c6700cc71950c7872a58da862c0dd129942f607e9764a14f0744b8a480b8c92202a48bc1e9122d426e5d181f318293b8617982f520f92ad655a8b5e9d0f138c7434dada13636b4770509ba3f247fc2799094a0e741cc83684d52309282e0448a0aa12f0cf49864e8789d23a1a839c4d109d641ca832cc630ad62bca35ac32b2c2e1ad2819c02310ca3c8a80cc5c7200700649784eed87aa31ac1ca8af49dbf4dbc2ab495bac2e256a76cc42b23013a764a085109c9b340c00b8bf490ff21fc0e14ddd81f6070a6b8d5b928f64b62509c62b0fce25fc5094d19804621a261ac02102da35c2608c11702992bae5758c1117a60dec6164c119d3a0e1c5e34aeb95f63a74575477da2b2421c172914e87731f5c3be83b897671e644c9858292d3))) (q (ReplayFast.packedGroup 6 0x1d7c52653c1a032128287fcfab042643fa87dcfa5042643ea951d3c1040d49560c7816310c9491692a82d50252052a7f6cfed2cbd45ae0c893611b0532beab48caf02953fb69d09320951b21fc0fc49eda2d627b2504c2091c163fb42cd487f85be0bd48b6857f84423dda183c30710fe051c1a585f90fd216b4ac8878f2af10c1e0a2887f04d22a342bf830701ba5e9c19e814725560aac1d7849f018a502c07b8d7714d628222bfc147028a21fc1619245075e4a8c791819129ce4f540b3857f0366401c9ac84cb28375f7c999c5a317cd4a8e43f8a8d058649141488147028a09a49518be70b460d143f4975d093e1e0429d940aa5472a3443f82c3248a0a449558147028a09a4bef92a30636406424f52a3aeba506c24f8a6b1aee502a922c0dd055546ee5e78ad117fe2fe40e383d525452a360a2887f00d609a4198807d23760cf4bd38307151a168c2439244a37705140a3807b00ee0af403e887f05860aac9998be71de2168c1a283af028e008c3f4975d087e112485e95f5226e1edc3bd91bb12794cce03e82c3028a04fc43f83312fbe4ccc18d831f04d20aac80c806b13be4ff4922533380fa0aac1d78145028e01ec03b82bd004609a4bae941b08924ccaa0dd0070b124e841695115901600926acc03705ce44548a58d592a6945ae17a82df22d5453e8a7941785ea0b7c8b4514fa3b20b9c8a747c78f761f0c3e38b209537193454d4f5f9ebe0b5243fc87f282b0374252540ba0324964945487f804610fc06e834d055604fc03d814700ee0ebc250887f251547c626c91f0951b2a34aa2487f8c9a11e443f53fd9fde5f7a9fbc9850bb5488eafa8bdf2fbd3bae9118eeaa7eb02441b08250a7e3317cad18b0aa50f4a1c33252058b7a171c2e48d831d7947aeadd96c323d610b490253ed811a2ea29f4c63f10994f8e9268150837f06cc0df90009fe33fc4b458af2a7632f8c00c801b27614f6654f809916154f4e5a3953f1965127603a849ca79b0a8c361828ca78b1d5c29b53a58e961e4a9c3c09d038606dc05f802aa61b02740e180890055367e6cf930c9a8756b43334a5d81122972514ca29193d333e07989489693105c20c85c72b3d0f466a183d11e4a10bc78d43d1886210d481543cf999e2d2200fc01f079e0f425b3ca851f062d9c8c3537588f2070a9b9c44d251531261b08c48a5931f9c0118b1912914a9e320884c9e6f3cdc27a8fcc96cf109c8c842a5854a2d9a00fd18b003e3dea6d7c6411b5d4a1e96483de99f7022c0e1467399f61e0c4c28672a1ef48ec9d096f0a04f1b4487b802705261f9c81f934f0f9e409a934c293297543de3688f42a02f1c8cb9095ef03764a9a7cfc9fd2e753a7673e85db12ee3a72426c5eb109a07ba787cf8b05f23cba76cc94109893a4e17782dd1eed2d168ec91b109ba4722551c305279a0c22542d3731db23dea4cfcaa323611c1e9ce870692db160c70e844e8127024c49a899e83c3006c87b4027a02e009c7cf8e930c423c3c36882ad03c2123c06d896d267e2a4c5a2496d96ca2d6c5bd8b71150a1a349ef891f005225b45ba4f9f9f3e009c3f492690e8a4cac36682ad2c721e3c3405269804e3e7c2f986c726560ab424a914d0cfd3e7e7cf90179c6a009c0ee87e91c824cfc9a787b71e853e7e01380b9267e0774549815102565d149e24f0fa656009a749c027265648d26c8cb0501322a72624c6570ed514262848db8970303dc16a4b6da0b23f7c12f908c8d7304bc59086b90f865f348d24b4384864d8a101cd9f04064c32560c0450f991be662486f8956b15a4a2649d9886a3e7a4bfc0650895245670c848490132a94242472983b62762365c12f273a5d4c106467d83ce2f7438593708c670b0c156462b84020a8a05cc1ab27c5009e0139369267e0b0c15180b90e8a40fc9a78f4304f619f4315903b06da2d3c31982ad04f22a1c8fe87df2ded18ce81d80230d962bbc319467d829e4cfc92581d1023605443db92872bc118ae16182a30172053c3a28f4304f640a49a7903f004e4da499f862b055a582c13c8809249e47f4097836f0fbe40ec5778b4f2cf2146c55a462b85860a8c05c814f0e8a3d0c13d81f1269e40fc013933f0fce1d243e78723249e0dbc787862b0c671d243919029207659e40efc51d0a362e0205cc02726d202e432e85f30d8e19f48a68639123249a46c840b985864da499f80b903bd18ae5ac8b6d16862dac19b959311ed077e0a782c30546008c0139369267e077c13e827f0c6607446898119023605444c8869127a60244242849b0fce18c4315897f26e21d0a319c14f0586009c0ef93af0e51077e48a80750c66077a48ac2a3055a3a4c80b4729a78a4da401382c308e23d341518023267e09f413f934500ea09e440481d9125204bc0948991122a0b54560872916b22abc19c838727dd24560a789150122538a80bc6c1051926463088e188e534dd410b82dd2e9918ce74185f52759009e0a782c3004e1d147a18633055a582c13c93db261d18ce3a2852f27b6370a060d0171e2d02e63098a872689009e0138613267e4da454382c32689009e16182a3004e04ac060843d00d1009e16180230c6618dc1568621004e2d142458b7b16e22d6c4c88b78804f18dc1518635055a02e49899387004d18ce151814f025a4c349d2880902a21f0c39480f3055a) (q (ReplayFast.packedGroup 6 0x2bd65e78c2b06f62bd2571d36f2b7e17245ce4a1f979e02945fd4a0f836606ac0c448c581162312465c31d063e0d8c1f781c28e571cac46543b9941e0ee4891834f0706283a4b4c2151e8d232e17a887d9faa084c889472b85ea0e9e11082151ea9063610a8f2a82431cac0c683a702412036a5d82072da2017c242472b874e25a40c646a9927a58fc7754413943e3682061c0bf018510365e68af306f630a2204c37115c50df607b8a2e860f36ac62542e38f66232a03cc9e71aa90196032834b00f248a439c873b060e008c338878f0f06363417183698d52127a171c6710bf2254470291a311f60ac66228f4080f30d2c03287330e721cec18380792451044e1be851717a22f141bb8c0480f3112c2fc80230ce21e3c3c18709002e4bac8d283ef0b36103420481ad031e01e42d681130aae0a867b88f4e82273f3cada40df8f1e4e2204dc4130e5501e6262936b00f2153a032c2e300ca0d14158830704d2330c04d82911019026e18382e300ca0ac46618ceb068a08245cf830705c601941588cc323e63114b1f9137200e0d141a5826904a6197419880c90536037c06d8b8105420da43f4887d237a1c8c433920f01362e140ba8113074e14645e84cc3804619e4338878d1cd625845dd8639146618446654c45832a03ac218842f1a1d2e1617a91ea85c70b0c171487f90fe5ab2171c065068a0ac4011826905c60a44661880d875e12942d585a9093e47cc80c940b226e4ae43db47c99c8a4dd2171c2e3056216a4032834506960c1c13487c90be62eec39a91f314663d0447d47c980461cfca8c91372bea1c847ec91a304122c44b5642e380ca0d1415885590662129406d80df054217cc5dd91f30e6a28cc47d880d1ce22e12150c0232a3257d48d192a10542074a0dfc2e3037e400429f895c80cb0d14183826900ca0ebc3e48e7724b231143f4843d19d61cfcafa872326160a32622c26924b20a441478c449cef445422547c980ca0d141a5828f05220ebc1588307004609a432e83310cf219c43c391fb13b625842cb8283050a1a9c3e4945309412ace6ac814a8f931a1c36a876d0842094c25081dd0af210f4529895d0dea2acc9b193470f9a00b473b8e8f160a31643e48ca09d1f3b447478e55ad3a13442748e549da343ecb678ed11f9a084c8864e8fa5c60bd487f4e77a45a31a487f416b82d60b42032c065092a2e7a72ac213220d0a8609e81c280cb0ac401180650be61cf421e87350c5e3a3c72a9115152a16048039669035a1f04794901726de0a8272ace8f00ca18bc39a843d0e7a17cc15880230ce21e1c2be89831caa06d40d687cb031239dc11595bf0de93956011806505621e1c72a85969d1f019431782b108420c1c011858b0eda1e1c4c186d51d1e165c0ca80eb19a63bb427483d30bda4f3a776c8fb0426346a747c0231cab1aec2458b9e80cb0ac41838023089657d4a8c91a30b1633ac95082c30556122c79180db00ca35626fbc5f326c936ae1c38afe9ab3061c0c281c299ef3fb494f44cfa6fa14f474784ce999706540758431084633da661c3af0cf219c43c387df23f6258450e863898d317bc6d581ee988b4f041554c4386ee1e42612cf711d9d308e8a582e723712fe6378923a82272ffc5e78bc306ee044a5d0cc5f0ab631721b1c1c306c64d62546c75d2b1128d60bb904081372a346fb91eb146a020c2f7809a82272f3c5fe811317e528260d385ac90fb123c2cfd0190555133e4a0936e876f133c1db42b1aeba0ac21dccba118a90e6e91691b286b7502c15542b186960ac41ad839b200e33f21cdc191045603cc134887c856328241a5839b05860c1c13482530cba0cc41ad81750ba207440c78167184a308c5fc914f17a6167c81283450562157466183b918cd2fe65ff855d17f1308e1988c69198e2fec1be8c431982574c44088732996308a612c02306b6064408c81d1031e058c08a9243249a0c1c33c867112c21e5471289a10e950ee69df93f92d821acc3d28621077259046ac4bd3ae1231ac1b88c4486b728241cd8bd31c190ac66358ccb188a30949df96c105621ea43d2835a98470d146114bd38736282464f8a250eba1e52504c34b073609a45048fed099f133c5e984ef23e12f4e267912523fd28265048bd3288607440c78167188f2fac2ad8bec97a7505c27184e525c921f63ef8795290a1ef44a4437d90fa0df41c48371188d282650484e309ca46e2504d1d909de46c21cdc2c3060e0cc41cd834b098227b45e98eed1f2e477c72a82f92112084c7fb80f3028643bc1fd831b1fce1cf4504931929921bc4b3a4eed9dda06449269243147a0d14a644bd3866213045e989ec99fb07448b54bd3868a1f7ca0e8794978f3f1c109910889832f3c7388bfa87370c1c01183b70736064407a81d10232063c0b1816712d64df426385cf0b821baca6284c100ce24a47a7487d978e2f4a1cdc269076e1bbca2382c307360d2c7f6818d074e27b44b4439b876e511c011826904a60cc43b6920106963fb44f6839b0a3a2f643ca875d12ca56221cdd0392276489c67e916505c20d44421887d0735480613483b70dde511c16193f08ddf4e84b2f86ee876f56dc1db920109a24882a23d1d323be13a48d9544397da15a456646ef86d20d9c3779214a86b059c2a85431aaa22822a12c2ab28161282a0ec7bd0f82) (ReplayFast.packedGroup 6 0x346a7e3cba90b2d15ae55b83970ad53ebe6f6828d203258ea7b9d28b0935104e20983d086f30de41bf4c099fea43725eacc0917a9399e3478fae8dfb178437e4417891e381c20b4c09a24a452c215913a97ab3f1c73382e71ee610b48af4b3997aa39c4604456b866215ac59c8e71069a2cb28a5d5f31fa944ee90b82e722c1449621484351edf3dbc1738fb69ccf0b9c8b342a5a85e4d1c54991372bea094c011814b0256540c11e836b1cce1a4492281930fbe172420e96ad054a2532165c02305964d8ca548ceb0bb50db61b692449f5f071c01442a582220a9277acd2f1dfe3bd278ec5fb2d7104460888fad08563f54a258f3a822310a421a8faf02223c72890c7c10f25443e0e180f71b693eb690b920b267a428a11fc02306d608fc7d64ff58422443a79acf35086a10ac8df4ff38b3a3fd2795c6c317bd30b6958831f2f7d302e6168c0a8fab1f542d34f1180723c421edc5e307b5311e62384c098474ba46114397872e3fca5c4cc591712317a266c4cd08d12f7e7958bdea21b20dc153510b94924fda875c117069a1752872c34705593f4608b868094033d3c47f96ad10fe28040be8ad8997716342c885931975361ea1592052a2133de03b89ea943b005c4b08a1c8c5b18b430e844a977f4d1c79148df979a237c5f64b3b944e27b22b3cbed17ce159c5f84287850e35a2504cf310cdf088484541178586045a101d2fd21dd045e10181170d9a1ccc39d873900460aac6c383af2d462efa27ed1d9239213848434203822e1b347354201835606e4545814c822f045c0dec5fb2bd249dc03d814e822f0804011866f05860aac1d781bd04d2045c2fc87112f8633acb3495430c9650942988cf721d62a2c9824117804619bc16182ab075e06f41348309060a1d1474181170be618bc6178e4d14125092100c0230cde0b0c155847104020a040de95cb04060c4c3928dfb09fa0bfc7e844fd89420c243a2811d09fa2cec23080249c9b19c46814c2f8c9a3934aa14a098cf61fa487293372742519c6178589141106f616180230cde06f27e8c14f087e4482337c66f0f471b1c3d141bd837a17e40118fd10ce21e244b08d869fa348a40de4d87804648a415586710f06361a0dec6cd0379141e88682eb227506f616180230a0e19c433c87df0379141e28382ab2eba1d1431a9543087a442a283c2ab0e8a2a54011900713b609a47e88507029e3adc9824fd18e8a2a5431a900719d6008caf48fd10fd2452c4fb858908924cfc4cd4fd18b16160495091251335141e48c87250a0e53f42c58581254226c47e85009a2a205e41729008a2a30b948a84d77a51e35da61dc38318750ba60f382e8a1ef50146844fd98cd643da6dac08d1b692d5e21f91c4962b099458a439387262d5a351c05f1fb1026e351809aa38719649fa4a558fd22952145c653051513f60f484fc9ae7079c6b94edfad52340a4cdc97d1dbd0ba6046899a81cb0ba40724f5d8fbe3d724b1c02312c52e865d08c58943f2b445e7838b143d46e6344868b107546ce393937c9beb3424ab49238985f37d491d4ae196c205f40bd8fdc901f020ca9a880f04612a9e4b5818e86f30e44194837915c115ae59e8aa70ad62ce21c9c38506f20e4c6174b61a0d645e40bc900c95732ae41c8838716c12ae655c838515f52fe6079956917f20b428d3d51b1c513fc67f8968ca22b09847f14b3b8046230c88a450b8a16070a599c4a125160a9a1a4cb2d16762a9c1a48b329c534d1c22595031c51469659a8b2d16720e7455340fb85aa0b4c07d936286ff0ca45de837f165927863f1857913c133ee04c8b3085170a2cb014a9b953633ec6bb4c47988e2f9a8b5cd832ad204b451e516580ee0af28a5c02313e204649958269229604ec03b89450555452e9e390eb152a24d289dc2ef23bd3b865f88bcd06ee2f02684d1091dc23422892c1d1025e4bec03b8944a24701ec03b802a8f8f1ecc3e351158942444e21e84849307524c8b842038ce219e4101898294e30734538510da34e45e2884c2ed05d60bbc84751078366113a87dcf8b1ef613747c050f98896121c20f50eb83ba121c4bfc97f02a1439eaa1893499ef4e440a7807b1269141e67b85069f8703dc1684f4b808604447e182151e954106a1380649e433efc0888f209cd7410413480650bf639acb34867b0c9607743f490e505565a54af483af268e50bc3db828c9cd739ac0325041894a019482097d508721284844d28b0555410615583af0ce2008c03285fb088647ea735c5fb004619c43ef81091cd540e602d881c99eb33d4252480da4b24a2c4064e9989aa13b48e84bd183ba540a5e2cbc51d322f42812c4392739405e85a922709c248627ecc287040d3f3e6aa924300d13f1eb268fcc99eb10e467a4d5ba1ce13e4875468581ea1a1225dcd5b097646c27dccfe70b9256ba7d6d0f90bb53db6b2884849e570eac1684eeb80ba10fc93141d783ae0622768c36b0f7a44d2747ce8f086a10c48f74e8f9f5a3eec2128fa09cef46e48e184271f393856baa81f89c0b3eac1738f6c92ef25dca624a07940e0b4a1b6c2d10de20db26d5cfcd09ba3efa6d0c88b139935560119255214d332e26285a293974b844e54cc3a6321f3470a811e899f25042674c058fd239aa5e5c18f26c22dba5dfcceb1f712e765df8bcb06ea2b2a5c2c31b2fbd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57c24780bb054609b400e82470662076403a80c92a06052c9a38047262227ac04097a90fd25d740ef836d07a258fc4d2841304c217ac1a4436dad5a2d3c5a1839683bf04b4151826d003a26243db89d71d99057e06d824701760cc40ec836d027a070cb05834b2632057cb1f83d10ad60fd43ef81df2e42381c391926324e9077e13081de8723261420e41dfa34a077c55c415f80ea036c0ec81c32c160d2c198815f07225c84703872324b2498c93a96ad0fbe15aa1c8c2a304da00744f18aaf1dea0e44b56820d050616f42e384972ded057e03a83cf02bd0fd6907925921890f3e7e0898921890db60ec814b268e04b4bd4836d2c7e15ac13b924526da0dfcb3c8b530a3a1df21b6c33103b2540c0a5812d2f5204a49a3836d1be61ce41e796ad149e2a1c3db8ef50f063c1a1b6c36d13c64ff4639436d82be07ac5f042e9a4be1cfa123c34b01761264245849501b60d3403a915b03b2091c09e87cd01de070c008836d272618d431782e90b2d0db6151826d003a01d48ad86210e761cf431a862f274a34bc5a64247854609b400e950302964d1c0238129025a27ac39d87350e7a0db41238091048609fc1688b8312da0fd21b6cd2f029604b40949347066246941b697de89330d2c24584950176126406d834d2632112c03a861521ae107c703850512a918560ec87cd002204f40e19319089601d430a898927263acc4888d7523ee2ea2488ce250d530e5cb5646158546076409e81c3263201d4b05930f274e26fc3de95f526a658346c68e07242a3b94417449983b202ec245844b092a01d4a81814b285e4d1c71493bb025204ac2e485cd0c2a36e4023802b069a4e9c04882a1889e0a8205dc0dd069602ea1cdc3b92d5902ee1cd807500ca07641488499027a1aa439a873d0176123c48840bb80ea0e6c35481d91252126498c82910e7a1cd439d914d069a04f40328331155602ec75d91ff15e2294c242936f0f7a09ac68f8b6f0b1605c46124af188f6548493a8e06955701d41cd873d0e6a04f403281d91223459c13580db1636070a354c29b0d52123c03a806509324c6409e81d905220e6c12980c904d6036c3e681c3005a582c33596b3040e1fa450083d12c7e24449318eb3163524469078fcb1d1e18fcadc8817127a2444ac74a01860e5ab2354c499027a0764148839b00ea019406d829b01de1f340e18011002a09ac578960b2632081c6da8a01178e1aa2500d12f26322bd4555847b083a171c30c8b6f163605c43ef87390b062802555c4850f7a57d4b1e89511e7a05c45138f4e89330764148839b00ea019419880c92a06052ca179347008e04a4095812d0536382c24c848f0fd210645c08aab004609ac4f58081047a2d64310873b0b465f7c5e78ad117fa399c5cc4b59ad662454209c4132c7d245620496ac893307640a5942f053604b4023950307360cc403a849903ce27ac11e8fc3122a24a439d8db90b465f7c5ed8bcf17f62fdc28d946a922b12640ec804703ce27ac048823d029650bc14d93470252540c1cd807506622d6460e8cdd1b7257d42e48914893307640a5942f053604b40239503073601d403283310192341401189eb1d9a2e74494873b248a36e489285a30936117c62384991e092e760ec814b008e008c76689eb025a0a449a38e0b15e2117c150c58305412bc603a839b0935286e6488be71756307c64d9747143510265ce8af1070e102260ec44f0b063dc460e8ecf187e0c1c4f38627244937762698fa287370d2c1cd4b3ba6ce10f4b214af5ab7e4dbc0b88ddc8737122c24a807d084201d4032825303b20a4414d80db2c162bd439d873d0c6a18bc5c0802304d64e948a5858b0ece25f40908f7116760e6a612c3b718492bd69518af52a0603bc3e6801504d65ab449e8bc78e46381c71287df158e453a57ad2a308960cc4011826b0cd65ab457a813d2632070c759964716361f7c49e4af5a68e011c71489eb0b9250446dc8aeb089e28947388583178e279c57a514f8e1e47dc35c514b8c5e5a642cb4ecd827a452a702d14f1d9a3812905c01124d50fd61db91d0809b01341fa520784d6264c335948b089d48062b38ff6a3ff11dc8af51fb8b06162c3ef8992a3e312148afc08f22be0fba607cc0f06720cd460b51eb8ebe347a58dc08d07de195c58d4307860e2f628efc075208147665b7826aa3a35f7c5f351c98b9a171431c50fda0a6441426f90fca24b17c49034f05976a4a748928f04a38b0794033802a87d717f41f55167ac6a4eb28b0c08f08cd457e2a6846896b301d424d4b4186720cd45a04aab9b722aac70e4aaf96b22abc1c38a4e8a9f1d742a751518b16154a8a5c047126944ee0b88fd686bf03dc1af8a2e9ba702341af8dd326b131b66368afa970303dc5c05125809e0fd2682c12b1a0a10742e6893495e3595457850f786be3f0a6ecc7b92955308e16f82f51eed00ce6118dd900660b9c7ce4397956e0e5a6eccc2300663daa1e7cb4f26da0f3a1c8c38507222bc2039cbf11bb22fb2019c03329fe01ca7b7c19501d600fc2188ce287eb01cc01983f49c0b5d347028f6f05ce108cb2d4aa984d608f487b4397872e2aa25c0cb8115562f7a877c21121f93fd62a184909f2f476c7cb821b21dd3076b1f8ee6969b24f45ad8b7b156230745b84aad969a0dec5564d1b82425ab2671cce30ba6) (ReplayFast.packedGroup 6 0x76409e839b038635547e783b9079e4b3431543cf85c6005408d8119022a04f41cd81d90386059c1dc8a3d066244dc529834d0f2a25741db8b5303f219d21dcc13d002a07647e78a3d00ea0a4403283590b8e582c1044033876e2d4cb1f803317b50e6e68c8d5885c700540ec848b0602046c171874527b625fc22585bd0b92186408842e3802a0c0408a8119023612540ec834d027a0b8c9f093db2bd216fc2e2913710d228f40e18d5902ce0d642db97291a5e2aecad28ff685c70c0409e834d002a046cb05849503b201d422580db24b228f40e18d5902ce355420784112b7e0e6c15183b912aa1a0439982e28773008c1988327011a26fc697801715765ab21cdc01502ce0d3419880750522019419387390e660d64135865316350d6614891d8864f0edc3cc8a291d9d0c06b66801480670edc5a98032859704a460842a5a0e62c7210bc3270e5a50ea046c08d23ee093a00ac21726d2005210bc0dd042e094c00a80eb0376076403a80c902a2546c1159525032a0194150804da24a01342748eec809b065401f88fb19c63dbc02642a18e76054210bc0dd002a06ec0ec81512a36085c8ef96f303760a9453482a0854b311447d81f10f820eac3dc83a90549085e10b81d9002a06ec0a8951b066223ec0f883ab0f961ee41d683af075201d424a848b08720194a8c8a69059637941ac80f5099609acab98c032d5a156498d909a85974c643dc81b5083e3c1c6ec92070b05085e00a951b042e5bcc0ec80150376054410b91df2a3623ec0f887c107561ee41d48c4505420c04152c79307350a8662288fb03e20eac1d48914842f0054a8d844b02bf4f6ca8c401581ba0052023c7e30f2500560238015004d04463a28b170e2d00560ec804702a204b497d933f029e02e413c80750222057c49493af13225d146dc8015023a47244a382a12eba085c13485f323e60b2c3c78aa2842f0764148808105360b6c0a8812d029e03247a68f53054a1c4417f957b042e0ee48308f4121a90a967a98f4d01020b6c064834918e6085e542821705490d267a689fd1caa08749eb42a1829e047403a80b903b2170c1508946854b08444e08f128543170c8a6849b142a1214048826b0be647948f9401583b2011c97d80b9022209e40a8807502be24a46dc812d2e8a4cfc4c8814f275e0a4414d8015091e5d748b381bd1e9a0a845428c0f042e084472a8f4685433d3450d8afd13f906f64f487850a61005602381d9029e02e43e68291002a00440a88129022201d40af8929025a0b5497d8db9267e264403a914d1252126c0de85f3118647cc4b08485146635da0dec075229a09ac768825082bf0764023827902a204b414882071e850446023849509160444221814f02be047414d81d902a204b413c974525f64cfc03a82910c5e18d40118947037a09a435d8e4d21cd06f601188dd04d6162c335823d04822b8c2a8870b076e3dc458994a282bf07640a8812d04f202e4ba292fb267e053c03a87cd002a0a4414d862f0c6a057c32e86bb1c9a550c80393710b1636e44cd8df5076e3dc48dd415f8c6a09ac335815f17ba1cdc91b89da82bf246468f858b15c615447b8893d294504462458495008e09e405c81d902a204b497d933f029e04440de93e1052217041038db90541044613c81d902a204b49878f4281772c5c7834047808e042406e8047054a057c0ec97b50f360f9c53396f3284e00442de85bf0b8206c40dc812f025a567470c8db902220d1c14a9245049a34bc05d4111808e0a940af834b07ce16fc3cd801103b2299c2de959d025a06c42e097b500ea4914afa91371c564e9a05dd0c50176044459742a5869a0d2c06d80470872122c24a815f0662076403a8ac12a06052c9a38129025a0a8c1528989150e24dc1b385bd0b8e172486b92771b7234bc00891a508ce1df42278f710b062d747fb8aeb0652145c5af42a584da007456082a504fe1dec1a48f1d1de90db62fe873923ee335a1a4c331234a5ab41cb87df244647dc00b42a5a74e26fc3de96090d4a3d74354415f85360d2c0af42a184d619ac150415f808e07640af81b315824d1a0afc04703b20a4406d8ac103862a4c095820702be477cbda826b226e0a94123cd1f1a35057e0ec804701b62a4c0e1812b0522081c094927f15821254245815f248a064c7e1827722a2162c513893d1fed057e0af85fd19ba49dc00884650541057e01195f5226e5f7c1b5815f2346347a0afc58b0242480205dd29d04423be2023c0dd0176076403a8247008e0d2c494960b0e761cf4922815f01b60d2424785ad23960db409e9319038642fc85e8fcb1c0a2cc41318af71cee4b845f3436daa063b1c6dc9332869302ec123804700ea0d340af80db2c160d2c0ec8929248a1cf439a873b06620db409e93190692070a1b6d5031d8e36e42d18bf7166a2fec28d8a1e82bf01d412380470696076449480bb0e7645340af813d01b61f340e1801123962d9469793931f8d0d268a6849b2dc62bc48f8415faa0650bc6dc85a317b607ac5b44047869a036c12380bb03b20a8c0af848f008e04f407781c32c160d2c3f4975d023e4c64008834906da0f44b1f839714d609dc43a8173248a132c6d2922f1c0e483c6c6826116e62f5428c8b3686db0d2c50043498fd208346988df90b7a172492f91bc83bf541c85e95a6808f)) (q (ReplayFast.packedGroup 6 0x192c29849a1866227d2160c2e5058125b61498f4092b75f7ca4940318062434c10a916d04263ddc223915d042245248b4814520d213ac53082532fbe55aa1a0c5f30da243ac31c430180ce0c02018c34100623dda1a0c34122da4e2c9f340318062402a2bfc06b004d00c61a0803122d90d062bf85e5068209ec88b826d00b6256c12c900b250225b442992832582225c48480432afe48fc8ae495ba2de256c10f914892db00dc4b64995a56a4a024b6c4210bca4a04429889707be11148ae4341932a094c4b6916d0bca08847bb942b2a22186c4d0906900760d04bef81ee868352ec8b1896d22da08847bb81e5285616f4a8885c71d7a45a4214801506820aac35586030bca20fc4e0c7f90c512696222881c932b079415189951eee50aca8885bd0b8e0d0475e49a1828a50ea4cac96d044245b24b6d00b285a3ddc018c03106b208748a44031932a45bc132803104f625b488b88530106205444b809f0da201c4a36915d0dff110c37f492d84d624b21acc0152a3e184c1ac496d84da09ec4b649958c26385c36385f30c7208748a4844300ca456a4bfc1e5022e0a9c1418d2892db4a0488b49678a763f5a4adc95b028a41a48b4884f2016455cbef817712ce598c8ae496789d64abc94c810c92b7402c1309156909f037487548118106213c40892c72b62028c1c18e5892ab2c841c8493780c65d12497c3df125e3c4248ac03d122300e47f548df88ea112a465c75b288923263ef929523d121a6171942690271ba417f916a90131e646ac924722411f2e2f483ac8f731ecca4d43b980460ee23dbc1d100f64592150c2a10c6a1b443cad45306ff005425242e3802a045a150c1090da20a841718015022e4eb472e837e85430b0c00a86d11cba09ac01182ab047609fc4b085950c5e1b4415047938046259c690477dabde332a396cfaf25151bfe2fb8a428d7716442c78ca48d5354d4a3d8e588d4b253c89b467583722022315c3bf1ebd17162e1834d0b89185687a82e721991546061855112b512667e084988b8b17e42f987448b8700542ea45ada1ba087c604456b802a0a9a2a8c7c328ea1212251d019094512760e6925a8937232c7af44998322036c55844978326154ca6643cd879a28da235c43f0949107621f8dec882f1b147464413893a126a208c0150559103e0579339119220621faca3106ca2c6c329951687d75a5403243cf8dd2176a1dcc9671a3d08ce3208232875b00e4ae0946887372654a11437f8cf218e430787df065a1e0c3a14379a73e0ca61298026864f49448c4919909a24672180c611087a204a127c7030dfd03e69b5936f01f20532126c1e70d22093c12680bd147901fe009801b00fd0b8e33b8064818f015c0634279886209e2158c6cd09490a86a2984a4853f1b3487286cd052b045c820427988463eca0ecc32304110586366806481d7195c12640db81b62e2c8cd40dba10e40740bc91d281b32be463640b786363d7a049c7231c4901f61948379155a0dfa026c71918920cb2019c0d916c5005606e81d9006606ec026807d054223ec1d683af002a0fac158401580fa0134019936904a607640dd82a1002a05d4064842127b606546698cd9163e34aa026c03300fa01340a28bf4809b00cc6728033002a01f408d83ab075a532404980eb00ea0324a929369032a0194129804c81275464019407d806606d4791801480670374049802700ea00cc03e960b03b224a406d8015053e3d7c0a791c904f22194abd92fb1b725d14a908151249a549414882c3017609ac05b945313d237d47a68349181e2a145ed40bba29a47242f996a923e6258451940b7893655c489a87bd1d06254479e409380ea00cc03e81d91252036c00a82c306621cec05b81c302962acc0b1816102ce0464a92975d13424df431c85f3064d01f6019801503b201d403e848b012617d415081b10256008c14f80b72066009c148862f0e621cdc9b8846b0d7609041354093806610f4221849500fa00540ec80750126009c198915b01b602dc0e1814b1566058c0b0816702323f3c4d083b9052a0c9c52995be816f005405ac13d1361024e019843d092a01f400a81d90522036c0498d55249a582c59d409380fa0a6c00a829f00460a4401981d900ea156455981b1025204ac097812d13624e048198119027a18bc31a8e83016a09a46178092816b24641358aa91a3e08f47a680b50226303c26040b5a0c2237a046cbed0ace51345e6403381ba0b8c18096f3002a0c0408d82e303b200cc05a80db011a09e40a892fb083a2a9405d408d85c600540ec813d147a070c0b3951d016e0d34703808d1f5e0a8a05ac033002a0c0417181d9016a0f3c00a81150232076403a813d073628f40e1816302ce02dcbae834d0e721ccc151925d1ee50ee615183598682082205bc07500ca09ac8fb8358816b00540d980b5016e40ca019c74505c600541808119022a0ee406d81d9027a0e6c0e183f5069a0b8c00a811b0232045409e839b03b2070c0b181671aaa01248e28a3d01920a8c20780331aa24c84703403392ba3ebc6e98032881f076400a8d550092059c08d807501925324afa93a70b6e00cc2e7937c87eb00540b3813d01b628f4198807500ca0a6c1ac85c70b9e4df420b83268773005418081d901b60ee41e7d24b267e009c1488e0b1e850ee600a8119022a) (q (ReplayFast.packedGroup 6 0x19dc33c86710f06287437647958fbe28748f445118586312c3ca8aff038e19dc63d865d2d8e144413482c3189619dc63d87db0f2a2bfc0e383bb110e246c51186790ce21974a1b86b3174e188446490188f2b19dc3ca491580ca1a02488c015056114463468c708837144428786190835196e9e98e0c87d70fac3ed87d719690fae63087d318c50d460cb901682174d3c81f865a801700d41ef889910560eb4005810a86830d048608aa906a23cfa1a0c9110682430c48a909d1fd609949168221043e085479f907d20aa0fac5c2951087d7245484e891107d60d0486185e91fd60f7c4479283150d244685d8915213a10c42178ac087d72454488909c86a3084c10e905506a241f21acc4752a650d0600a83eb1e7e26841f58f3f122a0d6483e806521ae0d0455d43eb86b20fac5258feb094a292c55490c1122a42741ac868128a624bc9a843eb86b20fac5548744922b24542219549122925fe06e8116922b2aeca6f8f3e9017179494289090c4e4b621acc3591016088479f480b95524304405805b042a4152405c915214a202c2228915214a2abc4054915955243042f280750d560854bc09055213a49a4bcc8a5720b6430c48a892f885e42ea405c6ab1552430484e8603084a1794a3689c111210d6636890c086a30d64405834f1b3a09ec141905b15c60d44018480b9b3a24bc861880b002a25fa497c35904f6416c7f58aa91e7e56c442986d1112e42ec37f909d0bd210c44974ae386360fec00d873d145d0d461a8908e95af016c9604ac19e7e2aa48604abb8442430255cc5c50cfd295e52b80670c3a083436680dd1cda0ab2557c0432581295e6ce8aa90d8e295c1058aad8b2e009a525caad1552430406e8a4b218643ac10f907c9497292c55490c1043e41f406e8421155243046ce8077028e48b410a90551a6212ac16d82a7055a0a0414183c109365f7a556c44521392aae51b82a2922b19047f5891504be4a1a4bfc6c70be6184c4bf8a4295532aa4223909c95531b44224892901ba01fc85d8aab14fe430c5548fea95570f5c8528a5308464dac85996d71b512aa685d80dd04ca10fcbc08eeb213a2aa4860954b21a252cc308846d08fa42a4ad988b11556211c0a38d091c212aae7038d9d293a4dfc93f90551556084483e4aab8e7a1cd493a4aa9885e51b410a888f20aa4a14baa8cd108da56cc8544a8784f609b4940905a9497098c8474a078bf655320b5c193140e50f40b5498d8c9a14eca28966f0042132c52385c10f1a1b24aa147f7809e1fdca96442da4123efc216921a8a2b580479484850f761452465d32b0949209635088ca8ecf1f9c3a14763a8fe5a5c2ca46ed802a0aaa2eecce11e010eae9e682ac872700e44124381802a127a1b9c0152f610db60e88367a7320d9a121c015069a090a1b3c1d100463c8ca739123268d0a2e1c9828b17ae2cf41b98bc885171db455d8381071a2ef2121c0c5055508fe108821f21f905960b28972847b0d342084165822a046411e834d027a28f405e82a3051608f409e83ab0232005401181d1022a0594121930d068a28f405e8e0b01860d340a2811b02ea094c1b394d306d644b43dd87bd0ec644dc30f823f1ac20db42ee82ab0d56112cb5688ff222225343768c7d18960e245ec46ed9d1e00dc2e8d2d9010a54da1b3c345069a051408d81d1002a491492786ed0e7e1f9c155428b847a04f451e8119022a02f41a683ab002a008c39a82ab131a1b3a075c089051603ac2cb4243847a0d1408d8366847b05941d58243047a490c3e2423d847a046c9258366847b07441d58165022a04641b08243011208f4525802686c3008c36b894684870d8412140c7802a02e404480c686cf05945fc836686c3046408a81650756074400a802308e2492c5498063017a030c6b4942d269e48ea121c2c30232046c08a816503a200540118a870ece030c38a869106c21744abd824305510d861d5924f05aa2fe474185c90b821bb404883608ecf008c0b28a8707563f643b3924f05aa2fe474185c90b821bb41b0c59506c12a1e3f38a8706d62a969278ad6950f26349a7476782ca008c1b5934f0ece127a1b0c193249e0b541b086ed29fa3cf2542c21f1ec929a63688bdd0cfa11ec306c27f0c19142e285832c94cf3e2c1738f6894c3279c5b9449b8e32126a527c26105be48b23d9c64d19dd131600a84cb098a4df403f950283b31eec3d9859b03b10c7e3d9831f17bd28de39482a68337145c254855b03364ee24fec7bf0555103620689fd18de28dc1a588dc946f3fc44fe8c6f081a0d2c01186790ce24792519c117145128c633b904090d321a40324a298e220ee469e47938f2600545394793819210344fe8c6f1fe2008c3c986790ce20a7c8f2479395e6032451489fd18de10343c988dc945327f4637840d0e223fc40118a3128121ee45148d3c94631f7c38886790ce20a7c6a34a298ab246f41988e7127e11e4e57981cb01921884198840d13fa31bc14f8a31187e57740148b0314521e4c2524a298d1e2b0c2438a28946327f46378b871fe128a64fe8c6f081a3fc438883af00460d2c74088dd0e8a1c8433c86711dbd10362068a2915ca0dc45664a2986ea0e1c5e04a1f8eb651e250dc015152127f64fe964b15e527f61c7921c93eb4d3c81f91fc93d731f462583892459278e1a7957093b7) (ReplayFast.packedGroup 6 0xd1420897350fce4e2c16395cb062604b423880150046437c3888713106e1f3c3a4814f0d8e284c0dd898720721d942c28d2f2422298424c42c58e4a0d1420887e727160b14701874280672bbc01942cf8e4a0d1400a8767055902ce9c583450e4a1fa418997390e86390416789e880672ac4059803288ff057c556431d8c9e005408b868281d700549a2404d809a0c7413f80ea863b050c0af804d01e60bec18f88af0c1a1cf443d847f063a04f4887404d82be1cf417d8597199e1d7c026431d863a0c6caf39650809b057c17d80f3063e08ac6678c2d009922be0af86c1259103ae0af82fb03ce0a8c0758343077e00547e18ffd054d21ee0af823704fe333a427c1c5038e286a29ac15f03a214d237fd06518bd1ad600982cd0d6919be23a8b488c87104c37884848877010c21d461daae23db2305c4e909d60d0215ec1d10579002e0bc800a8a4b099c99144db85e600ec43d448382be1492234c15f0f1e17d44c7444185be3a9a15cc15f25e5097667e9266845f267c114c2290856108c7c64229a35a10c47c742098da21bfa05bc05320fe02dc084908a816f1884504805329be41fa029c84f211a014c1328fde80a7057c104908b04ba420421280b71e62014c01f884f211a17a411785c707be48b444788991126087c9428817258e41ac15c827b14160944a888fdf06365efc321822908d2420a114c63f15524a4460080850d5e1164114946885730824845825d2102109410f906b109e42342f4803f07be223c9419059016e3cc4029805b109e42347ef826b250209b426d422f8412422c12e90810c06109405b8f3100a650ac136827b20b2213c8468641007e082484580b71e62014c02d85e9078e0f7c916888f043e4a0c6bf906b045e56bc15c905e84bb02dc7988053109e423430e94bb087e0d64baa979904da420c236905904ba22ba104c0b71e62014c427805b26ee1b44135863280a7412c02982152115014e82584412102082405b8f310906223c44d860b00a6100c27b801508921b4403f8929210e4dac4859084890700fc427908d090317a41ef4441841200fc427908d0bd21204845844107bd120610a904a88832264423888f250a082482580b71e62213c84690d10882552c097846d1fbe0994ad992db0422420c16d906b0902120c0a3866f0e76256a337c15f06c6165a104cb3b211619bc840820902be02dc7988fdf2a9611b430883d7109e4234a598eeb21061574ad98ef1250a223c9a4466f8846421a104c84f016e3cc459d908b002a552c80c892c816f19bc0af806b07ae0054427908d0412421c21886d116862cf415382ad20b20efc1e08259206e184c02f82830e763bc44ad94930e320b6c05b4b43841215fa59ec6d1041201ac00a82a704f640da59bc2592afd14b6296883c87f713bc1a0420980d6421c218821d206e41ac39d861304a60f5c778895b29260c6c1fd82db0412006c141873d17bd256e1eb8ef112b52be6b3784770af2104a503c15f0d8a02ea47dc5c51639213e47d908b140e2cdc798884f166e3cc47ef8af911f6422cb318b3d05862d9410a82a304ae412c13d9058967b41fc8458b3b885e421a59bc8fb0cdd2cbe21c83e695f323ec50488fb21165a543668065140f087c83548fb8be61b1c50388fb00ca41ac57c84b10422412a57cca0711f61b1c032906b043a3cc247dc6c70c6623ec013463381ba18ca4edc2832851263e717966913b523ee57c85f30d8e290c81b47fb802a4d421d7c8c3131d0ea66c88b72837707446de4195802a0db4252415f8376057c3cd81948377065402183a9075d06b61e580850ff5057e0ca8443088a06ec0d6815f029517760ba8a16832b06541d4936902c238d20cad369075206541d7cedb1a1e084c47d4195965e094c1d4819511f634ac01c8b37075e0374ac38e5d0d56085478085dd20ce213259bc1451c692cbe1d49518946b1dd4a0943af9c6a0ea61d783a911930054a8f459b8f0a1e2c2cd41358c2604d21fbc3f726f2030229cc7af0e8d13ce29c904882931f6c0a444db9192081a1c9c08307250d46133863f010a4c8ca3d94b082f70d440bd817920410d4651a91da832f0d440cb84f309b6487a590cdad1b6e3a1c2789226963f037421096f509752c76326904495f300548754af781ba4aac5ab443b80ba10ec960425d8cba2db412e82671fb52bd61908e0a856f0adc6864af18bb61d2c524879695c70c6c6f94645a19e49dc00880130c891f0607992671b063f6406187c095c3094c3798d4e95835ed466e9211204a14f439c8df89577134cb574aaf8b521e2c2c546f18d8612920dac1b50de108ae1158d6a8c1b194c3064aa98bd24b62396c0c50e591f0608d916a86c71f041b1450983521422553c0152e4d0c7e3e1831e934b03744d24359887e0d6202fc05f1ffd19d63e18674817f02fcb96428780be0a1a538c1cf002a29c2543c2db2445295e2fa93708fc317a494346f1834e49d233ed69d1b550d8e37883628b9b173490246738fc219ca284c1b90a11135e4f384d68abb17d433e45338ea215742994a4b98163b82518c02303a22a9a511c04524c9287613489c18b8a5ae24d0d06127dd24be5708b61202a05dc83b48c986860a8a288c2e3146214441618a230cee19e433887df119247a41508639125210341839581252523263ef82c31446)))) (q (q (ReplayFast.packedGroup 6 0x1c9e0e880612eba09ac216813f028a4f54167827f0af60ebca298023057217fc602463da5161872216c06103a210b40dc8057029a0464960424b8046118c1258934885b0744030975d085a106c4f24501a12210a484c442d8046003c00c812b170e301a20dc023023204ec29a43afa9420186030975c856b08a490742798d22070a030c57b0e4e05940304229845210bc13c4229845210ac2148fa6845327648f3406188360ad403083b128a62efc08d96f3075e2a5411443af885a2efc08c811b0af6514c0e88015004602e40a88947025616a45b19027093e3a0c3a283af0c7a1212216cbbf2de6061408d841b056a01841d8945303a23c1c5778229949608a220dcbbf28a6059403083b108360d2c5888c7501660ad40e8857b12ba045408c8185027a2a5455980bd149a3d046ad441b98ea514c0b287e908360ad40e8857b12ba01841d88175002a008c0a780b902a2046c08c96f30256409c588869116c6127c04083af085a13444d1442da39e46bc216901a8837320c03080151532072ca298c8902ca02cc6198c1b10d6424c5ed42b5977e0ad403083b103a2046c08a8119030a5bcc20d8501027a2acc05e945303a205940598b11149a3d04876450180c20ec4a2981d102ea005401180b9128e02040b290271622127c8d8901d075e475c216ca590f95106e0c2811b28a60744011841a856b514c0e88023177e046c0c282b508372bbc4c885bd0b8e3c1c60242b5977e5bcc11780610762046ca298af080c315eca2981d100c21fc415a97c92f8e4d1c4ae812d083614041f3954907ca16f4577842c8a03514c2bd80610fe20ad4be4814f06625f1c096841b025607444ae85a9069605945b1920f0e76168c43b8bce883731346278c5518a2304c2808165184d0ad60e894530af61fc408d81192de6106c15a8ad1189608bc578c16514952b460a8812b0046251c05c85a90cde2d8ca088026883715ec568841b15292b4608a8119002a008c0e8813d1566030cb7980610fe2127c368920f189501863f88060952b0744011813d022a04640c28b870186106604e841892bb56fca17895c8e4f074420d872680c315ec03089ab025e144cad391b32f9121de6358c6518ce30ac43b8c1680c315eca2981d1152a1fa40b28b6300ba04ac0308ab2952b381c2bd841b152a078c00a807f0b52267a20dc12f00460744be38ab3022a04640c2806101862da420d85c926f92a561a58a948e4f04bc28785130e4e131254ac2b513573164625851918b518f6b37809108c218f4495871f0e8518f63b5826b08fd0ebe9149007075e1d1454a8484856b15ec01181d1025e4bec531811b022a04644c389ab0186106c9be85c90e4e5842159c12f13be4bea0fac487087a10fc8d341ed92a20cb2054c88712362214436884b00e2189c3ed86b3280e1adc11285eb034202a43d4863d03da0c5c15982b503e91d9e494871f0ecd23763888e8111ba24649cb89fb8e425a9a0efc12f03ba11d423c81df03850dd656883751785187e196875d1691151e0318a6482671c8c3539343080e4a2c09985472b4d1366a3f861f15e1065e26c8197215a0d02302c60505ce27ea26cc197202e0d0426c90aa873f0e7c333459f8d9a127c1348bc10b3d2a167b28a8521dd2f0614e88ca95831f4c863415f82be2b0257ac15f15e914e60af853895e3057c5784bbd82be32fa534c15f14d126360af898c8a17057c285436182be0d823b1c15f0ec52ea60af8be887eb057c1fa4a5d82be29724aac15f12a927d60af89f4926f057c49b439182be0e4224dc15f0935093e0af824e8177057c05d435f82be0d7a5cec15f21ed2ace0af8ab2837b057c0de4b9982be3f0a5c5c15f22152a6e0af8a9a837f057c0df44cf82be133a5c3c15f1ab12a1e0af8a86970b057c661437d82be0df23e4c15f0f912e0e0af91a29703057c74e4b6f82be3b625b6c15f276119ce0af867296d3057c9c3450982be14225b1c15f17c51ae60af86b894af057c52b4b6182be38725afc15f26b126460af899083c3057c0f0455d82be15725aec15f17b903de0af80f696b3057c8fb4b5582be36e25a9c15f1af52d3e0af91f8969b057c8bf4b4982be4a32232c15f08c92d0e0af91fc967b057c5aa495982be256259dc15f20012bbe0af8e18955b057c6d24a6582be37e2530c15f1ae929360af8e0a9493057c6894a4782be2992517c15f1a05018e0af80629427057c69f46e382be1b8a0dbc15f036d02760af809c930b057c4c24a0b82be282a35fc15f0d7d28260af8a4c9353057c524454782be151a4cfc15f148d263e0af8a2e930f057c4d4495d82be25724a4c15f129125060af89409257057c495486782be219a428c15f10a1256e0af8e228f9b057c3e6492d82be49fa3e2c15f0f891ebe0af87ae8d9f057c367471982be1c62381c15f0e051b5e0af86d680b3057c02c45bb82be16ea2cbc15f0b2d16560af85948a63057c29840ef82be03ba196c15f0659070e0af81c292170a0cb2e48af82be36fa0dac15f1c0e1c8c0da8d1290f70bfc933449982be079c99d43fb89e20fea167c15f14ba0942162c0fb275506ee0dd83450e4a126458b41bb83764e2c16786e9058916161618410859f0b0c1674499858603aa162c2c50e2d0b1e0209266858b17d416183450e4a00543a482ac83770b0c0af82c50e4a) (q (ReplayFast.packedGroup 6 0x27dc218825b16d5141e47d830107263524a138e6f021a36041788eb90072171475a84e905ee108c75f977f0d8a554c7578a2121621e1c3c6859713ee4dba178c4ef131a13bc01c85c51d6a0bdc75f86c526c90436a1388fb07260c041788507006a043473784f51d6a0bde2c8858d123904361809427072623ec17885e10a0e2a1c54a82f10bc2141c543810d10862a42086c50705e2178454388271c8605dc17b810c95230b8472147018d9a4aca291c58f0b1a5db2283c2f11a8213d401e85e10a0e22541f0842f1aa5141e366890309ea1a043b68d3b05ee1c02178c5910b1a2a641788d491aba17cc36292b31a5a5e2c6a988ad11aa148a20bcd2d0eda3b52178ca9915223afc36285f3082e42c432585971d6a389c17885071c912a6627a8a9589da39ea548ca910bda2792548c0851d0a1b142f985930b1e554c20b90b10eda18ec325845b0b2e22b4710890305e21c02543c4f513c923ee1c988fa93cb115495b94f4931b16442c685ed00720f8c4478895250a235422a8eb51d2a108c28f47f58fea557248ec42f0eef32f41e94393802a045c129830104d2509c1c98d2d1a8234ec36682f5150e127c6a9883d09d24a14a49978b0846352423a8d4487270c0400a8117284e094c1c98e430d9a01947288e1b09d248f21c9c301002a0e4c08b942705c220f445e928504d21ddc73d898d2efa24724c6d28509ba24766f38ecb2f16263475a4777806e09a448e84d309d21dda48ec2e1108a235c2c8858d0a451dde4f2898d1ce9141e2c8858d02ee148ca07810c8727045c1808393284e09a42838d410ae700dc4f2450784a609a436680650a0e13bc2b982f52ad5141e48e8d568727045c1298301284e1b3424f806508ea0e4c2838e7f1d3e1ddca4984231dc51dde2748ee287270e4c27284ef1cf50e4e366806504d2094c1c9857302fa35046a282f52926108c6a945739c8648f470d43938ae6390c69d8dd50bda0e4a2b9c58f0b1a1ddc2b988e9108e2a1e17a82e11c22350252cc84711d1247601b89e514b23ae46f4891d1cad27966ed8e6f1c8624764f2891c94b30aec277888f2ad64a1417a84551c91287610f821d1a2127663f489f69347163c2c6945328423302180c3011acd25763668a1c8603257468e83011e1a268c2f98a949347268c762895d1a3a0c0478689d90d9a296458e49d993b20c04a138f0c934727641808f0d1346509c74849a392ba34744ec83011e1a115445492850d9a2274447893528c63aac6fb8f0892bb0c047868a8714fe3c245488ec52d2a3a446b3895d13452a4654389d919a252cc6e782151e112a1e1808f0d13b22a1c78480dd01771b143db80bb2eb92a1e75583011e1a5a5474884252aba226c44783dd150e3b144d18d66950f0c0478696951d223bcc1808f0d09c6134454849d986023c344ec8ec5150e347406e811711f52a1e5438a9584423c22548cedd131a3bf2543c9d91d8a0c04786844908861b149738d1d14b3019410e8e3c93b327646b349e5a5525e2a4ecc42113463a4421c84431d563c24aae889f115611524d1c5f12f1925e62c7858d195925ce2c9858d192d2526ad99271155112be01c848086c71124960430186c612bc74883011d56109c6d989348603359c2578e9106c617ac4a4978d042608847628dcf06023c224a4c363095e3a442188ef2926b164c2c8804f084e0ffa257c4af02123c22257c22106c7347406e8d1d1ace09944a48e911cca12bc22a8ec5126a3c244b98362926b52cc22485911d56294c49a8c7492e7211444b946d12bb10bc7794949888e3c242229039042a373a49ac4231de512be458884706c712bc9578e3d028a0d02195c7bb06c60caa43bd34d298a07743f48a472eb920763d587a110ee207463048778b26315c2c6848d18bd207640e859318ae16342478c5e903b164c62b858d18be121c62581990346521c54841d583aa005422480612aed1ede22484a483ab1edc19881d503a225e415189f104d604ec52e8331150a008cb7087490f962bf49ad8423085e084488047cb80f601dc4328c0683ab005415382ab06620754011826b13e204ec52e886500ee2f023dbc445002a5e041f6881d03a201842df805700b2492432147279d06192400b966889fb02dc74c84fc8a2b059c0e8812f125a1f2423e851486ef2f4c5e78bc306ee2ffa0c4d1390311118e007801919ed0d9e4e6961d1c9502ce0e5970080c301840e8836703a202cc00a80610926514c7e8826b022a0464bae818504f22e7a216d32b055509e601180bd047209e2059c01500c2124cb7e80b3023204542168b87017a00540308493054d10b605982a9827a04ec013424b8166046408a811b002a0184249945300464f6c3f481fb1e0e53e40b284872e7a118ca8e82c31c0e0aa4095813b126a092c87c827f0ab90aa65c380bd05510ebe3db97c682c30d2c4f840b386da0186216834b02c2018421681452eba15ec1d79453002a02cc3f686c300fe267c4a4941b057307ec15c40b3885a02cc11e416180c210b40a28972816710b41d7816100c207442168145002a5d7403f857b075e514c13587270b9e08ec26286530cae165c00a87e901660d341a597b116b2168c2468a8717b62a0c5d58bf317722e945e7472783a20184bae826b085a05149ea813f0af6514c167829304fe1c9c2cb89290ed5) (ReplayFast.packedGroup 6 0x16442c6842b009e2b141ff43db81260c0427696f31b310c7604982f11d160c7421d8d1687a7024c17895271d150c7604982f11d16043404983e70bee088478142f1821a024c18085ed00723bbc274831d13ca3c0c76182f1035f06bc75442f1860213a42c8858d08461dda0d7c593296611d468b843118fd0436049810d035e3a2c01c82f11d523bbc2108093060213a418e83d31e06223c224889b07b506be0498682821b108418085930b2216340868439088611142fd8573082e06bc28f88cf11a6226c94288e52aba56ccbbd856e835f164c2c88ea51a22013c1ff88a1113e239c45595b32ef606ba20bc5930b221af445086d9082e3a9236cc5910b1a557428f97731d2d1af62c8858d2ee115ce26985731a02088476945fb8bf63ba22b9c59309ca15cc0d785272b6622ac46945738b2633e46888d0b2aba191444f8d9719fd149e2c8858d0a4d15be74a86451d3d06be0d782211ded06be32282211d7d043618084210b2616442b78449087a043473d8cf31cd2013c1ff88a31142227c42a88d5115656cc73781af09a61394bd58e751cfe597c4b38dfd1bb6536472141af8b221634290410d8ade10f418085e70842163c2c68039021a1204bc6889511ce06bc74d8e9509d20bdcbbd84871d3e14ec65641af884200e42408893258e223c44d83010bce5e34086856f089206bc12985930b220ffc1fe8935000e16d467f8d07075a4b2c3ff84e902ea1db468582f7090e393a2b7c3010bce06bc12984210b26163c2c8858d0ae63a1401c810d05e21204bc68ea5111e224c75f889b258e0ff42da87ff1dee5e8429d856f05ed15ce21083010ae600e41788481063a5e0c4474573884216442c6822119e610fc73486d91cf506be2b98093035e3a2c341c443088a3c0c1108d16835f15cc21083010b2616440d786830d7a110c2228ea51dd2344402783ff1142227c46a88ab2b663afc380839309a613949f08ed3219e3bda380cee90b221634bd785208d7b1a0c21085930b2239a4742844919e6013c1ff88a3108e00bc3fe8e428d0710e421e8e84835f15cc21083010b2616442c68683035e10e41c984ed09a613946bc8e751cfe1bf473795b30d7a22b237ec4752f5649ecacc41af8ae61a0c31086fd1cd20e4c180858d09da134c6be8e9701ea4f842e0936b04ca06bc5bc46fd8d0610842c8858d0db3557445086bd91aa149a341ce7b088a17ee1108d068bc31fd42404573821a108418085ed2f1a164c2c7858d072613a42838eb50a7632542b7c48719590f6e49a8d168727163417b8487193d0bde2c98c9085e3043421083010bda5e3401c80930b26163c21e839307a60bdc44a8f031d7e239cbbd847505e23bda1c9c3010b26163c27485071d6a14ec23a8c9485ef0c042f6978d0072024c2c9858f07a60bdc44a8eef1d6a239cbbd84751dc60bc629d8c94821b108418080392efe024c76b8481111e226c0868e97087a3b4c18e8eca821b1084aae89351da61124680409386020e4c08682f101260f6c36684210b2216342e289c11aa619fc69684e90c9a147c6a488cf250a5e2a22dc4e91aa50f6e1c9810d07b6116c3268ab888b7164c2c684890926325a1edc30105e2024c2f6810d08425e3401c8e4907b60f4c44c884705c10f6e18082f1012613a475a431d89d20bda178c5fb021a10841c983010872110c18e8b1d05e10c7622184390bf610842c9858f0b2216341ed8e9b1a8a3a94042856f0a3e233c4689285124a5e2c22d8ddf0b720c743b686fc8adf13b4af48d7c87b717eca9385930b220f6caae841787fe013c68843db9142227c44d88d511562414bc5856f07b6105c6f743db8c060f6a2b7cde7082f1b344e043db8bc217ec2c8858d0a3e18a427686ab2bd24acc6b742f18b22163475f8e951d6a557445088d50a3e13b4af48d808127043421083930b2616442e28093089210f46798e69009e0ffc44f88ab0d8a4acc9738ddb2f1639ba049c10d012612541784093821a024c178d0eb0e89024e086839300ea122c34080931975096e5218db0821b096ca1383930602171408682f10bda141c4f28d531aae0f6c6ae86c52b2e163c2c6888f112a4a14473978b082e15ba1edc5910b1a10bc28f8bad07b5141e274979685e3163c2c68d411cf639fc2728455115a239c2b8817d1c8504361c98301284e096c2e2810d11f61b6417886bd1426141c3808d411af239ec2b9868309a639d44a0936f0a125c822b9ce7b08523a1436289c10ae51a0e2c8858d0d06376cbc5977111591a0e00a864f26a2268c34147018a0e17142f688271aa613a4211891d2f161c04696491d8b2616444549285113a223c460ccdf07fd209e2f689e52f1a109450397a08a0f39a474d8d450bda13a44f242f187261b642e286bd04b60434a138301104e133c1788e7b1cea134cbbe88c111565e2c3808dda85e30e4c36c85c50d7a0c04a13810d04b6209c2678a130c320bc46a98d4d167e5df428388c10eda22ac6e8978b1ae634b2413cd7905e2348a36cc6c90f1a1a0235ec6bd2161141e18084e90db25df493e88bd112a248ca2b86fd19aa29fc6ae42f18bda17144f284dd09d23b2c6c586cd0d0242c43c684ce84b7509c47d8393060216446a48e6f00720bc475c85071d2a171475a84e905ee3afc362955314fe42c44e087870f1a33fc2cb8e491bc6))) (q (ReplayFast.packedGroup 6 0x149eb2c85218e460cb218ec42100c21292086c78f1fa100d618e8e7b000a0c740868d790a42149c2968573091612242d78175006a163c2c68cad196215f46598fd1193e3a2c26a86631cea114c29d8e6e8b5f0c742908005021a0644293457392e614b6002810d063a148429385930b1e121cbe98c948a4f35e42c9852d090e149c581452d8b1a149c58545218a42043418e80051af22bfc293c1771c851486086858f0b1a018464781671e45116e23e8a48863b043418e445388aa4a5caab431d88a6110c04985fd2a4e116c049926b0026003c22184390bfa549c0028521063a0884752431d800a0c7445188470a4e3ba42568e508a4f024cbba84170426139c50e82211b923bdc71b815f1da514862218439012617f4a938d1119f25574451884719da12b613082f31d81116e66d82211b29114ebda809287b7334410a8db0857f11544588817057e390a1b1c2611c85096e2c7858d02fa1de42ba410d86c6024c2fa810d07b633cc22481451c420844368825a87b70434049821d0e7638821b1c10d06c63a1410f81451c410d8e0868e85044233ca086d3db01250016049810d1a4600149ed8d40800b354c2c985910b1a00146ab84e306c6351421182f114da16bcbe288ce86c7354c0028d5709c616442c6836308b629b21b1cd5309c610bc2188d5d19aa00fc1ed4005802a354c0868d2306c635140028421086226dc66a400586c635140118d530b1e16442568d5d0bc6148446788d5250a22f444a84531a9a13441f080050969114e0868d230126522c373951d0a0a566429e8d4908a65e2c6b18d2d0bf21e3c5c586c92a0914862938d52895b0d8c6a28611087a55bc04943639aa6043469185930b22108c2568cd500821484467889b2aba0ffc6ae804906c514866a984230a4d12b6049821d044234d439d8d5c81db1b8407684ac8a0f1b34aa14359885e178c1f0410d821a355c2c8858d1aa6139c1ac8d41007a141c6ae85e3085e32f41f04507821a355c6a984e70a0e112421e8cd5082e3512283cd5306b2350401e810d1aae139c28383db0a423512283cd5306b235040868d5709ce040c2c8858d19aa10c46438bd119050f6ea598d49024a29fc6b14359821a355c27380932a5217f466a8417165e3512086c093021a3504a94810907b5043608684eb1aa50436049810d1a8200f42838cd506b235142968d630f1e15cc6ae85e7884a15ba2b9c5f90d8a59a4012456f8fea352a296c5e90a5a108422483e10fea3572296cd530a43108c63943599a823bac21f85930b1a14846b181251a920d6423a8619196e14964eb85a9065914866a98d410126164c2c8858d0f1e00946ae842f18fe320c6438e89091a019452a40258d8a009428fc64b0a61141e0868d410b2216346a984310a42116e46a889507b9043604997b52a5210e466a8d45082e354a049c10d01260424a6f83db9aba088466a431d8b261644bb34301884210c42118d1119f211d43088ff5036d0bc62c985910b1a108c29088cf11aa226c44a88c0812704340498d40824b33142294093860204340498d631a761dd42c7858d024a32746518273193d0496086845b0601043618082f10bce0c7409280392ef2279408682e11d5d0f4e2c9858f18ee325421184751d2d0b862c681df193d043618e812506020bc42f389e5021a0f6c17083d31b0231cc75a85e713ca10c42118cff1d2a010427ac0dd2de90b8601c85e707c62254473977b1132211c1708e5687b70c04178831d07b604921e9c58f07a50f6e01c85e707c614b444c43d38a763272092c3db09ea0f4c18e82f1021a0c0428396f3024a363cbbd88e9108e0b8405b412586020bc418e83d309ea04341ed85072de6149428f8125107a226c771826f1d3e164c2c8856f1dee111c685804f08560ffa28fc31d05e2147c180452d908e0492292ceb91b02147ebbd8a590249141e2c8858d2de619146c095492942049475f8cff108a235c29684350a3d0f6e27a83d3063a0bc4086830107b63abcbbe88c7108e5bcc0928d8087b713d418e82f1021a0c0413785070b225524a5083e51da60f6c680450791462284423927d2efa0494b798d8489eb141c18e84f48a0f0c741e98e6f03bf164c2c88c9b03be324227ac58d193d0f4e18e830105e2164cad988ad11ce5dec08683d31cfe163c2c68c9d193e15e465187751c850f4e2c995b3115a4a1448488d51162211c40b863f0bce1eac0cc81a30f4216442c696f304ca049460086651b16521c28f431d821a0c0418e83d30a0e5e4cb798e7e87a70bc4086830107a613d42b996f301ea149473795990dfa48ac37594c48a4b164c31f95b3250a24242928e428ae713d429684ed1af20424a5097af04425e52296c5931cf65bcc3228d8b1d6a14b409244f589d213d46c580f50ae600e41eb85e70b2617b42d485f724e63ad429d966f133d17de3ba8e508bdb179c2c9858f0b1a32b4bd58eb52b6622c440b92732aae1db495d457384ce39421e9c3d30ae600e427497791d950f4eb7983e507a613b476545739cf6134c73a443b8b22163465344058b26164420243dbaa5a3a5a1e9c3e51b090c76180810d09ca13bcbc896f31cf50bc60498eef01260bc4745810d07b60c74754843b1a2e15bc78185f707a515be2c8858d08522b14aae443b812604341788e8b07b60c7475484178b26) (q (ReplayFast.packedGroup 6 0x13ac74d4195836e000c2c68c9f18f20974076803508463ba4368819484bb03b40018d9909d63bba0dbc58f0b1a32b44b98489084215640ba8003000a024c37b87ab0f4e16442c6857d04ba329c6588cb3080e06dc76190c90bc65e320dbc005000600e42c985910bd21204331978d111e0eb40db8e9484bb15f44b98489084215640ba80ed000a000c01c85930b22163423a853b04ba17a42409315111e094c44d83ad000e0ffc6be976f1d2d0976076800307ae024c37b87ab0f4e1e842c68d991d525eec2b78cc70d6233220f4c4eb1d69067e24584891fa103b604983690dce4dbc0f4825d01da164c2c68c970706067c9ff81b1063a1b9c9b787c308f6144a18ec1b30b26163464b84850a0a1f7c2a5419f84ba16340f480ed0706503461e8c9f0206024c37b87a7033e06643d08cb3063a024c1b486e704ba16345228593192e03d49b781e902ce0f4a1c1c09306d21b9c9b780f504ba164c2c68c97148a07a429f83830b160f4e524811901850e0e1b481e90a7a09742c68593192e024c373936f0f16149a1b4c1e904ba03b408180930b1a10ec64f836907061e142ab81b11bc90e0e08180ed04ba07a42c68c9f06d2164c64b843b1e7a162c3b2851486d350f42c68c3d01261bdc3d3819f03321e847b0943519660c7618e8b0a84bb164c2c7825d192a097403081dd0206024c37b87a70b26067c0cc87a114d62c0c6488c99218e20cc1c18be5186e0bfcbdf425d83d2121c076806103ba29ac12e83638e4621da12ec10301261bdc3d3819f03321e842c8948b19365f04655943d187620ca0f4c0932a3a381c35d40ed83d203b4bae425b80c24c620f4c58d03d2164c64b41e988ea11e400183d70126077ca8e854908ba1634522843b012653143e287c70bea237c15a8c7883bf11d4ad3843a827317e43c486c90cf503b609c80932b3607a423b847506c6121c24680ed04ba1e3c32697c281db024c2d4892b000a077c7658e9b1c1203b401a88c71dd2211c699825a83bf000c04981df09a20f4c74b8541006a14c4769425d812607a423b83630b5224ac24384752b3604e400180051d523b5c12e8eef04b6134421182db136639821b1c5910b1a329c0f484750126566cad341e9820604e4049959b06c6569c0f4436383d2275c7fa89730b5616a41b18abf2cde142a1b1c0931fea19ac4eb836f0dee1e9c2c9819f03321e842bd857919222c0c61b8c99063b0e0c419425d800a000c01c8ed71c263bbc78180ed09a24f941ac41e98b2616446494139812616442c681e9249e1ba417f8e03063a04e4acd87c1002209741b18475090e53a465343639fea119c335946684bb024cacd85930b22097494f8c8084bb024cacd858f0b22163423c847529d2322c64685430b562a4a09cc093249e380c18e858f0b22097409c855308520d8c64541398272024a12ec093249e380c12e80110dd20da49b7872f08560f6c4b9842b8126493c3748e0306d25b649b743698b1e16442c68553085211d4243842a84bb0bfc374825c863b1084049800307ae0c741b4442ba9d23332214c5930b1e164494f8cb886d3024c701924f06d204e609c80110116204c43d41398dd2493c9b7872f027210a423a85128853104c1edc4670fd22d4a1b4c5930b1e154c35d8c9506c711d4a74431d88420bfc374924f03d2566c3e0804104b60ad494f866e84b727a457c81bc83fb1cdc4f486e50f5e005a0dbc0072eed00d60028003007210942f04003800600d4049802588425ed2001c0350842001404980251cfe06dc74285f50da2290c6d880031cde115445888a9102e22742028e690c2229a401b81fc800739fc36880930f5606640d187a10046390c0be81531d16096c133877911d2239c40b890d0006521c33341538bea1934aa1873702a61e0c3d742bf8c26086636296a683fb376c6b68e42836f009473f8035000a39ec21a842919e639a40db803703fa3a2c1b18219057e39ba10cc64d08ea45844628bbc83fb10841ed852c836f00d473d84291cd210d46798621004a108400285931c420c744719285036e3a2cad98e6f19a208646d841b79dd6017473f8421012617e40db87890f0619cc011836907220cb44aa84750a0a18ec73781fd1ce906de210842b0d9206da18ec0351cf610d467984291cd218842108573063a1b242154573804a39fc0028e8b04b6390a18ec0351cf610d467984291cd21884012831d000910ae9ad8746863b39fc2c7858d036e1db4721817d0ae906de2108ceb0855009601a8421012606dc74585f90f1e0c74b348ceb122a39ec0128e85086a10a46798e690857368c52a9414804b1e3c012431d836e1b3474541b7806a108400281b700ea0c742158cf3255615cc23b96328ae701d421092ab19ce2bdc73480930a623a142148e7a885710ac3688e84863b1aac2c98e6f2b6618fc94289090da23a142ef8e4304ce19920dbc035000a0c740db8cf308424ab20dbc42108563a140db852d8bda39ba215c4351cf506de7fa89d7082639ec2d585a908561ebc0db8e68863b005401a8421094a0c7401a80050a5a16bc2b98e428bdb164cad99285121222c440b87ab0332068c3d085eb04ca3004a4392d88b5f39ec049847508ee1504734853108523a122b9c5931cde56cc458884704ce00dc2f581ef08a60e54939452d8b52024c2c487850d76) (ReplayFast.packedGroup 6 0x1752180c2691d110bde00a96ed055904c626395bd16de006c09896b1065d0bc608b826a85c3166c78342cf807217a44228841102a225c9638a17126615b472c42cd91da23cc439881f2a020d7215fc015004604bc97d934d029a017495580d685432d542d1429f8f6a1f0c4d48e8c84bb1ee4712410b8696042c385424f8e4a1b443a4424d8d860cb2125c42f086a25a2124c249086210bc7e94249a40610d47d442058f761c8c1c841e99e4e098c78c4137826e3d0a0efc057090906de0ee8a92835f266cae341a580420b3412841a38bea1ebc31c419f84fa0922034c70f00d21e0c011819f0cda258435f419f802a01a43c1819f0a62008c5308b832735067e03480230e121c3c38887c3003a230c00a82a7052a044205ac023106d0076136801d10ad01a60b28069016a27c20c3c26b075502d603480230e121c3c3ef80b5030e005408c819f0f0a0cb442b910c833f0744b9b80230fbe1e5c3b18a31031e1d6c2db932d0545061e05a806900461c3c3dd87c312c251fc0c38185022a04641b091f505522e1a05ac06900461c3c13581d1022a046405a896128fe09040c28360816b01a415087090e1e1c4408840698346074400a8733016a01a4bd885bb059e09aa034c0b50346005439987df00461c24387945310ae0a4c19685950f0a06449218145033e081403484150941068e1a981d10e66008c384870f0fbe161415188370b760cb42ca878503225384996819f827a2512001c00326f50656001948882f3000c94441538006069209cc00310090496001890081db000c47e409383a229741264059823214d201ac03503762d02029c063041900d6596833703762ca2004ce871b5a2c841fd90b4800b17d449585da8007001400180ed02a6016401a80091b16137cbb585e7117e49f4774889d112a24d420293491a0e37047778449057d002601a815300b2001400180390b26163c2c884d10846014c25a84b3001216cc49083fe80a7000c0a98059084600d426880050072164c2c888bf24fa227444a92c507f900d60a980590126014c01a81950b5604e407680031b0a3b2c27584170bce108c6808ed3089204920a9c053006a06542d585a901da000c1eb84751fea275c04e898503ea2ab202cc0591d3504e629d8abf049d016600180ed1afa13ac02c819502a604962c78c85006a014c2c8853b2b5101660298035032a16ac0768003084210bc1808af71afa13ac170403581da00d46c5805900a6000c04981791b2a04946cc85e902720bc46be413980a611d409c4179800603b401a8d8b02f201640ccc42f18e500d60ca8139091a123c01a413980b20bda01ac179032a014c24f84752a0e05e409c81951c8e207407685910d7632a4be98035160d05e602c839282a7164c2438c908273016402980030b26054c0cc81391dc63bdc21785e71d3e11d463f4139832a024c029864d027253cc02c800502f22c120ccc059000a000c01c858f0b1a3bec7778f03036e593c1ac415380b2014c00180930b1e16340928efb1dde06dc2b888e7112a223421181ae824b1b1c011815280b3000c09284f100b23b8a092c05901da362a02cc0ed0332000a029c0ed0006014c02c8125033313ac2718d8e824b00140928455250a223cacb8002824b014c0768003000a163c2c68eb91b0207a40bc857111ce2254acb40599d6a014c0028455115a239c0768003000a3b8c6c584f10a45014e0768003000a014c0928d8b1d6a1154456927d00b23b2c26f976a80b3001422a9285111e06542bc853d00b23ba4368819880b314f429f819501da362cbe985a90b56000c04985e328c638ec6838421084a016474d83911dd60a7a0ccc00500061154942888f0072024c2fa85312cd23bbc2f68480824b065402985790ab203b400180050126066422a9285111e542409284eb09a2067c6c285f50da214f42989669000a03b46cc85ed03bd04960028003032a00e404986f70f561e9c2c981251922328c864848d194106660ca80530af203b4be985590006001404986f70f4e164c0cc81a30f4236040f48b051922328c0bb8487091e1dfc6398a9d127210c4b86405380a6163c64e4053832a001400180390126163c02981e908a6094c1258b0883d303b400181e91b01014e0ba858901da000c12e8053000a024c3b6878f063a3664133836884bb000c12e800486d303b400280030072164c6c097331b310c760ca80ed000600142c9858f013232542438c7707b20c740bb8d8124e6366218ec5931cc249cc72441958b1e16340ca8cac84bb05dc2758e5083bf03b400180051b0236642f4978c832b06542c68591194e164c64b81d3880e294a0cac093032a074c2c8858d194e09742c98c9708f60a7c0ef858b155e113c3ae872307dd0a7e29e8505155e0cb212ec1d3032a024c12e853d155e0a7c00a86f0853f16342c88521194d09760ef85930b1a325c2c88ca7032a5804883848483bf16342c98c9703a614ec0ef41d3832a00142c68b0b03a609740bc8e5684bb03b4029800283a703b4002817702fa363a01ac0050f5605e40bb8e9f006a50020dbc0ed000a36640bc8efa833f03b40018d9509d63ba20cac0ed032225cc04981950f1e067c049819501da10ec0db878f03a612920dbc78f00ea1b1c4ac829f081506564b9858d12f2059c21d8c9f032a116c07680031afa))))) (q (q (q (ReplayFast.packedGroup 6 0x3e0c8c3902707d2109c219919126ca467a20dd19f01ba4a9220bc4870a49079630981e514ad0e4e1c989ba882b422424f40fd81fa581a203c2f305ea0d0212cc259254d101617184390f660fec00a8b3287ff0b6c4e1410d802a0fec08b810d21d61d143db802687f712548758495022e4cac62043ef85da55aa1d0c3a507420e8c606420d83c208321edc0ad01aa4faca3943d9855a08ec155436988360af21aecdc52afd02ee1ae9079017641b4a6f83da86bb02ec084906c81770f641b4907b01763cbc7ee83ef0d8a0d7483a843108d234249db949287df41e41b4907b01760f6e1108f2e86d30da47ee4383887e2bda1b4c3d9004641ac13383831e5e0da422486d1229a24a41ed906f20ea108c91682db03fa34221edd4b32dce41c42fa863f07b50da683c836907063cbc8358267007217a41ec946d245a224c27982db1a12204482b827b05c250aa1c1c3ef07ae01ac1c143ef886241d21edc3411a1228d21aec26506ba41ea1c1c0271fba099432e803720da12049168023044222646849079108e17d4835826b16ba0e0a1ecc92f079f06440f6438384ca17ac01782130ffa1104824834120ba184c1e740bb870613cc05d86c70892472a1c1c0bb1216016c366838321ae1a043258dff04190e0e05d86cd070619fa1e9c01504f62aaa05dc97f017641e4b31906d06d2598c8368253058614444f5906a8177037408b80ba870717cc2fc835706810da6217907486bb095c180905686af1bdc3a240058e622d4c0024355a2123c3a197c023065e1d041e987b8865f008c3638b7e862b01a43cc430d8f0a1e2c19640cf815a07cca76887110de208442e80cf04ae09d20f6c30d06620d5458683690b3a00541a2834b069a2b7c5668af311ee07b44428b0710da2814b16831515862b9419782ac861b0da41aa8b0d002a29cc2ce82c315e607b4583835d061a2b7c38e833711ee0d5c44288810706145c436930315fe53b4a6092d503e20abc5619019055a08dc1298ae50f2616c47fc844313050c361aa8b0d06d216741618af303da2c1c09683d906722b34186879313162c121ecc355161a0da42ce82c315e607b4583801514e60f6c1ab431586aa2c34581868d06d229cc0e681270e3a0cdc47b8029062a221410d8b4a86bb00541b483550b3a12821aac2c306d22bcc1ae829906ba0d54581869b15e60da44b7946b2d0210341f78b190e4a0f621f7c36915e60d74b4083ef15620e341c28b0f12c62b321f7c3ef15fe0d74579807514e60da41498ac300e2269a1f7c35509122c0a1e9c66d0f450d761aa8b0315e60d741c1848915fd0e0e1b4851b07062c1a1aec35516062bcc1b48331277e222447a848915fe146c1ae8b0686ab01d4539836915e60f4c57f8355160e0fbc1ed946a87df0cc419b97350e4a2b7a1edc51716090f4e05787dd00e24b7c2e5851b07a62c1a1b4c30f16150c565398b0d0fb628ac581430f861e0b0c579430f862a0c3c1ed8b0307de0da21edc315061e2c1c58687db002a29cc0e5846d0d1a127c1ac8adf066e5a1c0148a2b110a086cac64359868a27542248e40862b00545398493091a2bfc581807107b62b0c14b8af3062a206440f88b3110e0d641f7c33706722b7c1898acc86b3005453981cb015e0ef41ac879f27f62c1a1edc48d1606124c57f801514e60f6c5798aa7053a2c1c0dd883515be22ec430974087b71a5400a8a7300e22e9451d8a2d15bd0f4e198838387620d54011812f0e46294c703830f0fce1d0c3a486e7129e39f431886970b7614a415f832d0f2607744be8b0b144e51321aacaf307062bcc3918e07061e1f9cb9a849306aa0cc458580f51ce21b0c5a38ac706590e4e0ed812f069a5edc5958e3e87070e0c198852f061d0e0e00a8a7300d604bc1ac97b716050d562498b0b025e25bc0a7814b268e0cc40ed8af328d639c42ac8b05168e289427284e70eba4a3c25e834120462982187c01514e62c343918a5307e207b40ee838315860d5434780ad1606127c1c9847283db294c1f8801514e604bc4b88b0b07a62c0cbdb8aff03da0cc41a58345139a2b340548ade83db2c2c00a8a73061e23e444589cd002a29cc52983f107a62c0c4b78723025e1f6c1d89707081a0f6c3ef875f03da27da1edc3b10fb65c1c206893d061a0f6619b8ade861f04bc00a8a7314a60fc458583d316065edc1878afe87a7072c3ed80af0d1a392c97a92f9116e22ec310888b139a5c1c1988779164e2c3a1c1ca5307e21c8c00a8a73161a07741c18b03093e392c1c9c2b311760cc46d043838fd20774703848706c61e021aac48715fe2c3400a835514e50da62438aff161a0054539836906ab0d545614369802a29cc58689cd110221cc442886d0fd2121c57f975d0ab2077458383b10d4e0da419687cf0e3e2b7ca7681f12032089c1c18acd06960e44572879328662c245358b0f01f22c143a987910a321bdcbeb4391846e0ab21c1c01514e627344b880a886d303140ee836915be0d140969739061a0caa1b4c0c50d4e005453989cd110a21b446684872eba2c1ca7681f120320da424285411fad0da657f8b0707e21c6c28c8b0486bb04bcbdb8aff091a2c2c187c30f0a3a2c121acc1cb015e28ac99c879f103222cca408a52865f08dc185901903e24964a768a53160d0c760d389c886030c0400a82692dda) (ReplayFast.packedGroup 6 0xd7c161828d2a3d0b560fe834b061107f63688929229a037403f84470046116cbae81fd08aa05141a2845905aa474222ac0dd00461b44494914d08b65d740fe81dd255601fc48c8e8313ee1f3c22a81b30dae3ada22ac6d112520774011914d2eba07f4223898705420374bae81dd130e01fc49482d5004645340fe845517cd116e368941488b3465c2d1800914a627dc2658147148d1156884860488a74c14135820905451106bae84a4887716f42e48721022110ce06e807e885b48c4a6f8fe08857072c1da888910424ce44758b9688531a7434c869b200658ca213c32d269e15743a14425a99e08dc9da43f58d3a1a6cafd43e38d9a127c1fd84a086430954180861684ab44547fd82552019080e3eb893b13310666b6a825504c2401201eceff04f60a8c01e903b06420c8c18d83c1077e29741fa8ec8807b0a8c0a2802d802a28da005c0dd0836537c9558145016e0664129800b16ae5c944fc84252da64f44b5990f3005a13ac1f1888f1132224c9428817258e371a005c199028a02dc09f81470836537c25d96d327a25acc275803d07c2224c9638899102e223c94290f304a609ac4fc800b1b8e080c212866b0cb21f220ccc14529be066425d80b72da64f442758c728333051405b80dd2556106ca6f8b572e4a5b4c9e896b321e600b427583e311264b1c2c286ab084a2aa40cc968e884b43a410a91c68837537c7fc80dd0d9a43ac03282a70b8a2c7424f931308fa4a2a20ad1dd04ca407a1f6ca5d04d50fa681f877a87bf0374235437984f634ba194d26d0e890a7e3a28447029d082e05b82ed2ccd082600a932b0e5212920efd2bd04c64c7a02ec05d03bd079609782bf0a250126830821d066240ec10481e504160b740248f6a8417008c14f8f9b04161b447c68e11108a225c2fa803f14861084240429f8bea184c36388070e4e14c20f2c21d20c20cc481d82090c263e7417781e50d8e201cb5382e3053e11fa0f2cf8d1f360794105c2651e3107967cd8f9d03ca13a47ca41e59c22211444b93491e3103eea458f92810f064479c81ec8093184c2fa80230dd2176c02481e50e2e1a5c9d68653151e03ea024c6130bea008c37485db0092147c02482ff016e0b6c3098f9b0bd600ec2fa80230dd2176c5ae85311f2a3c543b281ef2cbe21146d38f9280930bfc05b803b05b6184c2fa80230dd2176c3e186490416194c4ed86511f361c1c7ac8f15009234e47c885eb0992021c0f795591f250b662118d3727ca0f7216bc07700f62b720d2ce6b055905760ae86c703490866538895715f50696086878d0f0e1ebc10c415d8f1e1d12028cd89278d00960128f8302ba016c4d282d707d200947c1805102ba03740d282a704f6447413691a10962467c8c385f1007e404c94088532506225c48483df0c4e2cda16bc0251f06014406e81e7858617520d2c0251f06057402d86d10da627d20aec051004a3e0c96186d10c6501460128f8301ba057416c9177004a3e0c028804306522c94bcc92c280a30b64961805105261aac0ae82692342079c809803704a600947c183e900b650aca8885c70b923af40d28917135a0b5c8ca82db27d10ca612980251f06010c020939f064f0bcc05d42d982ba45dc0f38253004a3e0c1f480dd08921b44223807f255612c4494914d1b3e4eb4b73918712ee0b0c155823704fa0b648a282df2ad64dac1528f9f064e1f1409d8b872a5e14c20aec0251f0603740ae919f0da201420aec0251f06037488e86210bca0ca40ae86cd00a1057680991a10c8200dc12980251f0655fc48492c32506016c94089a504da461ca5d815c86531aac028415d964a1f82028c15d08420fa40128f83093e014419497a303ba5b9c31c92ab2e22183c3f4832d19ce2f0420a432987d200947c1842107da461c2368253233e2c9423a9195065246841349013223a45dc5e0954f128622c41a788170bba1032194c80b2b66404a0aec15d230e01441bc85f1090e11b495f825307be223c44c889311364a1440b92c706524654aa7911d04d246846e3901286f305748c392bf00a2094c0128f83093e0fec22491a127860de41ef863f11324b2c40b939f202645dc1ca955686f301440ae91870bd24afc1ef888f113600947c191950652127c224841b0fd20de220dc66b00a200947c1800f0032006c02d9633139e10b21bcc9f525850ca60128f8307d211b423a84872322373486d8a4300b6027e3f489f480a300947c187b7094a106c8d0919f08d6464430183e92a4e461c2f184a108da2c94a3692c3111e224402d889b0ff2241c00380510c521abc04f8a9f280e27d43f58c5e813f51b444c8817007e467c2f18253004a404c8bb83ad013e05f4087415d804a3e0c1f49526820b01fc52840258afe00941718425233e009436383e9148601ac7a64025884a467c08491a100d6461c7a68213004600941bc9013005e01ac012848111264b1c44c8817111e226c9418425233e17ac19483e91c5a1b44521843d2322013c082815d080216d4304860712be19943e981790ede45da0aec2db0c2611b4b759281223a550452b86f8820b4a141e3802f0c7e0214adc8aa9252256ccaab84590fe60334346926f072a04140ae85652972247a212c62100d640a2202c6cd080a509a194c06b0651106e20d8116804b109c3a280250849109e08484258842)) (q (ReplayFast.packedGroup 6 0xec4648833f292a5d04767806b1756156429682c9075101be0b08015153a072c2498487061e328464887db2d0e02bcaee80d3145622240598123024e01bc45c809503a90da660f8161002a2a740e58ca30fae0ef4442888910da22e41b48493090e328464895dd1c9628ac10d83f109e10da66518c9f06d201ac26f452d80b2429a1b4cc9f002a2a740e5816119461f5c1de8889104223d41d8833f0912328415593dd018a196c26f807700f60da219fca9d26723242188cc1f03e214b20b0c339066e2f9c60f831103761c946fd8c3905c60cfc1578ca302c20e6c0f6452da4b213c6a768a531935137e00a8a9d039650fc0f6805903a205940b097c9293a30e45f38c9b10d6307a25cc015069628cc01344b580b25f22029c2811526014a258c1290201128e6d1933f15dd03fe17e80fe87eb016452842b387ea28220f2c2b303c9070602c81c0838f071c2af959487db25fc03b814102760fb481a43f585a20fd45cc446380b25f1a22ac65727d90dbe4e58b448403009c03d848b004e06ec9af8077042e008c9a7903f0e8a24ac4e7828d004206cc1008eb70f9655a41b782c300fa3fe210bd3e713e9041602c80150209056610b9510800705643a98002888f17ac7a8441595460b4a1ffc023145d0ede10f821d1e490db60798059023d0ac63a98c4283c7078c26742a9804612c2144c22304360c62120c4b503d906de99f80b9036d075626f8e4a835f16ec3af84b90d323d720c7c0591389061602c836c82c7018462f411b8cfa115208cc0210d09045e0118462822b016479141138ab203f602c8190817b029c0ce932f0519019e02c836d00cd02c602c89f080cf0a740334065977e016616181650236074401180bd0162016407e827b00c903f600a802d05e2019c02c802d016202f40b2811b03a2008c149806589e24f8a02cc02d0232005402c80fd022e5c4c03240fd80b200b4058801513f901660a280b1022a046402c80fd107216f49f0862c81fb00540168117027a05940e881c304d6058c144827b03b21b4c58d40598162016409e802d00c2074400a80fd0386059c223864281fb045408c80610046044a058c0fd0162018400a818509460aaa0c2c0b108a200b2089c0c3082503f601680b1018f005417840b1805a045408c806103a2005401180c704f206c44b5829301fa01dc05884a081fb031c016801500c203ae14984a4818f074405e80c702ca046c03080151796063c1ec816701d6051432b89ff0ca6165c2b08a4b1fed03ae08d81d1017a2f2c063801507b2195c4ff81fb02ca173c6c1818f01fa059c2df81191462018491c8a03267e01dc93c83b703aa3b3a063c64f179502f600a802d017a045c03082b0817b061408a802d02320744011826b04f202f40318a4d10ca04b452e40bd802a00b408d811503a2061408c826b04f20aac0b28061004603ac34b82410cae219436b809d018e29842e78d8304d6195c00a82ab2ae24e5c05e81132a3e21fa089c3310b9e16fc2e385590046294c0d793e10226272c260411382260dda05ec0150179031e0118115023206140e8802d04d603ac12086910386030c13c80c681d70054016811b022a07440c2811904d609e4155816524ae261c2419026817b547c4a64093802a1282016c11502320aa40758093147a02f401640938552074408a81190126070c05e80eb0059024e1618167030a14bc075811b00c20a2c04980352b4a45e2049c167030a14bc075852d0552046c08a811900c234bc04985cf03f60ffc50184148a5f03ac29682a9022a0464b9b82a3017a14ba075c34d022a046415180bd0a5a0aa4075852f80d22022075c2a903a2045408c82a3017a1c5408d81bb2992120c0b38b87002a0ab434e826d0a5a018414582b901d63bfc69795a523ba407c4f68931224d03ae08d82a903a2045408c82a3017a1c54145814501d65ab2016c02d054514b616185c28a53112c71c846680cf01841bf40599bda04bc08a81190046019cbaa80c300b102c608a81190046030c05885348a4f1a744e74385870e0e14558452584c65a3a291c44903f90b6626882d88a4309a41e942cf84be0b3a187c061061d058608d8160852b19dc14a451f8bd62cda28cc1b115e914563908538833f2d4c8af40898112067a288c0210d69037606e97248a171b0430645098ce2209225ec1b309790fd603a83f48a0b1bac28444f3827e3b32278c1451b0d139e38c8cae89bf0f243fb44cb84be1aa2263c0232069130e5a991fe842f04b410b44bd834e2e7225accfb150103e6531925319ba130c07c44b3a3da5b1a258c2d7267d125648f926e891f19acbde448b8892009a19fc33f1451120639195750fce259413b870f106e0cb2130c10904c211143a2846ba7b6053a234d4ad18510986aa497b50e890816102873e83d307a413282611f35116e01284eb017511664f7902e88ab3e946ee8faa888f2a6c7eb826a86cb24ac6b0435f82420b5611b826a83fb03740fe86d10fd212920fec0dd03fa0d2c368807f05aa1c4c9d68a4308e20d7c75b844705560ab41b2828c888f0d2c1044365860608dc4c7435f8da224a406e807f03fa0b54011914d0e161c440d192ab02821b5c81a82c306be4cb4a8f435f86ca1dac2a2844085ab03740fe834b255601fc01189191d061f3c9f382d502821b5c1a583050366) (q (ReplayFast.packedGroup 6 0x11140218850876f005467a84a5088a50ba023c7e903ba018413081b506960d340849137068a008468f893d29be4d1c2a396ac804306d400a8023008a01640a28143027a5bcc9f081d5023e4c6421c85bf004203c41db84870a5225d40238588876f12843e48d248487090c3e64239821208e4afa4323a6324d1a11cc5fd04c21b0c3de810906964f84bda952924d606149a380110472314c2c585890aae121c2324239802a09dc2c2936d003a58f41784131804200444e782390559018e0318131213e13b4906413189aa134c1a04063a142484c27092088013109c1e1904d076e088423584990b46002439e849d06464e7423f828313b604c429f8063077e232224ec73d26ce0a0c39a847e876f0edc7d58f3309da3e92213c3c3209a109c24cc34524b1109e1e18427209911fe2d1800912820cb429e877c88d744fc3058ea2884f016c69885a300120d14a889379050217243be853f17790f0e0f882130786109c2358523227911ae0f88213084e08542358523213111ae2768523227d109e7d296bd21fd0f0e10a82130c1644fc29183b78c163cda1d4c2111ea90e6e01c8dd683132d640c44399824202da1c9c569015101f603e8d1e87234e3c5bc438f84a6262451f437d8442410a1b4ce410e4a0014a7e435984f618721a9c04506d90cfe39d81b50f7a1b04470850b0dea00740f9427f84fe0752000c4f909aa4d5c46788d9113620ac000840286570c6c1df83c128610c5618d9510862714fc0e14311824212ea187c40d016d08d61a7823481830edc06042c9846e394a082c041028a0054960805b020a1f94156859f020a00540a280412582016c3f282c9055a0aac0a08851036601fcb0a87b9139e425c182823706fa1f8c25242c98e220412153c07f10a24aac0b9408980b2050402087cd023e0b0c00a8145011207ec03f82a327960802044c01500b205140a081bb249e01043e6811f01e20224161807f04020a8a044d36d011109fea4584c9060909e65da860b15d9080e20380b705f227420dec659137d04d64a8859480a30e3c10140058e760014291814e800b148c00280230e7617d40138bbb0e6e1cc40288613148637c41498e0302690146002873b029e1b4405c933f002a17d40138bbb125206f402882aa837b1cec1044051802a0a34252975d03ba06f4077811d04f1001600a80230e7618bc31b8737089202e413f80050aba444c153828d00a21282153c0150c6e2e7a13fc637002a2e7c39d862f0c6e1cdc398827f002a0a3c148427f802a0a9c100827f084d0a46155827f05e1068e3f69384824702bc34692f7283d03262358f7b1e2e009c12981a3084248b401f82e31f120a4444c8817111e4a0c44985e901923d5c7bc8a4f1ed21ba424c40c9a58e094c68a95352afe396494095b10192071435587d304da0aac4de8122852312bc78b41a382121cdc39880a91ef60094271845b09a23e147c0951d0a7a1b3c0d140198be60a442df82c928520064a3c42c98be61efa148c6130ebe17cc2df8f5c82670a4409942bd8046216429842b78b125d72158c34b0e2239ccb50891911ba148c23f429b9ce6112425c40a58a36029214ac7452f6a2c92138c3310161088e3ce87a50d6d07ce13582a683cf016415e41d580b2288a0dac1b5002a0a540f341b59d121b3443441a5869a0a8a03ec07d0ebe0e5a0b0c06d056d05269ee88f3103e073499c82231c0104ce09689191a3d04b609696a70c265bb42cf82ac825b5bb401182ad055619c433c91e90f061e52069c0b1025a034c0348353034904b6069935d0629034e3ef86cd01a61b44034873e81a701a43dc40cf87224062054c06f18e604b403a8a9d00e2033c19880d318b24cac64f80a9052e2eac24e881f11e6206498183930376326c60f851b03e653bc3cf893e825b01bc1bf80cf0662034c9958c58819f034c62c834d00de00540698c59119601bc6398015153a01c40698c5901522dcc14b932b1756327c0e683930376033a069c0d301520ec41518015055a1a740378c73153a01c45b9935f025a327c3ee946b0b960e6428d80a703da06d464d412d953a072c1d88b7300c25d7418783a92c321564075d2ed0bb1034e05483370376307a054c12318b201bc00a8a9d0152327c075806f18e601c45d589a7015a23ac28d85cb04e2326c1988771183d02a603081ed0246316400a8a9d039601bc639807114725d74099816119420aac24f86270d4e03140968c1f066e05240149407110a222405487a9034221b44188be7062e034c1a58711055e0c12096c7e903ba04b4189834506561f3a0b0c06f18e601c40918c59091a1b441498c91175628ac5d283311c82307a099c7e9002a2a740918c5900de31cc3ed87d71942328c24686d10d9a0a4c6488a0d175628645d28c1e824701bc639829b053a0a3c54e8ca1175601c403381ed038a5c7473c87d3183e0f0c65140d38ab207b41298ca30b124c7461c839b0562175c1e240cf9936033c60f406f80de0b0c62c406f876200540b0806f068a1c941ac84712e6a0aac0588ecf05063dc432d875d1bfd01be0b083b1002a2a7460f83690eda1f7c0378c9f277e2214444886d11ea0c44069848919420ab415593dd05c640640998559281208dc64d8be72c5a30e2069c161183e0da43b6806f193e4efc44093031112208400a8a9d0396) (ReplayFast.packedGroup 6 0x20b47dc813901d2454a03fc0390bd20214baf95572b724b649488751038a056c560405f805e46d402f80b723aa13ac037808922f606d48f0802f236a017c11e91e30a4a02dc8ea84eb2ad6419c00a807f15c6002a02fc089028a45ea025c04b016e02248bd805f2d5a0434894827b2f3207640af815323c5057e01791b5204202248bd81b523c2017c29296ad021a44a4bcc81f9095e224c963922d04f6005432382e70d56454c19582aa82a746fc01791b5011245ec72f91d522a60b648e694c52915043602f804b016e4084044917b036a4784292802f236a5ab47cc80390bd20f1c04183f9059e478c96d8e5f23aa58fc8a984e3095e38cc9a08161111d017e044917b0096051405b404b8ab2040c086402f805e4f6c8f191d529be02248bd96ad27c202a42de85c109ca134c02f91db239a4df429f8482805f4084a6f8f99005e02248bd81b523c2396c05b817b238e0f2c042863f0a4a057c8f182f9124e2c544269413107a211406680cb250a012c40a975f08ae555c0ad868d02a612520afc08922f6043405b94df1f3249ac00780130152475426a8213239a057c878417b821a02dc32291cd23aa1354054410d82f602da044c10d236a066404480b705da1494108956a833304348da8089016e475427591e112ba06641f7417b82f60f3a086d4df207903762108cd103f10226828804101ba4b0402d841b0111037608680898662022412994df0082037425d8059236a48b416d82dd058e454a044d4df0082037425d91b503be0222086d1d529be46d4366810d05c6476c271822c848f09f411b8b5e81130224916424394f209ac13d82ab065644ba11ec23d22f606d405b94df236a077caf1423d86620d5a11cd4df163d08b6116814501130b6c8bd82ef0112478a116d56b0332077c0da803d1ff1084627591d483cf0b6c9168253135e3d6a0e0c07700f6079a0cbc1cd29324ce200bc6d1002d01d64f380a8802f537c0e080e300ea1bc4209874926b6005c75b848513e2065a00bc74508160164a4580168383070402080e300ea1bc4209802300fe4b04061805d07ea1d143a4871f0e4a4d3c3f3851500461b34a91870b271a114a0e0c1c103da1d2438f840b00ea01fc054936b13ce036a0cbc5830a76005e9a787e70a2a1d1401185830d3e005c2c540e3a9be038a0c3c26b0545038e3688075091a038c0cb81a300c2077436187ed00461b343a2934f0a2a061c0d98ff5063a0a3408580411709061e99584930da201d4071819703ba01fc95580230d9a1b5c75b8186832f1fb402d89f481c701d424981dd091a038c02d828704f64b041038a9300820c72071c49301c61b440cb932b15fa2a14108821f2202108c4dc420b845a10bc6a741978da2065c14994df01c62c9403a8493091a4cac0358e4103f72a5c6388c4b174e3d0434a8a3a832f038c24980610fda1b447208747052a1c843fd83f681c7124c0ee848d1cc656ac30c82be8097012c07187f2832b008c348412994f201c45b2411f8a322c6c0e140f78af2274a050cf1704ae3d5a027c20b05d60c9a023c01b0286013a00dc0012eba011c00d8045012601641a5824280c7120c07781728037005400d80010881006e0318047069a0d2c0da801b00025d7400a8443088a028489b97290a5a06d4bef82ab00e60d7c7fb40a1808e1ce42fe84430872018c1a6834b000200541b980a10e2e0a4449540a18e7206d40118277003a136413d82f080c708f4023c047009e053c08b89a4809f011c22193db0e89011e000975d06fd006e00d804500b221ec194801b01e60164022834b023d006e00083c3293a006c14f834b0326065c054401ba93a03dc6f99529029d0006130834b00020d4c00d81ab0785006e02782610696000408483450046006c7af92610b9e170413b8c050b15006e00d804f004209840d381dd008e162a00dc04f04c20d2c0008109068a0d3416882d31732006c2e48277028e56bc68d404f84c20d2c0008353068a07440b283c31731011e1a6801506e6523c1564021808e006c09489a508c6011c0098020808f1f9c0008261068a0d2c7954021a9be1f9c130834b00020d4c1a28193021249ac3cd92770e7e4d1c24484930b7e0c7c0508d24800300540118261069608e40108001021206d402387e7009e034c3dc8993237a160a027c047004609841a58239004200040da87b90955011e11c826100460d2c0108001008e016494d96f2808f008c130834b047200840008109226e5e1ca6f87e7008e1e6c1f2800f00262d0c5b088ff1e9608841099104808f08e413080230696008400094df268e124c791858a80431ccc39c85fd061a24ac0fd8f070bb50006a6f8261036a00040e881dd23f50006130834b069a042489b8021036a00540a58047094200041b980cf1362091a000c26106960d341a28109226e00840a58d890c0216f4095823916861f7c3e88207002a06d41db826f008e128423697df0ab20cc459c84a508421914216804f08021794000838f00c62cc2000c3411f9a3f140008fb680c707bc41e889b12f631a4a8a80630b0249dc1e483fd05923c8441d91b909f60e8432f874f032910067e48f3b15c23f547ba90af0bad013e23684210c8a08845708fad009e1004451884703de109e2f78446876f09841a58109226e008411c8047076d0f0e00a81b3285e)))) (q (q (ReplayFast.packedGroup 6 0x112a07dc1cb01f5008e0119122802b005409441fb802a07ea098c01502610a9e00a82a6826b008c09a42d78046005419f42cf80460fb2067c015019d04b600a812c81a70054069411980460462100c01504010b1e01184808433005410c42c180460b5a120c01504810afe00a83d88217008c08542ad80461f2a155c0230a690a7e00a8fd0853b00541d5429580461542148c0230d490a1e01184f284ef008c2aa40c38046030a13ac01506b509be00a8d6884af00549ec424f80462e02121c0230d7108f600a92aa846b008c547422d80461c2a113c0231429084600a895681af008c06b41f9804625920f9c02312c1079e011895083bf005442841d58046253a0d7c023128d066600a963082f7008c3a54163802a2a0a0b0c015151100ae011802a82bf005453b4157802a29ea092c015152d047e00a8a9e821b005454040ff802a29ba07dc01514e903a600a8a7881cf012c02440dd844246aa00cc0191485020603f903109ba3d0c00290d921f501fe7a1800521c60ea47c5406d8102276202ac19300aa1ef43508d8d0b120b241cc405594c20c3429e8588807f57b42808423085e428a01dc0f507e9001e0248007016e00fc01794df00aa00ec10f9170807702dc01d802f0bca10bc10f84eb07c22264423841b00da297c8a0406d8a4201b416d8fe31c2101b62908fec80ab087c8be403f805e537c0da91b7085e13ac87981b529be46dc07f8a5f22a9001e05b802f0092537c4da807f01ce01540da85e5236e00fc21783e1111e4a0c44d8863117a037403691c10c060b6427c9155080612dc17e86e9062a3ab400385b91bd609b411a912a81bb06d4879406d836a4c2492c806d22a90156017821f005e01fc8be80b70092537c4da9171005e35941ee8899108e223c44d803b171e039c00a832106024034967911908360b9402a850d083a45cc27c83fd08da0f8a03fd1cf036a087c8ba404981d23e3402484051f3501260748f8d00925bccbda80b7021a3e72024c0e91f1a012406e93db24d602dc009807f05b60bb41728f791ed61ba47f396ac80ff012403f40dd81d23e3421c8f8f08423c64024802f002a3e7408f810d05ce0b6c06e40e99e32012481d96ad036a3e6c01e8049207606d47cd807f2d5a3c6401780150d5603a47ac979904f63e3c15581d9077e0cac28c8f6b05ce0b947ce80b71f2a144c16c80fa821b012417c807e809301240848f8c809300147ce8f9509d204340248f78821b00147ce803f0da20b0c00a81b52a3e07a420885d304d655ac7b5827b009a080a074c5df04be190432e82270d56189c311801501d2054c7c681f304d609b49c183c9132e10e47c740e98d5a33a40ab86df0d5e1b7409288610dc23e4c310825f021a085416d82e501d202dc0ea8f8c82af1b5400a86ab0c4219741138f6b20765ab408681f304d60c6c16d82810c560ab20a9c3c7275212ba074c5df0c4e1ab4257839b127e265203fd03b2d5a06d47cd810d02be055c0a981b51f36057c01785e5002a076478c92db10824b1c96c8f9101d21b4c361832d03b206d43d887bd033e01fc151816104d501fe1df807e81d306d407481f282bf06d40f44157821a2fbcb56802f043e40ec0da810d02ae52ec0ec8015034a0a740af8b9114fa10ac244848d17262e6c79a946a82bf0a7436186d3065a06d410a85e502be3e6c78c826b006e35c47c88161a38644ba0afc0ad02be23ac06a81c5039a058c564415f815a20649818275044e09aa0abcf9b02a709b413d8f5912623c62086d03b2d5a1aac00a81b51f36054c0868f1882a709ec0ec82ab077e1fac1a18a4d2da22c6a08fc265006e17ac0f7883f0ff2180c31082150c523d1481d86ab021a09ec0ec82ab0fd61cfa086c65d1eb207cc136893081d309ec0ec82ab06760efc1e086a32da2047a06ec0b706a63daa06cd513040d033698c85cd25e1032e1a6872881131b340d78408810b0d141274081800a295203fc33b149901f61be8f2680df0364b65406d86160b0202fc07d072d00f6025803903d201bc036808700fe3d6401e926900bd01fe01c83d70c8258fc3f0406f83d207c45bd826b044e09ec5d88015154202b413a885f104203540e281cd03da0184658406d83d2156401c805f24d24e8c1c88493091a5d5202fc6d30d860f5c0fc87e1207618fc3208f911eb226b47eb827b03b24ac2025c221005f02a4044917b00de017c7cc9021036a4784292802f236a00e42f4804b00e201b4257922d03ce223c44c80cb102e285c1d69557225202048e3865904f6119cab8912f03da11e41928a3c80df017cb56404b8096017c7cc806f042643c2037d021011245ec0da91e10a4a00bc8da803900de01fc8e3957d116101fe02f8f99204202248bd81b523c2149401791b50bd201bc8e380852b6638cc2368e1480df017c017801501ba2a5a025c05f204202248bd81b523c2149401791b50bd2005421084af245a223c44c88932d5a4a1440b92c700de01fc8e3804b04860e6c244866b2251012e02591db011245ec0da91e1204200bc8da8525084248b4257888f250a226440b8893258e01bc03f91c700be5ab47cc806d019607b450b80591e4626c45078a3d03a244a46af83591fe9032e02f8f992042033406582db009600bc8da8039078e02248bd8e5b02ea025408387f3016e03840ab93172632) (q (ReplayFast.packedGroup 6 0x57da040c14100d6317c50d8c6106fe02d404080db98b6034e28b80a8816b01640f680ef0137029c0548569021d0206291813b02820b9c9ca802314ba2ea47038745021600ea03cc06100aa0d2c03c84491ce501e603084b900a901be00c858880ab01543f4849303ba5d74376806f14a604bc7038723087a133c07a873f050a0c4c908406f80aa096c3f48bcd061a305419a975d00020a7c0f6806f020e01e4040874513ea007449e8ff88103096c1868449000a5d149e380810a0a53f203cc487092648d4376825b061a305462b8c61143607b40e2829f179a051403c86210c6a18bc04d8c6307d6162443c8123185211340b582c881371cd4002857923d62d3cadf94c905ad01e600087e9090e112c87c8eb30b7a1724174898480ab121c2498bcd061a305419a8c5718c25d7400081ed020e286c14f80bb0136316c03c92350136000418687e9090e124c37680b501a6007439d873300aa0e642c4844b046e50f41608769269630d45a640d39fde182c5da40b58fd2121c04d81dd022e10f421f96471d664d1c20b832d10ea04a4bde830e80f3049c0f68107217201e491a409b94a610fc5e8407984a607b408384f70e3a01e40028fef15d901e61d281ed038a42dc3118079116a22ec436882305124ce203cd0b70d5e42542f4868d03da07142108e4b28060fc431f844b00d64ce47f28819012e054c076874d259501be2b1856d18ba09cc6314069914a10da031c25716f1006600e801900c60cbc14d82c3082204cc37640638696006600c801d053e046412e4019803a1f7c00c80d305f1006600e812d1a3e1d6c3ac80d313c2077416184c5226e0a4420886ed0702381c291801920323f5c94595210646264200ec00505860074bae80630112024a031c2e7003a1f7c3cb80890ebe1d74031920b08220c0417387bf003a01e438880691e9e2534b56806f046a2baa031c2e7269e02242c283730f7e079c3ef875f0e224d3c1a28a0900f2018c9a3870f02f6026c54684b10169018e044801d0e2201a43ef975d05ce04440a1834d068a1614b4b879701b61d7c3ae83730262037c062806281bf022400e975d0125036e98c87bf040d02d600e80a90e2201a43ef80df0f2e2b1c4f380db03d90226387808907ce0b1c38480b5057a124c06586cd00f2007403487df0f2e51fc3af82d9081a3fda044c7090e1e02d415e80cb0d9a01e400e80690fbe04d43cb875f0eba3dc404481f91b8610347cb4089826a01a400e86cd0fbe1e5c3ae8f7128fe032c3888089003a1b343ef87970ebe1c2438780b5057a032c03c8069081a58fa09ac01d271102260448ee680f31c44104801d2d2e54a43ef800502220d143888a610ebe28240348145003a02a409a8433069a2b1c2068078826b1c44104801d015210840fc8a8d00f2279c75084d722b2098c881922d264d04463888209003a1c24387947f022103ce2d68a8509c65b8200ec7090e1e1f7c3c280f3003a02d415e87cf065a2984390902726f23fe200ec7090e1e04d400e8373000a40fa09ac1bd0fbe1c443c281b114c20cb439187210a6204d404985ab0002069c04e41bd83621e14530870f0fbe0cb40f98723026a1c243888069090e160c22e81bd034e113a0ded36f029d06c638787850fbe0cb40f9872314c21f3c09a870900d210fc0d880930b061a7c22e936f0a0a3d9c24241b18af24cac91a86ed057e142455f9304826b1e141c081e70a6203cc530903b0f0a0e040f382c30e1e1f7c19681f30e4229843e78105026a4de475b8485037a1bb209ac7df130a54cc9ad813481e70b0c384870f01e602d416940f385861c3c3c287df065a07cc39187210a6229843e780a90e121c44079824f058a196412297bd24a600040d382a506d6083c11f40f38e221e143ef80690f9e298407981a706d610320d3c1a7036206cc0a68987267d08d63888069046a090c1ba42358e2201a41d88371070e2b9c28e8517046a10240fc8ae8846b1c4403483b10b3a0b9c3ef851d04860ca42048371070e1e5c11a8adb0ab20ccc73843298b3a0b9c3ef90e12899093e034840c84871c3c38880690fbe147428b8329025e090c3de875b02f607e4127843b15960cc41ce432987622f1455a8ad284871c3c3ef872304860cb42dd86a107621bb209ac70f02690b1e31b82c682330a7c1dc40c98e760322009c01302310c9e0d48518864b1b34453431f85e24ca20aec1b502b90c5616d8208861b0d141b4430b86be0e5a180c783143d03ce0798aa484bf097c1ae402d805a0eba17cc2e717650ae67498a668567148c0324167818a1bb2010c0591e46059c50781d1068a05941a587e7056603f401080d30ab20d3403086c306622cf415c85a32fbe1302126c07100910866369824c842307240e2815681f7084453880fb04310bc617882e685ef0b0c376412d8d9a06d4096425586020952104c2f705c608240da848a85ef244410480df0d9a06d41fd89fb29f9082606f81b50e89037e0da80df04120b8c37180df036a5bb206fc2f701be0b9a17bc00505ee1b3420882e312210bde0da903f0fd20d92178c1b526550bbe1f4822c85cf1b341bf829f8d9a0a7c17186cd036a0bda0bfc17f033a4fca16ec28b016d0b6624480b50c3e153c7b842d3803a1bb2023c14f008e112a0ebc2d11bc20b4a094c58903ae160204ed0f9013a) (ReplayFast.packedGroup 6 0x3c1c04e402f90ce151420c401380c207749c2848708ea06fca1e81bf015210346f68001001a0dbc002800b2d59003625186110c321d1a001ca1b001a004c62d806103ba07b44278003189601c40178c29074601bc3f48019061a318c60a8753024e1c7402380a91356103c62b848d18c20fac313971d02f226f45d18687179a0314457807907e201a4281407986960314000928b017e1a7c2a087c9065a1454095871f045a131c1504047801a0c340018c4b143600643f4802f00c207b442781dd002631745b6804718ae123463083eb2e3a2e8c9458fd720320784106933514c901bebae800c805f0034bae802f003200340308588805f004c00680f7005e31840018c4b001a01840f6884f14360facb8e8ba3263a1042017c1710ed200bc50d8003189601c4006806103da213c0ee801318b61fb459d89ab091a315c1f9840f1f62049c071833d182900be5e6802f18c2286c0018c4b00e2003403081ed109e07740098c5b091a315c05783f32672206440d88b3122611cc3cf87a5008e317453580a90df6318a023c0031896004c62d83f3143602bc038800d00c207b44279339103222cc23987ad02b604e4093806e805f01e4017804718b901e65e6800d066a01be1868c14808f000c62586270d56286c038800d00c207b4427801318b600641868c6307d630541c081832e3a049c5ad8ba3019e08dc0f8804710920892017c00d002603dc0b880031896189c355800d00c207b442781dd14360fac49e8a5b2e3a315c5d180c5019e2a4c49b802e800701bc631800d061a30541d28a1b090e315c057801318b6049c03081ed109e124c630868d0e3a0fac0018c292eba162424793a080df003403c80a880ab52a4116404782b630541d28a1b11b604e4a0c80af089a502c62b40138152003403080132eba01541b1806e802700340ee872306960792006c00d012e317c31b801303e202040238c5b0152145c4a64081812e00342448c571436317c0e680808027025c006848918ae286c62f81cd00260206035843f2672294c40f8c5b11e60202009c00d00260a4c0dd8c1518be009c198804718b653b443888f50103034c0444047812e00340098293004e0d2c5e681bb0c6e0b1c9ca84b526fe162c5c48ab71f2d004e00680970c6e122462b8a1b18be07345d180131c62216c42f886d104222e499c944100d60fc42258a5304c2316c198834529da3052009c1f108e2426a006c093012e0034055801303a20acc0404013812e074c62d8c5f143631843ec81cd0026169c478886d01162e8c023834b068a2f3460a8127014d011e0f6808b174602ac945844d0d4e317c50d809718c21f640e680130b4e23cc48d88ef25fe00342108a1104c2053c01380470206188431a862f1c3e1acc11186890d1614dc62e845d07fe432c63186ff0daa0f14330817f1852054c9c18237226102ae04b81d318b6317c50d8c610fb2073400985a711e2233400683f10e3630541a2843d2051004e04980970026317a053c71d066a58b418c8c2903e2033a04bc37f1896286c00c8c6318be073404d81ed28be23cc40f807101a2035405680971745026e01080b0812f286c04c829316b5022650d8c5f039a49043ea85a118c2318c2ac8089064a1d745d0408b98c2286c1368c5f0fb20734045806b012e026ca3b409780b20dcc0a7408b98c2286c62f89f30ab203f404d40818036112a009c1d301b5003603d842118be31843ec8523002601ac50d81cd1422022c18e808100460ab40ca80e103da026c2d28d9b021e27cc47888ed11de025c04a8099033a068405580af1746233443992ff16b62004006890f114622c405a80c318ba029c2c581ed291e103405493311ce62f32061c1cd0fb21694479891b11da236c29b94190f4a1d5411197db0c4a19a205ac1ad19e21a24bed40a7814e04049478553055e11a463140a7894e12fc0548c5b0a2e13fc4839224813707b41c98c5e811701ec03b8c6100d6317c50d813f014e04fc0a38c5f18c21f640358a1b039a28440f6808b01c2026c06b8bbd12b605a462e8ff3185210346e58d9b021e27cc3ab9301012e025405594af0599022e045807b18c2317c0118a0b016a2ef40618092816b07b40358a1b02de05b462e8ff31852043c4f98757015e2e8c0ff8c5720324a2c253850d0839022e6308c5f1436113405a80d70046023c0458bbc81af07b409f814718be31843ec806b01362ef44ad816918ba4f14614409b83da317c04d8a1a816b04fc03d807700d6029e15580a70226043a040c0131d6e0c74630806b1436317c0e68093087e02040d481d1016a4a2c2428ba31b2639e460a40b583da1f6450d844d08be31747f985371b3627cc3a8875701322e8c6318c29291e2d6a040c43f088a024c0098eb7063a148c630806b1436317c0e68a93125a305473c8ba30d4e4a2c09880bf089a11849bc8c5d0b92186c266808100ea02c458b85868103286c0e6924111da02c458b88db03da5064631401380d6286c62f81cd028205140098c610fb202d41bf802301022ea496f924118ae51745d183df2515004e020813b028201ac50d8c5f039a037c62d80ed00ee122462b89df087e4ce4397850f00261b2c40c8c1501ae4c0c7da8a5d0a4e2e8a076c145002d037e0a2801700b207b40358a1b18be07342448c572672207c47980a90a2e))) (q (ReplayFast.packedGroup 6 0x24f4005408580ae104c34d818b0909015e02b834d00061234198806b052602145b880e9015e252c00c8b7c810b026c368829306621fb49c28559069a000c0f6884f00ba00bc021838b010a09ec00540858d9a082c386405d83da1fec5b28125071603aa02bc48d069a01ac042809b03da026c017848d03322ef436881a50d861fb40218041001e1b341358b1b0f7634c4556800b08b205dc01f402f8da200ba019c99d013900be00b802f08264b0402b805d00b62ef41a68033227626b2019c6cd04d60a72017c033091a1e6c01787f109ea02ac11c8459007e05dc0f640ab80d6021604281fa80674b0402b80e3177a016c21982930a4e115410c873305264b0402b80e3177a016c219852708aa08643f6938503ba1fc43cd86cd0bfe02ac2bc81710066002a055d2c100b610cc15392ef03e5017634d805c81470e5c02440a1873a02a2049c019072d02461328f24810f01bc0ee8bd12df500e6bef8d09068a00e2022c24704d500e616d8193080e13f4054403784d2009a015c0110a46007c807802b003e0044043918d008a2e3c01b809307a6446c01c83d30121024e00f8a848123021c8c6911b0c82403c01b8045171e15ac355825f0a3e0964484928326aa0dec8b840838ad6032c151403984da24c4320808304da08c4941890910a620540518e59072a45c2015c01f0056403c04880390175024600f8011005605d4043826b150a010402d827b15ae54440ac82cf122e0332015c01f201e007c0088087231a01145c780370126462405091710ef200ac5209182805702445c78a8500b609eca1595112ae2186c1a7851109b600ac02080ba8143024c8c48037010e46340228b8f22361904a9a84cb101e20543b6877304da21148c792db150a0b6c783942a8127024c02c81ec8127462c043918d014222c445180bb008a024c210843f230202ac236826b006e19ac8b891832aca12b2055d18b0c0600941fe95b309ee13e48c191850a76494c3a240a18176211c25691708127009405d9171006e021c8c68045171e462c256826b107a2114420889b250a20549638dc723060e0c33589672326460423691850c0636ea043c04523162574807911b006e020c04382e3062a45c47608845102a028c80782e702ee00bc05d4087862a403c01b8ec1108a2054744815d231235b48b8404584aa46341319170807305dc8b8401fa9be004600f8f7b002210147c44011803e3dec01c80a100721bdc03f804504f6007c7bd8103010e3e14935800f00224bc410385c705c2260412840878206021a022c65d04d6009a01ccf17006e197478585eb003e3dec7c5803901760d54493883d108a21049419285102a4b1c0498f871e8601147ab89312b62383c136834f1f0a52ec7be83c90c060f346bf8f810daa1b6c3228f691efe036426490251b8d011632e8f0b01263d0c01c80bb1f163c5c2f5827b00920d443ba81771efe278c26d4039803e3dec0228f8b2a4a00e40248f871e2e19747858ec11086240c7a185eb0eea009400f8f7b1576009c7c087bf026e09fa050d3db0175024e00f81091ef5021e2ac808680730b6c1b682b8803f007c7c4809302ba3a2412980391f16009427483152ad5024e00f8f8901423a24129809305b600e47c58f8509de55aa050c0391f163e14277801f1f120b9c2ce876d1e2e0aec44a88e70aee05f4024403981260b6c0648f87007248b47a18253135e0282049c01f04123e2200fc01f1f16024c012401f87ae1bdc00f807e807310bc012401f8cba007c3558039014f09ac2c2403984f60bda00fc65d1e2e3c2c7bd80a71eae00e42f49799009202ac33292d10b6a3e2c0648f87003e2dda055cf7b121e225c5b3946c814f00e42f4808325a6097c6d78259121205d416d8107250602ec9408233263209b41a780cd040d02765bc8b7d0d262d4204bcc230091024e27480a8811707743d88655270a39143e48089af96070a037c06f002604f40ee834d070202240aa81670385022603081ed00260d3442780032eba15641a5806f0662040c00c83eb127a349c1de4079aeba1fa403c406f802604f43f681a3069601bc03cd72103c63792037c01306960c340d1855900c207b41a6884f00060cc4037812518ea306418383b5110a222443692ed29da25b43fd406f80260d2c0d196f30ab201840f6834d109e000c0ee848d066200bc0818019127a0ed444488310302055420c806e802700bc813807900c200bc1c093df2de65d7415b932b002501e60ee802f27be29acb7995bf00f1020600e874480f300740548f9f043a046a023c0472eb901be36882b4808f00bc0ee811d035e011c9ef81dd00c21fa400687451d061b441c080bf05621622023c1dd005e04740d7806127be1fa4006801d0b12011c8138380808f089c05f402f83ba01040ef814501c604ec02081dd00c203c43f493850702011c082802e80d3033c376402fa582016c11e84f5036600ba023c145265500be2c481710a8618f414a82748027004c01785a903ba02e40a8933f090a19d43de855729161d0a017c1dd14d612341f585a90ab2040c03081ed109e000c2a1847708f2117c0778a930f8a0d8408e84e7127a0eec4448831276608bcbdf8c3080271fa400981dd270a00bc21e843f0002011c4c2809d03ea107c99f834b04b5011e00081dd14d64d3c2a291370696) (q (ReplayFast.packedGroup 6 0x5484185963e807f1a9c15a928b2e8a165c02b8ce6802704bc03c8bd0801b004c0328061086629443f481dd0866017c006806500360c340308c7d029a04ac10b81fd0e8a2c9422c803f01f20bb40b08ad901322a1411f956a80cb01940ee975d0fd20c3403082cb00be00340348047029a04ac10b81fd07d21d1411680f900861a7c2c44069829e04740d74065847a004a02fc363025e017a031c26d0071017e91989d880030004053405d800201a200dc0010035015e000813080ab000408240538002033a028c001057d012e0008372808700041c0403d80022fba01cc0010dd900c60008410802b000417b4007800e00544a6402f80020dfa016c31b03ad008616f8030802f0d2c3a24015a09e0854857400b828a00e2003c3a710f90006017834b000200740038053005e0d343688065127a039a003c001005e0d3402886d10d9a1aac00a806b001605140a3813f00f601dc24484931fc2005c1518253004209ac505826f00462ef44ad87030582200c03a840d2856161c00393d125ae1db46a14021802a07040054017802a002c017813f052600b4149802f002a0514035834d0006000402886d1002e00841208385000d008600b8015005e051402886cd205a3fa427580a8802f00bc1a680150016124c07d81ed0526122403580030662005c02f838b076a222441080d103d6043200bc293002a002c2498489005e01ac1a6833104ca017a00ac021005e0d3400186d106621aac01e80550096005c1498015008603a4249844b015e2de41f88e71277e1f742ac8889016614b447a88b903da517c0e3846f012a0e7a00bc001005e005c02b846303a201640c4828680af1b4402b88ff005e0d34001833103da0174249852b02fa0e1c7388bec80bb00bc1a686d100ae00845004057804200bc1a680030da20cc400b81f1064e52ec231844b024a0c1c5d390630d2a31c41a2880c809700f4010802f069a1b44366911100ae5e642258065060e012a02bc6cd005e005c143846304d607b436886cd00fa015401e802f069a000c1988015092602840314055805e0d3436886cd04a60a8c02a837922210156017834d04a60a8c36886cd1a5e09ec47f82672d5900f6010802f069a531c00186d10d9a5acc00b86ab00aa00f47d08f1b1f52174431f80571099015636681e8807b51b444992c700aa085444c881700061b4400b86cd245a00f403e8fbd2aae015e1c38048807b1b4400b86cd0d564b643338f1f1e920e2401e40558da2005c36686ab1fa63eec04892d880431b4436696b300a2005c35584210016531c11483d10492099401080551f4e3eec4a4846d010e104a02ac0510da210840058229005e12641254021886210d40388d7123dd000602a802f00a21b44010859d0fda1234249806f270a021c0ee86c3246250bc00082b509362f6413c8953176900860108413030a0154017834d00661b4407340218da200bc244802100aa0d3400b834500662034b564055805e002c0a28445005e00240544053888a002a028c6d1005e0cc41a68003068a0d2c028848d0926018403781dd2eba002c0f680332a0615640008087109e0ed415a888518322f6463a805d10da0a4c5028ba680a300bc1a5834d00a6014402a800b004231e4019824c80ab01440298019005e0d34001834b17da0d146108489192e02bc0e5833119661f5c1c4950f287222049819741175e0a4c0c2806280a700bc1a68003066251ac08f4051805e0d3414c800280872d942448b708067006449e402f805e409a009c013029d00be05880e3019603ec0058449002e1b4c017800303da1d1c3a28081269e1c8437b807b00ee00cc13b8a2700865134206893d05520152021ccb300a232b2019c0810b1500be06582a3006609ec065800b0912038c035802f0642017a017c00b0892020401740338402002a017c00b0892111405880e30152162c07940178066122400b834b069a00bc019848900862d940218033091200bc24684750042024c52983310016000c0298057014a2dd202bc0191719014e558876d287e028c038815680870d1402182930d9a09ac7eb8497225d010e00c8033091a1224010858a8067010c1a580328087409c058806b0cd61b340f6826b0086124c335802f089a03a45b8821107b6080459140438016014a019c0430066005a021c66b0d9a09ac02b804300d6124c01780cb00bf2de400180e9032e2dc2021c02f0086032c01a40578066014e0218026806719ac02980570d3a0a340d581b90066124c037800b029500ce335805705261a7402992dd051a06cc017811500322ac435594670065015e1a6866b0d9a061a029c42900a61fbc1df829703b20c9c5a9819f0111014e021802f0d9a014c04784910a8615340b8930708ca5d74b94882e80a7010c15182810d9a2ef402b87350e661c84029805f01cd015e02182a30502120c5de87e7085200bc10c8b4916a6187c95889d70ec2075414582dd1bd60644bae8ff7156240240394053a60e074402940438cd61142017c6cd1a5e00bc3358489002e094c010834b03d60902017c66b0912002c12986d10de623fa00bd0270017002c00b400f88b600aa005c23d013600bc020804300ae104c00581470fce062c5de8b570986294c38f8733054202a2005c05708260d3404d802f001e02143f386d1068a0d2c102880d003a) (ReplayFast.packedGroup 6 0x3036a000400582f1053e00dc01c803b05ce00642fc8507036a010c036872c8007000c00380010012001491c4009800e000c16d80088007000c003800100a5000e006800700163d0c0078083135e09b4001400f800e002c7a187bf001600447a14007800e0d34018400780960004005826b001e1cec00380970426185413d803d259a4d9a007c00f00b20b0c011800705b600e400e830a801f0004bef800f0e7608848334011802a00e2004c0010016003400980168007002c060800900060042009d03b00360874009401580164cfc0ed80148037002c10f82210021005e005804905d60042009c2df228d003e000800b00920bcc16f8f2c800f000417a8020800300043748007001d0006003800106a600040848007001a002c20380e6801f000400e8704800f00040038031068e00c499582e7010609b416d810900163d0c06089af001d001e0038347000e0a3c0ed800b00264cfc00ad2cd1499004e000810900163d0a003c039002606d41358237067a551400582fd04a60bec91882db0002042421381ef108a20a401e8023002e23fc00393bc802700e400080130212002c7a180290f7e031c758400f8012000c00f40098016087c10e8f6312623f4a001c00b018208848d48931223d000600082c30062005400482090f7d0006004800304120034002800f00360134000401b8016080a007c00b13420bd403f40098696000c00a800b004e4cfc0078051000a0022007c003001606dc028802e801301743b394cf0829000e00a800b001e0024006800300620efc1e0802300360094927822b05061caa012c00d05e6101c01980168037003c00183430061000e004800d001e0054005828f0006006c984802d02ca006401183870712112c15a8b008047002c073401b801e002400a800d036a002cb5682f30e56005c374801a802f002c00b401b82860112004c00f05f60bf400480a8801f002c0138015051e006c007820900460b547014023801a000c0058339002240ec17a80dc8037002c3a282ff029d005e02f82210319004e005814e801f002c006803501760bcc81d400b8a460b0c01880390016004c00c8061001e0824185801a801f004c005802505b6011c035800b002e00ac161803f001d004e005801700d600ac161803f00460b6c009800f801e55aa009c023001600941618031002600e2011c2e7004a10cc11e82c30072002c020805900aa008c1858ff880830034173800b002e0b0c01c803101760bcc00dc7bf1ff1005e00582c3007200c4012800306720034009843300ba0c74a67801700b6027c17387be802f11c400d4013886608f40208a8b004613d400b801305dd009616180310072002c001803f29be01ac210802505c6087c19c8523245a09b40278a8480170d2c161800b00ae00c401c8345018e09f425e8bbc80af002c1618031007210cc1a28057046e0b4202bc031036a09aa005c00d001600141618031007205140da87bf20ce085402b82f300c5015e05b82df00ad00d61758034809f09ec901804f2055015e02b906680c70b94866405fa0a6084c79d4057842a411a028c2c300720144029c005007501460848449000a18bc31a8027051e3a0c02e829f0f7e09ac21280512c1e0d2400c89a1031e2c4a014c27b1e85006e00d96f90051013e49891328013002400d404b8696003201ec7bf007100ee1829239001900d617680b680670a0493040298606013c006402380b6010401192c080373424184800d806a00343f88bcc801b00f43ed800d006a012c1d8810d03ba0c3400d848700662edc5f281ed0d1a0cdca008367290628aa006c03d021a014c4e68889104222049818887123600ec441891310e620c4442886d10961f6c0e583b1006a0064030975d061a00340218559172a271c0198bd9176e07b435384b300e2189c330865f280e08940148223033a06840f881f70f521dfc0c080bd00ad014e01a8337061a2eda025c061006b00d40b1801500ca2fb40258bcd2792006401a805302ca0f5202ed34f000a2462029c03506ed012e147803500a62cd201ac03d00a62fb4032804b02be4f7447c888b05862f3401a89cc80972fb40258063179a01941388e70809701740318bcd17da019401e80ff2792017c55e81cf264a23e444589cd00322b6447688db009608dc98e86ef15aa381c5698149033612a456783f126e614ca031c05f00ba019c1478abc80bf2fb402f85590ab6018c034831f0eba2faa034c56700bd019600c856680bf09b401c805d00a6017c0af806701fd017e01e8bed0fb20734a3b405d85862f345f6856902ea017401993c880bb01745e68bed039200f42b4932513ba23e2029c05300322fc202ec01902c1014e161805280af039418b40538eda2f341c6808c80771a3c47583b3043624fa012c0110152009416d806b00560a7c210861724590096035800f008200ac01284d108420db401d90112286293c8ba404b80320b0c090403f84a600c2009c23b137d003663e800d0026010c09f834b069a077400d87e9061a0184291803f0622012c029928b0116166201fc23d08660d34bae87e9061a018423d925926b611f41968bbd0a8a01740b94013801a0d2c1a681b503ba006cbae830d00c231f4009806f0086052c095804b007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39142 : (runProg 6 (evenMask 217) (s39142,get4 s39142 0) p39142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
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
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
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
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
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
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h38 h70 h76 h82 h84 h88 h94 h102 h104 h106 h108 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s39142 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,(R Z6937 u70 70),(R u1 Z3 1)⟩,⟨Z960,Z4492,Z7765,Z960⟩,⟨Z1788,Z5573,Z1788,Z1788⟩,⟨Z2594,Z6416,Z2594,Z2594⟩⟩,⟨⟨Z194,Z3614,(R Z7119 u94 94),Z194⟩,⟨(R u88 Z1161 88),(R (R Z4817 u38 38) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2015,Z5762,Z2015,Z2015⟩,⟨(R Z2803 u102 102),Z6556,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z455,Z3773,Z7367,Z455⟩,⟨Z1330,Z5156,Z1330,Z1330⟩,⟨Z2212,Z6007,Z2212,Z2212⟩,⟨(R Z2988 u60 60),Z6702,(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨Z694,Z4176,Z7643,Z694⟩,⟨Z1509,(R Z5397 u106 106),Z1509,Z1509⟩,⟨(R (R Z2395 u102 102) u106 106),Z6139,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3201,Z6823,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3397,(R (R Z6989 u70 70) u94 94),(R u65 Z28 65)⟩,⟨(R u20 (R u18 Z986 18) 20),Z4550,Z7839,(R u20 (R u18 Z986 18) 20)⟩,⟨Z1818,(R (R Z5621 u38 38) u102 102),Z1818,Z1818⟩,⟨Z2647,Z6455,Z2647,Z2647⟩⟩,⟨⟨(R Z271 u38 38),Z3647,(R Z7140 u108 108),(R Z271 u38 38)⟩,⟨(R u88 Z1228 88),(R (R Z4873 u38 38) u102 102),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R (R Z5799 u38 38) u102 102) u106 106),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z2847 127),Z6588,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z512,Z3832,Z7432,Z512⟩,⟨Z1375,Z5317,Z1375,Z1375⟩,⟨(R Z2264 u12 12),(R Z6030 u70 70),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z6726 u70 70) u108 108),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4282,(R Z7680 u108 108),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5454,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2476 u40 40),Z6234,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3235 63),Z6840,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,(R Z7031 u70 70),(R u65 Z63 65)⟩,⟨Z1059,(R (R Z4602 u38 38) u102 102),Z1059,Z1059⟩,⟨Z1854,(R (R Z5679 u38 38) u102 102),Z1854,Z1854⟩,⟨(R u49 Z2707 49),(R Z6494 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3701,Z7171,(R u79 Z343 79)⟩,⟨(R Z1259 u17 17),Z5091,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2125,(R Z5843 u106 106),Z2125,Z2125⟩,⟨(R u88 Z2892 88),Z6620,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u76 Z602 76),Z3884,(R Z7567 u94 94),(R u76 Z602 76)⟩,⟨(R u76 Z1426 76),Z5341,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2329,(R Z6063 u70 70),Z2329,Z2329⟩,⟨(R u124 Z3119 124),Z6764,(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u79 Z755 79),Z4378,(R Z7703 u94 94),(R u79 Z755 79)⟩,⟨(R u88 Z1650 88),(R (R Z5523 u38 38) u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2527 113),(R Z6275 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3256 127),Z6870,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3543,Z7097,(R u65 Z127 65)⟩,⟨(R u18 Z1093 18),Z4678,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z1913,(R (R Z5722 u38 38) u102 102),Z1913,Z1913⟩,⟨Z2764,(R Z6527 u94 94),Z2764,Z2764⟩⟩,⟨⟨Z406,Z3741,Z7341,Z406⟩,⟨Z1294,Z5127,Z1294,Z1294⟩,⟨Z2146,Z5970,Z2146,Z2146⟩,⟨(R u49 Z2932 49),(R Z6674 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z645 79),Z4134,Z7602,(R u79 Z645 79)⟩,⟨Z1491,Z5369,Z1491,Z1491⟩,⟨Z2354,(R Z6094 u70 70),Z2354,Z2354⟩,⟨(R u127 Z3162 127),Z6789,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4432,(R Z7730 u94 94),(R u79 Z793 79)⟩,⟨Z1736,Z5547,Z1736,Z1736⟩,⟨(R u49 Z2543 49),Z6316,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3292 127),(R Z6891 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3352,(R (R Z6960 u70 70) u94 94),(R u1 Z9 1)⟩,⟨(R Z965 u84 84),Z4510,(R Z7782 u108 108),(R Z965 u84 84)⟩,⟨Z1797,Z5581,Z1797,Z1797⟩,⟨(R u49 Z2608 49),(R Z6431 u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3618,(R Z7124 u94 94),(R u65 Z232 65)⟩,⟨Z1168,Z4825,Z1168,Z1168⟩,⟨(R u104 Z2062 104),(R Z5773 u106 106),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u63 Z2808 63),Z6562,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z480 u12 12),Z3810,(R Z7388 u108 108),(R Z480 u12 12)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5160 u38 38) u102 102),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2231,(R Z6012 u108 108),Z2231,Z2231⟩,⟨(R u124 Z2992 124),Z6707,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4260,Z7648,(R (R Z718 u70 70) u94 94)⟩,⟨Z1513,Z5407,Z1513,Z1513⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6150 u108 108),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3214,Z6827,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3418,(R (R Z6996 u70 70) u108 108),(R u65 Z32 65)⟩,⟨Z1025,Z4568,(R Z7846 u108 108),Z1025⟩,⟨Z1826,(R (R Z5654 u38 38) u102 102),Z1826,Z1826⟩,⟨(R Z2668 u60 60),Z6464,(R Z2668 u60 60),(R Z2668 u60 60)⟩⟩,⟨⟨(R u15 Z302 15),Z3663,Z7151,(R u15 Z302 15)⟩,⟨(R u88 Z1232 88),Z5075,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2084,(R (R Z5804 u38 38) u102 102),Z2084,Z2084⟩,⟨Z2855,Z6595,Z2855,Z2855⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3848,(R Z7441 u94 94),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1389,Z5327,Z1389,Z1389⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z6040 u70 70),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u127 Z3057 127),(R Z6730 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4296,Z7685,(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5469,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u104 Z2494 104),Z6248,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3241 63),Z6846,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z88,Z3508,Z7056,Z88⟩,⟨Z1070,(R (R Z4610 u38 38) u102 102),Z1070,Z1070⟩,⟨(R u104 Z1863 104),Z5706,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2727 113),(R Z6503 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z353,Z3716,Z7299,Z353⟩,⟨Z1265,Z5104,Z1265,Z1265⟩,⟨(R Z2133 u106 106),(R Z5849 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u104 Z2899 104),(R Z6654 u108 108),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u76 Z612 76),Z3978,Z7577,(R u76 Z612 76)⟩,⟨(R u124 Z1433 124),Z5348,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2339,(R Z6071 u70 70),Z2339,Z2339⟩,⟨(R u124 (R Z3123 u108 108) 124),Z6771,(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4388 u38 38) u102 102),(R (R Z7718 u94 94) u108 108),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5531,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),Z6283,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3260 127),(R Z6875 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z139,Z3561,Z7106,Z139⟩,⟨(R u88 Z1106 88),Z4710,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R Z1922 u102 102),(R Z5734 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2778 u38 38),Z6535,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u1 Z420 1),Z3749,(R Z7345 u94 94),(R u1 Z420 1)⟩,⟨Z1298,Z5132,Z1298,Z1298⟩,⟨Z2150,(R Z5985 u94 94),Z2150,Z2150⟩,⟨(R u113 Z2947 113),(R Z6679 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z656 79),Z4144,(R Z7626 u108 108),(R u79 Z656 79)⟩,⟨(R Z1495 u94 94),(R Z5375 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2361,(R Z6100 u70 70),Z2361,Z2361⟩,⟨(R u127 Z3166 127),Z6806,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4450,Z7739,(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5553 u38 38) u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2547 49),Z6335,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z6899 u70 70),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,(R Z6976 u70 70),(R u65 Z20 65)⟩,⟨(R u20 (R u18 Z972 18) 20),(R (R Z4519 u38 38) u102 102),(R Z7789 u108 108),(R u20 (R u18 Z972 18) 20)⟩,⟨Z1801,Z5597,Z1801,Z1801⟩,⟨(R u113 Z2623 113),Z6440,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3633,Z7128,(R u65 Z239 65)⟩,⟨(R u88 Z1211 88),(R (R Z4850 u38 38) u102 102),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u104 Z2066 104),(R (R (R Z5789 u38 38) u102 102) u106 106),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z2821 63),Z6567,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z484,Z3817,Z7395,Z484⟩,⟨Z1355,(R Z5173 u106 106),Z1355,Z1355⟩,⟨(R Z2238 u108 108),Z6019,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3004 124),(R Z6713 u70 70),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4268,(R Z7655 u108 108),(R (R Z722 u70 70) u94 94)⟩,⟨Z1517,Z5420,Z1517,Z1517⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6156,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3224,(R Z6831 u94 94),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3456,(R Z7006 u70 70),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1046 u17 17),Z4588,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1833,(R (R Z5663 u38 38) u102 102),Z1833,Z1833⟩,⟨(R u124 Z2684 124),(R Z6476 u108 108),(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨(R u15 Z317 15),Z3670,Z7161,(R u15 Z317 15)⟩,⟨Z1236,(R (R Z5079 u38 38) u102 102),Z1236,Z1236⟩,⟨Z2102,(R (R Z5811 u38 38) u102 102),Z2102,Z2102⟩,⟨(R Z2881 u24 24),Z6608,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z550 79),Z3866,(R Z7448 u108 108),(R u79 Z550 79)⟩,⟨Z1394,(R (R Z5331 u38 38) u102 102),Z1394,Z1394⟩,⟨Z2304,(R Z6052 u70 70),Z2304,Z2304⟩,⟨(R u124 Z3099 124),(R Z6737 u94 94),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4334 u38 38) u102 102),(R (R Z7692 u94 94) u108 108),(R u79 Z747 79)⟩,⟨Z1606,(R (R Z5478 u38 38) u102 102),Z1606,Z1606⟩,⟨(R u49 Z2510 49),Z6255,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3248 127),(R Z6851 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3522,(R Z7063 u108 108),(R u1 Z101 1)⟩,⟨Z1075,Z4628,Z1075,Z1075⟩,⟨Z1886,Z5712,Z1886,Z1886⟩,⟨(R u113 Z2738 113),(R (R Z6515 u94 94) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3726,(R Z7327 u108 108),(R (R Z376 u24 24) u40 40)⟩,⟨Z1282,(R Z5108 u106 106),Z1282,Z1282⟩,⟨Z2138,(R Z5935 u108 108),Z2138,Z2138⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6662,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R Z4014 u38 38) u102 102),(R Z7584 u94 94),(R (R u76 Z616 76) u108 108)⟩,⟨Z1452,(R (R Z5354 u38 38) u102 102),Z1452,Z1452⟩,⟨Z2343,(R (R Z6082 u70 70) u108 108),Z2343,Z2343⟩,⟨(R u63 Z3127 63),Z6776,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4408,(R Z7722 u94 94),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5536,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),Z6292,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3264,Z6879,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3578,Z7110,(R u20 Z160 20)⟩,⟨Z1142,Z4757,Z1142,Z1142⟩,⟨(R Z2001 u40 40),(R (R Z5753 u38 38) u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2788,Z6540,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z437 65),Z3760,(R Z7350 u94 94),(R u65 Z437 65)⟩,⟨Z1304,Z5138,Z1304,Z1304⟩,⟨Z2154,Z5990,Z2154,Z2154⟩,⟨(R u113 Z2956 113),(R Z6686 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4155 u38 38) u102 102),(R Z7633 u94 94),(R u79 Z660 79)⟩,⟨Z1501,(R (R Z5382 u38 38) u102 102),Z1501,Z1501⟩,⟨(R Z2370 u38 38),Z6112,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3190,Z6812,Z3190,Z3190⟩⟩,⟨⟨Z917,Z4460,(R Z7754 u108 108),Z917⟩,⟨Z1765,(R (R Z5558 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6340,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u127 Z3300 127),(R Z6920 u70 70),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3392,(R Z6980 u70 70),(R u65 Z24 65)⟩,⟨(R u20 Z979 20),Z4530,(R Z7833 u108 108),(R u20 Z979 20)⟩,⟨Z1813,(R (R Z5608 u38 38) u102 102),Z1813,Z1813⟩,⟨(R u113 Z2634 113),Z6448,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z261,Z3641,Z7134,Z261⟩,⟨(R u88 Z1218 88),(R Z4861 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u104 Z2076 104),(R (R Z5795 u38 38) u102 102),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2837 127),Z6580,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u76 Z496 76),Z3828,(R Z7423 u94 94),(R u76 Z496 76)⟩,⟨Z1366,Z5313,Z1366,Z1366⟩,⟨Z2244,Z6024,Z2244,Z2244⟩,⟨Z3018,(R (R Z6720 u70 70) u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z730 15),Z4276,Z7674,(R u15 Z730 15)⟩,⟨Z1521,(R Z5424 u106 106),Z1521,Z1521⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6163,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3228 u94 94),(R Z6836 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,(R (R Z7027 u70 70) u108 108),(R u1 Z42 1)⟩,⟨Z1052,(R (R (R Z4595 u38 38) u102 102) u106 106),Z1052,Z1052⟩,⟨(R u104 Z1845 104),(R (R (R Z5673 u38 38) u102 102) u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2696 u84 84),Z6484,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u79 Z334 79),Z3686,(R Z7165 u108 108),(R u79 Z334 79)⟩,⟨Z1242,Z5084,Z1242,Z1242⟩,⟨Z2108,Z5823,Z2108,Z2108⟩,⟨(R (R Z2885 u24 24) u40 40),Z6615,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z557 79),Z3878,Z7459,(R u79 Z557 79)⟩,⟨(R u20 Z1405 20),Z5336,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2321,(R (R Z6058 u70 70) u94 94),Z2321,Z2321⟩,⟨(R u124 Z3110 124),Z6744,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u79 Z751 79),Z4370,(R Z7696 u94 94),(R u79 Z751 79)⟩,⟨Z1629,(R Z5514 u106 106),Z1629,Z1629⟩,⟨(R u49 Z2518 49),Z6264,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3252 127),(R Z6858 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3538,(R Z7071 u94 94),(R u65 Z116 65)⟩,⟨(R u18 Z1083 18),(R Z4654 u106 106),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R Z1896 u38 38),(R (R (R Z5718 u38 38) u102 102) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2745 113),(R Z6520 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3732,Z7337,(R u88 Z385 88)⟩,⟨Z1287,Z5114,Z1287,Z1287⟩,⟨Z2142,Z5958,Z2142,Z2142⟩,⟨(R u49 Z2920 49),Z6668,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z621 15),Z4036,Z7588,(R u15 Z621 15)⟩,⟨Z1465,Z5363,Z1465,Z1465⟩,⟨Z2348,(R Z6088 u70 70),Z2348,Z2348⟩,⟨(R u127 Z3151 127),(R Z6782 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4420,(R (R Z7726 u94 94) u108 108),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1726,(R (R Z5542 u38 38) u102 102),Z1726,Z1726⟩,⟨(R u113 Z2539 113),Z6310,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3272 63),(R Z6885 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3595,Z7115,(R u76 Z178 76)⟩,⟨(R Z1154 u24 24),(R (R Z4790 u38 38) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2007 104),(R (R Z5757 u38 38) u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2797,(R Z6550 u108 108),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z447 65),Z3764,Z7356,(R u65 Z447 65)⟩,⟨(R u18 Z1308 18),Z5143,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2191,Z5995,Z2191,Z2191⟩,⟨Z2972,Z6692,Z2972,Z2972⟩⟩,⟨⟨Z689,(R Z4164 u106 106),(R Z7639 u94 94),Z689⟩,⟨Z1505,(R (R Z5386 u38 38) u102 102),Z1505,Z1505⟩,⟨Z2377,Z6131,Z2377,Z2377⟩,⟨Z3197,(R Z6818 u94 94),Z3197,Z3197⟩⟩,⟨⟨Z934,Z4476,(R Z7759 u108 108),Z934⟩,⟨Z1783,(R Z5567 u106 106),Z1783,Z1783⟩,⟨(R u113 Z2572 113),(R Z6408 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3320,(R Z6931 u70 70),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3326,(R (R Z6941 u70 70) u108 108),(R u1 Z4 1)⟩,⟨Z961,Z4498,Z7766,Z961⟩,⟨Z1789,Z5574,Z1789,Z1789⟩,⟨(R u49 Z2597 49),Z6420,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3615,(R Z7120 u94 94),(R u1 Z200 1)⟩,⟨(R u88 Z1162 88),(R Z4819 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2016,(R Z5768 u106 106),Z2016,Z2016⟩,⟨(R Z2804 u102 102),Z6558,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z459,Z3774,Z7384,Z459⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5157 u38 38) u102 102),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2214,Z6008,Z2214,Z2214⟩,⟨(R Z2989 u60 60),Z6703,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨Z695,Z4178,Z7644,Z695⟩,⟨Z1510,(R Z5399 u106 106),Z1510,Z1510⟩,⟨(R (R Z2396 u102 102) u106 106),Z6140,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3208,(R Z6824 u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3399,(R (R Z6990 u70 70) u94 94),(R u65 Z29 65)⟩,⟨(R u20 Z990 20),(R (R Z4554 u38 38) u102 102),Z7841,(R u20 Z990 20)⟩,⟨Z1820,(R Z5634 u106 106),Z1820,Z1820⟩,⟨(R u20 Z2654 20),Z6456,(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨(R Z272 u38 38),Z3651,Z7142,(R Z272 u38 38)⟩,⟨(R u88 (R Z1229 u84 84) 88),Z4890,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u104 Z2081 104),(R (R (R Z5801 u38 38) u102 102) u106 106),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u127 Z2849 127),Z6590,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z524 15),Z3842,(R Z7434 u94 94),(R u15 Z524 15)⟩,⟨Z1376,(R (R Z5318 u38 38) u102 102),Z1376,Z1376⟩,⟨(R (R Z2265 u12 12) u60 60),(R Z6031 u70 70),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6727 u70 70),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4284,(R Z7681 u108 108),(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5455 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2477,Z6242,Z2477,Z2477⟩,⟨(R u63 Z3237 63),Z6842,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3493,(R Z7034 u70 70),(R u65 Z65 65)⟩,⟨Z1063,(R (R Z4604 u38 38) u102 102),Z1063,Z1063⟩,⟨(R u104 Z1856 104),(R Z5689 u106 106),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2713 49),(R Z6495 u94 94),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3703,Z7172,(R u79 Z344 79)⟩,⟨(R Z1260 u17 17),(R (R Z5093 u38 38) u102 102),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2128,(R Z5844 u106 106),Z2128,Z2128⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6623,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u76 Z603 76),Z3885,Z7572,(R u76 Z603 76)⟩,⟨(R u124 Z1427 124),Z5342,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2330,(R Z6064 u70 70),Z2330,Z2330⟩,⟨(R u124 (R Z3120 u108 108) 124),Z6767,(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u79 Z757 79),Z4384,(R Z7704 u94 94),(R u79 Z757 79)⟩,⟨(R Z1655 u94 94),(R Z5525 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2528 113),(R Z6276 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3257 127),Z6871,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3553,Z7098,(R u65 Z128 65)⟩,⟨(R u18 Z1094 18),Z4680,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R Z1918 u102 102),(R (R Z5724 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2768,(R Z6528 u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z408 1),Z3742,Z7342,(R u1 Z408 1)⟩,⟨Z1295,Z5128,Z1295,Z1295⟩,⟨Z2147,Z5978,Z2147,Z2147⟩,⟨(R u113 Z2940 113),(R Z6675 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z646 79),Z4136,Z7604,(R u79 Z646 79)⟩,⟨Z1492,Z5372,Z1492,Z1492⟩,⟨Z2355,(R Z6095 u70 70),Z2355,Z2355⟩,⟨(R u127 Z3163 127),Z6790,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4434 u38 38) u102 102),(R Z7731 u94 94),(R u79 Z794 79)⟩,⟨(R Z1737 u38 38),Z5550,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2544 49),Z6319,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3293 127),(R Z6895 u70 70),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3353,(R Z6970 u70 70),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),Z4512,Z7784,(R Z966 u84 84)⟩,⟨Z1798,Z5583,Z1798,Z1798⟩,⟨(R u49 Z2610 49),(R Z6432 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3619,(R Z7125 u94 94),(R u65 Z233 65)⟩,⟨Z1171,Z4834,Z1171,Z1171⟩,⟨(R u104 Z2063 104),Z5774,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z2811 63),Z6563,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z481 u12 12),Z3813,(R Z7389 u108 108),(R Z481 u12 12)⟩,⟨Z1341,(R (R Z5161 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2235,Z6015,Z2235,Z2235⟩,⟨(R u124 Z2995 124),Z6708,(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R Z719 u70 70),Z4262,Z7649,(R Z719 u70 70)⟩,⟨Z1514,Z5411,Z1514,Z1514⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6151 u108 108),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3215,Z6828,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3420,(R Z6998 u70 70),(R u65 Z34 65)⟩,⟨Z1037,Z4572,(R Z7847 u108 108),Z1037⟩,⟨Z1827,(R Z5656 u106 106),Z1827,Z1827⟩,⟨(R u124 Z2678 124),Z6472,(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨(R u15 Z305 15),Z3665,(R Z7158 u108 108),(R u15 Z305 15)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5076,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2086,(R (R Z5806 u38 38) u102 102),Z2086,Z2086⟩,⟨Z2859,Z6599,Z2859,Z2859⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3849,(R Z7442 u94 94),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1390,Z5328,Z1390,Z1390⟩,⟨Z2295,(R Z6042 u70 70),Z2295,Z2295⟩,⟨(R u127 Z3061 127),Z6732,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4298,Z7686,(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5474 u38 38) u102 102) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u104 Z2495 104),(R Z6250 u94 94),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3244 63),Z6847,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3510,(R Z7057 u94 94),(R u1 Z90 1)⟩,⟨Z1071,(R (R Z4612 u38 38) u102 102),Z1071,Z1071⟩,⟨(R Z1868 u108 108),(R (R Z5708 u38 38) u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2731 113),(R Z6504 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z354,Z3718,Z7304,Z354⟩,⟨Z1268,Z5105,Z1268,Z1268⟩,⟨(R Z2134 u106 106),(R Z5851 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u88 Z2900 88),(R Z6655 u108 108),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4000,(R Z7578 u94 94),(R (R u76 Z613 76) u108 108)⟩,⟨(R u124 (R u76 Z1436 76) 124),Z5351,(R u124 (R u76 Z1436 76) 124),(R u124 (R u76 Z1436 76) 124)⟩,⟨Z2340,(R Z6078 u70 70),Z2340,Z2340⟩,⟨Z3124,Z6773,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z766 15),(R Z4396 u106 106),(R Z7719 u94 94),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5532,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),Z6286,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3261 127),(R Z6876 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z141,Z3572,(R Z7107 u94 94),Z141⟩,⟨(R (R (R Z1127 u70 70) u82 82) u94 94),Z4712,(R (R (R Z1127 u70 70) u82 82) u94 94),(R (R (R Z1127 u70 70) u82 82) u94 94)⟩,⟨Z1923,(R Z5737 u106 106),Z1923,Z1923⟩,⟨(R Z2779 u38 38),Z6536,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u1 Z423 1),Z3756,(R Z7347 u94 94),(R u1 Z423 1)⟩,⟨(R u18 Z1299 18),Z5134,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2151,(R Z5986 u94 94),Z2151,Z2151⟩,⟨(R u113 Z2952 113),(R Z6680 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z657 79),Z4146,Z7629,(R u79 Z657 79)⟩,⟨(R Z1496 u94 94),Z5376,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2364,Z6106,Z2364,Z2364⟩,⟨Z3175,(R Z6807 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u20 (R u18 Z875 18) 20),Z4454,Z7740,(R u20 (R u18 Z875 18) 20)⟩,⟨(R Z1761 u102 102),(R (R Z5554 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6336,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z6900 u70 70),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,(R (R Z6977 u70 70) u108 108),(R u65 Z21 65)⟩,⟨(R u20 (R u18 Z973 18) 20),(R (R Z4520 u38 38) u102 102),(R Z7790 u108 108),(R u20 (R u18 Z973 18) 20)⟩,⟨Z1808,Z5598,Z1808,Z1808⟩,⟨(R u113 Z2624 113),Z6443,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3635,Z7131,(R Z244 u70 70)⟩,⟨(R u88 Z1212 88),Z4855,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u104 Z2073 104),(R (R Z5790 u38 38) u102 102),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u63 Z2824 63),Z6568,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z485 u12 12),Z3823,Z7396,(R Z485 u12 12)⟩,⟨Z1356,(R Z5177 u106 106),Z1356,Z1356⟩,⟨(R Z2240 u108 108),Z6020,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3006 124),(R Z6715 u70 70),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4270,Z7657,(R (R Z723 u70 70) u94 94)⟩,⟨Z1518,Z5421,Z1518,Z1518⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6158,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3225 u94 94),(R Z6833 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3458,(R Z7007 u70 70),(R u1 Z39 1)⟩,⟨(R Z1048 u17 17),(R (R Z4590 u38 38) u102 102),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1834,(R Z5665 u106 106),Z1834,Z1834⟩,⟨Z2685,Z6480,Z2685,Z2685⟩⟩,⟨⟨(R u15 Z320 15),Z3680,Z7162,(R u15 Z320 15)⟩,⟨Z1238,(R Z5081 u106 106),Z1238,Z1238⟩,⟨Z2104,(R (R Z5813 u38 38) u102 102),Z2104,Z2104⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6610 u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z551 79),Z3868,Z7450,(R u79 Z551 79)⟩,⟨Z1395,Z5332,Z1395,Z1395⟩,⟨Z2316,(R Z6054 u70 70),Z2316,Z2316⟩,⟨(R u124 Z3101 124),Z6738,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4336 u38 38) u102 102),(R Z7693 u94 94),(R u79 Z748 79)⟩,⟨Z1622,Z5509,Z1622,Z1622⟩,⟨(R u49 Z2511 49),Z6256,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3249 127),Z6853,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3524,Z7065,(R u1 Z104 1)⟩,⟨Z1076,Z4636,Z1076,Z1076⟩,⟨(R Z1892 u38 38),Z5713,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2739 113),(R (R Z6516 u94 94) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3727,Z7331,(R (R Z377 u24 24) u40 40)⟩,⟨Z1283,Z5109,Z1283,Z1283⟩,⟨Z2139,(R Z5954 u70 70),Z2139,Z2139⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6663,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R (R Z4016 u38 38) u102 102),(R Z7585 u94 94),(R (R u76 Z617 76) u108 108)⟩,⟨Z1454,(R Z5356 u106 106),Z1454,Z1454⟩,⟨Z2344,(R (R Z6083 u70 70) u108 108),Z2344,Z2344⟩,⟨(R u63 Z3128 63),Z6777,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4410,(R (R Z7723 u94 94) u108 108),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5538,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2536 113),Z6300,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3266 63),Z6881,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3589,Z7112,(R Z163 u12 12)⟩,⟨Z1145,(R (R Z4759 u38 38) u102 102),Z1145,Z1145⟩,⟨(R Z2002 u40 40),(R (R (R Z5754 u38 38) u102 102) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2790,Z6546,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z440 65),Z3761,(R Z7351 u94 94),(R u65 Z440 65)⟩,⟨(R u18 Z1305 18),(R (R Z5139 u38 38) u102 102),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2155,Z5991,Z2155,Z2155⟩,⟨(R u113 Z2958 113),(R Z6687 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z669,(R (R Z4156 u38 38) u102 102),(R Z7634 u94 94),Z669⟩,⟨Z1502,(R (R (R Z5383 u38 38) u102 102) u106 106),Z1502,Z1502⟩,⟨Z2371,Z6124,Z2371,Z2371⟩,⟨Z3194,(R Z6813 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u20 Z922 20),Z4466,Z7755,(R u20 Z922 20)⟩,⟨Z1770,(R Z5559 u106 106),Z1770,Z1770⟩,⟨(R u113 Z2568 113),Z6344,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3317,(R (R Z6921 u70 70) u94 94),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3393,(R (R Z6986 u70 70) u94 94),(R u65 Z25 65)⟩,⟨(R u20 Z980 20),Z4534,(R Z7834 u108 108),(R u20 Z980 20)⟩,⟨Z1814,(R Z5610 u106 106),Z1814,Z1814⟩,⟨(R u113 Z2635 113),(R Z6451 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z268,Z3642,Z7135,Z268⟩,⟨(R u88 Z1222 88),Z4864,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R (R Z5796 u38 38) u102 102) u106 106),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u127 Z2840 127),(R Z6583 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u76 Z497 76),Z3829,Z7424,(R u76 Z497 76)⟩,⟨Z1369,Z5314,Z1369,Z1369⟩,⟨Z2247,Z6026,Z2247,Z2247⟩,⟨(R u63 Z3036 63),(R Z6721 u70 70),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4278 u38 38) u102 102),Z7677,(R u15 Z731 15)⟩,⟨Z1522,Z5427,Z1522,Z1522⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6164,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3229 u94 94),(R Z6837 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3467,(R (R Z7028 u70 70) u108 108),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1053,(R (R (R Z4596 u38 38) u102 102) u106 106),Z1053,Z1053⟩,⟨Z1848,(R (R Z5674 u38 38) u102 102),Z1848,Z1848⟩,⟨Z2700,Z6488,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z335 79),Z3688,(R Z7166 u108 108),(R u79 Z335 79)⟩,⟨Z1247,Z5087,Z1247,Z1247⟩,⟨Z2109,Z5824,Z2109,Z2109⟩,⟨Z2886,Z6616,Z2886,Z2886⟩⟩,⟨⟨(R u76 Z593 76),Z3879,(R Z7479 u108 108),(R u76 Z593 76)⟩,⟨Z1421,Z5337,Z1421,Z1421⟩,⟨Z2326,(R (R Z6059 u70 70) u94 94),Z2326,Z2326⟩,⟨(R u124 Z3112 124),Z6745,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u79 Z752 79),Z4372,(R Z7697 u94 94),(R u79 Z752 79)⟩,⟨(R Z1630 u24 24),Z5520,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6270,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3253 127),Z6860,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3539,Z7081,(R u65 Z117 65)⟩,⟨Z1084,(R Z4658 u106 106),Z1084,Z1084⟩,⟨Z1897,(R (R Z5719 u38 38) u102 102),Z1897,Z1897⟩,⟨Z2750,(R Z6521 u94 94),Z2750,Z2750⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3733,(R Z7338 u108 108),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1288,Z5115,Z1288,Z1288⟩,⟨Z2143,Z5959,Z2143,Z2143⟩,⟨(R u49 Z2921 49),Z6670,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z622 15),Z4040,(R Z7592 u108 108),(R u15 Z622 15)⟩,⟨Z1470,(R (R Z5364 u38 38) u102 102),Z1470,Z1470⟩,⟨Z2349,(R Z6090 u70 70),Z2349,Z2349⟩,⟨(R u127 Z3152 127),Z6783,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4422,(R Z7727 u94 94),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1733 u38 38),(R Z5544 u106 106),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2540 113),Z6311,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3273 63),(R Z6886 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3601,Z7116,(R u76 Z182 76)⟩,⟨(R u88 Z1156 88),Z4795,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z2009 104),(R (R Z5758 u38 38) u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2800 u102 102),(R Z6551 u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z449 65),Z3765,(R Z7357 u108 108),(R u65 Z449 65)⟩,⟨Z1317,Z5144,Z1317,Z1317⟩,⟨Z2197,Z5996,Z2197,Z2197⟩,⟨Z2984,Z6695,Z2984,Z2984⟩⟩,⟨⟨Z690,Z4168,(R Z7640 u94 94),Z690⟩,⟨Z1506,(R (R Z5387 u38 38) u102 102),Z1506,Z1506⟩,⟨Z2378,Z6132,Z2378,Z2378⟩,⟨Z3198,Z6819,Z3198,Z3198⟩⟩,⟨⟨Z935,(R (R Z4478 u38 38) u102 102),(R Z7760 u108 108),Z935⟩,⟨Z1785,(R Z5568 u106 106),Z1785,Z1785⟩,⟨(R u113 Z2573 113),Z6410,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3321,(R Z6934 u70 70),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,(R Z6943 u70 70),(R u1 Z5 1)⟩,⟨Z962,Z4500,Z7767,Z962⟩,⟨Z1791,Z5576,Z1791,Z1791⟩,⟨(R u49 Z2598 49),Z6428,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3616,(R Z7122 u94 94),(R u1 Z201 1)⟩,⟨(R u88 Z1165 88),Z4820,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2029,(R Z5769 u106 106),Z2029,Z2029⟩,⟨(R Z2805 u102 102),Z6559,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z465,Z3793,Z7385,Z465⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R (R Z5158 u38 38) u102 102) u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2229,(R Z6010 u108 108),Z2229,Z2229⟩,⟨Z2990,Z6704,Z2990,Z2990⟩⟩,⟨⟨Z704,Z4186,Z7646,Z704⟩,⟨Z1511,(R Z5402 u106 106),Z1511,Z1511⟩,⟨(R Z2397 u106 106),Z6147,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3209,Z6825,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3412,(R (R Z6991 u70 70) u94 94),(R u65 Z30 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R (R Z4556 u38 38) u102 102),(R Z7843 u108 108),(R (R u20 Z995 20) u24 24)⟩,⟨Z1821,(R Z5637 u106 106),Z1821,Z1821⟩,⟨(R u20 Z2660 20),Z6460,(R u20 Z2660 20),(R u20 Z2660 20)⟩⟩,⟨⟨(R Z273 u38 38),Z3652,Z7144,(R Z273 u38 38)⟩,⟨(R u88 (R Z1230 u84 84) 88),Z4900,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R Z5802 u38 38) u102 102),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u127 Z2850 127),Z6591,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z530 15),Z3843,(R (R Z7439 u94 94) u108 108),(R u15 Z530 15)⟩,⟨Z1381,(R Z5320 u106 106),Z1381,Z1381⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z6032 u70 70),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6728 u70 70),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4288 u106 106),Z7682,(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5463,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2478 u40 40),Z6244,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3238 63),(R Z6843 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3495,(R Z7035 u70 70),(R u65 Z70 65)⟩,⟨Z1064,(R (R Z4606 u38 38) u102 102),Z1064,Z1064⟩,⟨(R u104 Z1857 104),(R Z5692 u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2718 49),(R Z6496 u94 94),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3704,(R Z7296 u94 94),(R u79 Z346 79)⟩,⟨Z1262,Z5102,Z1262,Z1262⟩,⟨(R Z2130 u106 106),(R Z5846 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u104 Z2897 104),Z6627,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u76 Z605 76),Z3886,(R Z7573 u108 108),(R u76 Z605 76)⟩,⟨(R u124 (R u76 Z1430 76) 124),(R (R Z5343 u38 38) u102 102),(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨Z2331,(R Z6067 u70 70),Z2331,Z2331⟩,⟨(R u124 (R Z3121 u108 108) 124),(R Z6768 u94 94),(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4386 u38 38) u102 102),(R (R Z7707 u94 94) u108 108),(R u15 Z760 15)⟩,⟨Z1659,Z5526,Z1659,Z1659⟩,⟨(R u113 Z2529 113),Z6280,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3258 127),Z6873,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3559,(R Z7102 u108 108),(R u65 Z129 65)⟩,⟨(R u18 Z1095 18),Z4692,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R Z1919 u102 102),(R Z5732 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2776 u38 38),(R Z6531 u94 94),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u1 Z414 1),Z3745,(R Z7343 u94 94),(R u1 Z414 1)⟩,⟨(R u18 Z1296 18),(R (R Z5129 u38 38) u102 102),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2148,Z5982,Z2148,Z2148⟩,⟨(R u113 Z2943 113),(R Z6676 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z647 79),Z4138,(R Z7623 u108 108),(R u79 Z647 79)⟩,⟨Z1493,(R (R Z5373 u38 38) u102 102),Z1493,Z1493⟩,⟨Z2358,(R Z6098 u70 70),Z2358,Z2358⟩,⟨(R u127 Z3164 127),Z6791,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4436 u38 38) u102 102),(R Z7736 u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1754,(R (R Z5551 u38 38) u102 102),Z1754,Z1754⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6330 u108 108),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3294 127),(R (R Z6896 u70 70) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3357,(R (R Z6971 u70 70) u94 94),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z967 u84 84),Z4516,Z7786,(R Z967 u84 84)⟩,⟨Z1799,Z5587,Z1799,Z1799⟩,⟨(R u113 Z2621 113),Z6436,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3620,(R Z7126 u94 94),(R u65 Z237 65)⟩,⟨Z1181,Z4838,Z1181,Z1181⟩,⟨(R u104 Z2064 104),Z5775,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z2814 63),Z6564,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z482 u12 12),Z3814,(R Z7391 u108 108),(R Z482 u12 12)⟩,⟨Z1343,(R (R Z5162 u38 38) u102 102),Z1343,Z1343⟩,⟨(R Z2236 u108 108),Z6016,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2998,Z6711,Z2998,Z2998⟩⟩,⟨⟨(R Z720 u94 94),Z4264,Z7650,(R Z720 u94 94)⟩,⟨Z1515,Z5414,Z1515,Z1515⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6152 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3217,(R Z6829 u94 94),Z3217,Z3217⟩⟩⟩,⟨⟨⟨Z35,Z3451,(R Z6999 u70 70),Z35⟩,⟨(R Z1044 u17 17),Z4576,Z7852,(R Z1044 u17 17)⟩,⟨Z1828,Z5659,Z1828,Z1828⟩,⟨Z2679,(R Z6473 u108 108),Z2679,Z2679⟩⟩,⟨⟨(R u15 Z308 15),Z3666,Z7159,(R u15 Z308 15)⟩,⟨(R u88 (R Z1234 u84 84) 88),Z5077,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2095,(R (R Z5807 u38 38) u102 102),Z2095,Z2095⟩,⟨Z2860,Z6600,Z2860,Z2860⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3854,(R Z7443 u94 94),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1392,Z5329,Z1392,Z1392⟩,⟨Z2300,(R Z6043 u70 70),Z2300,Z2300⟩,⟨(R u127 Z3062 127),Z6735,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4310,(R Z7688 u94 94),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5475 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2503 u108 108),(R Z6252 u94 94),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3245 63),Z6848,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3517,Z7058,(R u1 Z91 1)⟩,⟨Z1072,(R (R Z4618 u38 38) u102 102),Z1072,Z1072⟩,⟨Z1871,(R Z5710 u106 106),Z1871,Z1871⟩,⟨(R u113 Z2732 113),(R Z6512 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z364,Z3719,(R Z7321 u94 94),Z364⟩,⟨Z1273,(R (R Z5106 u38 38) u102 102),Z1273,Z1273⟩,⟨Z2135,Z5853,Z2135,Z2135⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6656 u108 108),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4004,(R Z7582 u94 94),(R (R u76 Z614 76) u108 108)⟩,⟨(R u124 (R u76 Z1439 76) 124),Z5352,(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,⟨Z2341,(R Z6079 u70 70),Z2341,Z2341⟩,⟨(R u63 Z3125 63),(R Z6774 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4400,(R Z7720 u94 94),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5533 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2533 113),Z6290,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3262 127),(R Z6877 u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3575,Z7108,(R u20 Z147 20)⟩,⟨Z1129,Z4720,Z1129,Z1129⟩,⟨Z1977,Z5743,Z1977,Z1977⟩,⟨Z2781,Z6538,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z426 1),Z3758,(R (R Z7348 u94 94) u108 108),(R u1 Z426 1)⟩,⟨(R u18 Z1302 18),Z5135,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2152,(R Z5987 u94 94),Z2152,Z2152⟩,⟨(R u113 Z2953 113),(R Z6682 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z658 79),Z4152,Z7631,(R u79 Z658 79)⟩,⟨(R Z1497 u94 94),Z5378,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2367,Z6108,Z2367,Z2367⟩,⟨Z3177,Z6808,Z3177,Z3177⟩⟩,⟨⟨(R u20 (R u18 Z878 18) 20),Z4456,(R Z7743 u108 108),(R u20 (R u18 Z878 18) 20)⟩,⟨(R Z1762 u106 106),(R (R Z5555 u38 38) u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2549 49),Z6338,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3298 127),(R Z6917 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,(R Z6978 u70 70),(R u65 Z22 65)⟩,⟨(R u20 (R u18 Z974 18) 20),Z4522,Z7794,(R u20 (R u18 Z974 18) 20)⟩,⟨Z1810,(R (R Z5599 u38 38) u102 102),Z1810,Z1810⟩,⟨(R u113 Z2632 113),Z6444,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z249,Z3637,(R Z7132 u108 108),Z249⟩,⟨(R u88 Z1216 88),Z4858,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u104 Z2074 104),(R (R Z5791 u38 38) u102 102),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u63 Z2826 63),Z6571,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u76 Z486 76),Z3826,(R Z7412 u94 94),(R u76 Z486 76)⟩,⟨Z1357,Z5189,Z1357,Z1357⟩,⟨Z2241,Z6022,Z2241,Z2241⟩,⟨Z3009,(R Z6716 u70 70),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z726 15),Z4274,(R Z7662 u108 108),(R u15 Z726 15)⟩,⟨Z1519,(R (R Z5422 u38 38) u102 102),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6159,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3226 u94 94),(R (R Z6834 u94 94) u108 108),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,(R (R Z7022 u70 70) u108 108),(R u1 Z40 1)⟩,⟨(R Z1049 u17 17),(R (R Z4592 u38 38) u102 102),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z1838,Z5671,Z1838,Z1838⟩,⟨(R u124 Z2687 124),Z6482,(R u124 Z2687 124),(R u124 Z2687 124)⟩⟩,⟨⟨(R u79 Z328 79),Z3683,(R Z7163 u108 108),(R u79 Z328 79)⟩,⟨Z1239,Z5082,Z1239,Z1239⟩,⟨Z2105,(R (R Z5815 u38 38) u102 102),Z2105,Z2105⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6611 u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z555 79),Z3874,Z7451,(R u79 Z555 79)⟩,⟨(R u20 Z1396 20),(R Z5333 u106 106),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2318,(R Z6055 u70 70),Z2318,Z2318⟩,⟨(R u124 Z3106 124),Z6739,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u79 Z749 79),Z4340,(R Z7694 u94 94),(R u79 Z749 79)⟩,⟨(R Z1627 u24 24),Z5510,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2514 49),Z6258,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3250 127),Z6854,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z113,Z3525,Z7067,Z113⟩,⟨(R u18 Z1081 18),(R Z4650 u106 106),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R Z1893 u38 38),Z5716,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2743 113),(R Z6518 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3729,(R Z7332 u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨Z1285,Z5110,Z1285,Z1285⟩,⟨Z2140,(R Z5955 u70 70),Z2140,Z2140⟩,⟨Z2912,Z6664,Z2912,Z2912⟩⟩,⟨⟨Z618,Z4020,(R Z7586 u94 94),Z618⟩,⟨Z1456,Z5359,Z1456,Z1456⟩,⟨Z2345,(R (R Z6084 u70 70) u108 108),Z2345,Z2345⟩,⟨(R u63 Z3138 63),Z6778,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4412,(R (R Z7724 u94 94) u108 108),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5539,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),(R Z6307 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3267 63),Z6882,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3591,(R Z7113 u108 108),(R u76 Z172 76)⟩,⟨(R Z1150 u24 24),Z4764,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 Z2004 104),(R (R Z5755 u38 38) u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2792,Z6547,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z441 65),Z3762,(R Z7352 u94 94),(R u65 Z441 65)⟩,⟨(R u18 Z1306 18),(R Z5141 u106 106),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2156,Z5992,Z2156,Z2156⟩,⟨Z2961,(R Z6688 u108 108),Z2961,Z2961⟩⟩,⟨⟨Z671,Z4158,(R Z7637 u94 94),Z671⟩,⟨Z1503,(R (R Z5384 u38 38) u102 102),Z1503,Z1503⟩,⟨(R Z2372 u38 38),(R Z6128 u94 94),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3195,Z6815,Z3195,Z3195⟩⟩,⟨⟨(R u20 Z925 20),Z4468,Z7757,(R u20 Z925 20)⟩,⟨Z1771,Z5560,Z1771,Z1771⟩,⟨(R u113 Z2569 113),Z6348,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3318,(R Z6924 u70 70),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3394,(R (R (R Z6987 u70 70) u94 94) u108 108),(R u65 Z26 65)⟩,⟨(R u20 (R u18 Z984 18) 20),Z4538,(R Z7835 u108 108),(R u20 (R u18 Z984 18) 20)⟩,⟨Z1815,Z5613,Z1815,Z1815⟩,⟨(R u113 Z2636 113),(R Z6452 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3644,Z7136,(R Z269 u38 38)⟩,⟨(R u88 Z1223 88),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R (R Z5797 u38 38) u102 102) u106 106),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u127 Z2841 127),(R Z6584 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u76 Z499 76),Z3830,(R Z7429 u108 108),(R u76 Z499 76)⟩,⟨Z1370,Z5315,Z1370,Z1370⟩,⟨Z2253,Z6027,Z2253,Z2253⟩,⟨(R u63 Z3037 63),(R Z6722 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4279 u38 38) u102 102),(R Z7678 u108 108),(R u15 Z732 15)⟩,⟨Z1525,Z5430,Z1525,Z1525⟩,⟨Z2454,Z6166,Z2454,Z2454⟩,⟨(R u63 Z3232 63),(R Z6838 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3488,(R (R Z7029 u70 70) u108 108),(R u1 Z44 1)⟩,⟨Z1057,(R (R Z4598 u38 38) u102 102),Z1057,Z1057⟩,⟨(R u104 Z1850 104),(R (R Z5676 u38 38) u102 102),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2701 49),Z6491,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3697,Z7169,(R u79 Z340 79)⟩,⟨Z1248,Z5088,Z1248,Z1248⟩,⟨Z2121,(R Z5838 u106 106),Z2121,Z2121⟩,⟨(R u104 Z2888 104),Z6618,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u76 Z594 76),Z3880,(R Z7481 u108 108),(R u76 Z594 76)⟩,⟨(R u76 Z1423 76),Z5339,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2327,(R (R Z6060 u70 70) u94 94),Z2327,Z2327⟩,⟨(R u124 Z3115 124),Z6746,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u79 Z753 79),Z4374,(R (R Z7700 u94 94) u108 108),(R u79 Z753 79)⟩,⟨(R Z1631 u24 24),Z5521,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2525 113),Z6272,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),Z6861,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3540,Z7095,(R u65 Z118 65)⟩,⟨Z1085,(R Z4660 u106 106),Z1085,Z1085⟩,⟨Z1911,(R (R Z5720 u38 38) u102 102),Z1911,Z1911⟩,⟨Z2753,(R Z6522 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3735,Z7339,(R u104 (R u88 Z398 88) 104)⟩,⟨(R u18 Z1290 18),Z5116,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2144,Z5966,Z2144,Z2144⟩,⟨(R u49 Z2927 49),Z6671,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z631 15),Z4126,Z7596,(R u15 Z631 15)⟩,⟨Z1471,(R Z5366 u106 106),Z1471,Z1471⟩,⟨Z2351,(R Z6091 u70 70),Z2351,Z2351⟩,⟨(R u127 Z3153 127),Z6784,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4424,(R Z7728 u94 94),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1734 u38 38),Z5545,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2541,Z6312,Z2541,Z2541⟩,⟨(R u63 Z3274 63),(R Z6889 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3602,Z7117,(R u76 Z185 76)⟩,⟨(R u88 Z1158 88),Z4799,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2010 104),(R (R Z5760 u38 38) u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2801,(R Z6552 u108 108),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z450 65),Z3769,Z7359,(R u65 Z450 65)⟩,⟨Z1318,Z5147,Z1318,Z1318⟩,⟨Z2210,Z5998,Z2210,Z2210⟩,⟨(R Z2986 u60 60),Z6699,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z691,Z4170,(R Z7641 u94 94),Z691⟩,⟨Z1507,(R (R Z5389 u38 38) u102 102),Z1507,Z1507⟩,⟨Z2384,Z6135,Z2384,Z2384⟩,⟨Z3199,Z6820,Z3199,Z3199⟩⟩,⟨⟨Z936,(R (R Z4480 u38 38) u102 102),(R Z7761 u108 108),Z936⟩,⟨Z1786,(R Z5569 u106 106),Z1786,Z1786⟩,⟨(R u113 Z2575 113),Z6411,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3322,(R (R Z6935 u70 70) u94 94),Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3342,(R Z6944 u70 70),(R u1 Z8 1)⟩,⟨(R Z964 u84 84),Z4502,Z7768,(R Z964 u84 84)⟩,⟨Z1796,Z5577,Z1796,Z1796⟩,⟨(R u49 Z2606 49),(R Z6430 u108 108),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3617,(R (R Z7123 u94 94) u108 108),(R u1 Z213 1)⟩,⟨Z1167,Z4822,Z1167,Z1167⟩,⟨(R u104 Z2061 104),(R Z5770 u106 106),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2806,Z6560,Z2806,Z2806⟩⟩,⟨⟨Z478,Z3794,Z7387,Z478⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5159 u38 38) u102 102),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2230,(R Z6011 u108 108),Z2230,Z2230⟩,⟨(R Z2991 u60 60),Z6706,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨Z710,Z4258,(R Z7647 u108 108),Z710⟩,⟨Z1512,Z5404,Z1512,Z1512⟩,⟨(R Z2398 u102 102),Z6148,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3211,Z6826,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3417,(R Z6992 u70 70),(R u65 Z31 65)⟩,⟨Z1023,(R Z4564 u106 106),(R Z7845 u108 108),Z1023⟩,⟨Z1822,Z5653,Z1822,Z1822⟩,⟨(R u20 Z2666 20),Z6463,(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨Z300,Z3661,(R Z7147 u108 108),Z300⟩,⟨(R u88 (R Z1231 u84 84) 88),Z5074,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2083,(R (R Z5803 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u127 Z2852 127),Z6592,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3847,(R Z7440 u94 94),(R u15 Z531 15)⟩,⟨Z1388,Z5323,Z1388,Z1388⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z6038 u70 70),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u127 Z3056 127),(R Z6729 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4292,Z7684,(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5464 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2479 u40 40),Z6246,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3239 63),Z6845,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3496,Z7055,(R (R Z87 u70 70) u82 82)⟩,⟨Z1065,(R (R Z4608 u38 38) u102 102),Z1065,Z1065⟩,⟨Z1860,Z5704,Z1860,Z1860⟩,⟨(R u49 Z2719 49),(R Z6500 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z349,Z3706,Z7297,Z349⟩,⟨Z1264,Z5103,Z1264,Z1264⟩,⟨(R Z2131 u106 106),(R Z5847 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u88 Z2898 88),Z6628,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z3939 u38 38) u102 102),Z7575,(R u76 Z608 76)⟩,⟨(R u76 Z1432 76),(R Z5345 u106 106),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2338,(R Z6068 u70 70),Z2338,Z2338⟩,⟨(R u124 (R Z3122 u108 108) 124),Z6769,(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4387 u38 38) u102 102),(R Z7709 u94 94),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5528,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),Z6282,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3259 127),(R Z6874 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3560,Z7104,(R u65 Z130 65)⟩,⟨Z1096,Z4696,Z1096,Z1096⟩,⟨(R Z1920 u102 102),(R Z5733 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2777 u38 38),(R Z6532 u94 94),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u1 Z415 1),Z3746,(R Z7344 u94 94),(R u1 Z415 1)⟩,⟨(R u18 Z1297 18),(R Z5131 u106 106),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2149,Z5984,Z2149,Z2149⟩,⟨(R u113 Z2946 113),(R Z6678 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z648 79),Z4142,(R Z7624 u108 108),(R u79 Z648 79)⟩,⟨(R Z1494 u94 94),Z5374,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2360,(R Z6099 u70 70),Z2360,Z2360⟩,⟨(R u127 Z3165 127),Z6792,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4448,Z7738,(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R (R Z5552 u38 38) u102 102) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2546 49),(R Z6331 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z6898 u70 70),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,(R Z6972 u70 70),(R u65 Z19 65)⟩,⟨Z969,(R (R Z4518 u38 38) u102 102),(R Z7788 u108 108),Z969⟩,⟨Z1800,(R (R Z5589 u38 38) u102 102),Z1800,Z1800⟩,⟨(R u113 Z2622 113),Z6438,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3632,(R Z7127 u94 94),(R u65 Z238 65)⟩,⟨(R u88 Z1210 88),Z4845,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u104 Z2065 104),Z5779,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z2815 63),Z6566,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z483 u12 12),Z3816,Z7392,(R Z483 u12 12)⟩,⟨Z1344,(R (R Z5164 u38 38) u102 102),Z1344,Z1344⟩,⟨(R Z2237 u108 108),Z6018,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3002 124),Z6712,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4266,Z7651,(R (R Z721 u70 70) u94 94)⟩,⟨Z1516,Z5419,Z1516,Z1516⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6155,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3220,(R Z6830 u94 94),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3452,(R (R Z7004 u70 70) u108 108),(R u1 Z36 1)⟩,⟨(R Z1045 u17 17),Z4580,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z1832,Z5662,Z1832,Z1832⟩,⟨(R u124 Z2681 124),(R Z6474 u108 108),(R u124 Z2681 124),(R u124 Z2681 124)⟩⟩,⟨⟨(R u15 Z309 15),Z3668,Z7160,(R u15 Z309 15)⟩,⟨Z1235,Z5078,Z1235,Z1235⟩,⟨Z2096,(R (R Z5810 u38 38) u102 102),Z2096,Z2096⟩,⟨Z2870,Z6607,Z2870,Z2870⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3861,Z7444,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1393,Z5330,Z1393,Z1393⟩,⟨Z2303,(R Z6050 u70 70),Z2303,Z2303⟩,⟨(R u127 Z3063 127),Z6736,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4312,(R Z7691 u94 94),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5477 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2509 49),Z6254,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3247 63),Z6850,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3521,Z7062,(R u1 Z92 1)⟩,⟨Z1074,(R (R Z4620 u38 38) u102 102),Z1074,Z1074⟩,⟨Z1885,Z5711,Z1885,Z1885⟩,⟨(R u113 Z2733 113),(R (R Z6514 u94 94) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3725,Z7324,(R Z374 u24 24)⟩,⟨Z1274,Z5107,Z1274,Z1274⟩,⟨Z2137,Z5865,Z2137,Z2137⟩,⟨(R u88 Z2903 88),Z6660,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4006,(R (R Z7583 u94 94) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1447,Z5353,Z1447,Z1447⟩,⟨Z2342,(R Z6080 u70 70),Z2342,Z2342⟩,⟨(R u63 Z3126 63),Z6775,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4406,(R Z7721 u94 94),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5535 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),Z6291,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3263 127),Z6878,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3577,Z7109,(R u20 Z153 20)⟩,⟨Z1141,Z4754,Z1141,Z1141⟩,⟨(R Z1999 u40 40),Z5749,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2783,Z6539,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z434 65),Z3759,(R Z7349 u94 94),(R u65 Z434 65)⟩,⟨(R u18 Z1303 18),Z5137,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2153,(R Z5988 u94 94),Z2153,Z2153⟩,⟨(R u113 Z2955 113),(R Z6683 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4154 u38 38) u102 102),Z7632,(R u79 Z659 79)⟩,⟨Z1499,Z5381,Z1499,Z1499⟩,⟨(R Z2369 u38 38),Z6111,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3186,Z6809,Z3186,Z3186⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),Z4458,Z7745,(R u18 (R Z889 u17 17) 18)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5556 u38 38) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6339,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u127 Z3299 127),(R Z6919 u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,(R Z6979 u70 70),(R u65 Z23 65)⟩,⟨(R u20 Z978 20),(R Z4526 u106 106),Z7795,(R u20 Z978 20)⟩,⟨Z1812,(R Z5601 u106 106),Z1812,Z1812⟩,⟨(R u113 Z2633 113),Z6446,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z258,Z3639,Z7133,Z258⟩,⟨(R u88 Z1217 88),(R (R Z4859 u38 38) u102 102),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u104 Z2075 104),(R (R Z5792 u38 38) u102 102),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u127 Z2834 127),Z6579,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u76 Z488 76),Z3827,Z7422,(R u76 Z488 76)⟩,⟨Z1364,Z5191,Z1364,Z1364⟩,⟨Z2243,Z6023,Z2243,Z2243⟩,⟨(R Z3016 u106 106),(R Z6719 u70 70),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z728 15),Z4275,(R Z7673 u108 108),(R u15 Z728 15)⟩,⟨Z1520,Z5423,Z1520,Z1520⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6160,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3227 u94 94),(R Z6835 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3464,(R Z7026 u70 70),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1051,(R (R (R Z4594 u38 38) u102 102) u106 106),Z1051,Z1051⟩,⟨(R Z1843 u40 40),(R (R Z5672 u38 38) u102 102),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u124 Z2690 124),Z6483,(R u124 Z2690 124),(R u124 Z2690 124)⟩⟩,⟨⟨(R u79 Z331 79),Z3684,(R Z7164 u108 108),(R u79 Z331 79)⟩,⟨Z1241,Z5083,Z1241,Z1241⟩,⟨Z2107,(R Z5819 u106 106),Z2107,Z2107⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6612 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z556 79),Z3875,Z7458,(R u79 Z556 79)⟩,⟨(R u20 Z1399 20),Z5334,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2319,(R Z6056 u70 70),Z2319,Z2319⟩,⟨(R u124 Z3108 124),(R Z6743 u108 108),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u79 Z750 79),Z4356,(R Z7695 u94 94),(R u79 Z750 79)⟩,⟨(R Z1628 u24 24),(R (R Z5512 u38 38) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2515 49),Z6260,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3251 127),Z6855,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3536,Z7070,(R u65 Z115 65)⟩,⟨(R u18 Z1082 18),(R Z4652 u106 106),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R Z1894 u38 38),(R (R Z5717 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2744 113),(R Z6519 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3730,Z7333,(R (R Z379 u24 24) u40 40)⟩,⟨Z1286,Z5111,Z1286,Z1286⟩,⟨Z2141,(R Z5956 u70 70),Z2141,Z2141⟩,⟨(R u49 Z2917 49),Z6667,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z619 15),Z4028,(R Z7587 u94 94),(R u15 Z619 15)⟩,⟨Z1464,Z5362,Z1464,Z1464⟩,⟨Z2347,(R Z6087 u70 70),Z2347,Z2347⟩,⟨(R u63 Z3140 63),Z6781,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4419,(R (R Z7725 u94 94) u108 108),(R u79 Z788 79)⟩,⟨Z1712,Z5541,Z1712,Z1712⟩,⟨(R u113 Z2538 113),(R Z6308 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3268 63),Z6883,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3593,Z7114,(R u76 Z176 76)⟩,⟨(R Z1153 u24 24),Z4785,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2006 104),(R (R Z5756 u38 38) u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2794,Z6548,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z446 65),Z3763,Z7353,(R u65 Z446 65)⟩,⟨Z1307,Z5142,Z1307,Z1307⟩,⟨Z2189,Z5994,Z2189,Z2189⟩,⟨Z2965,Z6691,Z2965,Z2965⟩⟩,⟨⟨Z688,(R Z4162 u106 106),(R (R Z7638 u94 94) u108 108),Z688⟩,⟨Z1504,(R (R Z5385 u38 38) u102 102),Z1504,Z1504⟩,⟨(R Z2374 u38 38),Z6130,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3196,Z6817,Z3196,Z3196⟩⟩,⟨⟨(R u20 Z926 20),Z4470,Z7758,(R u20 Z926 20)⟩,⟨Z1782,(R Z5566 u106 106),Z1782,Z1782⟩,⟨(R u113 Z2570 113),Z6404,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3319,(R Z6929 u70 70),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3395,(R (R Z6988 u70 70) u94 94),(R u65 Z27 65)⟩,⟨(R u20 (R u18 Z985 18) 20),Z4542,(R Z7836 u108 108),(R u20 (R u18 Z985 18) 20)⟩,⟨Z1817,(R (R (R Z5618 u38 38) u102 102) u106 106),Z1817,Z1817⟩,⟨Z2645,Z6454,Z2645,Z2645⟩⟩,⟨⟨(R Z270 u38 38),Z3645,Z7139,(R Z270 u38 38)⟩,⟨(R u88 Z1224 88),(R (R Z4872 u38 38) u102 102),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R (R Z5798 u38 38) u102 102) u106 106),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u127 Z2846 127),Z6587,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z510 u106 106),Z3831,Z7431,(R Z510 u106 106)⟩,⟨Z1371,Z5316,Z1371,Z1371⟩,⟨(R Z2263 u60 60),Z6028,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6723 u70 70),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4280 u38 38) u102 102),(R Z7679 u108 108),(R u15 Z734 15)⟩,⟨Z1553,Z5453,Z1553,Z1553⟩,⟨Z2467,Z6168,Z2467,Z2467⟩,⟨(R u63 Z3234 63),Z6839,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3489,(R (R Z7030 u70 70) u108 108),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1058,(R (R Z4600 u38 38) u102 102),Z1058,Z1058⟩,⟨(R u104 Z1851 104),(R (R Z5677 u38 38) u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2706 49),Z6492,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3699,Z7170,(R u79 Z341 79)⟩,⟨(R Z1257 u17 17),Z5090,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2122,(R Z5839 u106 106),Z2122,Z2122⟩,⟨(R u88 Z2889 88),Z6619,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u76 Z599 76),Z3881,Z7486,(R u76 Z599 76)⟩,⟨(R u124 Z1424 124),Z5340,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2328,(R Z6062 u70 70),Z2328,Z2328⟩,⟨(R u124 (R Z3118 u108 108) 124),Z6747,(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨(R u79 Z754 79),Z4376,(R Z7702 u94 94),(R u79 Z754 79)⟩,⟨(R u88 Z1649 88),Z5522,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2526 113),(R Z6274 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3255 127),(R Z6869 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3542,(R Z7096 u94 94),(R u65 Z126 65)⟩,⟨Z1086,Z4676,Z1086,Z1086⟩,⟨Z1912,(R (R Z5721 u38 38) u102 102),Z1912,Z1912⟩,⟨Z2755,(R Z6524 u94 94),Z2755,Z2755⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3739,Z7340,(R u104 (R u88 Z399 88) 104)⟩,⟨(R u18 Z1293 18),(R (R Z5118 u38 38) u102 102),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2145,Z5968,Z2145,Z2145⟩,⟨(R u49 Z2930 49),Z6672,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z634 15),Z4128,(R Z7600 u108 108),(R u15 Z634 15)⟩,⟨Z1490,Z5367,Z1490,Z1490⟩,⟨Z2352,(R Z6092 u70 70),Z2352,Z2352⟩,⟨(R u127 Z3154 127),Z6785,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4426,(R Z7729 u94 94),(R u79 Z792 79)⟩,⟨(R Z1735 u38 38),Z5546,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2542 49),Z6315,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R Z6890 u70 70) u94 94),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3613,(R Z7118 u94 94),(R Z190 u84 84)⟩,⟨(R u88 Z1159 88),Z4815,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2013 104),(R Z5761 u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2802 u102 102),Z6555,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u65 Z452 65),Z3771,Z7361,(R u65 Z452 65)⟩,⟨Z1324,(R (R Z5148 u38 38) u102 102),Z1324,Z1324⟩,⟨Z2211,Z5999,Z2211,Z2211⟩,⟨(R Z2987 u60 60),Z6700,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨Z693,Z4174,(R Z7642 u94 94),Z693⟩,⟨Z1508,(R Z5390 u106 106),Z1508,Z1508⟩,⟨Z2390,Z6136,Z2390,Z2390⟩,⟨Z3200,Z6821,Z3200,Z3200⟩⟩,⟨⟨Z937,(R Z4488 u106 106),(R Z7762 u108 108),Z937⟩,⟨Z1787,(R Z5571 u106 106),Z1787,Z1787⟩,⟨(R Z2593 u82 82),Z6412,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3324,(R Z6936 u70 70),Z3324,Z3324⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39142 ok39142)
