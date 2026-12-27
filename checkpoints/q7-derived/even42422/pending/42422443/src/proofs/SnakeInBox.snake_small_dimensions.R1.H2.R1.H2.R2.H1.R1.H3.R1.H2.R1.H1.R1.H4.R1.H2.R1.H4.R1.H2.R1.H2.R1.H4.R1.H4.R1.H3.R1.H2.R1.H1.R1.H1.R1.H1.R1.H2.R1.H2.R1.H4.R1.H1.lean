import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s31770 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 111063291478076) (lf 57349)) (node (lf 1564827) (lf 7896134297435675148328) (lf 1564827) (lf 1564827)) (node (lf 8486466157489772093634) (lf 122608834625584) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1957999) (lf 936830091722620948) (lf 1957999) (lf 1957999))) (node (node (lf 92918464454789) (lf 1008916280780783688) (lf 92918464454789) (lf 92918464454789)) (node (lf 31338833174537) (lf 1008926169741606964) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092566125297862) (lf 13289119814) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140754200477940) (lf 801730900605157412) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 114908697059465) (lf 9150512881256066826256) (lf 114908697059465) (lf 114908697059465)) (node (lf 133603213631667) (lf 8265123247394833252438) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470319253) (lf 846751500763267080) (lf 134704470319253) (lf 134704470319253)) (node (lf 3293453) (lf 6789203553321033809962) (lf 3293453) (lf 3293453))) (node (node (lf 3959660571) (lf 819740897712701468) (lf 3959660571) (lf 3959660571)) (node (lf 33539064487979) (lf 860280997248581652) (lf 33539064487979) (lf 33539064487979)) (node (lf 1008927827197329564) (lf 801717702841729036) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3342661) (lf 16375513136) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7158066364012550996100) (lf 927831143100301328) (lf 8117477227315245695044) (lf 7158066364012550996100)) (node (lf 15100813469) (lf 837765192095268910) (lf 15100813469) (lf 15100813469)) (node (lf 12101424440460528091144) (lf 891817741525762098) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 8255332403) (lf 9002839851673342902292) (lf 8255332403) (lf 8255332403))) (node (node (lf 5033517067) (lf 7822122127965194256400) (lf 5033517067) (lf 5033517067)) (node (lf 101716168319113) (lf 116560715481146) (lf 101716168319113) (lf 101716168319113)) (node (lf 123709085573321) (lf 14093639762) (lf 123709085573321) (lf 123709085573321)) (node (lf 14020102025499227619388) (lf 7674728330355460833316) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10134659219) (lf 10469212184) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412501) (lf 860280996443275272) (lf 64324987412501) (lf 64324987412501)) (node (lf 999917328870719638) (lf 9002839845076273135624) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244315) (lf 828760191729549360) (lf 3244315) (lf 3244315))) (node (node (lf 33537051025429) (lf 123155772080156) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548349) (lf 14966489108) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450695200) (lf 101164465455116) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490127) (lf 9002947954557074407474) (lf 3490127) (lf 3490127)))) (node (node (node (lf 10000375941) (lf 963862690173468712) (lf 115462009143366) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 9150539919346505515054) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 120410416439435) (lf 105015709335608) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727597867061) (lf 9002947938064399990804) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9887580933094851559428) (lf 7379481334988652527632) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11476967565) (lf 117661569302606) (lf 11476967565) (lf 11476967565)) (node (lf 102158438020455122562727954) (lf 5460866824533992112136) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2056431) (lf 134151425392676) (lf 2056431) (lf 2056431))) (node (node (lf 46732801155093) (lf 123151745187864) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 12818907144) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407790235) (lf 891787499989942280) (lf 138003407790235) (lf 138003407790235)) (node (lf 3309861) (lf 891816085010481200) (lf 3309861) (lf 3309861))) (node (node (lf 121506572230797) (lf 1008892086760243228) (lf 121506572230797) (lf 121506572230797)) (node (lf 581699) (lf 945846088077295652) (lf 581699) (lf 581699)) (node (lf 942115) (lf 108861046964236) (lf 942115) (lf 942115)) (node (lf 3473755) (lf 7748515317645549535288) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13355835527) (lf 14228676692) (lf 134154378182736) (lf 13355835527)) (node (lf 127004935774343) (lf 15033172020) (lf 127004935774343) (lf 127004935774343)) (node (lf 1495245659191197708) (lf 891820491177246788) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 16712130803) (lf 6936741473815424745508) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222795) (lf 109960827043856) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664260774) (lf 16644014200) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995625029) (lf 8117233999950018412552) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105569) (lf 101166210285606) (lf 2105569) (lf 2105569))) (node (node (lf 12282159251) (lf 109959484866584) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136309) (lf 1004410478438940684) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605853) (lf 666609717644263436) (lf 68725718605853) (lf 68725718605853)) (node (lf 3195187) (lf 13288128560) (lf 3195187) (lf 3195187))) (node (node (lf 8117414157133615890572) (lf 8264961092519480180776) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 116561454579844) (lf 1004410480452206634) (lf 116561454579844) (lf 116561454579844)) (node (lf 7449927751) (lf 9003001976861882023948) (lf 7449927751) (lf 7449927751)) (node (lf 3260777) (lf 115461069619256) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 936852083566051388) (lf 1138821)) (node (lf 1826967) (lf 8265096200508301541416) (lf 1826967) (lf 1826967)) (node (lf 8486466157489704943750) (lf 516144) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958095) (lf 6936777493816350752788) (lf 1958095) (lf 1958095))) (node (node (lf 756683911430455428) (lf 702640708586242064) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26940786647049) (lf 109963377180726) (lf 26940786647049) (lf 26940786647049)) (node (lf 1712209) (lf 108864469794886) (lf 1712209) (lf 1712209)) (node (lf 140754200477880) (lf 7453313358275015016484) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 114909770817673) (lf 954842294161932304) (lf 114909770817673) (lf 114909770817673)) (node (lf 1089971177395601554) (lf 1008926171620704346) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470204565) (lf 990866690986606600) (lf 134704470204565) (lf 134704470204565)) (node (lf 3522833) (lf 101166478721066) (lf 3522833) (lf 3522833))) (node (node (lf 85232590957988797898440714) (lf 954848888547082268) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 94905178124558541550600218) (lf 860288693830090772) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123160135106716) (lf 909804095509233676) (lf 123160135106716) (lf 123160135106716)) (node (lf 3293511) (lf 6936804531906789441586) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 1335320) (lf 936856481612562500) (lf 2483101701)) (node (lf 319523) (lf 1008901980485484590) (lf 319523) (lf 319523)) (node (lf 114912455598217) (lf 12819251250) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443662547) (lf 7674728321559367811092) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624254603) (lf 756683905725431824) (lf 13624254603) (lf 13624254603)) (node (lf 101166412513416) (lf 12483264570) (lf 101166412513416) (lf 101166412513416)) (node (lf 123709085573265) (lf 1098993770618060882) (lf 123709085573265) (lf 123709085573265)) (node (lf 14020102025498824769596) (lf 108862657576996) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 12013723795) (lf 837761893560287256) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 122604673695752) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 103363220307976) (lf 1794139) (lf 1794139)) (node (lf 3473693) (lf 936846584397054000) (lf 3473693) (lf 3473693))) (node (node (lf 51131384569877) (lf 7896107269240841109532) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810909) (lf 1099000914557960212) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890896033) (lf 7674692288364302270476) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162451) (lf 134152364916786) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13221798021) (lf 13087653934) (lf 7748569370736682729546) (lf 13221798021)) (node (lf 30239724216359) (lf 900819985864507444) (lf 30239724216359) (lf 30239724216359)) (node (lf 119860392116362) (lf 891817742196850748) (lf 119860392116362) (lf 119860392116362)) (node (lf 112434676557187077582389332) (lf 120956211920916) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731940485) (lf 900799095143563280) (lf 9731940485) (lf 9731940485)) (node (lf 12684927117) (lf 13825441870) (lf 12684927117) (lf 12684927117)) (node (lf 133605361361107) (lf 6936606350433440595976) (lf 133605361361107) (lf 133605361361107)) (node (lf 2023647) (lf 801731996492890150) (lf 2023647) (lf 2023647))) (node (node (lf 83418980840616371454885892) (lf 900822184887795736) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135802102669491) (lf 1099000913752653832) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 9002947931467330224136) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227943) (lf 990895278289027120) (lf 3227943) (lf 3227943))) (node (node (lf 121506840682645) (lf 7895990182247599030312) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630403) (lf 990882084351082532) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 111060070252556) (lf 1990851) (lf 1990851)) (node (lf 3375457) (lf 9002893914660080746552) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7305658333200028598407) (lf 14631329882) (lf 134154512400466) (lf 7305658333200028598407)) (node (lf 6715398561535624495238) (lf 963880277192015924) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644900102929465414) (lf 1004417079266902084) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577880279) (lf 882795691481890852) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892968591) (lf 119856431841296) (lf 13892968591) (lf 13892968591)) (node (lf 26941189333009) (lf 9150539933640156676168) (lf 26941189333009) (lf 26941189333009)) (node (lf 46734814781461) (lf 6567779555349635563528) (lf 46734814781461) (lf 46734814781461)) (node (lf 3219847) (lf 103365233573926) (lf 3219847) (lf 3219847))) (node (node (lf 14429905047) (lf 1008923970718318616) (lf 14429905047) (lf 14429905047)) (node (lf 31339638497305) (lf 1004417075508805644) (lf 31339638497305) (lf 31339638497305)) (node (lf 8389402717) (lf 6936714439023520940044) (lf 8389402717) (lf 8389402717)) (node (lf 3424567) (lf 936859778536783920) (lf 3424567) (lf 3424567))) (node (node (lf 221207) (lf 109962437656616) (lf 221207) (lf 221207)) (node (lf 98531217821735768226848834) (lf 945860936517435434) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577781959) (lf 6936714443421567451156) (lf 16577781959) (lf 16577781959)) (node (lf 3482023) (lf 134152767569976) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 1597475) (lf 134153036005436) (lf 1138823)) (node (lf 1318945) (lf 963862687556223016) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 12818645040) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040714415) (lf 97866467393556) (lf 16040714415) (lf 16040714415))) (node (node (lf 900812294115631238) (lf 900799095143333904) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 57727112224777) (lf 136351656640566) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750412361) (lf 13556768842) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389615675) (lf 9002839860469435924516) (lf 8389615675) (lf 8389615675))) (node (node (lf 936836693155233932) (lf 963849493416689680) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 31339638579237) (lf 1826879) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098995421161226388) (lf 9002812823478508863496) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293461) (lf 8117414162626811232298) (lf 3293461) (lf 3293461))) (node (node (lf 14698127515) (lf 100066027552796) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109995) (lf 891817739512496148) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 76972793659404) (lf 778319) (lf 778319)) (node (lf 3375437) (lf 103366038880306) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630618117) (lf 10940022812) (lf 120959433146436) (lf 4630618117)) (node (lf 1368227) (lf 109962840309806) (lf 1368227) (lf 1368227)) (node (lf 114362699792520) (lf 1098983324385181746) (lf 114362699792520) (lf 114362699792520)) (node (lf 16846315731) (lf 882786897804951572) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624369291) (lf 7379454313390888255504) (lf 13624369291) (lf 13624369291)) (node (lf 10994520702000933650442) (lf 1008908579434659898) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15101206673) (lf 14967079004) (lf 15101206673) (lf 15101206673)) (node (lf 1007711) (lf 8117477209723059650596) (lf 1007711) (lf 1007711))) (node (node (lf 14161436819) (lf 92367298560024) (lf 14161436819) (lf 14161436819)) (node (lf 64325524299813) (lf 1004406080123928584) (lf 64325524299813) (lf 64325524299813)) (node (lf 104576584825608357357895706) (lf 7674728314962298044424) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3408159) (lf 891813885987192880) (lf 3408159) (lf 3408159))) (node (node (lf 85837127663781805736280084) (lf 900805695703154716) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516155) (lf 1004400584444756004) (lf 516155) (lf 516155)) (node (lf 9445746397716005126304) (lf 7453367388276404027404) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3342675) (lf 7305757431078695960632) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2617368583) (lf 12215148598) (lf 945866979402203210) (lf 2617368583)) (node (lf 88859811120685952419553314) (lf 900822184887795764) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 6241738821) (lf 1004418178241675324) (lf 6241738821) (lf 6241738821)) (node (lf 136355885498580) (lf 9003001981259928535060) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 1171471) (lf 981863889644191760) (lf 1171471) (lf 1171471)) (node (lf 103365502861452) (lf 123159664394326) (lf 103365502861452) (lf 103365502861452)) (node (lf 133605092909203) (lf 630578721601978376) (lf 133605092909203) (lf 133605092909203)) (node (lf 1827007) (lf 990883183661023270) (lf 1827007) (lf 1827007))) (node (node (lf 116558702747794) (lf 14362001432) (lf 116558702747794) (lf 116558702747794)) (node (lf 7010591510958326464662) (lf 1004392886252634124) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321755) (lf 9127657480) (lf 6510321755) (lf 6510321755)) (node (lf 3326251) (lf 909834881834975280) (lf 3326251) (lf 3326251))) (node (node (lf 103914386137229) (lf 11274715176) (lf 103914386137229) (lf 103914386137229)) (node (lf 5704851525) (lf 1099000915631702052) (lf 5704851525) (lf 5704851525)) (node (lf 7047258181) (lf 8117504218126684389388) (lf 7047258181) (lf 7047258181)) (node (lf 3514795) (lf 9002902921859335503928) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13745036271621) (lf 15033983072) (lf 16375513192) (lf 13745036271621)) (node (lf 1384489) (lf 954876376337989684) (lf 1384489) (lf 1384489)) (node (lf 100949364644899552838074382) (lf 13154115652) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577650871) (lf 90166933192740) (lf 16577650871) (lf 16577650871))) (node (node (lf 44531361882121) (lf 7600959357463881646096) (lf 44531361882121) (lf 44531361882121)) (node (lf 167129056083984) (lf 981894678251782216) (lf 167129056083984) (lf 167129056083984)) (node (lf 64327672045589) (lf 738665112659066888) (lf 64327672045589) (lf 64327672045589)) (node (lf 3326211) (lf 7674728331454972461094) (lf 3326211) (lf 3326211))) (node (node (lf 31337759285257) (lf 92369446043676) (lf 31337759285257) (lf 31337759285257)) (node (lf 136901614297257) (lf 9396019212) (lf 136901614297257) (lf 136901614297257)) (node (lf 6241820701) (lf 90169349013516) (lf 6241820701) (lf 6241820701)) (node (lf 3506491) (lf 1098989367538040880) (lf 3506491) (lf 3506491))) (node (node (lf 86441664369572614215221262) (lf 123156577386536) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127007486189767) (lf 105014769811498) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500754985) (lf 90169885884436) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375481) (lf 107764756545596) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335435) (lf 10939924496) (lf 891820485338775620) (lf 1335435)) (node (lf 2214797329) (lf 9150593959243499175976) (lf 2214797329) (lf 2214797329)) (node (lf 57729796874309) (lf 1004406082942500914) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990771) (lf 7231952420594004721684) (lf 1990771) (lf 1990771))) (node (node (lf 5033271307) (lf 6198808649475800924176) (lf 5033271307) (lf 5033271307)) (node (lf 57728185999369) (lf 963870384137617462) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436416017) (lf 13960208464) (lf 5436416017) (lf 5436416017)) (node (lf 16846119099) (lf 103365099356196) (lf 16846119099) (lf 16846119099))) (node (node (lf 1812111379) (lf 1008885489690476560) (lf 1812111379) (lf 1812111379)) (node (lf 33538661834773) (lf 860268901815189512) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104422856248672278) (lf 7674674271766769500168) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3424537) (lf 114360618450986) (lf 3424537) (lf 3424537))) (node (node (lf 14698111115) (lf 109961632350236) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 945860935041040404) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 6936804511016068513804) (lf 1827023) (lf 1827023)) (node (lf 3359055) (lf 9002893911361545863218) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9463472261) (lf 819747502097350696) (lf 1098986069003403332) (lf 9463472261)) (node (lf 10773132748219717271556) (lf 136351119769646) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7181295691) (lf 1004410481391730744) (lf 7181295691) (lf 7181295691)) (node (lf 2007157) (lf 111060607123476) (lf 2007157) (lf 2007157))) (node (node (lf 1140957195) (lf 8264898028930557345808) (lf 1140957195) (lf 1140957195)) (node (lf 11745452171) (lf 119860189937736) (lf 11745452171) (lf 11745452171)) (node (lf 47834460741651) (lf 16376127604) (lf 47834460741651) (lf 47834460741651)) (node (lf 2105583) (lf 9002947946860493013028) (lf 2105583) (lf 2105583))) (node (node (lf 46730922074131) (lf 95665833492504) (lf 46730922074131) (lf 46730922074131)) (node (lf 93091568007182266614972436) (lf 909832137216704520) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 138003542139083) (lf 882780300735184904) (lf 138003542139083) (lf 138003542139083)) (node (lf 3178789) (lf 990893079265738800) (lf 3178789) (lf 3178789))) (node (node (lf 86322065875085) (lf 8265105201110486532124) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564855) (lf 1004410480049553444) (lf 1564855) (lf 1564855)) (node (lf 942181) (lf 8117450174931155845132) (lf 942181) (lf 942181)) (node (lf 3539287) (lf 9002857885863061717048) (lf 3539287) (lf 3539287)))) (node (node (node (lf 10134560903) (lf 13423108168) (lf 990902975675990090) (lf 10134560903)) (node (lf 96218610196615) (lf 13825065012) (lf 96218610196615) (lf 96218610196615)) (node (lf 5436383245) (lf 990895278490615868) (lf 5436383245) (lf 5436383245)) (node (lf 16645005524) (lf 6936723459416915230756) (lf 16645005524) (lf 16645005524))) (node (node (lf 9731956875) (lf 102264245534736) (lf 9731956875) (lf 9731956875)) (node (lf 91277957943850287122137102) (lf 136354072559706) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929188018558074372242) (lf 7231790284410349322248) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8658067553) (lf 6936777503711955402790) (lf 8658067553) (lf 8658067553))) (node (node (lf 1237015) (lf 1015832) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 860288693293219852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605909) (lf 7231790286609372577804) (lf 68725718605909) (lf 68725718605909)) (node (lf 3211569) (lf 990899676335603760) (lf 3211569) (lf 3211569))) (node (node (lf 8117288054694580748428) (lf 981877083783725096) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 116561655931074) (lf 122606955397162) (lf 116561655931074) (lf 116561655931074)) (node (lf 6778560549) (lf 120955675049996) (lf 6778560549) (lf 6778560549)) (node (lf 3309923) (lf 114361557975096) (lf 3309923) (lf 3309923)))) (node (node (node (lf 79791760605869319544422404) (lf 1597564) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112241189) (lf 981901273039798324) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405666967751) (lf 1099000917779185732) (lf 131405666967751) (lf 131405666967751)) (node (lf 13872528070710259515448) (lf 7231925407792333471780) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 82209907429036952849072140) (lf 9150485859658302554128) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 63225878470707) (lf 9150593980134220103758) (lf 63225878470707) (lf 63225878470707)) (node (lf 134705007206611) (lf 747672311913824264) (lf 134705007206611) (lf 134705007206611)) (node (lf 3293449) (lf 114360350015526) (lf 3293449) (lf 3293449))) (node (node (lf 10330428896601853558792) (lf 756690507627036700) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 136351858475176) (lf 1098983321835044876) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709890977949) (lf 91268860657676) (lf 123709890977949) (lf 123709890977949)) (node (lf 3178821) (lf 1098992666072973360) (lf 3178821) (lf 3178821))) (node (node (lf 1564833) (lf 7896107275837910876200) (lf 1564833) (lf 1564833)) (node (lf 127007083520135) (lf 105015708942384) (lf 127007083520135) (lf 127007083520135)) (node (lf 108807751456828358694338600) (lf 801722100888240148) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3187075) (lf 108864268189756) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155655) (lf 3441021) (lf 909830485801779260) (lf 155655)) (node (lf 1826971) (lf 8265069178910537269288) (lf 1826971) (lf 1826971)) (node (lf 7896134315035445444742) (lf 122609103093808) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449960527) (lf 9932505108) (lf 7449960527) (lf 7449960527))) (node (node (lf 110510650499205) (lf 109962102538312) (lf 110510650499205) (lf 110510650499205)) (node (lf 57728185999399) (lf 119855089664052) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092566125297806) (lf 13288333382) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153058410315284664) (lf 9002812838871671652388) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88520417976457) (lf 7896161305839299887120) (lf 88520417976457) (lf 88520417976457)) (node (lf 133602945163411) (lf 9150593984532266614870) (lf 133602945163411) (lf 133602945163411)) (node (lf 134705007206597) (lf 882780298319101960) (lf 134705007206597) (lf 134705007206597)) (node (lf 3375377) (lf 6936777505910978658346) (lf 3375377) (lf 3375377))) (node (node (lf 6107144219) (lf 837755296490618908) (lf 6107144219) (lf 6107144219)) (node (lf 32439015923739) (lf 105013292957716) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008927827197329564) (lf 828739301008605196) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3162439) (lf 120953259130928) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 981874338628845584) (lf 909834883848290372) (lf 1089541)) (node (lf 15100813457) (lf 11677368366) (lf 15100813457) (lf 15100813457)) (node (lf 114912455614661) (lf 909832140035276850) (lf 114912455614661) (lf 114912455614661)) (node (lf 7718199347) (lf 7674692292762348781588) (lf 7718199347) (lf 7718199347))) (node (node (lf 9597722763) (lf 7895909104260166680592) (lf 9597722763) (lf 9597722763)) (node (lf 828755251310133384) (lf 119859250413626) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14027448521) (lf 14966997074) (lf 14027448521) (lf 14027448521)) (node (lf 114852675792889672658288700) (lf 107763145932836) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10403094675) (lf 900805692213133336) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286629) (lf 1004396184519131144) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553951382) (lf 7231970428395444469768) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3375389) (lf 846774590507466800) (lf 3375389) (lf 3375389))) (node (node (lf 18143888187405) (lf 136349911810076) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064504349) (lf 990873288258060308) (lf 33539064504349) (lf 33539064504349)) (node (lf 106390194929471084095471648) (lf 8117396131735627300876) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3539279) (lf 115460666966066) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13221601413) (lf 1008898686447255592) (lf 120959567364166) (lf 13221601413)) (node (lf 11342749829) (lf 954858786836348974) (lf 11342749829) (lf 11342749829)) (node (lf 119860593516738) (lf 1098983324787834936) (lf 119860593516738) (lf 119860593516738)) (node (lf 66528306044981) (lf 115458653700116) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 9731940491) (lf 819734300642934800) (lf 9731940491) (lf 9731940491)) (node (lf 1400997) (lf 119860592590926) (lf 1400997) (lf 1400997)) (node (lf 120410953392339) (lf 6051162634893771505672) (lf 120410953392339) (lf 120410953392339)) (node (lf 2056415) (lf 990882084955062308) (lf 2056415) (lf 2056415))) (node (node (lf 46732801187861) (lf 12214255640) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 9127583752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 114358336749576) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326245) (lf 909830483788398640) (lf 3326245) (lf 3326245))) (node (node (lf 121508719730843) (lf 1116978477817331740) (lf 121508719730843) (lf 121508719730843)) (node (lf 614467) (lf 12819136548) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 8117459182130410602508) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490139) (lf 107764488110136) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11208417415) (lf 14362632278) (lf 9003002014245277368400) (lf 11208417415)) (node (lf 100617059360903) (lf 16643981364) (lf 100617059360903) (lf 100617059360903)) (node (lf 1495245659191148556) (lf 909834889686761540) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 16712130791) (lf 93469494558756) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892706443) (lf 113259361976336) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176664260750) (lf 7822347338732888768584) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045651) (lf 9002677715489687502856) (lf 64327672045651) (lf 64327672045651)) (node (lf 3162371) (lf 828753597881057318) (lf 3162371) (lf 3162371))) (node (node (lf 14429642899) (lf 1008919572671741976) (lf 14429642899) (lf 14429642899)) (node (lf 31339772715033) (lf 891817738975625228) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321749) (lf 9002677717688710758412) (lf 6510321749) (lf 6510321749)) (node (lf 3227955) (lf 990900775847247920) (lf 3227955) (lf 3227955))) (node (node (lf 270363) (lf 102265856147496) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 891817740988891178) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 738671705970737172) (lf 6912794663) (lf 6912794663)) (node (lf 3309929) (lf 9002956965054864048184) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 9002947960054632546364) (lf 1204357)) (node (lf 1564815) (lf 9150539916047970631720) (lf 1564815) (lf 1564815)) (node (lf 1646665) (lf 1564720) (lf 1646665) (lf 1646665)) (node (lf 1958063) (lf 7231925398996240449556) (lf 1958063) (lf 1958063))) (node (node (lf 900799099506311300) (lf 756683904919994384) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57727649128485) (lf 116560447045686) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465225) (lf 1098987173548294214) (lf 5436465225) (lf 5436465225)) (node (lf 140754200461496) (lf 7674674287159932289060) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 720655664502898824) (lf 8043744265628499492880) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1089973376418857106) (lf 1117012562677792858) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098999269653364932) (lf 74773770403848) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3195157) (lf 9002839863767970807850) (lf 3195157) (lf 3195157))) (node (node (lf 10537361555) (lf 981870486713958428) (lf 10537361555) (lf 10537361555)) (node (lf 103916399648923) (lf 860290892853379092) (lf 103916399648923) (lf 103916399648923)) (node (lf 794719) (lf 936825693676109836) (lf 794719) (lf 794719)) (node (lf 3342663) (lf 7231952437086679138354) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 1597464) (lf 115461874925636) (lf 4630585349)) (node (lf 352291) (lf 95665833541678) (lf 352291) (lf 352291)) (node (lf 114362699792580) (lf 11946156082) (lf 114362699792580) (lf 114362699792580)) (node (lf 16443662515) (lf 7748515297854340235284) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476787339) (lf 6715371526736136437776) (lf 11476787339) (lf 11476787339)) (node (lf 101166412497032) (lf 8265042167208377647162) (lf 101166412497032) (lf 101166412497032)) (node (lf 14027448465) (lf 1099000918718709842) (lf 14027448465) (lf 14027448465)) (node (lf 1056891) (lf 9002902910864219226148) (lf 1056891) (lf 1056891))) (node (node (lf 14161207443) (lf 11274616856) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 860285394489851912) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133398278219) (lf 8117414143935113560072) (lf 51133398278219) (lf 51133398278219)) (node (lf 3490077) (lf 11945787440) (lf 3490077) (lf 3490077))) (node (node (lf 51131384569869) (lf 8043681221830785957916) (lf 51131384569869) (lf 51131384569869)) (node (lf 12685107357) (lf 860280998322323492) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214564942032) (lf 103363488743436) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195219) (lf 990889781536456754) (lf 3195219) (lf 3195219)))) (node (node (node (lf 7231862348606289805445) (lf 1335348) (lf 114362765934666) (lf 7231862348606289805445)) (node (lf 30239724199943) (lf 954863182198259764) (lf 30239724199943) (lf 30239724199943)) (node (lf 5436432453) (lf 909830485197799484) (lf 5436432453) (lf 5436432453)) (node (lf 112434528969722038816768052) (lf 9932963860) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10537279629) (lf 927820693310439440) (lf 10537279629) (lf 10537279629)) (node (lf 1548453) (lf 123159530176596) (lf 1548453) (lf 1548453)) (node (lf 120410819158163) (lf 7305541231908302716936) (lf 120410819158163) (lf 120410819158163)) (node (lf 2023615) (lf 828753594659766310) (lf 2023615) (lf 2023615))) (node (node (lf 117108525670547) (lf 13422362648) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 860268902083624972) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 115457848393736) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162411) (lf 103361072824368) (lf 3162411) (lf 3162411))) (node (node (lf 103914654638221) (lf 783718702461075496) (lf 103914654638221) (lf 103914654638221)) (node (lf 1663171) (lf 1004423674189283364) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 8117477196528920117260) (lf 1990819) (lf 1990819)) (node (lf 3408225) (lf 7674737348549831868472) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122313) (lf 15033172003) (lf 9003002015344788996178) (lf 1122313)) (node (lf 8486285992611741450374) (lf 981894675969933364) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100948774286038799349235726) (lf 945863686705791044) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577880247) (lf 909817289648767012) (lf 16577880247) (lf 16577880247))) (node (node (lf 7600842263877932630150) (lf 123154966773776) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1369121227842846736) (lf 954873080487510088) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 64327135158293) (lf 6789140484234552836104) (lf 64327135158293) (lf 64327135158293)) (node (lf 3227907) (lf 8117414160427787976742) (lf 3227907) (lf 3227907))) (node (node (lf 963870385950048390) (lf 117656066375704) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524279119913) (lf 945860934504169484) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510321693) (lf 7231862344203410636812) (lf 6510321693) (lf 6510321693)) (node (lf 3506487) (lf 13556596784) (lf 3506487) (lf 3506487))) (node (node (lf 221199) (lf 113260972589096) (lf 221199) (lf 221199)) (node (lf 98531217785703672605851654) (lf 12819185706) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 7231862348601457147924) (lf 16577781927) (lf 16577781927)) (node (lf 3277173) (lf 990893080071340088) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1204359) (lf 734172510832263184) (lf 990895279094595644) (lf 1204359)) (node (lf 2214830105) (lf 8265123222106065813544) (lf 2214830105) (lf 2214830105)) (node (lf 57729796874311) (lf 134153237332016) (lf 57729796874311) (lf 57729796874311)) (node (lf 1958097) (lf 801722104512135188) (lf 1958097) (lf 1958097))) (node (node (lf 900812294115631236) (lf 954842291477086224) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 31339370061833) (lf 12214829110) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535523123217) (lf 14966931530) (lf 44535523123217) (lf 44535523123217)) (node (lf 8255135803) (lf 7231970443788607258660) (lf 8255135803) (lf 8255135803))) (node (node (lf 936836693155233928) (lf 8265123208911926280208) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 31339638579221) (lf 1564767) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002017000365523092) (lf 6936804508817045258248) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326229) (lf 9002857878166480322602) (lf 3326229) (lf 3326229))) (node (node (lf 12550627475) (lf 7379517370382741323804) (lf 12550627475) (lf 12550627475)) (node (lf 138001260109979) (lf 891794096455729172) (lf 138001260109979) (lf 138001260109979)) (node (lf 1843423) (lf 1098955282677366796) (lf 1843423) (lf 1843423)) (node (lf 3391821) (lf 9002857882564526833714) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483200005) (lf 10469531676) (lf 13154189380) (lf 2483200005)) (node (lf 1400995) (lf 113261375242286) (lf 1400995) (lf 1400995)) (node (lf 114362699776136) (lf 1099000916571226162) (lf 114362699776136) (lf 114362699776136)) (node (lf 16846315699) (lf 9002893894868871446548) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624500363) (lf 7600815242275805528080) (lf 13624500363) (lf 13624500363)) (node (lf 10994736874783047434250) (lf 113263120072776) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1008921229322158224) (lf 1564776) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 115457138689183988937637950) (lf 909817291662245924) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 7748434236364146507923) (lf 95661001654296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325524299797) (lf 882810539452432392) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439179) (lf 7748515291257270468616) (lf 121510733439179) (lf 121510733439179)) (node (lf 3440927) (lf 909828284765110320) (lf 3440927) (lf 3440927))) (node (node (lf 85837127663781805736280076) (lf 8043735265026314502172) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516151) (lf 860290893927120932) (lf 516151) (lf 516151)) (node (lf 1153045214564843680) (lf 7674728317161321299980) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3424597) (lf 7674692312553558081592) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4764852231) (lf 900819991971561526) (lf 120959835799626) (lf 4764852231)) (node (lf 88859811084653856798556166) (lf 954865381221548084) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5033730061) (lf 12819333180) (lf 5033730061) (lf 5033730061)) (node (lf 16645005554) (lf 1098959680724336660) (lf 16645005554) (lf 16645005554))) (node (node (lf 3154255887) (lf 1008885487811067920) (lf 3154255887) (lf 3154255887)) (node (lf 1433647) (lf 136353804124246) (lf 1433647) (lf 1433647)) (node (lf 133605361344659) (lf 6051198663690790535176) (lf 133605361344659) (lf 133605361344659)) (node (lf 9445859000902036996286) (lf 91266444820518) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 116558232961156) (lf 14630469656) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651925158) (lf 860280996711710732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057755) (lf 134149546344456) (lf 68725987057755) (lf 68725987057755)) (node (lf 3359023) (lf 936856480001851440) (lf 3359023) (lf 3359023))) (node (node (lf 121506572181645) (lf 900812289283096616) (lf 121506572181645) (lf 121506572181645)) (node (lf 6778691653) (lf 12819152934) (lf 6778691653) (lf 6778691653)) (node (lf 7047258149) (lf 936825695286984716) (lf 7047258149) (lf 7047258149)) (node (lf 3539297) (lf 7674755362948341383224) (lf 3539297) (lf 3539297)))) (node (node (node (lf 40133852274697) (lf 16644333688) (lf 40133852274697) (lf 40133852274697)) (node (lf 26940786663461) (lf 963883575726948404) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912858300615) (lf 14966882372) (lf 114912858300615) (lf 114912858300615)) (node (lf 9150697582724241866934) (lf 1098968476816900132) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 44533509398541) (lf 7822320286348798918672) (lf 44533509398541) (lf 44533509398541)) (node (lf 1466419) (lf 9150593976835685220424) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 9002749773083725561864) (lf 64327135043605) (lf 64327135043605)) (node (lf 3178761) (lf 107763280150566) (lf 3178761) (lf 3178761))) (node (node (lf 84626873552489231146975240) (lf 7379454319987958022172) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12416630952) (lf 14966423564) (lf 12416630952) (lf 12416630952)) (node (lf 68725718556701) (lf 8117306059743079727116) (lf 68725718556701) (lf 68725718556701)) (node (lf 3522875) (lf 13959299120) (lf 3522875) (lf 3522875))) (node (node (lf 1319067) (lf 136350717116456) (lf 1319067) (lf 1319067)) (node (lf 113812943986823) (lf 1098983323848310826) (lf 113812943986823) (lf 113812943986823)) (node (lf 13282196222757368004680) (lf 738671709728833556) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424633) (lf 8117450201319434911804) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597579) (lf 13087408144) (lf 7674755369545411149892) (lf 1597579)) (node (lf 6509830169) (lf 1008898683830009896) (lf 6509830169) (lf 6509830169)) (node (lf 44535120437257) (lf 882810542271004722) (lf 44535120437257) (lf 44535120437257)) (node (lf 8255348851) (lf 7674674278363839266836) (lf 8255348851) (lf 8255348851))) (node (node (lf 2885804043) (lf 702640710196887568) (lf 2885804043) (lf 2885804043)) (node (lf 101716168335525) (lf 1008906380411404342) (lf 101716168335525) (lf 101716168335525)) (node (lf 6510223377) (lf 13959422032) (lf 6510223377) (lf 6510223377)) (node (lf 138004951417018) (lf 8117414159328276348964) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 3422724115) (lf 1116971880747565072) (lf 3422724115) (lf 3422724115)) (node (lf 64325524299827) (lf 666607518017028104) (lf 64325524299827) (lf 64325524299827)) (node (lf 12618104422856248573974) (lf 101164197019656) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3473689) (lf 120957688315946) (lf 3473689) (lf 3473689))) (node (node (lf 14698373275) (lf 113260167282716) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 945837291984273428) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 7231952416195958210572) (lf 1843297) (lf 1843297)) (node (lf 3408207) (lf 9002902918560800620594) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10000343173) (lf 11275624488) (lf 111063962566726) (lf 10000343173)) (node (lf 10773348927599102173218) (lf 11677958190) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 5302214667) (lf 891817741928415288) (lf 5302214667) (lf 5302214667)) (node (lf 66528306159669) (lf 909808495569223700) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1946263563) (lf 9150341744470226436112) (lf 1946263563) (lf 1946263563)) (node (lf 12550758539) (lf 123158724870216) (lf 12550758539) (lf 12550758539)) (node (lf 63227757748243) (lf 16375513183) (lf 63227757748243) (lf 63227757748243)) (node (lf 2105567) (lf 115459727441956) (lf 2105567) (lf 2105567))) (node (node (lf 29139004497941) (lf 426008) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772796967) (lf 1004413776705437704) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733373595) (lf 9002893888271801679880) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195173) (lf 101162049536048) (lf 3195173) (lf 3195173))) (node (node (lf 103914386186389) (lf 8265123215508996046876) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564847) (lf 909832139095752740) (lf 1564847) (lf 1564847)) (node (lf 876647) (lf 882782499758440460) (lf 876647) (lf 876647)) (node (lf 3359067) (lf 7305793459875714990136) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208302727) (lf 13423370312) (lf 115462680232016) (lf 11208302727)) (node (lf 127005338443943) (lf 14227767348) (lf 127005338443943) (lf 127005338443943)) (node (lf 6241787917) (lf 105015977771068) (lf 6241787917) (lf 6241787917)) (node (lf 8121147479) (lf 91270471270436) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956871) (lf 7896044212248988041232) (lf 9731956871) (lf 9731956871)) (node (lf 91277957943849737030778894) (lf 14630748250) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8929206032956583854226) (lf 7453151213295266594824) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8658034785) (lf 6936804525309719674918) (lf 8658034785) (lf 8658034785))) (node (node (lf 3691192343) (lf 927851479636181016) (lf 3691192343) (lf 3691192343)) (node (lf 1515577) (lf 860290892316508172) (lf 1515577) (lf 1515577)) (node (lf 51133398294557) (lf 7674512144379207122956) (lf 51133398294557) (lf 51133398294557)) (node (lf 3244337) (lf 107759119401008) (lf 3244337) (lf 3244337))) (node (node (lf 8117414157133615939732) (lf 1008898681950601256) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 954873085387358340) (lf 860290894329774122) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1892455) (lf 9396092940) (lf 1892455) (lf 1892455)) (node (lf 3342691) (lf 8117504242315940200504) (lf 3342691) (lf 3342691)))) (node (node (node (lf 92918464454791) (lf 927851487487967304) (lf 92918464454791) (lf 92918464454791)) (node (lf 31339370061863) (lf 1008922871206674484) (lf 31339370061863) (lf 31339370061863)) (node (lf 114912858267791) (lf 909835989198389318) (lf 114912858267791) (lf 114912858267791)) (node (lf 13872528070710259417144) (lf 7305712384087305895972) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 82209907429036952849072136) (lf 900799098633388048) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 92487031301390908245950482) (lf 1008919574550937678) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510330785941) (lf 93467615510536) (lf 121510330785941) (lf 121510330785941)) (node (lf 3326217) (lf 120957419880486) (lf 3326217) (lf 3326217))) (node (node (lf 10330428900450345598984) (lf 783712100559470620) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 136351858475176) (lf 1099000914021089292) (lf 136351858475176) (lf 136351858475176)) (node (lf 121510733455517) (lf 747674510937079820) (lf 121510733455517) (lf 121510733455517)) (node (lf 3195205) (lf 1098993765584617520) (lf 3195205) (lf 3195205))) (node (node (lf 1826977) (lf 8265042157312772997160) (lf 1826977) (lf 1826977)) (node (lf 127008023109831) (lf 105015977410608) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196222757367775272) (lf 828743699055116308) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3219847) (lf 8117459208518689669180) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 114361826410556) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 9150512894450206359592) (lf 1237135) (lf 1237135)) (node (lf 8486430125394151096454) (lf 115455096930352) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449731119) (lf 990873288056373268) (lf 7449731119) (lf 7449731119))) (node (node (lf 110512261111941) (lf 1008919579315667022) (lf 110512261111941) (lf 110512261111941)) (node (lf 57727112241161) (lf 123153624596532) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092566125265038) (lf 14966898758) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153058410315284664) (lf 6936804524210208047140) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 114908697043081) (lf 8265096187314162008080) (lf 114908697043081) (lf 114908697043081)) (node (lf 837769598262853778) (lf 1008923972597448790) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510330671253) (lf 936823494652854280) (lf 121510330671253) (lf 121510330671253)) (node (lf 3408145) (lf 6936804527508742930474) (lf 3408145) (lf 3408145))) (node (node (lf 6107127827) (lf 10469408796) (lf 6107127827) (lf 6107127827)) (node (lf 94905178124558541550665770) (lf 860285395295158292) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123160135155868) (lf 846753699786522636) (lf 123160135155868) (lf 123160135155868)) (node (lf 3227975) (lf 1098999263142838320) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 89619862355984) (lf 114362363281476) (lf 872488965)) (node (lf 123156108116112) (lf 954858784151732270) (lf 123156108116112) (lf 123156108116112)) (node (lf 110514274869385) (lf 945860937054306354) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577896691) (lf 103364025614356) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403029131) (lf 9150287701274697891856) (lf 10403029131) (lf 10403029131)) (node (lf 101166412513444) (lf 123157785346106) (lf 101166412513444) (lf 101166412513444)) (node (lf 114912858284177) (lf 1004423677276291154) (lf 114912858284177) (lf 114912858284177)) (node (lf 14020102025499227422780) (lf 8117450188125295378468) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12013707411) (lf 1008892084880637976) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286613) (lf 105012487651336) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108007568553853078) (lf 7305757404690416893960) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3391773) (lf 882803388063301680) (lf 3391773) (lf 3391773))) (node (node (lf 33537050976269) (lf 10469998620) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860085) (lf 105013293416468) (lf 68723570860085) (lf 68723570860085)) (node (lf 12987084341976450596896) (lf 828739304229896204) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3211601) (lf 120958225186866) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074183301) (lf 1116985077504344104) (lf 13288407110) (lf 11074183301)) (node (lf 92370051022980) (lf 1008901982364893230) (lf 92370051022980) (lf 92370051022980)) (node (lf 981897982089117834) (lf 882810542942093372) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528305913909) (lf 8117513229723985657876) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10537246859) (lf 837748699420852240) (lf 10537246859) (lf 10537246859)) (node (lf 1548459) (lf 123159127523406) (lf 1548459) (lf 1548459)) (node (lf 133605092925651) (lf 6124949611188743929864) (lf 133605092925651) (lf 133605092925651)) (node (lf 2056383) (lf 1098968476817358884) (lf 2056383) (lf 2056383))) (node (node (lf 83417800140907063963435012) (lf 100063880069144) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107957927) (lf 14966390792) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 8117504215927661133832) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3162407) (lf 936852081955274800) (lf 3162407) (lf 3162407))) (node (node (lf 88521223348365) (lf 783718697629237288) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 11006631972) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 891789699013197836) (lf 1990887) (lf 1990887)) (node (lf 3539291) (lf 8117450199120411656248) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13355901063) (lf 14362894422) (lf 120960372670546) (lf 13355901063)) (node (lf 127005875364007) (lf 1015860) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 1004413780731969604) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 828752495148138532) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222791) (lf 116557896908816) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664227982) (lf 8265069196502723313736) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995624981) (lf 6125057697579801018376) (lf 51132995624981) (lf 51132995624981)) (node (lf 3187075) (lf 9002839861568947552294) (lf 3187075) (lf 3187075))) (node (node (lf 12282159239) (lf 113258019799064) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136297) (lf 891789698409218060) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057749) (lf 738667307924226060) (lf 68725987057749) (lf 68725987057749)) (node (lf 3424565) (lf 108858631045168) (lf 3424565) (lf 3424565))) (node (node (lf 270359) (lf 7379535391378320605224) (lf 270359) (lf 270359)) (node (lf 47834058006599) (lf 909832139498405930) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911047) (lf 6567779561946705330196) (lf 16040911047) (lf 16040911047)) (node (lf 3342697) (lf 120958627840056) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 120958896275516) (lf 1335429)) (node (lf 1826959) (lf 954855488301465640) (lf 1826959) (lf 1826959)) (node (lf 44535120453701) (lf 778288) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911055) (lf 7305712375291212873748) (lf 16040911055) (lf 16040911055))) (node (node (lf 7379454313395251101828) (lf 79168327057424) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31338833158153) (lf 117659958689846) (lf 31338833158153) (lf 31338833158153)) (node (lf 6510223439) (lf 1004418179181199434) (lf 6510223439) (lf 6510223439)) (node (lf 2056315) (lf 101166076067876) (lf 2056315) (lf 2056315))) (node (node (lf 7674566190327676371080) (lf 8265105194513416765456) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8929061901273685835922) (lf 1117015861212676192) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 990909030104334484) (lf 1098953083654111240) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3227925) (lf 7674692304856976687146) (lf 3227925) (lf 3227925))) (node (node (lf 10537361547) (lf 1008892084880834588) (lf 10537361547) (lf 10537361547)) (node (lf 138001394393267) (lf 882810540257738772) (lf 138001394393267) (lf 138001394393267)) (node (lf 778331) (lf 9395634188) (lf 778331) (lf 778331)) (node (lf 3424585) (lf 101167015591986) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1409392645) (lf 109962102112280) (lf 8117513256112264724548) (lf 1409392645)) (node (lf 417827) (lf 6863008546213539004462) (lf 417827) (lf 417827)) (node (lf 936859236700815496) (lf 14966734898) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577880275) (lf 107762072190996) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624270987) (lf 6862945479326081286160) (lf 13624270987) (lf 13624270987)) (node (lf 1400875) (lf 9150485882748046737466) (lf 1400875) (lf 1400875)) (node (lf 15101206729) (lf 14765514844) (lf 15101206729) (lf 15101206729)) (node (lf 1056879) (lf 7674755351953225105444) (lf 1056879) (lf 1056879))) (node (node (lf 12013756563) (lf 900812289282998296) (lf 12013756563) (lf 12013756563)) (node (lf 64325255864341) (lf 1004400582565707784) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357961290) (lf 846751503716155400) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3522845) (lf 846777889042399280) (lf 3522845) (lf 3522845))) (node (node (lf 85835946946058649289785356) (lf 8265042150715703230492) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685099164) (lf 105014366699556) (lf 12685099164) (lf 12685099164)) (node (lf 1013431976714698912) (lf 8117414146134136815628) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3277139) (lf 1098976173398753330) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2617319431) (lf 1597492) (lf 8117504252211544850506) (lf 2617319431)) (node (lf 56628540203047) (lf 1008906378532012084) (lf 56628540203047) (lf 56628540203047)) (node (lf 6241787979) (lf 1004413780195098684) (lf 6241787979) (lf 6241787979)) (node (lf 112434676543674628493180980) (lf 134150351650836) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10537246853) (lf 954842291477315600) (lf 10537246853) (lf 10537246853)) (node (lf 1351821) (lf 136353669906516) (lf 1351821) (lf 1351821)) (node (lf 133604958691475) (lf 76974940848136) (lf 133604958691475) (lf 133604958691475)) (node (lf 1958111) (lf 846767993437683750) (lf 1958111) (lf 1958111))) (node (node (lf 117108525670533) (lf 13825064984) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 860277698176778252) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 9002956938666584981512) (lf 1810525) (lf 1810525)) (node (lf 3195179) (lf 1098981670956531760) (lf 3195179) (lf 3195179))) (node (node (lf 121506840682637) (lf 819747494782468136) (lf 121506840682637) (lf 121506840682637)) (node (lf 1728707) (lf 105014367158308) (lf 1728707) (lf 1728707)) (node (lf 133056343589026) (lf 909804097522712588) (lf 133056343589026) (lf 133056343589026)) (node (lf 3440993) (lf 108863999754296) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13745036271623) (lf 15033720928) (lf 14764802140) (lf 13745036271623)) (node (lf 8486322021408760414342) (lf 1008916274136809524) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929465358) (lf 1004418178778546244) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577781975) (lf 11006246948) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187857) (lf 136349106503696) (lf 1187857) (lf 1187857)) (node (lf 167129056133160) (lf 963880279742267464) (lf 167129056133160) (lf 167129056133160)) (node (lf 64327672045637) (lf 90169080578056) (lf 64327672045637) (lf 64327672045637)) (node (lf 3285391) (lf 846767996390572070) (lf 3285391) (lf 3285391))) (node (node (lf 13745439023113) (lf 123153624596504) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524279119897) (lf 1004418175020449804) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725987057693) (lf 7453223273088327909388) (lf 68725987057693) (lf 68725987057693)) (node (lf 3522871) (lf 990902974870536240) (lf 3522871) (lf 3522871))) (node (node (lf 778267) (lf 116559507521576) (lf 778267) (lf 778267)) (node (lf 98531217821732469624815622) (lf 11409285162) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 7305649324896429572116) (lf 15503777959) (lf 15503777959)) (node (lf 3309941) (lf 7305793462074738245692) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1335431) (lf 756694357259911184) (lf 7674737355146901635140) (lf 1335431)) (node (lf 2214830097) (lf 9150566937645734903848) (lf 2214830097) (lf 2214830097)) (node (lf 44535120453641) (lf 134155384815664) (lf 44535120453641) (lf 44535120453641)) (node (lf 2105553) (lf 9002812830075578630164) (lf 2105553) (lf 2105553))) (node (node (lf 1138699) (lf 1116971880478343184) (lf 1138699) (lf 1138699)) (node (lf 57728186064937) (lf 8265042165009354391606) (lf 57728186064937) (lf 57728186064937)) (node (lf 53331750412305) (lf 1098989372571549770) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315739) (lf 7453331372673524531236) (lf 16846315739) (lf 16846315739))) (node (node (lf 936836693155217544) (lf 981863891926204432) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 64325255864371) (lf 12818645087) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653250196) (lf 7231952413996934955016) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3375385) (lf 107763548586026) (lf 3375385) (lf 3375385))) (node (node (lf 14698111123) (lf 102265050841116) (lf 14698111123) (lf 14698111123)) (node (lf 138001260044443) (lf 909832138022010900) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827035) (lf 97865930522636) (lf 1827035) (lf 1827035)) (node (lf 3457357) (lf 107764085456946) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630683653) (lf 13087506460) (lf 134153572876356) (lf 4630683653)) (node (lf 1466531) (lf 116559910174766) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 860290895269298232) (lf 1663051) (lf 1663051)) (node (lf 16309182643) (lf 108861583835156) (lf 16309182643) (lf 16309182643))) (node (node (lf 7453250302387237781643) (lf 7822176171160722800656) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 10994736881380117200906) (lf 116561655005256) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1728595) (lf 852063) (lf 1728595) (lf 1728595)) (node (lf 2105595) (lf 114360215797796) (lf 2105595) (lf 2105595))) (node (node (lf 1220629) (lf 11677319192) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 1004410478170505224) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003542139091) (lf 107761266884616) (lf 138003542139091) (lf 138003542139091)) (node (lf 3490079) (lf 936849882931986480) (lf 3490079) (lf 3490079))) (node (node (lf 85837127663780156267462668) (lf 8265096193911231774748) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516143) (lf 882810541331480612) (lf 516143) (lf 516143)) (node (lf 843877) (lf 7748515293456293724172) (lf 843877) (lf 843877)) (node (lf 3359063) (lf 103366441533496) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4765048839) (lf 12483584058) (lf 13556842570) (lf 4765048839)) (node (lf 88859811120682653817520134) (lf 1008908577555300404) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241738765) (lf 12617244732) (lf 6241738765) (lf 6241738765)) (node (lf 136355885498580) (lf 747687701318516772) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 5301739535) (lf 79173159125008) (lf 5301739535) (lf 5301739535)) (node (lf 26941189349415) (lf 14362312790) (lf 26941189349415) (lf 26941189349415)) (node (lf 8929206034056162730178) (lf 6272559592575707807752) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2105473) (lf 1098969576328527910) (lf 2105473) (lf 2105473))) (node (node (lf 954848892909928580) (lf 15033171992) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 105012756086796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555816989) (lf 6051198665889813790732) (lf 53332555816989) (lf 53332555816989)) (node (lf 3457327) (lf 945863679390810160) (lf 3457327) (lf 3457327))) (node (node (lf 121508719730837) (lf 927833887449972776) (lf 121508719730837) (lf 121508719730837)) (node (lf 97926681115941660810297348) (lf 14966636582) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 9002947933666353479692) (lf 7852564549) (lf 7852564549)) (node (lf 3162467) (lf 111063023042616) (lf 3162467) (lf 3162467)))) (node (node (node (lf 40134926082057) (lf 16644595832) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174565) (lf 981897974504865844) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405666967755) (lf 107764958167108) (lf 131405666967755) (lf 131405666967755)) (node (lf 2039929) (lf 6789203550022498926628) (lf 2039929) (lf 2039929))) (node (node (lf 44533509398537) (lf 7896107262643771342864) (lf 44533509398537) (lf 44533509398537)) (node (lf 32439284441139) (lf 1008916276016054344) (lf 32439284441139) (lf 32439284441139)) (node (lf 12544308438262509879316) (lf 6789149491433807593480) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3211529) (lf 882796793409601574) (lf 3211529) (lf 3211529))) (node (node (lf 10330320810210796666888) (lf 8043537106642709839900) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 136351858475176) (lf 990896930777956364) (lf 136351858475176) (lf 136351858475176)) (node (lf 8389369885) (lf 738667311682322444) (lf 8389369885) (lf 8389369885)) (node (lf 3350935) (lf 990906273405468720) (lf 3350935) (lf 3350935))) (node (node (lf 1319063) (lf 11275305000) (lf 1319063) (lf 1319063)) (node (lf 127008023060679) (lf 1099000916034355242) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196222757368004648) (lf 9002749779680795328532) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3449251) (lf 882808888037507132) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335443) (lf 900809545336029200) (lf 7748542345840383574084) (lf 1335443)) (node (lf 6509830161) (lf 1116985074887098408) (lf 6509830161) (lf 6509830161)) (node (lf 57729259970569) (lf 882803389875388466) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852679251) (lf 7748461254658811691028) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033287691) (lf 85771570872336) (lf 5033287691) (lf 5033287691)) (node (lf 92919941079177) (lf 109963645616186) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750363153) (lf 14966980688) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727329235005) (lf 9002857874867945439268) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5570207763) (lf 756690501989793816) (lf 5570207763) (lf 5570207763)) (node (lf 29140480991253) (lf 1004384089891045384) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211661586583) (lf 8117396129536604045320) (lf 118211661586583) (lf 118211661586583)) (node (lf 3490073) (lf 11409358890) (lf 3490073) (lf 3490073))) (node (node (lf 1286173) (lf 116558702215196) (lf 1286173) (lf 1286173)) (node (lf 9224227824150619963546) (lf 12819005460) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12987084341976450695248) (lf 7453313345080875483148) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3440975) (lf 909824988243640370) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11074084997) (lf 900812295390167080) (lf 114362497499206) (lf 11074084997)) (node (lf 10773348921001831055364) (lf 8265069182209072152622) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7181393995) (lf 12819300408) (lf 7181393995) (lf 7181393995)) (node (lf 68727329415253) (lf 114359142055956) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1140957189) (lf 756683910557270032) (lf 1140957189) (lf 1140957189)) (node (lf 102816082649227) (lf 136352864600136) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020456222141603906) (lf 16376389748) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2105535) (lf 120957285662756) (lf 2105535) (lf 2105535))) (node (node (lf 46731190542357) (lf 109955995041816) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424633258007) (lf 1004418174752014344) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003542139035) (lf 7674737322161552801800) (lf 138003542139035) (lf 138003542139035)) (node (lf 3227941) (lf 1098979471933243440) (lf 3227941) (lf 3227941))) (node (node (lf 121506572230805) (lf 981870488995971100) (lf 121506572230805) (lf 121506572230805)) (node (lf 1597507) (lf 909817291058266148) (lf 1597507) (lf 1597507)) (node (lf 942183) (lf 9002893890470824935436) (lf 942183) (lf 942183)) (node (lf 3391835) (lf 7453367412465659838520) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355786375) (lf 13825761358) (lf 120960238452816) (lf 13355786375)) (node (lf 100616656707719) (lf 14362001460) (lf 100616656707719) (lf 100616656707719)) (node (lf 6241689613) (lf 1098983325056270396) (lf 6241689613) (lf 6241689613)) (node (lf 8121147447) (lf 747687705076613156) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745239183) (lf 8043618164838932889616) (lf 11745239183) (lf 11745239183)) (node (lf 96218744414351) (lf 136354475212896) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206034056095482002) (lf 7748299118475156291592) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2105593) (lf 7231952430489609371686) (lf 2105593) (lf 2105593))) (node (node (lf 5838675991) (lf 1008916274136809496) (lf 5838675991) (lf 5838675991)) (node (lf 31339772813353) (lf 1004406080392364044) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389369947) (lf 7748299120674179547148) (lf 8389369947) (lf 8389369947)) (node (lf 3326257) (lf 1098986069003108400) (lf 3326257) (lf 3326257))) (node (node (lf 8117414157133615939724) (lf 92367298658344) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 109964384813188) (lf 1004406082405629994) (lf 109964384813188) (lf 109964384813188)) (node (lf 7047274567) (lf 134149814779916) (lf 7047274567) (lf 7047274567)) (node (lf 3178857) (lf 936849884542795832) (lf 3178857) (lf 3178857)))) (node (node (node (lf 110510650499207) (lf 954873083104755784) (lf 110510650499207) (lf 110510650499207)) (node (lf 26940786663433) (lf 116556554731572) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405532717255) (lf 909835982755938374) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905775554745) (lf 7674647265562168016932) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 79724190736521) (lf 7822347307946563190800) (lf 79724190736521) (lf 79724190736521)) (node (lf 92487031319405306755432466) (lf 8265105231896812109908) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134704470319301) (lf 801715503818473480) (lf 134704470319301) (lf 134704470319301)) (node (lf 3178765) (lf 11140923430) (lf 3178765) (lf 3178765))) (node (node (lf 10330428900450345582600) (lf 6862972507520915324956) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16644513960) (lf 860277698713649172) (lf 16644513960) (lf 16644513960)) (node (lf 123709890928797) (lf 93467883945996) (lf 123709890928797) (lf 123709890928797)) (node (lf 3260741) (lf 14764703792) (lf 3260741) (lf 3260741))) (node (node (lf 1269911) (lf 9150485872852442087464) (lf 1269911) (lf 1269911)) (node (lf 127007486173319) (lf 107764957872176) (lf 127007486173319) (lf 127007486173319)) (node (lf 13282196222757233557544) (lf 846758097833033748) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3375485) (lf 891816087292264508) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 1106053) (lf 3539325) (lf 8117504244514963456060) (lf 1106053)) (node (lf 1564823) (lf 927833890537193512) (lf 1564823) (lf 1564823)) (node (lf 8486466154191170060422) (lf 122609640030256) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958119) (lf 1098959680723877908) (lf 1958119) (lf 1958119))) (node (node (lf 110512261177481) (lf 1008923975214694486) (lf 110512261177481) (lf 110512261177481)) (node (lf 31339370061861) (lf 102266795671606) (lf 31339370061861) (lf 31339370061861)) (node (lf 8781650092016033906830) (lf 990900776048754758) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905708437688) (lf 7231952429390097743908) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 114909770817677) (lf 9150539902853831098384) (lf 114909770817677) (lf 114909770817677)) (node (lf 1089973376620322978) (lf 9150593986731289870426) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134705007206549) (lf 9127198728) (lf 134705007206549) (lf 134705007206549)) (node (lf 3457297) (lf 7674674290458467172394) (lf 3457297) (lf 3457297))) (node (node (lf 6107389979) (lf 900805692213329948) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 1004400583371014164) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510666338460) (lf 882782497342357516) (lf 121510666338460) (lf 121510666338460)) (node (lf 3260743) (lf 134148204068912) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409359877) (lf 92369915805720) (lf 8117504248913009967172) (lf 1409359877)) (node (lf 303139) (lf 963865983540690990) (lf 303139) (lf 303139)) (node (lf 114912455614601) (lf 1004418177570586674) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846332147) (lf 9002857866071852417044) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476770955) (lf 702640715028725776) (lf 11476770955) (lf 11476770955)) (node (lf 92919873962120) (lf 136351925076026) (lf 92919873962120) (lf 92919873962120)) (node (lf 15101206735) (lf 115461539561554) (lf 15101206735) (lf 15101206735)) (node (lf 14020088513050675216444) (lf 9002893903664964468772) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14161191059) (lf 92362466721816) (lf 14161191059) (lf 14161191059)) (node (lf 64325524332597) (lf 74773166424072) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798001593970114710) (lf 7674692286165279014920) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3440925) (lf 891810587452260400) (lf 3440925) (lf 3440925))) (node (node (lf 51129237020685) (lf 7822320292945868685340) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860061) (lf 1098983322371915796) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345474257) (lf 7231970430594467725324) (lf 141302345474257) (lf 141302345474257)) (node (lf 3244369) (lf 11946229810) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221666949) (lf 11678277678) (lf 990900776652734534) (lf 13221666949)) (node (lf 1368103) (lf 12214255668) (lf 1368103) (lf 1368103)) (node (lf 113263322349706) (lf 882808887433527356) (lf 113263322349706) (lf 113263322349706)) (node (lf 68727329169461) (lf 9002956945263654748180) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86321394720901) (lf 9664102416) (lf 86321394720901) (lf 86321394720901)) (node (lf 1400973) (lf 136353267253326) (lf 1400973) (lf 1400973)) (node (lf 118211795902611) (lf 6789032397843495747592) (lf 118211795902611) (lf 118211795902611)) (node (lf 2023663) (lf 765703199339659302) (lf 2023663) (lf 2023663))) (node (node (lf 83418980840614172431630340) (lf 12482723864) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107957911) (lf 105012488110088) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 936823496263729160) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211559) (lf 12616958000) (lf 3211559) (lf 3211559))) (node (node (lf 103914654638229) (lf 95668786282536) (lf 103914654638229) (lf 103914654638229)) (node (lf 1614019) (lf 14966620196) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 7674755338759085572108) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 882806689014251576) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 14631067738) (lf 14093713490) (lf 13356032135)) (node (lf 127005875298439) (lf 954873077803057204) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535523139655) (lf 936856487451033668) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712130743) (lf 846766893926055972) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706439) (lf 117657408552976) (lf 13892706439) (lf 13892706439)) (node (lf 8781505959233624260750) (lf 8265096218100487585864) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158341) (lf 738665108900970504) (lf 64327135158341) (lf 64327135158341)) (node (lf 3195139) (lf 7674692302657953431590) (lf 3195139) (lf 3195139))) (node (node (lf 14429642887) (lf 1008922871206674456) (lf 14429642887) (lf 14429642887)) (node (lf 66524279136281) (lf 909832137485139980) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555767837) (lf 6789140486433576091660) (lf 53332555767837) (lf 53332555767837)) (node (lf 3359031) (lf 1098987168514752560) (lf 3359031) (lf 3359031))) (node (node (lf 778273) (lf 8264979106917989695528) (lf 778273) (lf 778273)) (node (lf 43435608825863) (lf 936853737262678058) (lf 43435608825863) (lf 43435608825863)) (node (lf 16040911015) (lf 6789140490831622602772) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 12348883000) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 12617318460) (lf 1597573)) (node (lf 8191210140627507527822) (lf 8265105207707556298792) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259987013) (lf 1826864) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911023) (lf 7674647256766074994708) (lf 16040911023) (lf 16040911023))) (node (node (lf 900812293645844612) (lf 9663873040) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 57728185999397) (lf 123157516910646) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436465169) (lf 13557555274) (lf 5436465169) (lf 5436465169)) (node (lf 8389615707) (lf 828752498369429540) (lf 8389615707) (lf 8389615707))) (node (node (lf 936828446616682632) (lf 9150548910053085855760) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 33538930286643) (lf 105012756471820) (lf 33538930286643) (lf 33538930286643)) (node (lf 1098999269653364884) (lf 97865662087176) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3277077) (lf 103365502009386) (lf 3277077) (lf 3277077))) (node (node (lf 12550643867) (lf 85770228891676) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393243) (lf 1004410478975811604) (lf 138001394393243) (lf 138001394393243)) (node (lf 778327) (lf 990868890009862156) (lf 778327) (lf 778327)) (node (lf 3244363) (lf 9002839868166017318962) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483134469) (lf 10469269532) (lf 9002956971651933814852) (lf 2483134469)) (node (lf 1351843) (lf 102266258800686) (lf 1351843) (lf 1351843)) (node (lf 110514207752328) (lf 105015306682418) (lf 110514207752328) (lf 110514207752328)) (node (lf 16577880243) (lf 8117450179329202356244) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476885643) (lf 92368640737296) (lf 11476885643) (lf 11476885643)) (node (lf 58827831894059) (lf 900822188377571386) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027399313) (lf 14764728412) (lf 14027399313) (lf 14027399313)) (node (lf 1007735) (lf 111061680865316) (lf 1007735) (lf 1007735))) (node (node (lf 14161240211) (lf 1008898681950502936) (lf 14161240211) (lf 14161240211)) (node (lf 33538661720085) (lf 860290892048072712) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608357357961242) (lf 7305793433487435923464) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3359007) (lf 882806686598234160) (lf 3359007) (lf 3359007))) (node (node (lf 85837127537679366701088780) (lf 9150485866255372320796) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564735) (lf 122606552743972) (lf 1564735) (lf 1564735)) (node (lf 1153045214564941984) (lf 846753702739410956) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293523) (lf 7231970454783723536440) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4764803079) (lf 116553870237748) (lf 936859780147445834) (lf 4764803079)) (node (lf 88858040197222780681601030) (lf 12482723892) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436432397) (lf 945859282216828988) (lf 5436432397) (lf 5436432397)) (node (lf 136905641320661) (lf 990873288862040084) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 702640716170477700) (lf 963849490866274320) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1548429) (lf 14228095060) (lf 1548429) (lf 1548429)) (node (lf 133605361377491) (lf 8117197971152999383048) (lf 133605361377491) (lf 133605361377491)) (node (lf 1958079) (lf 11140464678) (lf 1958079) (lf 1958079))) (node (node (lf 85771907383428) (lf 14227767320) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669463) (lf 738667311078342668) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332555817045) (lf 120955406614536) (lf 53332555817045) (lf 53332555817045)) (node (lf 3244331) (lf 891820483057057840) (lf 3244331) (lf 3244331))) (node (node (lf 121508719763613) (lf 837761893560385576) (lf 121508719763613) (lf 121508719763613)) (node (lf 1613893) (lf 1098983323445657636) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 114358605185036) (lf 7852597349) (lf 7852597349)) (node (lf 3473761) (lf 891813888269008952) (lf 3473761) (lf 3473761)))) (node (node (node (lf 40133852209159) (lf 15033172035) (lf 134155183489116) (lf 40133852209159)) (node (lf 8486322024707295297670) (lf 109959484866612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929432590) (lf 13154902084) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577781943) (lf 990882084149395492) (lf 16577781943) (lf 16577781943))) (node (node (lf 26939175837705) (lf 9664692240) (lf 26939175837705) (lf 26939175837705)) (node (lf 1369121227842846736) (lf 8265123239698251857992) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 51132995510293) (lf 8117306057544056471560) (lf 51132995510293) (lf 51132995510293)) (node (lf 3293443) (lf 9002857875967457067046) (lf 3293443) (lf 3293443))) (node (node (lf 18143619751945) (lf 756690502795198492) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524279021593) (lf 12818939916) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389369941) (lf 7674584201973245181964) (lf 8389369941) (lf 8389369941)) (node (lf 3359035) (lf 111057654333488) (lf 3359035) (lf 3359035))) (node (node (lf 188431) (lf 117659019165736) (lf 188431) (lf 188431)) (node (lf 118211393167559) (lf 14966669354) (lf 118211393167559) (lf 118211393167559)) (node (lf 1108016365720617126) (lf 7674584206371291693076) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3252619) (lf 7674728343549600366652) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204363) (lf 9663963152) (lf 108864805060676) (lf 1204363)) (node (lf 6509830173) (lf 981877086065737768) (lf 6509830173) (lf 6509830173)) (node (lf 57729259986953) (lf 860288695843356722) (lf 57729259986953) (lf 57729259986953)) (node (lf 17181819088) (lf 6936804515414115024916) (lf 17181819088) (lf 17181819088))) (node (node (lf 2885787659) (lf 79173158895632) (lf 2885787659) (lf 2885787659)) (node (lf 57727649128457) (lf 900819989354315830) (lf 57727649128457) (lf 57727649128457)) (node (lf 6510223433) (lf 1099000918181838922) (lf 6510223433) (lf 6510223433)) (node (lf 16846315707) (lf 7674692301558441803812) (lf 16846315707) (lf 16846315707))) (node (node (lf 1204243) (lf 9150593946049359642640) (lf 1204243) (lf 1204243)) (node (lf 33538661834789) (lf 860264503768612872) (lf 33538661834789) (lf 33538661834789)) (node (lf 1761367) (lf 7305739390291907379208) (lf 1761367) (lf 1761367)) (node (lf 3408153) (lf 882798992432857130) (lf 3408153) (lf 3408153))) (node (node (lf 12550627467) (lf 7379535384781250838556) (lf 12550627467) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 909808494965243924) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827031) (lf 8117369110137863028748) (lf 1827031) (lf 1827031)) (node (lf 3539277) (lf 882803390479368242) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4630814725) (lf 900809546141335580) (lf 9003002007648207601732) (lf 4630814725)) (node (lf 1351717) (lf 123156980039726) (lf 1351717) (lf 1351717)) (node (lf 6107553867) (lf 882810542673657912) (lf 6107553867) (lf 6107553867)) (node (lf 9224480056519836713138) (lf 9002902902068126203924) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1155085) (lf 8043537100045640073232) (lf 1155085) (lf 1155085)) (node (lf 12550791339) (lf 117661166649416) (lf 12550791339) (lf 12550791339)) (node (lf 50033618231379) (lf 1826920) (lf 50033618231379) (lf 50033618231379)) (node (lf 2105591) (lf 8117504231320823922724) (lf 2105591) (lf 2105591))) (node (node (lf 15944596496403) (lf 927837185984806936) (lf 15944596496403) (lf 15944596496403)) (node (lf 93091568025198314593337364) (lf 891817738707189768) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510733439131) (lf 8117450172732132589576) (lf 121510733439131) (lf 121510733439131)) (node (lf 3522847) (lf 12348489776) (lf 3522847) (lf 3522847))) (node (node (lf 85837127663781805736230924) (lf 954848891231698972) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564859) (lf 882795693293994020) (lf 1564859) (lf 1564859)) (node (lf 876645) (lf 107761535320076) (lf 876645) (lf 876645)) (node (lf 3424599) (lf 8117414170323392626744) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9597689991) (lf 13087752250) (lf 134153975529546) (lf 9597689991)) (node (lf 100617059377319) (lf 13422362676) (lf 100617059377319) (lf 100617059377319)) (node (lf 6241787973) (lf 14966816828) (lf 6241787973) (lf 6241787973)) (node (lf 16443654356) (lf 6789149506826970382372) (lf 16443654356) (lf 16443654356))) (node (node (lf 5301985295) (lf 100065222246416) (lf 5301985295) (lf 5301985295)) (node (lf 26941189316623) (lf 123159932829786) (lf 26941189316623) (lf 26941189316623)) (node (lf 8043744303020015894674) (lf 6567707497755597504520) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8658067577) (lf 6789203551122010554406) (lf 8658067577) (lf 8658067577))) (node (node (lf 116558702747780) (lf 16643981336) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076653869361651826838) (lf 860285394758287372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869909) (lf 666609713886167052) (lf 6241869909) (lf 6241869909)) (node (lf 3506479) (lf 13153894448) (lf 3506479) (lf 3506479))) (node (node (lf 6936696433977169445004) (lf 954855485616848936) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 117111478853765) (lf 1099000915765919782) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 9002956940865608237068) (lf 7852564517) (lf 7852564517)) (node (lf 3195235) (lf 8117477220718175928376) (lf 3195235) (lf 3195235)))) (node (node (node (lf 79791760605864921497911300) (lf 1335420) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 1008919572671742004) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912858300559) (lf 1098986074036666436) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528306077753) (lf 6936777502612443775012) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 82209907356971112272592904) (lf 8265042144118633463824) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 32439284424723) (lf 1117002667073142856) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510330785989) (lf 91268592222216) (lf 121510330785989) (lf 121510330785989)) (node (lf 3260681) (lf 8117477210822571278374) (lf 3260681) (lf 3260681))) (node (node (lf 10330428900450345598996) (lf 8264898035527627112476) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16644513974) (lf 105012756545548) (lf 16644513974) (lf 16644513974)) (node (lf 123709890978005) (lf 6789149493632830849036) (lf 123709890978005) (lf 123709890978005)) (node (lf 3547567) (lf 114356189265968) (lf 3547567) (lf 3547567))) (node (node (lf 1319055) (lf 7600959370658021179432) (lf 1319055) (lf 1319055)) (node (lf 118210990497927) (lf 105015306240048) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282128667113555558440) (lf 6936723450620822208532) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3506553) (lf 7674737350748855124028) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597587) (lf 900827137522073616) (lf 111063828348996) (lf 1597587)) (node (lf 10805813393) (lf 819750793317351470) (lf 10805813393) (lf 10805813393)) (node (lf 57729796874249) (lf 1004410480989077554) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852679219) (lf 101165002326036) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033385995) (lf 7379400270195359711248) (lf 5033385995) (lf 5033385995)) (node (lf 101716168335497) (lf 113262180548666) (lf 101716168335497) (lf 101716168335497)) (node (lf 12396644407632502259728) (lf 14094426194) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 14020102025499227619420) (lf 7453367401470543560740) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 5570453523) (lf 85765396856856) (lf 5570453523) (lf 5570453523)) (node (lf 64324987412517) (lf 1004392885984198664) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951430) (lf 828737105206640648) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3522841) (lf 134151828045866) (lf 3522841) (lf 3522841))) (node (node (lf 15944730714125) (lf 117658213859356) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 9932890132) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944728738600452128) (lf 7674674273965792755724) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457359) (lf 114361155321906) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13221568645) (lf 927833893154439208) (lf 936857581124190278) (lf 13221568645)) (node (lf 88255274414891845003001860) (lf 9150512897748741242926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99740291233317385788735498) (lf 14966784056) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727597867093) (lf 8117504222524730900500) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1946296333) (lf 95667175669776) (lf 1946296333) (lf 1946296333)) (node (lf 837765199679471754) (lf 13422788680) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102158438002440724053245970) (lf 134153237332072) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2056439) (lf 11006705700) (lf 2056439) (lf 2056439))) (node (node (lf 29138736029701) (lf 116553870114840) (lf 29138736029701) (lf 29138736029701)) (node (lf 93694038668630720082395158) (lf 9127321608) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003407855819) (lf 108860778528776) (lf 138003407855819) (lf 138003407855819)) (node (lf 3260709) (lf 882808885621522480) (lf 3260709) (lf 3260709))) (node (node (lf 103914386186381) (lf 9150593952646429409308) (lf 103914386186381) (lf 103914386186381)) (node (lf 565315) (lf 1004413778584485924) (lf 565315) (lf 565315)) (node (lf 942187) (lf 7453376395475658784780) (lf 942187) (lf 942187)) (node (lf 3440987) (lf 7674728341350577111096) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11208351879) (lf 13826023502) (lf 13959495760) (lf 11208351879)) (node (lf 127005875314855) (lf 14630469684) (lf 127005875314855) (lf 127005875314855)) (node (lf 1495245659191197764) (lf 1099000917242314812) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 7986667575) (lf 6789167521225479897124) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892722831) (lf 9150422809263519252496) (lf 13892722831) (lf 13892722831)) (node (lf 855780147877691534) (lf 15033401440) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 81372987424776) (lf 1744981) (lf 1744981)) (node (lf 17249018081) (lf 7674674288259443916838) (lf 17249018081) (lf 17249018081))) (node (node (lf 5838921751) (lf 1117002666804314136) (lf 5838921751) (lf 5838921751)) (node (lf 31339772813337) (lf 882810539720867852) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241869853) (lf 81373255860236) (lf 6241869853) (lf 6241869853)) (node (lf 3162419) (lf 936857579513495600) (lf 3162419) (lf 3162419))) (node (node (lf 8117414155484147122316) (lf 100066832859176) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 954873085387358340) (lf 882810541734133802) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047274535) (lf 990868890815528972) (lf 7047274535) (lf 7047274535)) (node (lf 3211625) (lf 9002947957855609290808) (lf 3211625) (lf 3211625)))) (node (node (node (lf 110512261111943) (lf 981894680869027912) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727649128487) (lf 1008923970718318644) (lf 57727649128487) (lf 57727649128487)) (node (lf 113813078204559) (lf 945864779774967878) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303956283577) (lf 97867541135396) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 114908697059469) (lf 8265069165716397735952) (lf 114908697059469) (lf 114908697059469)) (node (lf 102816619585683) (lf 1008922873085821012) (lf 102816619585683) (lf 102816619585683)) (node (lf 117112149942421) (lf 828737101985349640) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244301) (lf 134151559610406) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 95667980976156) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 738671709124853780) (lf 1531963) (lf 1531963)) (node (lf 123160135155924) (lf 765688909446594572) (lf 123160135155924) (lf 123160135155924)) (node (lf 3293509) (lf 852016) (lf 3293509) (lf 3293509))) (node (node (lf 1269903) (lf 900812292772921384) (lf 1269903) (lf 1269903)) (node (lf 127008023044231) (lf 122608700391472) (lf 127008023044231) (lf 127008023044231)) (node (lf 7181262891) (lf 882786895388868628) (lf 7181262891) (lf 7181262891)) (node (lf 3391869) (lf 7674755365147364638780) (lf 3391869) (lf 3391869)))))))
set_option maxRecDepth 524288 in
private def p31770 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8d418444dd879a137226bc3cd09ad09a61188268880f0f2420345278b2e149a292c5970a49148e2cb852286a30ee41a8435587720d52186c23506190c1e11a8306861708d418542bf84660afa204c3c9081110161e4840488030f2420044038792100a223c3cb088d11261e5844889b70f3426d451f8b2e147a290c5970a4116be2c985ae8a9716542a545478b2a151a2a2c5950a8915262ca8548a1130f2c84445ad8b2616b22d5c5930b5516c62c985b0a2db0f248b65145879a451288dc22f2235430e2cb90c28cab08d432a50d1877243423d6c0470f5946063058616a2ff00e4044517d82ee45ee3e687198fea1c62171c26904da179c1715179a12a10ba398c73103e145de01a83d4a2eb171432947698fea1da28b9c18f03ad0916134800704891fb632583d50efe1fb28b8c11b22b545be02d8067085d45b603385ed081145ae07280e100410f561df83d4a107065c8414e439c8613ac2738e2c9c87390c279902a89b30f3426c5169877603740a8502d89d640b28b3c19901b2083a396c7770e5916962c585a487bf00fc1ef51658c0e17328b1c7cd0fe71fd43f951618b16085c2b385a086cb0d94495836713bd0d961b783651285457e06581dea2bb016c835c03b011140de728903709d241aa8adc3bf006a051c88c83d489b318d426c4a919522255a8acc18d018a075a8abc5970cda0fd429251558b2e42548a3866d0a49454e5d48cab09d231e27bdcf5d1c0e13a47bd44d9826213621cdc3b70735454601e805b01111d463ba8750952327cc1b18a90a29f01241f0514d824e136a8a5c5eb228d45260098088a28f016c13651458b2a165c26a45eb8bd6179c36942fb845a0bea8a1c3cd09b145062ee804f0bf201e489fc7e30df31f1c37c513d86ae059404742d981a60b621cec3b7073944ee0c781dca2731b5c32086a2a26f087c065811085cb0eec17251358ba217e2158c22b012e0ac2899c2e12263183c2e645b3895a1b842d9512f886610bc23c8408a25b44b48198417202d44b620e8411208944ae20e85d107a944a622d8459089e4082893d12719fe03c46c1512781e603d46635125a11e4494523836714c54496847893aa24701140a75121876e189c315839ea23f0edc313862b0731447611580a105691dfe3e3877ea237012412250bd823a00cc19a84eb218a42f40a347118f8e1c4288cc7810e271dd438951178b8a1a6a84ac5ed21290b9e36286c10d7e09941ac820505cd445606580c520ee017c01051138e961ce2888c3c90b32165c204475f81420aca08ac7f90ebd043e08a81f7021d443e11780450489043606f810ca21b04c426e434187660d02885c6f50ef544261e4806101d21022883c02121320c0c1aa510581521112881c597213600840c5820e8ea7202c3a9510183f2082c08650ff8b16168c0d790fd8f9643ee400872484d708c413550f98152111a84ac231212943de2238443003243d634a85cca1e7060c29850af8b3203a485750f181521122241c3c905ca120c0338408a1df164c2be85aea1db16541db86990da543ae02383dc8cab18d4098830883c318942e686630ca9077e0ef81f303c143a619084f302360522873c5d3047d439611e90e380ee1cec37ac7fb0de94386020814ea1bf067429485868d1701040e8814e8d0f1a2c35b8686a1bb1ed44058714a1b70a4411e50d9851608f211dc2270475435e2298fd4a1ab089c1988240a1a717742fb50d18ce205a41aa50cf9fb210647f350cd9a3603bc79b50cb8022002404550c98c661a6418550c789d604740a450c58bae0cd412050c38ce205a429150c1842e07c42d0872f10161f2285fc149217b1cfc387c7e70e1d42ee0f887bd10021cc285cc04307b942de0ae865b02f619ec0abc71d0fa21fda0a8c60b05c9024e0ab800b02a102460498007012142d62c985b2a1630f2c85850b3a14a053a858c0b3088d42960918121041d1d168528744a15f184424150ad87760b8a855c5990c22121a83bc1b9038a031410781210462033c01081b9038a41da846c23521191e262cc84828f071f1c3c446e58dca1e0a854c22f048942963fc87dc8f2b1fa43ca47ad878e42923a5c7f90e951bb637687ac8fbf17741f546e98dd21f7a3b0c0251ae11d1e3a387fb0ec1429e3fd8746a14b14241f042df87760b7a851c3c708460f72850c7470ff61d323b1c7f90e891d3e3b187ef0e9d427e3e787078fd21c1a84ec21f018e076284dc16302ce008284cc16502c2008284bc59501be036c01084cb088e151284ac06704d9424e0928308a12301ec0408020a11f423c1b683611285423e548835f12ad4236092862b0611422e0fa81fd03b93f5e8458fc508a63f5a845c45508ba3ef2844c18d03221122843c1f703fe0772842c40f083a34fa83fc34506ed08f6113823ca0f708c42e2830104dd39d673a907b20fe3a741888f92a1071af435a82bb073939d673a8327061e0c8c741507da0fa0c9c1918e72a1031af435a818f073541fe18a832b1ced41ee73a907a9f1f049401085c9061539d67c7831b066239d27c7ce91062e3e3a83ece6506623cf283dce851f120c7c7dc48ff892e126424588fea0f3017c83bc063041d41d602183e0998701040aa4cc19986330401280291aa933066618cd3005e3302661c027005a00cc66150738b96172403f80850041) (ReplayFast.packedGroup 6 0x497601d808aa4b711b492cc79f0f9d495e1d5913aa4ab062c0a581d8a4a70494182525182d21492927d1850d4745543514a3f81aa034c51f51b38db246ca12cc2e504b2098c1bc524da2d60b92925c3cd07961512924c65f0681491e04592458026053a921c64702863942920c65f23c7478c3ce47a38e5e1e8a91fc195041d48f639681b28ee31cac3b8480783021a4440381b28e4b15b4392523b857242b291cc25705c20b7c363820506ad48de26190c2a32303a48c852358bf21ba43bd523380d6091c15452318c16486a917c2210b5947ee1db91faa45b00ec8998020a45700ec914d1330111489e8aa9184a40f07fc0895161842e04f49039160a44b06442bc81dca44704940a9521185764842910c3f30909487e3de87caa43b47741ea521b8dc2185a90cc6e12169485e05f8da8a42b1ed43e485a4a427098c908c2ff0041483e0c5818d21210e260c083888f2f062c0c6802087130e9c1c447098e121e5a906c7bd0f35482e0c5814b03b548262d29207a2f605f2902c0e902a1480e6c78d8708a23622900c6690da547fe21b91fd8c0a11b28fdc697073647e631786d2a3ef17e48fac6e90e7547ce8448486a3d3063c8f451f180ba022a8f7d1ef08ba11547a851ef9eb2114c7b651c7874e471a8f6c56d0db2168a8f5c2b70d6a1ae41ce81ff237947a615b91bd0d820e728f3c18107131a441c451e584ae0d5c1028150a3c71edc28d51e1843a01cc8efc5a522f605ea8eec7430f01476e34984370a61476604080c9021d475e84c8356a3ab021c08751d381ae11ba8e8c6990a95473e167810ea39b03240618020a397152c2a484c30b1147260af851aa38f06042b682170f9643ec05f81b2a38b095c89251c38082033a8e0d1650c2d46fe06e91bd856e42b2398d0fb0e61201e352872d8e5a201a8ddc6910d4946e606e9136a36f037c89b51b580b609aa8d9d1670b4546c611090b4a35f088c2d951ad8bda101a8d5c19b0d3215228d4c6c70a491c7e38f87c4a34f0e2415690aca34b00f485451a3a1fa06ca8d0c0dd2325467e7ac84591b1d46760d990fd0b45466e3718778a333088c85a5197844216ba8cac0dd056e464e30590aca32318448564f7b9c863dea8c7c7070e514636376877ca317114c7505189a30a459e35291558fb61f2a07dd09f01f5452e11085b2a2831a3c35247518ea21cd289ec7d50f9144ce02b8059041d44ae3048484a22b004404447ed8baa1fb2883c3ef0a4943fe34787eaa1ef035407d50f38c12185a874c56d2309439e30582e0a1b31dcc3e950d5826218d418550c58e3205ea860c0412229120e1dd8482a12f036484b50bd8772441a7c7c58b21810b8e11882e295230ee489e480f877644ca406c4172281202e118914a9013085c87f4801846245523ffce432069168636d85a08ff708d47c747f98b2a459a3fac02b22550b661da82d886cb0d9454847ef844e42f23afc5ff0ebd1fae2c690f28fbf0f043ef47e9806643123f3c5d721a91f4611390e68f8f0f2c87b47c3806a43a23bbc5d321b108e61138238856b08ac15a42b384560aca21fc3c3087d168e2c585a287d30f041f443ed87820fb21a1c3b306850956114825484a308a412842538452094a127c229049d0cfe1d9833e870b0ec41c242db876a0b6a11fc227047d0906113824085fb08b417e44bf878a12fa1f5c3c107d512f61e284bc8a631634298446d8b2211b2296c58d0a591cbe3bb872e8ee71ddc3b9476d8eee1db238fc7770e3d1c263bb870883e31f440f8472b8fa21caa3d0c7d10f411dd63e887c28e3b1f4438e40058eea00123aec7750eb91d0e3ba87428df71dd437d46ef8f8e1bba380c7c70e011ebe3e387ae8f3f1fa43cf47558fd21d523d9c7f50f651d963fa87648f6f1fd43db478d8fea1e323edc8010ffd1ef640087bc8f2720043c947d590161f52378c80b0de11eee40587ba8f6b202c3da479990161e623b7c80b0edd1d9e40587668fb31f9c3f541898fde06223d3c7ef0f4d1e3e3f7878e8eb71fbc3ad46ff8fde1bfa3d2c7fb0f491d663fd87588e6f1fe439b46e38ff21b8a3d4c7f90f511ace40786b28faf203435947d590121aca2e1c7d70b851cde3ea85c28e6b1f6c2e147338fb2170a0f8c73503e11cbe39b81f08e431ccc0f846f18e5e07c20c4c7210311001637880048ddf1bbc00246eb8dd60012373c6e700091b8e37180048e4b085c2c585a30f962004392818103621ffc34886a30f92202c3b78321070d461e023850507c10e1e1d8838687130ec41c4452f8b1a14ba28cc58f0a31146e2c7851a88d7164423544718b2211c2234c59108d111be2c8846e89830f1426051858b1616822cec58b0b39167e2c5859e87bf0f1c1ef45b38b2616ca8a8c29d22a1451e1189146a0eb0f1c83a514f878e453a8a6c3cd229944762ff911ca20b0f2c882510d8c6a4432878c3cb21e143be11090eea19308d486450f9879643e2875c3c721d542e61e390b882a30eec0a842e187760b82243c599090d460e1e5907487bb0f1c1ee45438b2a150a1edc3c707b50f861e383e087b30f1c1ec444587961112221c3cb0885424e11a90928903166424044858b3212121a9c3b906a50d5e1dc835686b30ee41ac44d5879a13521cfc3b7073d0e661db8398872f0edc1cb426d846209b2137c23104dd0c1611a83048613)) (q (ReplayFast.packedGroup 6 0xedc1dc8c7725d6306a645cc2125d6322a981c0a7057d0fb61f6877aa603177420b8b38a5fb0edc1dd926f81660afa5ddcbe5097d2c1e014831f0fa12b9614d910e8fc3002c1f047df8d9e1af430b40bb8d7a0ee436580bb259e1a241b28c3c81772f4c57287e101762d02324c3b707724baa05dcbbb01760f743248b070fbe2e74027827108160ee46598cb90bba4bf42e787e524de17e23efcb07009e102c26f83b7077213f42819309173a32cc6568c9f023a4bf43c587b10fbe11942218c8f0a56130430c8623060e30a297ec02704e20ee437d807902e20ddc61e4b0784e20edc35e83b90d9619d4340864f0d120c1c14d8b07173930963768786960f102c0138cb318522f0c2ee831d0ba647dc3e847e197a64c1c6404649977602ec1ee840b09be4c1c3d6918709fe32040fc86bd0b5e080436285470d961a0413883b9196632e46568c9f0bba187493785cf0bf21f843ec86490ad215745834ae595ca2eec05d8c2507b949be1bb92fe984b10a464c4ba586e631025b1c3b707720c1a05dd307076e0ee41dd80070012002c0118047007e0124021826904de09c42e285db061a2d8c64080bb174a2c645be85d3082e2e5611e8b398e760fb637485f681772d041e083b707720c341dd82bf009e02ec2248b3901322f0c1f6841719650fb6113804f07820edc1dc830d172a1b9437183ed023a046c28b84dd184902ee26f930918522f0c113831d023602ec3e8823f0bae32fa05dc7390e821b8c38880bb02912d8e1db83bb057e2ddc5a58b6316ae2c5c5a6926f082e0c7402784470fa2119463dc7390dca1f7a5ddd307076e0ee41dd914f07c20f6400380090016008c023803f008609a413782710b8a176c15f8b6f0d96081c2929143076e0ee41868c8107822eec5d28b1916fa2e045c28b990ba6013c1138c23812e047c880823c97772fac1e0809717762d025f2c7af0e812eee2058bc3009e0edc1dc830d044e2e5437286e307da047408d8517228630925cac739257608f418e85d3185d2b9698383b70d9e082c1dc83bb09121214572914f07c2001c004800b0046011c01f804304d209bc13885c5057e111c186926f089e2ce65ca8c7b17ca2ce45dd8c23078208ac04b804f063a046c88092baa4df2ddc5a58b6316ae2d9c58b8b4d16a60f04116831d0236013c05087d122031bbc3a04ae58912082c3679307090a1af40fc92fd007e010c1eb9101216a23fe93788ff15ca123c47b52fd89124c1c1ee92fd2606110c98093098d8a080427e85030a8d4c0e1ee9303195a1134647530787720eec982c5ed00ce09ba981c48925fa081c365850309ee148c8b6930189121af40fc90b525fa1b2c34084312596021c14f890125ff30f465c867719654bf6367820b07720eec24283f107e609ba1efc42507bd4bee04592f98022033a97bd21d04810fa62ee83e8a5eb14cc87852f380ba101a978c50320e94bbe1db83b9026218d418652ed807e0f72975c62b060d4ba600b8152a5cf1bfc39e52e587720dda661c1d319854b8e3148656a5c3075c0d28984a5bf105c2ee804f07d94b7635e86cb0d114b6e20785dd22694b66311811f097d4b5e0938152a5ab1f6439f52cd876e0ee4182800b21510dd69668374a5a700fc1f052d193a20d8c49d52cf87720dca966c6bd0d961a02965c3b907764b2602d8268a433129c90c52c7895644aa962c3b10d221f52961ca57074a2a72960c98714de0e9c52851dda3ba08f295fc5c5080a47e295ec23304620b828fcc4d10a4d3f7e31991f89d17231c24d8a609c37386c7ef83351d1548ee010916b24754aee0198238a57302fc10a81b2a56f0b9412d85cca56b088c258921895472a8c52752b183fa152a8fec0d723f92a8e5518995255b0ea45544aa38a9a18e42be857b154a2aa455186d90d1e4ab4108821f25614ab6554857b15461a3c2be8aa50db2141c2a683a10c72251c10d92ad2563236424d92b0a567196c0ae851aa55b1a3c36c80cb03ae07fc95692b1a53a4abe3e587db0d3d4ab62449136a557087406a925b0b491ed632d815d0db6086c0bb87150e321ed43e6851b0b4a0f8c244842ca553066c34c8546a49f1b6492752a781b2036c01052a58afa4a8e36f9196a54306043488386a53f19bc1ac529d8db2154c2d1529b8aa210dc246904c8a33057432d8518a5330dbc3e952978e861cd294ac28d1ce145568aa86a8900f0e9c40347d38fa64a5474782891e754a5614b82911cc91f4e67f8d1f051633aa3b6c5a525221db43e95293a13614928d1c217030615548d19184825f0d9c097529186ce056c32e8342a51f05a4293528d8d1e46ca945c21b02f54a2632d8678825f056c93e412b825e04ac107528789961612942c5690ad615444de52838986147a940c42907bd49fe2b4856b0ac626da93ec6db23bf086c8ef4af9844215f42d6490195f2245c246890095f3126c2478af8a4f70edc0c7820e8b6315e42d8522181ce18249105279831e0e7293bc6b50c2d49d64768495158d49ce30880e9090949c621282a6a493057c924526f891a126c24b88f081f302fc10a849b23da427c07c426381ca098c172526d8986148a390c7210e3205ca935c04d04a949a61028358a4cf07a40b952658276084c0d852638e3a1daa3b8c7710361343618f8d0ca4c315a42ba89bea4bf0c2c86486350a8d) (ReplayFast.packedGroup 6 0x19ea543c0bb075e09d46378037065208fc39f87d916de2a2c05d803704ea0ca411f873d0eb602ec13a8b6301da02ec3158b6718262fcc16a82ee8c370d9c30d83a7150d2a2e2798b630c3219ee3258675185d186e31c92ef05e60edc1dc8367150e2a2c0c085130a9a06cc391876f070e4a8430d864c875f31bc157830d075e19ea3f5c64916f119ee5ce92ef0c9200dc65c8b13193e027619a809d047d0ebe05d827304e20ee41b98bf8813b1874275811d078a02ec11483af0e721d0439f87a90e221f6425f84c1218e051c325864d0cb6057434785610306084c36b867b216e1fdc026877503e21b8c04e8530855f0edc1dc9252849b093415787368e3f0b54176430d876e0ee4929830c887b19dc325430d973a2e2401b83bf0176177c13c92ef04522f8c3e887390e821cfc388877f0fb20c3427987f5193e1ea408e861d218e051c39b84bf0982192c326821302ba10f4347855f0fd619dc38f817a861b0edc1dc830d25d62de2186c037017609e43e887410efe1c445e98b67077e4bbc1db83b917d22fcc08e84e90c5605243fa83d5061a067459084190016005c067810517cd2f4e01b80bb04f21f4497783b707722f4c9758ca897a702ec2ef83b70772047427483070c3218ac5e94be3971200dc05d85df25de0edc1dc83bb066a0c141838117002e186431582bf16f22fcc65484e917a61ddc6094bd3877e02ec11487390f521cdc26085ff0a5243c464a4b8985e60edc1dc8b8924a64c2419a8b8c97134bbc63583c516be02ec2ef827905e608a41db83b907760c1492983072612045c00b8b8d0c3200cc27582bf0fa22f7c39c87a90e6e13042ff852921e2318a5b3c3b707764c0a59bc41f21a529462ee8a50965744fc2fb4a51882617da012ca51005600945af4a51966600c458b481786560cd45c4480d876e0eec11647518c52173237cca8906ce2af221dc09701322f7c97e8c6286eb00ac1ea910b00ed08b615f82d0817702ec5e98375045a45c414d8c3c848b17fc3a8911c845b08c41dc83bb045a0912187c29900561e043bd86fb0dd201e41b39134845b4c1c61d8cb318822cdc986822d16560b0c1658b21061e2cba116d30d260e30ec6598c41166e08b461082c305962f8c1878c48845b4c341388c3b196631046448a51041607e41168bf7059a042c5ab843b01de205a116cc4114a230ec6598271191208b4166843b80564c1c59b880d07aa1be421d480d8bba0ee43bd86e9191510ee1dc84df17e2013c2ee802b077e4b6c40687dd02e21b945a583eb02a6119408b80170dc610ec2238b668df317749838b3707721be4645cbf122691be6027802b077e1f743f186f90efe2e4403b83d502e203bc05c84df17061b8c08b8152988332cc61d930718c22ccc0278417053245c46208bfd261a1f8c60d86f925a22d7c0128c8aa5a30b241608c45061e2f7a8b8c23107720eec1224c8987720eec003824304d131069838c6118762ccc20b85dd04e229442fb4b37881e107459b4c2f877244925f8c675224929465288c41185e0b0c5f84c4184620ee41dd829b048930be5288c75260e322461d8b47082231049868c2f061e0b2c62d4a5198764c1c11883b9077617442e78c611666105c1228c3b260e0a6c61b82cb058631145ef9309061f0c3c5284c3b853a4b2a1bac0bb06ea2f365e685d30ba22ed25e6cc750bb22f321bac0bb06ea2f4a611c15d25122c960ab817686eb0dd45e14b19a5a227321bac37516322c925d2c4f322e12c9635e86cb164a1a049724b91809e01e2592c6bd0d961a0c97f8a6296330dd498383b907762e440198b1918c231d461d85dd16664b2c02d827104de08fc2e2873b0dd22c9258ccb9106ea4c1c58c8c80964b194c33a85f496332c642078cb296332c64592803307720eec5a392cb00b609c4137823f0b8a1d043bf83d509be195a5c8c37518462e945c88b19963232ca645c0ef00ed2c6601b8b18972300dc1ba930719122e44148823f0e821dfc98d4a51876e0e042178a50974b4c1c9878c8b174a2cda987cba5168d322e6118b2599160a3c5924c8b881e00dc98b823e987717741dc82910052105c11f873b0dd217e433a912506ee30da611cc75260e31845d28b3300522c625d2c6bd07721b2c1dd805b174a09bc2e286890ca52c662ee8291082e4c3a1bad307076e4c341ba8c61176a306c98a83c1044e0c5c18e831118ee31145928b8d186e2e9498c83ad166614040e882c50052013c6358b5f18462f7a1bac37517851bf607786e30dfa03021bad30707720eec01b837519160c5c18e8311164a32e462982c5059e08f43a0873b0e021dfc374931d1632016c5d2826f188230ec2e292db0cea194a58cd307168e2cdc58c840f2632137c1ea531d876e0eb40ce931b16962e045c180ef012e030298dd3072632137c89683d4a6330ee41dd86570b8a09bc003801302a52e9614f92ca964b09c4965827107722e9414582911649322e98693071862322c617931904e20a449658b2aa63300dc11e840f262f1d0439d877f0dd20f5496d84df0cea19621bac037261a4c1c31c831f0656305c6108c2f081e0dd4138823d0e821cec3bf86e907aa191496d437587720dd298acbb5063e306a989d21d047d4c462ee930f967208fa986c3b707720eec985c307060a1714009826e99170edc1dc8c8aa613))) (q (q (ReplayFast.packedGroup 6 0x2e0c6528c65006e13841ea87810e861654878877718052e0e2ca90f10a9a2e0c6468c6ca2e30a2c1488b28994b443465251458b2e16645bc4ca588a231ca37dc6fb0f153236652845119192e0e2808b82a21b1eb45d0510b8d9a1aec30b50df8ba60a2c2fb50db881e31ca85bc77316e533a63b982cd16e52c2e2a88b0a99af13e45c24cd38bbe17746104155802e055265fc017029d1dce5be8772996704940a74ca9805e1dda653c46707d51dce3b98ba11892461c63947bf8f7e1dea2c1c19d0b0532562ef804d050a094a645c5d321b532262e9823c98df07542c985950a0e160a187c41d061d31ae27d8b8298bb18ac28386569893114c6494c418b261654281857e987732f433b8c3e98630a5c6074c2f809e103c2e885930b3212cc07683749843165c2cc8bd522da3212609c05b011d2e2e2cb85951715304602383e08f8b2e1465147bf8dd217ca3b9ccb108aa324a3a4c1250615193615091a48c9717643a446218012005c0ce814e8a5f16542cc910487d701542f183ea80a3187c38985d5077e0c843e1811b0c9a192c10981830c420bf417d85610a5e0e9c0ad87bf0f8a1da43b9872f252201448f34bf982ba086c36c8bf7a2fa46125f9c4fd17092fc62c985950a0e15fa5f4c42925d92f9e27f8b8297c716542cc80b308892f4e315830a979f1ab42d14bbb8b2e16545c04bb386b20dda5d6c4af041a07ec97690b902152eae20585970b3232dc5a2841d082e31cc6428403174f001c1ee4b998a0e19625c5c12709b92e0e2cb859517052e26092912296db137c27984e916f62db45c2c62922892e0e09384d697030f348864b7d8b2a16642214b7980ba100a4dbc6d90d5126ce4db855313652dd634c819b07392d668f792028c43188434882fc96ab15a433c916323092d36118822f05492cfe03391ac9007128c24247ef8b16159431f85a10eeb458c33c44bf8dba1a220d1c2970bed014e01f804919da008c5ba8b4d0bae2d5426f8b5916d60cd4113861d007e0f143f487ef0e721d0439f87a90e221f6426084bf218e1934325858d02ba068c0cf81a70dae1a3c32d86a5100620143db87750a3614c404c86ef00a62cfc0f84b7780aa094a5bac047007e047466f4b6396c60c7c1908cd296c7335c19a8ce896ab2d545acc03f008e337a5aacb4d16c6008c113833516aa2d6401f81a71a9d2d6611380230fd20cd4275861d023a2d625b5c32f034a42fc1204b63807e01246764b598e721d043d487110982437c8634b57844e1fa25aad0c70e1e1cfc3f44b53a3ea08f25a6c03f1aa52d2e2bf81910b112d1e0c8854a960f0a4430e811f17762c1a590c5dd082e013c1f5426d868a09b258bc2970522359258ac5dd082e17e2587d0a70dcd2a2e1a28308950f19c49474a538802102402e84328e9300dc12047478576065c1cb430d823e0c5c17e830d048116f612982ef0eb61d22295c27304790be60ea83ac81372f0c04e809b09be31bc01b85d9162614ac17c8b5716962d6c18e811b04821ce43a081150e2205240d48a8716ea0bf427c862316d50be661482f9062e0c745c542f998a630a42ec8037077e137c12087410e221dfc1ea840b0b7a046c0a4819d19661fd420c8b4105f232622dec0bb076e0eec2de452b89be1d1c58a8c290bb200dc1df84df076e294c5d38c5d0236090439c8a4f0a560e045458bf294a702ec1db83bb14a62e2c2decb6717020e042de8a2094a7187c2ec803701760ee408d8a53161e1ce439f81150fb20bec325833b0cea0ddc61a4a538236187c2ec803714a6090258ac7470bb200dc5ab8b4b16b62de408d82410c3e294e39c87410e7e045438887d905fa1f0c1d3864c8e8f294c5c28335186116e60ce83ac861b045439c4251861a1ce411f85b90b6a0bec3a38250861b1d8c08a830c8137026c589c2cf16dd294e18f831d174d0be608288168137026c629424d817608a41db83b90776292c5298a2505f20932587c0bb047e09cc5fd409b81362dba543c38116a6046c1df83b907760e9c5498a3b017608a41db83bb150d2a2e05d8229076e0eec5118a8784961b8c04a82be81372f0c04e809b18dd186e16a8c0a8b7b0b545c1409b876e026c30d8b85062e294c1c085bc8c370cbc52d409b9852026c2de84e909e62d9c5f992e317d116f65b38b8081370c5c1c083b7149d0146114809b00a20012295c3b9148d0ebe29584c0861b09442de82fa813b02741868b4d076e0ee41829253060e005c31582cf076e0eec15f8bab179e2df405d8bb306660ebc16a8bac875f0eec511430d8c92027418683af077e0abc97780bb05860b345b58b5309ce186c5ac92cd04e20a8458b8b7716aa01343fa85df05aa1de43f5c76304a5186e5a5832d05862d4c05d83bb16aa0b5451143af859a2d7a186cbcf059a2de204ec2f3013a17642eb9308813b0c341578c6f075e2a1c3f58c6f055e0c341d78a8716964bbc5b584e9023a2c3c01b83b707720cd430e8a8b047e02743a0873f0e221f640a381490c961934109861a951702ec1398b54950f4bbc05d8b9d194e2a1c545827318212a2e19a84e9023a2c5401b823f013a1d04388877f028e05241ea8171033a102c40b8b46950f192465f481780724bea33dc00b002e033a1d7cc6f006e0abc97780bb075e0d6c13a8a87173219245d3881709ce187411f873f0fb2) (ReplayFast.packedGroup 6 0x478c237451b82ba146c9a1d0dd02f54d061bb82a4a67f0f8c928451b82ba146a404c1e910111bd60fe83588dcf01dc37a86e69c1b1b6c3b6451b87ca196c28d476d84361db26f9ce131be537b67068deca25b0a9c12b8377055504fe896813ea67b013c89f90d2a67742940b553398336064c26d50e38052322c20b804f21c5055e36d817b02ae19e291ec16906ad1fae3f58738a13f004c0454fcb843a16947d3d09f01ed2dde2f18b769a2307d485a4b639f7e34642088fca8eb3392c18e8fa683cb1d6439d823c83c7060c91e9140836b08dc5b18ce3063a34420bec1b503c606da0bcc17d03ca05e299bc1e903614cd6098850ca1fb15b43fa90fd036d1c9636c8724a21345b488482dea667064c848427b852a09ec72e4eab91160db44544e7b9cf6347c13f8cf49cf70a5c13e8ee29bdb3aac6f683211cf54cc64e9892d027625ca842c19b073d33ce033826a8fab339413f8cf08e8b177c64a87450bed1dd65b18cf28dd719140a08e4c831319043ba85a4827f35448428d3480db190436b80d50b22086433c87f70fe21c743d081f1258a1f540bb817b08da046404f868f027604fc03681890dd54cbe10d865d02b61b6c2d287cd0e321da43f9834102ee0c8433c532d8d721b1c344532b8dae190433c532981e635c2993c0090022023a72dcebf04fe396a992c05b00b20d62850d0a104a54c8e0338404a6430754049531fa2fa169298ec14102ed4c6e3a5875ea6330814085513fa27e01da98bc12b09b94c5635c86c70d014c4e0cd854aa2c7458c2d2530f81ba0b7a986c1f303fe042a379c02b083a013464a86f300ed4c0e10f81d6a59b05748ef52b780ba101293bc21f02151ebe08d87aea18308c48604483a212120a84bc1ff212d0c36311830c848b0f0c122523ba57a48ea898d131256d482610d920884b31b0493b40e581ca0962909c235242542f62e490bca55719a4966443d8b9e10f25b5c02f16d51fbe36b87eea51b154c9465243892a4aaa90ac5732485478624e91e08e4b0e94392480ba596202a8ffc12d242947be10b91ee985f15546174bf18ba62fc20d1c5d1034547a606b91fea3b70eac8f44187830e476a2d0c58b0b414a8627c92e29ca705947294c8b8052322a401c609100547e633491f8a44b0e9c95045b1844216c28f6c22124491fd610b91ec877f0efc3fa475f84561d7a97fc13519d14b1e06f92c6a443128c91052fb83e607fc08852eb801a003c8b252db8fa60a1c14a8cf0a5a314cc22452cd8b96172484d802107ee149295fc03b0a1210941ed52518ce24942947c57b251d0d0632e8340814f029c05190aca52b168c92c846ea51f130c91fc1910a8d40fe36386c10c6e459280cc065080540560fe81f503b13eb60098163257d3e862f284049f3701841074e5384ba0d5a71bc29305324a526a3c0d5092a11aa238c0d70c0a11c269ecd3d1a83350407880f51b19350666680f31a0d34f67b98d399a8603bc6e74d319a62384418b8df09a630cbc18c8e7e81b7087c06d820e9a5f34bc6988d47082e3502698cd2f1a7a34c42098d389a5f34bc6a38e371a8134be69e8d2e9c6f351c20f90149a8335048144d478836351a707ce0f063a0cd47d04e0f9c820c7c7074e0d9c1a0c7c18e8e369c1b383419a8f9a9c27394c7d683351c25394e18f831d1ca5351e20e8411207d350620f8415203134f66a08d47081e34f26a0c419081a350290ac2030402480e7ef830aa3df15548c251e78ace39228d6d1ad23ce296c09d894ea3cf050c09e893aa35b24844c2814113390cde17a8336a0c7181c1374eb79c7e3adc19a90628a7702c429d8448a34f165491f51a3844612c4088517782fe07fc8d34c2f830630ba882c217036130be10b81b297e71b6c94444398dca1cdc21c8b208fc7325c5f18bf48f5f187c17d45c18db6086c90a85188347103c8bb41398272068c5b98c41196211541d7cb7d1925068e09c804307c2068c2e982cd178d068e09c92f1196214bc649844d193a2fa45a290b908160ebc3f18cd30346303a1d7c13917e6328c2848ba1023a137c9788cb10a5e324c61087af075e17046178c31889a3272617c52f19260f045f48b45009e009c37780a1058e2fba1d7c11d075d2e0e8828c92827304e461090db17052cde31484dc82732cdc63981391842436c2e8803507aa1dec3748bd519a617dc6468bc70516303a59bcc2107c610bc639813921b6174401a83d50ef61ba409c85d118422d146188c2f166e327285fc62b0ca508fe01990bf047d443608284b29723174c2fb49b3936626d25c2c29b21512cae36d91a28fd30a7404647e1844e1fa4889875e8f8b13a4651413982721f1463984f319791f163f084df0f891f8609c84e918e504e609c84df25a504e626f8c210b2e16548868b8520ea04e43f084d6827304e459e84eb18822d2209cc13519822df45e3804f082e0f0466985d3052204e45958b9082730a442e98227028204e411f87390dc6324c04c8b728f071e0c3a04b8589be46b45c28cb109e232f28d6ccb109ca328a886c4df229d32962e9828b21be47d411f4c8d853a4692601c29b22352fc6148823e9797074c2c046f38ec61bca5dfc03726252e0e5d08ce90ee616545c18b5121e21eb45f88bbf177211445e54b8397422e0c5f88cb0970732dc2e98ba10ee616548868b7321e2)) (q (ReplayFast.packedGroup 6 0x50b6150829d06ad49861aa829f06b12c2e585926082af086c0ab542b806e00cc7165399a1860dda8ccd1990c26043c8ec93bb01860b34153939904621b1c9ca852322ca13449555399854e18249cc541393422a941d38adea4c349845864b0ba4c22c2a8ccd199273b184c087539b9b5640042298ff0a3330b3406580ed04e21ae430991990c12181c85c82ab054e4c8c1ad8231280a41fca098abb157a216c8b293dd1a871b6c6a1905f204a40f49ce939aa853007c18554278bca1022a11d4230a9550963158308a84715242658588a1cb00a4872542186da4eca69fd4212846107c2098d3ea847354420a9044a843350c81e841720bd507e10b821b124129ae5378a6d0aa629aa3acc7591d7d50762c4858509ee152aa0dcf1b05aa3beaa0cc3771699505e1d48ae0a82b403c7f8841d1a51504e4af895ca823350c812841d20bd503e10f80cb0215503600b830aa8171794200531983ea4c62a04c0150022001c12e909900d12ece5d982a89f133ee470b83211f11501e49d892107522562a02c0671f414f365308adf134225549e68ad6a807410c83684171a9d4f964ab8935129a24844a886db27c9500672990bca5274e5494946938cb61a4a9ffc84d10ea0db441553fd90b6122c42f53e7909a21d43208878a7c74f9c4a553bb83ea4eea4afc95f27c625829fdc5110afd4fe64aa821313414f7e31593dea7ef25fc8e9899aa7d329648e98a22a25f412c812845120b92cae89785e5085d22165308a5f16562612440c88509162202565cacb15be298490a89a0a76b4fa49da53f58d9e1b349f9c0a50146083a459c49b091a22ca9f8c007001203aa9f7c06108094fb61ec8d2ea7d713a41df53e98bce0aa29f3c48b12994f9610b9258a7c7248c9d9893ca40f07cc90353e18a1a14543148652a7bf4e4428853dda6c22b142458abaa7b721c4246885ea7b30ddc14f8a8702d24e441ac53d786da27429eac41d19994f4e8908652a7a347a456d53cf84360db433c53cd82761cb2989c3cd079621a49898856a79708cc11a8867210a21529dcc1f527712c9609d82130dae1904592472d8d1e15840c1872c8cf3190436d8678a33b15ac8ce53c982b6197410d8641265e03d40ab53c78f9607a487d81aea78b1b5c109813d0c7e2c929d1c57b27454e7610d91050f9a1fcc36086c70b824e7494453c384361b6492c528b94a610aa931c6c71ca643440b48fa12722149a1a1c34324c64a2a5fbc6d917ed496624883e50b4a49648e953c1a17234ba0afc0d70922057a661c12519850a8e118822f05454efe10e84950b491ef60fa85b28d2716440c386930f791cb60d8872d22712c960ad865d16494ef626290dd83ea148a28cd0dd0a3105961aa835302ca09aa99bc6d902764cda9ddc20502254ee61028110a6db4db41ac539d896a4e723b6c6db0ed94ede262852282eb03bc0ba53b38dae4eca9dac26f05514ece10b87d6a76304f41e88e2ca75f147c27e842e97ef086c0a0856517ed45ee8bd9184a6db07f41cf514183064db48a053378ada4cda9d6c231046a0d4a3ebc3a90fad4eae86a90c2a66f084c8c287cd0f961c6487d933702ed1f5e2b686410cf319e48c247bd8f7a1f5a912d225074e06043b853a98c1a17329d3c6390a21458610c9160a73f05a49cf8a86a74b38b471a841119bd4e8e264923ea743050c05f8d62a73f18d41ac539d8c7218da9cdc02b00ed4e668b68430a72f13140b3c5230a3e059c2025395879a0f2428f539382d20d648619391846a0f34919c6350b991db63b69233025d4e3e01c808ea71b0ccc760538b864239fa9c4c40900ca0d629c3cfe705163a3298dd31b0ef14c3e1198231261d396e72d828b04e63bf29c2c4c50a3d4e0e2e692db898a430a149d2db05261f4a9b5d36b14754df636c937ca70303ac107537f842e22729bec5690b394dee3228641141919e63e687cb0fe61f6c33c93798d5e44e29bbcaf715d6191453753759df20b5478c5373a0be4094207903ca6e3061c906d20d23d14dbe10d815b1d01478e06b815f82be478a9b6c72d03614dae9b28a38a6d3191c5315367891629c24ebc6410c7e275a9b2c6410c7e28929b1c7db0f35256e246849712b54d86246849715654d7e2469294a44f489c8dd5209a412474a9a8c64126a1478e1f2865f23c54d760ad9358a6b70a2c1398cf8a6b31b648ef53578db2086c94a53558cee417a9a9c2891d7d2d5636b85690436493c3578b54a6a31b5c9a7c569043626da9a6c29704fa0a2472e53239a5e4c8c153534b8c7e41829a4c48d11c548261f1842aa31f050427a517d8db619042b486790d5e1a7a8b0c0730a352c965928678a2ab03dc8c7817c9c2704ec70951058db6169287ec017002603aa1c2c1d50df50cfe2d187cd0f921da43b7833f05aa0e12740d17d0b3d20262b3821906da1b6c40480ef22c1202609d836d0db6202498f4e7d82d20d620bac13b07521fd42b687cd0f961c6487d817503d24412709c3a921f926de91389b69be71b6c320856d0fea0ea48aa47f780d60a9a0d6c21b0b4a1f2c87d813b263e48240f480ef03591dd610d821911711c767098df31d023b1237dce0f1d7237bc1908e7c80ef013c96f86fb00ed06d60da87748e2f190436b87170e3a1f6c3fb86a10d5e19e2740c321066a3a029a3c70701ed4d160f98546a3c7) (q (ReplayFast.packedGroup 6 0x118a54fcac9100e2a7a92cca3b145e1b5c40351a985560d2c15348a38922223c248819f11d61ae445186130b55228e24880b711da1b047c788ef0dae46a40cf88eb00321ae430086c70a9a184c85a82cf058e0b340f981f5073a418c92c92f900d600e4067801b22ca4b14451852325b6133c2c352c58dae163c32d815d02f61c5496288d8a5f310cc15582a7078e4bc483a84f720fe40fa92cc87b0c123e8440b90b91a5e238246dc3772769228e46d8807114548969bc932aa38f0cbc720506386ee418a8d4c21311393c66109813b24492b667ec8a33a6aa4182164c21d2209067e30482c90936067c10e8ad90db602dc2d287cf0e0e28cc03592f89a8725641b68a649467087407b80d501a628ca49bc985238e293a0cfc2cd033d207e9e88ac8833f02dc56c860905920d6c10e86db0b4a1f3c383881f00d6067c303859b09221b041538d4320fe12cc16782c72172401493c93231e323e7c9618381155d10b636786c10d9a06442a481cd041d067e16680b715b21824164835b043a1b6c2d287cf0e0e207c03587c90f3218041538377069624dc021819f0c2610b41f1895f27ee4fa48e987d71591257e36d897f14761f5c511419f8c12166c2489405096634bc8d4819f12bd24de2cd8491044a02dc56c860905920d6c10e86db0b4a1f3c383881f00d60a9c1bb834b27ea033a40fc21d01ee496406a80d3126d0b2616684910592207c06680c5169a181c36390632802206c2e652f9859a0aaa960c2a500b635f240fcad909223e3c40f42c9892218249a482c8976741d4216481fa6fe1b6c477889d0fae231a164d2c1018a033456c84910d820ddc40f822f05920a8414d82c124f2206c30484470c0e124436390990b9a2ecc18190d50042223c300821b220a1f243cc92f9043644143e487990d8201a40ff854b268322fc47191e911d1207e40f92c1018a033430384910d8e350c03f8819103641de1bb943100420c0c2e64d4386ee0314304860709220a9c83f834b04ba03ac30988c107920f1c21648c18462031406686cf0d9a008483b85cd031604cc26684d120ea2caa40fc6090c0e2b642cd849109660b1c16690b9103e0a7c95b937326ea230240fc35b0c12181c13882a7264608c483f94051122207c6a185cca583166c248822506b62b6416692c100d600e406793f502b249f444752c189224b041bb941f15b21b6c2d287c90f32166c11286090c020a9c1a593f5019e010c21792f987c622fc8e988e2a583124440b92c125d70b3415352c186ee166c248822506b6182456c907f069650149fa86090b3609c406784b3008634bc9758d431121496636d85a524fa1f3c0f79346a0c70aac152805b20c52b664ab8a630d82466492c849b0c1243e457084f584361b642b48a39158e168c3e687c90f661e648f48ad90322152c2a484b50af62b340a0864709e9496653184910c1202dc92c52638436167c9e38e80a4b3268c10d8ae124ea384a8ccc49111d93e9e7d385a2a07b19ec8704aed957a2bb44a54fcb8262136a690cd2108223f227c7c8c711da0db44474d7d8072022a6bcc6410c8a242247ac8d711de23949e2889c893b1b6c039849d23c207bc7e548f185aa1f820d6c1270a1500660068019019d067e24886092816184c69f819f05560b344b188e0833f1824a0586131a7e12441ad81ad12c6230447888f9113e23d447b83b501ae084c0ae86db11fe15ac98f8f8f033e373a0d6c6c10c12502c3098d3f09220b3c16382cd054e0d6c83f93dd07323e7c0d68eb5062e4b0269cc6c728020d54a14916499f734e40778cfb05aa33da69ccd7905aa35f2576c36d14ad26a66e084171bb506b64708abb157a295c4cc86db0359258e6a08d3891033ad49ba8f19209638f43f0906090f7001c97c44918922032c8cc888112c64ad443d49638d8e08c411a861327720d6243dc6c72332124444080cb0c12021c0408613226e0364976844712ba21ec8b29091060650c4a00495ba4b22b1c56e8a39157a2b4c9e18ae09103506495a8881010e032c30480810c260f6c89b80d9088e25741bb91251f86112c7ea4881810e032c30480810c2644dc9dc92fb01b24bb4223895b12ba21ee440848d092e21ea4aed0251b9e114c825495b8c0e459495384cd02964f7c0994491a56a4664043807b0c123e8430393410922184c931895b207a26a44ae896307ca25a24d4d199010e12444a59199010e1824303807b1f424d0424892631351256e4ad895d0916258a4d4c60127c912468cc9341010e01ec3048fa10922184c97689a906da4f749b98a569353021c304860700f63e8493192ed13524f749b98aba93534bb4035821b0db64f7493e937302ba26a453487d715d949661b68a6104361b6c52b8a2314b2496452e50d3881e434a248d199010e01ec24852638d8e4f649315341a24a4664a1d808712964d048cc522585ea4892a1dd199010e4bb4309807b0c123e84035849128764f749b9543b95762a249ee812e89234bb430986091f422b7455e8609158e12449b954379be200bc6af5341810e182403d906325da3e84a1b9340a8731b5c56f54378542489e7e68fe7081e3f0a7d5cfd91f8610347e645bd80aa16f2761c56d244d393e7278ec3063a3eaaa1ac2bb01694cce0cb9332a867088c06f84a9022150c614f837721320d62a17c57712a5) (ReplayFast.packedGroup 6 0x501c9f18641017e15d46ea8dd103c650bc32c4493892206dc44743a381160a9a0dbc1750c12181c24886010d8e06dc44e89a30c2620c44d28835105e25fc419899b130a17341da8641091e01b44cf86cf012619648d68e40836f18240cf81b70aaa184c1d1836d14b202fc2478dce8747184c0db83a30dae155410981750c12181c0cf86c10d72124c38b864102760ea4396849d075a0b14165837f20c64f2c98987090b99127624e85ab0aee1c84561471794b2213442585cd017e15d42478d9f100e0ddc527830108de0e6c162839e8927182430386c7092604ec1d4871702f201ac4b144939096213440f84930b9a1b3c1ec47d79b3e03bc68c4493909a295c40f85cd0d9e024c9d88a5a874705d430386c110ee21e42e683a3075a124c16282cb20c61c261808708892705d40db855510f221dc30386090b9a299409d8d4314762b2430086c7157e01cc249916102f22b5438a86cf0f32024c32c8acf23a619141f18e2127b2338a1d1c19f02ea06dc2aa887910ee181c36086090b9a299409d8d4315921b1c30980bf091e1c846cf8d5b07460ddc0498aa90d9e0c0456a839b22c207cc2d98abe8e4302fc2478da88aab06dc10981750c12181c24886c71f1e0b6c39086d71032206c46385cd0c8204ec3968c2311d2239c26786cf11ea19642aa903f06020eb23a9c233045e0b42390c49111dd1b3e9cb93bd0b6515566bc849c85b723bc1d488c6836f05d430486b90d8e21d45708ac7233221cc51f848f036e0d6c5319125075215541d682db22ca0c04688835485b7298c1d4813b042612b457680bf0aea01cc8aa41b782ea18245639199091e28fc4398ae110ea084c0cf86c114c604ec1d48555075a06dc8b28a390d9e0c0416d82c50e130e7c237c1f30b650b6e1808abd00e61c2418083b50b221b0430086c70e4205cc0bf8715073e1d4c3cc82ad08de0b6c1f183e5048e4e7c5694709957a182430386c702b205741aa835915a60a7ca02939727d91b3e1bb86ce836f28fc10984ad017e15d40db8abd0e5201cc9a345558c122b1c247819f0aa91b3e05f8d9e8aab184c90b406d86da196c0ae806c893b024c32c8e2683434354543417582ea255424886090d8215540ba8add2872298456f864104320db44d0813b18462b4411286cf0d9a2c9454781690e1202fc9aa8447016202b41074175892218242aa8175034225644a68921127612546f941af80aa09520d0c601092218242aa81750db61b1c0d781a112fe266c4c280d3092a4efc1b6864127921f343e489910fe61e64944846f267e267a0d0c6c70c121b0424885550c0205d40d786db283e23042b687cf0e0e06841ad912527fe0db47298a2314b224dc069849524864a5421a83e3093a02fc21b80f714be01ac0cd854923965074595449da24a1824300925112b5068630084910c121b042aa8175283e1b1c0d788c10f9e1c1c3e590fb0f9215b436d895f0fae0ed40698a59092a490c94a843507c6068424e80bf257203dc442817f00d61524a0e842e893b295c05f849c8343162c05f80f724c606840b686f0835f1b6ca0f8d4314ca2b244d284950276202498f81af159e05640ae8adb24da2b520bad41f14c6255c4d18ae124ea05d4709455591d63e3c44e88ef11da4ecc46341af843215540c191ef0f9a1f2c38c90fb02f203bc0d748c18dae43a2451c89d074e236228dc3a3074a26920cfc6b90a361c6c0cf481f94b2295c8b08a5c8e37184c8d84693959228ec247881e885b0e94553419f833e146c43888a3018a0334436909915ba182487c86070d82180436382cf058e49e48b28d390e3641dc14f805d00ae4e7c21686928e37146c06680c50922067c438886d21320b3c36082c724f234e416686130c12181c153871b04ba0d1407588c08d2750e45628a3715be2b5c5688aa5076a157434948a3859a418a38dd0b926462aea382c0d501a628f2381c3a90e59146e248867b21c2228c304819f016e4b1428d892112aa25344ac9407042a123c2ba86d70e0612b41678e23200e078ca1791ac8e07146c248887b0c12205c7d0894b0c264f0228dc19f0c12228c248867b21c24b1400c80b70d820864381883512fe26944d089851336123c06986d70c82146c16782c7059a4be48b2806b20e603dc0528705073a1f6c4ca8691074a1a8228dc98506da266c10c887b102e3e844cc88db00e6146c928899e8e07228c10c819f0c12124433d90e1258a006405b86c10e0644949ff8d4306da1b5c2ba82cf058e201c8b28a4f06020e62381c19f0c12228c248867b21c24b1435c871b0e0615343848a9f895a16aa384c57515bd1c0e248819f0c12228c33d90e1258a1c6c10c90f9003202dc360860126aa12b416782c7059a4be40358039019e02941ce92590e122a7c1e7848f01a6086407b87030f32482297cc4ad0d724be42d5535595be298436b8641075204ec9e681b718461cac5688805239644e40cd869115491c6e33d90e110f602dc40b8fa111b608649aa80d326ea01cc9bc871b0e0e126407b537982f205ec09d815d24a229729baca57157e04ec36b86411846494455b5355944628c409d807319bd4b1605b89a3147e255c56e8ae114c6085409d8575075206dc3948707158e123c07b8073157a12b41678e228e1349640698a9f091e1c2254fcac90dae2a7a384c0f70e12))))) (q (q (q (ReplayFast.packedGroup 6 0x1fa28c7c3b90cce1b4a8b1c60b1d89458637084b10c2d456e0598448a0f312ac06e81511cb7019c72d4e0ba0f209ba574cae9066a0c7c70541ef80e6086409d80bf02fa1c9c39487190e0e05cc0f780f69b8336dc6e0840f1bb5365e6b9831f1b2d396e2f6840499eb396c67a4e798cda1492574cdeb064239e2533cfdf060d1dc69bb915514ce1904574438983021dc41c451558c7e4da24c5c5750aba262a883c6310c5a1b4a882c6690da618c42934c3f888e42c407090ac97e713dc1ec42ed99520a2c39e875b05d929d65f983dc83cb07941764a738c4e189436946a38db2159432386910d461672538c5970b2a16645398a75096e29c261ecc3f187a083a7e9d1a1058e3f4a16cc60504920b62330c6630cc21732880c257247243a616182a4a1b33f847f484e71f8541de3328680a0e70fbc88382050909418e253860924353f8e33285249fbb134c2a54fd381ba468a7e8cd071efe10747ab4d3b9a76298c3238af69a77191431f8a6e84eb34ec13a828f050639527e5c40128163f062f486d294174dec5054fada5862afa7c2cf8106363caa690cd211fa13dde95e802122d6016c1724a0b94c6282c3238a1c9dc709cc1438ee2966f145459b850c95430e945504f599eee120249bc9371ead38162e293ee9997332c7ac8f8509e6381269dcf3b1a7639927bbc40700c21e227b7cf59083a34227b2d3ab21a13d7e09c8cb69da71b7c85a4ec58dba185a13bc22704ee013474ad10104712d2e5a593030b113a4e4b889f5074e278a740c9a11cbb2b7c2b08ad69c8b13cc3254d919eb636442298f6e9c5f1b6ca1c4e1d8cd24eda70cc671273d384e33493849b8b18148e94db58cd23eb25f8c02917e135a634a93a29a9b19c491e4cf38bda33ca427c16323f10936427824c9a872a441b242759da609d47384a9195220d5c01c93b888f311e47d04d3b84f23b2a69cd0311bb2114c8294d33820a10aa68cc45d08ae367a688c00b0026023a652c0371949342e8128d0588ba373a681c00d002a023a67cc05d1f4133d67368f7f04f23b3a678c40d08323ff2675c05b0bcd33960fe854699c711446e344eb89d636d266ecd6f089635b24cfc99f1ad1336601b92f6998b33147a54cd188b611747a94ccb9996381c2768dfe999713c42778f5c998b399c13c8ecc8953088c254810c984703740854bf38012111a474cf371fce0a5c68d47d58faa23a2595ccff1e760a147654b2599a20a0c6624ad39fb2346c20f8fe6958f086c7404a3f998e10746cd4a3d9996103c668499f9d26114c74a499b85aa1bca3ead34d26b61f52325c64b0bb200dc90e49638baa3b124afce191c42139c70e486b823a13a48ad428d851a21ac6788ce5050633aa435c86b051e09d467c486b92be347a146c86b05320a041468e5c8bcf179c135495f84f233d2379c2850de5256e4ad84f309d23f8a4adcfc909d63f024a9c95319b233742738ce292a7254c27984e91a99254e69d84eb1a6524de7c084f31c0523d6685828f19cd23a668388db9d9e09dc73648d99ec2341c20b8f7e917f27dc24689fa910b341c7bf82851d9d21d643a8d051eee10747a9487590ea106420f8d0290eb342c20d8f5a90df341c73682911efd21ae74682771dc120ce7ee8edf050a3462417cfbf1a3210747ee481f903e34b469184191a4d207e40f841f083a3fba40fcff5083640223f6c03509e61fb2404c6351f951fd67b08f57081e3dfa38bc7f50e2e3d6c2068f648feb3d4c7af840f1eed1ecea0f93f88e5b39142738e2e8e4336347ab84531ed51c6e7be8f5708a23daa38bc41308323d3a384cf370daf3dfc33b8f808d9f10446e24693827a479a300d0110cee403a2e0c3c9078e10ba2dec2b7031e0eac1ce45558fea43641c444f5a4da1612264c195284512762f185bc8927161428a4491899216221c3c4531fa50cde3ce8765066d062636d818886831b6c8b18bf283d3387c746831d1f19078e1a081e9070d06de10e81b682eb18fc2b2924e80db1ae40ba871b00d9067e2bc919680db05d430486070d82184c248806d12b2255c4a6882b0dae20a449a89550b9a087424d85690b461f243cc91e923fa254c21a8b47099218a49a5894e80db12440ba86090c0e1b0430081e315ba21c44368adf287228dc435886f158a17341da848f14c2067c320806d154a2b441d286910d4220143d091e923fa2b5c21a84cf168d11be2a5857e83c7124410c81750c121b04300849b03c61b6c88287cd0f921f2c3d987f30f321f6c24e819f08de124c52c8a23149e490c2b491e90d2210d452f869f0322152431f857b14b5124e1b6849288df11bc532449da7fe21e48be884c8923124444781750c12181c24886c111d622fc471881b11da206410d9349220a17343e48799268247f421a8b47096a133c2e088e6833f05d4303819f0d82063c1d5927907361d4c16185cd0602418a249c219220a1f343f987cb0fb645f2237c6db0d8218043498ac90322490c21a854b0a9212d42a6857b159e19148c741e3843205d430486c10c022b7424d8ae1158e28fc0f186d90ad210d492d85a283c72b7424d8ae109ea298a0dbc0bf233905d6304819f02ea06dc24981e3095a25644ab894d124224eca038641017e123c3908dd5058a0eb423793d283c7124c0db8921042a255c4ac86d702ea18240cf86131276) (ReplayFast.packedGroup 6 0x49bc1638c63057e2d7c1e1809916be00bc00b8bfd017609cc13b8c1b062e07b411c82510e72000c3b1824e84ef0edc1dc830483db2d7c5fe83b707760c5c51080bb04e600bc18b82390e721d8c5bb8c6105ee09dc59981ed01da03cc865842718cd07b639e875b05d502765da83a1076e0eec15682d1016e027460d8381062e2882012cbfd017631141628bdf0f0e07b4599804d04fa0b3c1658b5f004a0acc5da41ed97fa3114162878717be02ec63a827f059e0b2c5af8bb5087600bc65481ed0e721d0439e80550e961c043ad8c610ebe318c5af843b17fa0b143c383b7075a0bbc0ce80c101e6319c21384730f4b432c22342ef81da0bba0f6cbdf01761e1c13981ec8f1f12ac3c4478781760b545ef4767a14a1ac601d81528bf30e4c8ff42fb8c0a478a12ac5df06760a0c2fc87dd0ec6045412a800305f51a2e02483dc8b770b5415945b78b26166488645ad8db226da159c09703db07b42db85b521420aca0f6c23d03da1ce42dd874b0565163e2e98291191647d458a41ed8fd608f20f1c36105ea197434881e30fe24caa0f1c7670ede078a0d8c64f0b99059e1dd860f0da504360f6810d0912059c3c781b10b5a16ac0f986df0f0e18a427e8650836306c42c8858f158204340b381ed0f1e15dc1f08009036212243d290b50d621adc35a8629088e1a2a3d2c167021a07b43c7857707c2003400483d9078e06c40f981f522ae43d422387510a951e3e2c6859103622b0a0b3c1b10b221634561848903da47bc08681670b8a1ac40fa81b10b221e3c8ab8ab28f1f06c42c8858f1581059e0d885910b1e1e3c560810d0c4a18a40f681b10a461ef40b3478f8362164442e84890b1e164408681b103da1e3c1e685cc8f1f1ac40f987870aee19442548ac08f0f151c35a85aa8d6316b476985770ca112f60cc8786887f00e48f341ed8b22162c0d88ac483cf459476241b18f1e06c436e8653021906c63c786e10b1606c42c684890f1e1adc35c810d0c52163c580843f07de2bbc24c891301be1e2487886b709124ee429141b1821a18a43c786b90d6a122425e81b12552151c91f81f303fa221c24485ad0b1e162c70e8b05137229fc2ba83a9075a31620d8c4890f1e0434315854d121a15dc281857b0c9e06c43d2858b23de2aea0d8c6b103da079c2c7858b160a26e453f8b03075244e4402872b036606c422c8c1d188e0c741658bb6897b120425e8788921b1e3c08686dd0cb110fe21f84849207066c34c839a91cf10ac9698430910f32bc22b845b18e2460c5b847b1879617323d5ca730c52189410385228f4f133c29147a58d721adc839478f891243ca3c5c60909011e1e0ca80208f0b002465f46ed9c264a0c33685cc82cf133c33481668d174ac429144bd83fe11fc2a544a99da6199486e410d821a32d224fd2ed021d10fe102852687e7066c8e843e98c121e22111c0df090905560588448815300240aa4043808602a4067410da4123014086822320ea2dc2111ccbb0446461c27b84df0f162dc45cf8ca1217212f421287b116861d0c62782cd1789088e26f83c71976088c01f92ed084a32bc5b88c8307d21e1c3c286ed0f4e1e3c25e8ca107e60b1c5f6843f192243c405484cb0986468a1f9c44d21f23242111c3c71976163c2c58489195e2dc45a18043217210c424f844d192243c405484470996130c1f98021110e2be42d68223019d127e26f858f0a1e328425e87b10e860b345e28b0717e230ac19881250d163152086d209180a239c08684a9229e137c65d84f7194212f43d587a5093e3032473ccbb007e4bb41f0842509be116c65784f70f17320c6128ca0821b301408691870953116c657410d980a32ec22d810d09be2d0c6578bc5173e13dc6278be5194104369048c050f1602dc1f083d90012113c08684a901e22d0a254c58f0b16239c1f78afd0952240a086c44f001212245a180f1021a239e2238c90821b2d0c05b858f0b160fbc473890d021a25a410f89b9027a2dfc8ec8291141d239e2c784a911cd1e2e65d848908620f741ec90eb0012008c26f8b1b164e116c3c54b2780a612f43d88bc50e86313a3c5c0b70f152c6e2c78b1b16fe2e4c14880f100ed1e2e5b28b4f089e0fa48ce878b0e862c9c5d18b9b25a22e5a593cc4f164d2d3e5a78bc11792113c9688bbc96cb321c5b28c7f089e4b4463e4be597ca12f2612c3e9184a12f2602d20918e232ec2e7844b1922116422b8b71059a02a48c68cd909e6173c2258c91059a02a48c68caf25ea312c8fc8bc1180a01040e98331019e03b48cc4cd9859e0b3490b8bc919b2316290bc2cd25ea312c5e08cd9866233628c6c5cf0b22162c273918d097a008c01b80350f562f245bf87a503a6485c067449f8b22162c079849e887f16442c680a10bfe10fa90bc0ed093d48262058419083e31c49768b42a0ef1b7483b51fd80ba1094047519d8b22162c65480f3233946662c8858b0516127c8cc823a989f0cd45f84c4b859e312c97a8c4ea3f32e5c97a8b9aa29b13ec8a6518d89ce0f548c684bd8b1a163c30e84bca3df31c420c8cb4a3cf02a401051a38b22163c2c58489093e03b4067922f110e468a1f4c5910b1e0fa28e9c1270041472e37085aaa3474884010519d893e46663d3873c85630e0416a82b08a571764295430f8bbe01343bc830f0ec649aa3f4c03d00b6)) (q (ReplayFast.packedGroup 6 0x4c825a0c48f15892cce1e483f52705280e2478a02964f3f6458dc4591b412c5606f80d9088d2c4e77082d51e112c3e1e483f502c6148c583c4d10b992c165178e5704fe3a3a517c28b1dc528865178a209607115c68240a9818a02a2036c60b00d92b0e82f824b1df128be22584531b9d288682584591b9126560798dda8f1f1adc36386168eb717645df429599e642548c890d122d90a1e14a82871d7d1cf60ae9343256517c62d986e103ea470430b8e1d06871824a1342bd811600f4152422381be18243c741a18cca148a089d1690c161c7c8b0824714c62984089806b010e274449d836f0342291c0ad865d0685068638f8a63022624ec04389d106de0df4041806b095e102c8d28fe70be206842128fc31d1a329479b41a194c6182c8b08a61127645a48d0884d044629640d08a5d02ba123493e41a193ae068415e921282272994305916114c21c7c5319169048e12bc06e8113021e084410f893b059a261446087cd0ed24a4452382af13a20df494c471f895e458a12ac61f062a095234ec6711cf918863108ea68977013c1e286e50dc612ec96f42eb85d645b2324c0090111186e29c84488b7711cc72d4445a2b6464422245b98a72110a0f6c2d503d90f7e2328b2085670c7c19883351c110ac6158831d065e3e4a158ce27062e3852157c25705c906ce0c083a7036506860d090d0849b0a44871409d8a06196202ac2af18a601541658bc280ab027401282af18a602ec1db81f904020ac41d68c0b059e09cc5b7802f049a01540268c8116824afc1ef850303b10ac665c82b10bae0abc62982c517d616e404e80250176186c6569187059e2e745b78c0b005a23c404b82f705aa09cc1598c8f01e616ea30dc2af18a60b145f5809d004a02ec1678b6f181600bc22a845b05aa09cc1598c8f0b77326402a8991190116e61578c53076e16e2158c3b707722b0a157c2b1055e2e741d0809d004a0edc0fc82010b764bc45b781d70b7f069428045bb855e2e741d083b703f2080465681db035214064c2851b13290ac61578b9d19720ccc2808bc30066175c15882410e821c4404e8025076e41d42dd869d195a13dc64f90c7074e293a2ddcb6717d602ec1dd861b1455140665c82af173a0ccc16682b1855e2e741d081f904024b845b742af813a00948c383b70772494c61482af19720c6c656869d14c90abe04e87ad0049093605d82c517d616ec605409d855e2e7415880b7049a0f3c0fc82010596314c0eb809d034a30a432492ef1972144472183331311027612682cb18a60b0c5f58381055e2e7415880b7076e07e41008c5303ae0272157c24d05862fac05d83b707760b2c1578c5318520e0460582d5145d0ac612682cd16dd09361268b13049a2f0c5818c29076e140418e83ad173a07541584501978609342ec803704821cf43ad82c517d602ec60582730e3d09361268bc3160630a401b85d9076e0eec629850105622c1c18b82410e7204543a5809707020ad4186911d0b7e327c64782fd0c5213e4299811709b514065e18b031852314c12680370bb20f3c5b7809b058e2fac1c0830d193e0be631485010cad0ac622e8cac849b32e45e18b0318520c7c05d83b707762c141268b6f058e2fac1678c5307022882126c3b7049a13b465682b105f2314a158cb03185200dc1db83bb0fce1ce43a582b1160f2fac9378453191d0ac605d82b1181509365818c29063e00dc2ec8b0718a61f9c39c845308ba323c65692fd17d60e04126830d09f6327a583c3b708ba0be46564b0597862c0c614831f0bb20f3c05d83b7173a026c279811b16d6314c1d6819d181609cc11f4b03876e0ee43248cb916060cd49298b9c96074bbc64f86491972139c1e783b70772494c2888a5a95fb0b5464a4a218c362882561c335063e2e749298c2895833d7c5394a758b2e4802516c5692365283e28a92d10a21275e0b4867121a20d6412b837c937306542658544936f140c1f0499188e6108c53a498380120f724bec39b0d2e195a4bdc03b23a514c62a884370a6125a6335896386fa0d5a298c5a3243e14c20dbc49b036d0dd62e8841d06e9257e2e2865683c70e940f144d58a6a13524adc95b12bd24364eb89dc910f221c8c58eac910f113c22c8e9e8fe31b1c67583568fd73fd47f784131fd91ef699d820e8f0f3cfc6c284591e891d3635f8526870f0e1c6cd8d9f089636721c3c3871f7e113c7de438788b20e1a310c23715d23e6418e8e3288773a8c19dc5d112c50bde017824125ce0302177c5d10baa41c2175d0c3212909de1dd86e10c161b4a129c6dd06e21a22128c66706a9093e3cb81d683db2c3c129409d863206944c14025804a0e845fe81f904020eec04e82c3059a2f7c3c38b5f03da306c32482af18ee2e340eb8333034a25ea0f6cb5f074202ec1db81f904020ee41dd8381056228b43a6833b214e30dc0f6910f171a075c0d2897c83db02ec1508b33192a31d204ec02517fa0edc1dd8bb5013a1e1c16382bf16be07b41988317261107b65da802f002e02ec13982390e721d0439d87010dd209dc60d81ed0c422ed401783bb076e1e1c9378c63013202ec13980c101da03bc59990cb081631d45e6824b8bbe17da0f6c3bb076e1e1c9378c6301320f0c1d080bb045207e41dc8b8d22b2069408d86e30496264204ecbb5004a0edc1dd809d17be) (ReplayFast.packedGroup 6 0x21a41f988570d221a940c2c3a5109902f62f08603077a0f2c1e6845f0d3e0f441e984e70c7e18f439b87dd0be6414205cc5550a9a206c10e859b0c22217c24780d510220ef429484370f22118422f80b9017a21e42bf86d9253a1a3c26f87c90f9614c43cc87bb0fb606146a3846d0a5a1a7c2f086030c3a1754399877f0dde0f9c1ea47918f221e543cc87cf179e11b22aac81b0c22217c169801b078e003c1e58555019e281c4348551086e3db481082cd20b23ac42e8828b006e07922aac61110be123c16983c707962d642aa88690aa210dc6e59059017e0bb441a8eb105960b0c84391928aab0f2c1e683f3140e492c42b883503fe464c43c82ad0aa92dc6434884d075230ba2bcc579140d2b0e561886496cb0e9c8dd4b05843220aa308c61116092c9e42b868f07e621a2582c3c9079603a42434b038cce12fa574c1fd03ea076a561c66527292a7e832903109ce41ba508c6e1153d281e0c8924a870f0f241e58609090d0a1e07490aa81c30cc473f408d850e0e1c57486db257a0f240468e5b0bda42545038169264e173456182230f4e1122046c287228a0e1c36d8ae9240a45a402e8405142207dc10290e7056e2c0c046803f007203843709169240a18545ca88ff12b92c0e2f483bb0c2e1b4c25991170b5e14d42914ae9967e48145bc4ac3850e0242548ca9106620ac2548ca911bea0c6c6f24a9186320ccc7414a2f88a6400a508d2051f420b9226dc6d30a7e136a27ac4f50b11283669c8ddb08aa41521c3c287070e0242505c473088d136e88384da94031b848cb49cb875645ca23cc47903ad225e5038356896311ec9f84479831e08b21c3c4b10b360a1c02e808f007e4c9c9c7847919e60f8c50089cb16f20df46a68365112e1224223838693970a1c2588a011396125c4f449cb850e11e425586db0c2e1adc6798a0b13960dec7ec4a0b86b6350a503c5e90ce24bca258c28700ba340c9c783c91402281c20285c513e212c437091c0940f50cc4f84a01850e0174047803d08f233cc1be827a93cb065ca1a497392e61c944f249cd81be12ac08849cb86fa2a424cac56d042e46ca13dca2f04f62c123dbc5350d351ec675784531ae111e602e82870f6211e4255810500ba0a1c20285c50dba2de45b88cf3228a023c688803d097e4b3c3db86d2918315a42b18a0c912f271c4f589f5125627c406b86050ad24d5a210c3d108411ede1b9869d06160e441c682d08f630a1c36e86170db7182467c462195d218822d0c21b112d0a1e21382870b421b7430b860900ba1b6a3a8c35f13bd1b6e9969427088a0dca2f8c3c907ea1d440d045a18be24ad41438b6513e20a1c5b2892b11821b6c2f8828722d21ec45b28427084a0f8c10d8995139627242d088970f9a281c3db83ef256628424e4cb031a16116c6db49958ad20a1c5b285f107c6086c2d087cd0f6e4acc4ca87cb0fb61fcc38c86db22d201ac4e4844506ca45f40bd815b139927264e48897140126561f789ee91830a1c5b289f2912f035c302935e8be301742138b77001a10941438b650f6200ec01e85f1115e27c420588968be30f242f885b30dc207d411086170b56470436383430f4e161a44bc909093626542e98ac28fff4fcc9c047b197460a1c5b287b1256a27c23d8c28716ca27cc1438b6512560a1c5b280fd084e44dc3c7821b00ba0f8c1e4883b13ea25c48e68b0f118227bc3e687b725651a4e2ec8b92888b0fd414ac67127250a1e02e87b1011200e48ae91a5084e10942228cf30c16185c36e837d050e17b411883c90b9a4f7c14a8d31058a2f02324c51b15450a1e679860b0c2e1b741be89d1050e120e5938fc2888b109c679860b0c2e1b741be86e100ba1ec4044803922ba469432485ed2222109432c8693112e45b42419191088a0b140ef85330ffe296c32c8bbf141622d4504849b20c12efe32c82871c362ede6d08bb588b23f0a583ce4d1be20c7c70847ff8ffe390c6ee845920c1275e19583232021225e84a90c319e6182c30b86dd0bda225a484d3291d69192602e87b10c91229e1d682d09147430c44bd39113ad1a4e3d8915d19e6109c2128bb523222edc16285890d262c1c45188970a01228e6d580f32009225e0d281a91bb11a4e5e088a3282624244538693112d2ede6798bb5056e46425daccf3212a17b411883c905d645b491989d6960f38f40798d5e8f6301741e48083010e33cc3d8860b24751ec6213808719e62ed49dc83c900ba08c498385ed222242545db8b0705d642bc5df87b10cd618ac53983550cfe0df25e0cdab200a11647f84bbfa302173435b86b5060618da5dec6b50c6d2c1e0438cf3084e2c1c857801704620f242f6844909a61732583c231079217b4583916c976f021c67982310d8e1844587916c976b021c84a8cf3046201741e491cd02c201742f69111002e037404383bb084e040c8d3812b089242bc1754b95a40a111a561d05f15863bc471485df00662e52561c037047a1cec3748ac2974701748bf465f8cbe05749a191c8973f1a7409890c2973b1b7c8d84b9b898e2e5e0b181a0972700dc8ee83d4971b25641d2894696ff48148584b7780ba02225b8c5e90cca10225b7d0df23ea32a24cac99520bd2d9e333835896cb09c48d28cf491cb28d417488e496bf16242c285330a212d3e9438588899313242c24b438a0e))) (q (q (ReplayFast.packedGroup 6 0x1d5e2e587568d4b064c352427b806e09ea26ac63109a90abe30582ae8f8300bc3f3433b8bb20cea13bc59304ed06560ca8fdc8f3f01241ed410d821a326a3cdc00f05a61c8c8b540518b1a01423cac6d91d851e462e293de8f1b1b649a7477f8cd650023b7c3a9266d01de20b8076848b08ac12247578cd642f23aad34d11b51d4e8c891088e630db499746b38ad221da06fc0df0f110cf600e800d029d07c63ab875503e20cf435946f58d1a1a3c34893ca8d573b7c78382d51e690b5e37090ee82ff1cc411a823310ee1d4c3b788550bc20e5c37a86ab10ce05fc428858d0aba20c4391801d046200344258829029e084c09d80b91bfa0b5c6fb42fd846a08c417e476f846a08c43b788510efe0bf61b882fc8eff212c43b87230b9608c411988730ca619047a68eef05aa3c4a3b7c76f05ea212a3b7c723046a08c41198f031e460b5476c47538ea621dc3b78819019620c41d4884a8edf21dc3b7877f10a91dbe07687530d560062398c73110ee21543b7877f874a212a3b7c83b045e08c43b7877f1cb20a2c776477f8e4608bc11982d504e639823b7c22f107608c4662474f90da086c41447298e521f52398c877046a08cc1cb818f10621c8c11a8233072e063c41d86f510a209242f0822f10ce158416885e110ce1c8c11890f10e623bdc76882e91032088c21b885c8e63161495a80188deb08d4118823307320e5c35f86f48e53005400680888797172c1e54723908e1bc6118823321cd1aae11a8233075610322f0c19b0bc11aa6110857d03b11a9e35486ab0d4d1a9617f839e8d3f184c30a8a728c932bd44d6856115dd18fe30587f08c7b17642e88e708c23198c2f7455b8ab615cc2b38b088c07182476245f3954619242f1c3a714c9069e6d49007034e388a2f0c23504661a641cf45c982e2341a2e0c00f0c9e44c22cec5d507a915e620b8fba82bf18140af45558dba1a02298cd17081e347a296c411083a3f3a24ac6dd0d0503ee06a849501f64efa293c66706ad12de36c918488db3f5c6d14185891a0612235c21b263d11861b4836f14c5047e311811e861b174c186445f886e43fa210c2030da50e06283815285fb199c1a9411f823e0e0417e874f223910360c7839687cf4dcc206841920890f4e510895d203e113c6db43d186620cbc72643cd8b0a0fcc1d643c79a720f1c80f84551b6d0f2e32992a50cad0f262298dda878f114422e8dc8870f0b148d042b39d320a2469442538cce094a158c3710ca509ee2ec823c835f178c0d742759c8640d472684e920d106ce13d8274830b15449b8400f801e21e207bc1d50a21003e158800f09120acc9ed400f856221c42b486d901ee20d40d9800f10920f240c28a0710d20f2c1e387c90f961e643ed91e90d4a217c1d092c709460e1c40d885b01a2421c10e80b71f4e01cc41543cb87960acc94d885e877b47a421b879b0f261182159c3c907961e2a0c2c2b1030a14a42bf88710ad21b640d983c70f960ef43ed81350d4a1a7c415884d05664f9a1e3c2b126fa21c21dec2b110e215a436c81b3078e0f343e587db274e1a7a0c2c869056221c42b486d9036616743e587db0d4a0f341e583f3030a215a159c32717f22b0a158c0f7106a15e44348221077a15f443082b110be10dc2d982b2877b03dc500883483670f2c1e68691164d03de1e880f7256a206a07bc3cd07960f44158885f077a0fcc42b800f1092035c2ba8215017e123c0d987230e521e6438387951b8a03dc231806b0822170442d43d18aea0f241e583cd10e20f4436c8217258e206c05f849b100e168c42b87cb07e643ec5b843d190e2085c36c8575001e21241e583cd10be4f6c2d187c90f961e643ed91e910d20fcc5b28856877b21a42ba800f1092119421b90ff0f821e7c8f493fd091e46bc40d42b187920f2c30484a70901003e426800f232a0ac47e9800e85630ac442b8879106a184443893db0e490ec6257861685670f1c1e5885b07a2407a158c879001e03748ed8857043e032c611806b23721224308885f07960f343059161095e21c442d856926fa1f343e4878d0f76061c4348a07168e15ec35f886108420f949ca8864817b0acc15840b982b60ecc3989264803f365c6f0401b8d222652007c60b0c22217c40d85c9003e003c1e583cd017221c405e885707e621a421b801b077a02fc41a82210b7a0eac0c782b713961afc1cb82e105a22b9485491e50611006e308885f017221c405e885707620f341e583f310d210dc40d848f00360f1c00783c9019e46f42be85bd040a218435f852710ca12dc80e904907a212b442d43bd879637221d8c3cd07960fcc43484371036123c1de83d31b8e12b41d8885a87a7006c0078a01019d0ef605b80bf106a088492b40bd817a21e21d8c3c707920f2c6df8db1081e373205ec0bd017221c440d861110be006c00783cb0d22280441a80cf042a02fc2ba83a70366372c39184370ede45dc9258868817b02e4438881b10f22c142a683b10c22217c06a859107920f2c1e68691017a20d40c083a703661c8c3b787bb0de2061c0ac886922ee152c35f852710ca057441540bd8d221534308885f091e035440885790afa21a44308437030e1f043dd87950f3e1ff4235846d0d5a02f20d9c0bf036502e62aa854d1036184442f848f043a21e436c85a30f961f6c1e683cb0172) (ReplayFast.packedGroup 6 0x32aa1c2c44318990cfe106820903f6080c61e433d82ba11aa17ecc2d063a2f1a164c04d009e308215ac3af056a114422a844d196e164c2cc82c916c231a425982fd059a2ee217ecbff020a2cd407682fd058e2f8217ec0290eee093439c82fd18410b262c9859921722da45d684b2856b1b3435d83b10816114422a83c30da21b3436186bb0d9230c465b8cd3067a171415a8429084e2d845ff85ef059a2c9c5dc82c7059231e4113828b17c217dc2ff87dd0fca1cdc3a1861d16ae31b45c58ba0856b32dc5b982cd056a45c45d78297163d0ad665b8cd308161b4436686c30d761b2415a8bff16522ebc21182270ba600a416385ef180217dc5ec8b27067e1f743f280a1182a12ec3a18c4f070a301a15accb708161b3436482b51842091c2f78423058e2cd45dc8be10ba60b543a242b58b8a32dc66983c30da21b3436186bb0d920f8c2f78b27059217dc3ee87e50e961d0c1d18b1f1692089c1638b230bfe028439b82b516ae187c1bf8ba10e922cb21d1ccb719a60b242fb87e50e8632dc6458bc6870b2f9c5d0433d88aa0cf45b9433f8786089c2e985f708721f7219ecc31196e334c00a840b08a20f0c166833d08522ffc5dc82c7044e174c1458be10bee17fc37485c30c32173219ec0150b9a0b1c30c8cb719a60f0c1668bef045617fc5e3833d1689006600c8a84867b174c94b8c8a85fb1d8c57e42c98b9e174c5e842bd8f421daa0c1c6d923c103560c1858d01aa42ec22f4187830e12343dd87c926f909260049114836b00e491440fb843604ec2b6926724c9034e679925080e30af4048401f8ad215745404019931a158454040159096007c164801901a605fc11a801d002a08bc118800d01120bf412480fb102a209c422807106da0df473240fb81f60a041be81b485fb0b241c2401f8032182436e833f003d0b2600c822f04620bf436e8383067906d63918235045e08c40da82c905aa395c772831f1dad0bf6a0c82fd0032182411a822f04621a741d184a307060a9c35b86e100d649843a78205090a0f8c43988630e7a20a21c1c609067f128c30b42fd86b62d3216cc4071a5d0b2611a822f04663c0472f831f1e1503ee11a822f046203ea038c4651f0201c4039831f066a175c7648df9029e054c0e884df1b0203c4794823d0d261ce479286e507d6428c7934249846a08bc12441b5846a08bc79e8e65063e3c82069c5cb01a6194c00c860903e23b1425181b481a7204441d40198032034c40c424999ce343467e40fb9d92395418f8ed481a7123c42e40198032034c40c886d043a05fc1d088550bc2219c946887681a70dfc06983ad02fd034e17e8019103221dc39180d310da162c10e86d910ba1bd44288605059220ec07d822f04621d52069c0d310d907c61178231054d034e0bf885d01a60eac42a40d38e46181437a86d9043a162c06983b5046a08c4119833f1076092416c8ec71d920e0c0f8433f8db2087419f86b30b450cfe11782310f9e1c1c3fb90f685fb00640bf83a10e4608bc11888190796217443685910c0a0eac10e885510ee212c34886d90592214417a82a506b620a40ad86b3067d0b2639183b5046a08c434e82fd10c621cc32d913d05910e8e00a822f046200341d143858796206200cc38500310f2e39182e91075006642586e10b9600542e380190ca6195c00f84ad0b5613e428184a9081210aa19ec2a7036b0054006808a803f003400a822f0462022c1e54019846a005411785c7001a0cf437d84ad00320f7420286211bda06d438e840f103a220c41b8575017e007a0dac22f046a0cf400a85c70df612b42028ded001a0f743108019036a1c74207881d10fa220c41b8647274106d611a822f0a9a00542e384051bda00341ee862102fe0e8439185cb003a14442bb84dd10264944069808b036a104443f883710a620b42c68183042a02e2409c7231026208441288230e53483422f43cb8faa0a9c41d4385879600541178231001a212c3948385095a0e8a1c2c17f046a08bc1c2922e8e5308bc11887291075132e265814b0a1901960328f9a964f091c7af85ea96133a741908e7694a3039c010443d8cc215520bac21d02e90a3e06680c5106108ee67990af1cb5051e14585d30052013c07a913f14a1000e2eb832b051e10f496a823a80030004001814689830474260438f871e0eb2582cac5146e2a3c17d8ad095df089c74a45fd8aee16bc0fa926c8bf7011c09384ff02a516d62fe85b50bf517962f28fc083cf13343158132801f003c0f34ae5801e49324bdc00f12f506c600781b0887f003c21f4ac3801e43d2376c00f0dd912f600784bc849f003c1274ac1801e4702551c00f1eed1e5e00787968cc3003c3304a91801e475a510c00f2421281e0079332932b003c90748db801e502243cc00f275121c6007903e90d3003c91d4865801e4a9a430c00f2261217e007922c90b7003c8e64857801e4592407c00f101d213600790c09093003c88141e1801e0782423c00f213120d600790969063003c84d482b801e4242010c00f0041173600785cc87132b7c4d083891549206e318853509b92046117823119e910861008420900f08d41188b668f2b085c3ca445f8aba117a1c0c03b07011ff61d08a908fe302ec560430f85020c3a3d5c5970f5514ae01b852a8fcf12bc83c42d985d20b623bfc5cb0efd)) (q (ReplayFast.packedGroup 6 0x59a1c2c0490ecd0cfe024910486330124901430f80924fca164c049220d0ad60248a72856301247e542938092382a141c049231d036e02480da84f301247ef4229809249ea095c0490255083e024885e841b01249154209809247ea101c049226507ee02485ea83db012440541af809221320d1c049216505c602490a4828b0124369412f8092083a08ac35b1c6e0a4c47a40a18092441c98b4079809206e485940518b8a18b41ac9261236901260a2804908b20282024c5990b2e0124028840b16f205141e78c8521b632da028c14500920ac4106820903f6080c0b88c9d084e321465b8cd30ba20144651811510d613a40d187790ef61d8c37480791ebe07b45e3864d187a0a0c89a8367035d01e603c8cbc822b0ad46588ba10ee633a45b98bc703a608a203cc14509ce068c3c0871304f101460b88049193a32dc2138c851622051403582b1056a32c42c985970b2a12d466b8c6b177632f45d08c2d006a13cc0d180790c3e1de43c0877d0fda045438987d90cee01443d787c3025e056c1098b010a3205ea0b8cc9d02e22dcc19f814484f3051401a8135079e0ac415a8cb10b26165425a90c70a22160a03cc145056a32c466b8bbb197a01e46164229828a0ac415a8cb10b2616542c084df0c9507b60a282b104f21d6a0b8c5b700910516639910b17d2012209cc1a505ed028609c8b7280932eac5a28049178e028465b41398b2a16642258b8281430ac4669829117e2174c59c40798baa117a024c07900920ac435d86c90d0a298c61d8cb680f332dc0248ce901420e140248ce901420ad46588079188230e203cc04919d2028411481ed056a32c466b8079229e31b203cc139050a33a40b882c9004e01e437b870f05620ad465885930b2a04742c181448453102c3cf8c7283db012467480a1056a11ac65840a182720ad46588cd7168a083410481fb040630f4651830f27d501261d7829b196e2f5466980490ba2303c0f682b51962028466b83af04e233a414d8bd50092303c65b820d0d9a0b94158859504522cf42748a7114f2289416a8b2317c610dc59d4229856a32c466b85d10b8502861d7827119d20a6c5ea8049181e32dc2e8803519a608a45a282c9063213cc1d1858d16da2df41608c9701422fd2114c3af05362f540248c0f196e174466981ed89be0c645a24049877e303c02482c317dd01265a283af05362f540248cb719a633a413882b5196216542cc80270592110c1f084f71926328c08e80a1878608a405081ec877f0b345ff8b35041a0ac40fd85950b32042c5b080ef08862344465843718c90ebe88d8c73059a2dcc19fc5990b2a110c62442fd94ba0f9452c42b185fa0b2c158431984fe0fb217ec2fd185a0c645d0812505620ad465881d521c242da18cc319197a0cd45e34319875e2f1c19f82b1056a32c42978cb719a63d7c31585ab09760efc6378cd70c9a42fc32b84390cea137c2f08b351652174413f83188bc332dc14285e08a5f0bf461644bb875e0ad465882fd081612ec281879f0cae18ac5d844bb875e0cfc5e38c730c9a17fc65b43af996e0ebc29784bb18e617fe20e8b44897712ec63943af875e31cc297c2b519620bf428186570c5630b21d7ccb7079e12ec20590db075d12ee7af8cb704f20efc15a8cb119ae328c2748692877f0ac415a8cb118de2e8218cd23507a90ac618c82b1056a32c425d850718ae0efc5e344bb85fa0ad465884bb0a5e1dcc5d08c2d19862dca297c32f18ad12ee1588bc6877f0cbc5d04385856a32c42818c72863332f462b82b106622f1a158c2fd056a32c418c82b119ae2eec61942b186320cfc17e82b519620ac46198c270c9a2cb465b8f5f070a310460f4385850a334c97f82fd0a5e2e1a158c6c304060b0c1ce8c5706320ad465885950b3233a42ff84bb0562012422189b7192e0e145a442b199d200b425d8cb725fe0ac46558bf5169231e48a983c5023a08ac04b82c923360efa2ffc6c304060b0c1ce831905620b345bd42b1867e18ac5e9830700160ac4854452f8ba213a41f6c41d07da0efa235cc4116690e160d2802d013232ac08e83c5067e0b241c2829b17ae305411486fc870b446c2298c78863333a4199846b16ba0b045ee822b0b2a165c97f8319170233a4199846b16ba314408e861d078a32dc2e78cd3070a1cd425d8b31004e0b2400280a10a5e313225dc64d067d11ae2ca8597067e4bfc18c8b8119d20ccc628811d0c3a0f1465b85cf19a600b41618bdd0456025c1c287330dde0b243268b30870b16542cc85ff07090c6617e8c1906662e1a17ec2fd06360c6418b846b17524bfc5e8446b856a32c42c9859519d22e843b9850717962d4217ec2fd18ad0cfe235833e85fb12ec17982cb05f917862f085d118e5178663985c399a610741f687c5077d16ae15a8c4119611636077899b08a61f8a25dcc5709762e822c5c007248912ee15a8cb118de12ec18f8cbc89774bfc5e3446b88d633a4196832509763d7c1658c5e89770d6c3648209048e0d5c35d8689211d11ae25d846a8ac300ec65944bb8ac20d6c15a8cb10976141c5d0456186522f1a25dc6bb0d921a2432c446b997a0cac5e3445f86422e9221cc439006a00ac58e4439971e009c59a441193d20da44a543eb8076053a1e5c55312e90ec620185ee875f451464243a38b2e165408b811d09ae) (q (ReplayFast.packedGroup 6 0x5960b2866b0bdd2cc629c857e83f702ec0fd4401a03233cc94f8400965b06c41ec40d381a61a72594d027225236e2593cedd050a3452591c78f0c2e2b04a1386350a45119e2338f42963f05fc0ee81df00761e5a58ec4bd0a892c4674d8d2b0522404a54bca9713e1065e2e281970a7a00840c99116961307f405a884692eb15442b58974938b15a44e244d989b209d20ccc16920320d2c30841978332065c34d4b078772211c010812f025a0d62580c021088e0652539c44714e61e7e3cf812e95fb4ad42c24a73897a0552443c88714e635aa225c44b1b99269e2b689a695572afc5648a9315aa057c51d4a9793ea29d636c918890e7252c43989548fa727ac24689f0889b116c22684571b6114de28a8511038614dc2c246f784061bda08ac1150fa527664e989fb125a27f49a889fe93ab0ad432849c58aea25da209c9cf13aa276c4e2818513b10f9e9b983e7202e104c819433f867e39e42e64461806a35521b5c46114ea0dac4ab4a7594ea298a54ac03f23f9285633685ee8fff19b43ff40f78b0a03dc2bf4a05940a4a6c50a4a7586de24ea539c88719b929c668c8fdb08b2368a533c60b19d528fe6c18f3508b23cba2c9c5931b163d4c2298f68937b0edc097454f8a9e26f2417c82f147e107c20d8fc6947f345420c8d1e947b304c993884712c505961dc85cd0cd609e40b24a258dba1a0436586dd0d0241dc35f82b0943b1a7472d925093872774498836d143926fe7a58d01050a3b32114c847045124467338f4b1a020a4448849b79cce3d2c1488d009353206c28847e7a60a1f9c8b149119cce3d2c68090e31e8123ee7a28f3f08963d0a37cc6f9129523de7bf84191ead23d63848a62830f2acc55f8abb153a061c55c4649a50a1922249c85f0925234673c826e8b27164c22c844b1b1122ae11780451712052c43292769093020403d8995016a212237dc78f06a9186637d8619065639021b3c36f06ce22aa466c66b06a90d861b088f6919749a40a848c9919e190448848a18cd60d62427d2ab161e213a248c4910b09227e02a81449127202c1cf4891856a0b2428845c38b860512441c3b71016051243fc6610d0121f67f384191f8521d62258dca90e7250c4a8893502be2532435c99503b1219e09485d490c7281c418812e90bf1a64842482580aa209242ec3ed0cad21560e783c690a70ad4329479f80221e7a381c13b0e05213616491428b43296451185a11275212e51d89590b422b22422cabf106f295c3208abc8fdb2aac54a87ed14d920d60fc820b021520b610f81d8904f1afc1c68358852707ec1494107820e03fc09748258cd60512411c6bf071a0d5238bc0110e2d1b3e51e841d0d9d20861b9932c903b27cc4e893511255206630582d30e460eec36e86610289205656f8ac925362b6a409c08d0855204627784b489e712d4279903690171a5c2e64717800e1c5a398caf50e622bda3f5ca750cda1732398ca6f12c21cc454b43618fd623220c4c65d06c2062212ad0351f863e5481982551de51676583859d27163b023ffc3f50bdd1fbe0798da08d5f1f3c257822482eb08740ba86af0fdd1fde4d48ccc8fdb078c57947eb913e23ec448942111f11f8e2178433094645b23ecc21b111d061e2b481868f9f1b8425686168f9313a42798dd689cf35646b184e71ab91f164e18565137d1f0e27984f1206119be21c84048cd719bc33585cc8f7b06ec1d147bb85a61c8c30787b583624c523d7c67d0cfe05123d0cebf1d46103c754479f802e05aa3c0c7f10ca51df644688cf0f6a234a339c145073e09e4339476f9236245c3b788a48ef735e4466435f95120d7c4a54779815603aa3bbc82b10ca02d23b9cb2f17b6266c62d476b8fd633c4804840f1fed1d9e41890188ec705fc503839c8eab00ac2e8933c882b105469687631a4d10563aa8ffd082a40223aac7550ec7104c20f8d248eab105c7fb474f9bb64f546db473d947e3692300c6011f69095633b85cf04a91cde15084328e6b4c3498147339b5203cc0778d268e5b091c05d82790b991c768b6842e8e2f004c55141db83ee076a389c1cd038204ba383d0ed0afd1bf60d883e08df718646f746f782d604ba37acfb9066a385a2f2c5e520151bbe00585d48da7050456346d1868a4c12366c32d1d391b2612c839c8d871b7499686168d7707ec13746b38cc212fa34fc0d90d0b0494010465b89fa4b8a323c6470cb622340a188888cb704f40a0889a8c8f224c466813b114118b6194832d1ce5181630292428c4312f42a3411183f2082c088461f9586150a30cc329065a3ae22ffc3ad045917ae1748a228bcb0cd471145e1866a40422eac2790611170e56180a08b6f39b4701831d1e5516ae86a91ab170116765838335063a3ea22ccc31d06523e322cbce3d1d6a0c747cf4595832600822c9cd871ea6113c7a8458d8e2e33e443a449fa172127a2c1c161026516062bd88348a5f005c0cc90c90a9502f605e8b091bd1018e30a93b880bf018c02f812e8a334a7c0b084dc89b713cc3e191190b39058e291816302a512ee01d81a2896b12d425d8e4709da38aa25dc4e109c638ca25ac72d1ca111ae19a8e4480cb04bc3cb81a280930124032445f809248a20dac049036910e602485e487db012434f43e58092299a1dfc0490ffd0ebe02484da874701243de41678092) (ReplayFast.packedGroup 6 0xcfc0958391027e0bec8758d31055b389474c831d1f2104ae15f8983027d04469868835021e087c98181dd0a0e217206bc373066e0ddc1f986dd02fe198434086ad256a02bc150829f00f602041689169055a4bb423883811576044424481090202184c414805502560fb425d85cd0cae18441f194130f6604bc0ac851d0a1a153406b8955134204ec1c440d781ae2632088c259022219bc1f343f38956180a1c0c17f043e093c1c0814b024a005c4be822c8257015497682d1256a27348588b7907ce040437b8961273604ac2c283f3282511c65038b7085f729dc5268a2905f629fa19bc2cf06ee0dcc19b810f0956122498c86ad256a02bc16282cb23420a9c3f38fe3160a2aea21ac3ab281e1a6c2c0857b029a427219bd2b5015e21b419b8376874727246ec905d08b240c219bc0550dba0dcc3308681053e02bc03d883109560424080861310520eb41d182f9026a0b1431c916907424ad41ad87bd1092147c21a83e314c22b1451b8aa5151e0cdc23848298cc21b7435690ed1106110c308882916f10e8e057837300f620c408483ab10d601543098101021212ac36e86610d024ad40a283ed0d3615ec1d148318dba1ab495a82590c06044424f866f07ce2aea3f6c7ed15e91e8e4ed8a1b075225da1d9caf5135a29b490a8ae681af250453b8a4d14522954109859101ae37141d981810f45079e32c81e70ca514f629e85848bc7178c527482981020edc4f288628a37146c95647ab92ca34aa0bdc59b02f51e6609f859b0b0a4a146a7903120861d548364715895e10c498282a6849b20c4291417b8b0a4a140b9d06d1d7a410c1268d4e815f0ddc0578373059a05cc0bd82a70fce4b1c87c817f0cc203240619293048e02ec16391a10196507c36e86810c72068424484af0c260fb43d785cd0d1a09843cc899710b50686963817f0b3610c424f800f0c9e16244dc417b8186032c0bf859b010e0414976882b0c06096487c84c9137102be1b986ad0dba05cc0bf86610d02166c057810f106a4c3498c939d091212ac1f687af0cae1a3438a91bf21da1eac2c2928502f60cfc0d08e5b0caa0a9c161839682f705cc1b9941f0dba05fc33086810c722da41ad80ed02f641b47be882905361a2c1618efb2062266c78d4829a0da03b41538ebd0fce093482147ab843e1cd4283913a8e2b02bc9ce83730dba05cc0bf86610d0220d43d7868d021e0fb432b85cd0956122498c930d0d5a18e434d926d0e2a507c3d5829b0d1645a42f787990806153400887f9888e0f1a3d5d41f0dba05fc3308681021e20d41f685cd095612243568639054e096c116800907ba1e642a689608f332da45554715843e15ec0ee40af86e61ab40b9817f0cc21b74150829f01024bb41688715095604040848613015e0edc15d8883140e04bc3b385ee815f05cc1b982a105a20a7c03d86ad25da1c5425590b10c260424080848922d201ac36e817f0cc21a0431c835b045a005c0578381283e1e643d585cd0bde01543ca812f0d1a1a6c0ac851d0a8a15342cf8b690f9a43144ac479980aa1bda1c0cb1f07024c0a38ac2d10dba05fc33086810b36180c12c92fb001e42c432786290a9615fc4b046ad895e47520b9c2cf02e60dda234c38703e314dc0f843878b36162493f906f1df63df478d82d526d507c604085150a222d7c5a7877682e70e1c1b9817303e205cc23483728d4315a45b644698cc2043c25784ab09124c6441a86dd0742166c9ce82cb028a0a9c34687e71fc62aac439821b145905ce1b9835b00d61fe42448173105221dc9ae885082e70d6c1b9829f0ff2184c3308109020212ac36e868102e611a41db8a07025d11a603d808700aa0ec20b9c639058a184c084810109561224040808700d60e840ac81fd040e05141f6868d0b9a17bc1f18767016a10d422190ed0a720eb443581350d42086c0b987150f32477c9ac86ad08d22b22350c959129a24d436c86a126c637123fcc0871d8a127c36d87f907ce21623fcc2c5010e3b1430393b925f60444301808100f61b74560849f04b21e3c36e859b0d0206c489083ad043e44dc3fc8b150afe26e69b0912e932f153494289b924fd22fe2cd8497117d264e4cb89b103c6264a5b8c0af057d2c3e00e8b0e89e740dc279902d09692a661c882d0935326a428a4a97910617fa4d2c13b274925ae2c485350a2125968098e9b0b1e3fea4b0c2d121620f1a1d8c6610dba051434082b50cae173434d926d076124e6a0f8939128b15a42b589a49273166c54b8a7512b201d455f417b9272086c2cf87cd0e3205ec0ad815d153124e64b2896112d624e40af894496db1b648b3937c96d31b6495785a296532d2c8af4b018f6a239a43acb29225221d23fcc7f916012d9e12b916894e73f9c7e69227082e2fa468d449d85aa12723f5c109020204ba3cac7eb02890e9e1d3879488df2bf41e343a380f602043cb812f0dba195c34090770d7e29cc0b583a3025611bc4354b65835208fa5b0c5f723ea09ea0f6c2310d7e19ac0f64b5d9a9e3af41448f7c96af3d147868fff1dce3a5c80588f11c452d4614b828b19d9042e1c6831881ff41f4796862d1bf9031e10f817f018e03fc84340c7821604bc0638796966b064459a4b49899e15fa5a2c5350afd2cf625786c296770dec79b4b398e0e44ea59ac421031e1a6a44bccf3112d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc485f82c50d5a4bb4040807b053e2d9c07d8b7907ce08bc6598469157508be1d5913721aa036458a87fb0a964fec1e340fb8d5a04c4976807d077204441a38235015e1fac4e48371217e0d2416283a1010201ec150829f00d60d6c5b390c324a22e7c86a83e316461ddc1d586d508861ecc6598b5f24da03ec8378e491d7a41741d983350f864d9a07dd185109616843e687cb0b5a190438c90fb134603ec4ab41318d5a01f408883710772043c9ce84ab0c2a214c117907f06920a9c0a2868b059604c427a83c70afe2d2c09290c889eb111c2218017219104c698c930d115614542889303026213d440d42a39e3e354c83890351dfe266c7c0422f821e185403e811106e20ee49ce885309564c643568b67045e0a9c118825f069a17340a2888305921a543e382a321d616741f942a3878e03dc2c2822d01b2503a117c22f05362282088c07d0222032406182cf0efe05fc2e6866b04be2a42088c07d054602045b38b4d0c3a097c2e6877f01b20a7435692ed00f61c8c97d93b904b21bec89b939120f60eb408882230a961d562c289608e4701f4151808116ce2d3430e825f0b9a1dfc06c829d0cd60ee425586150c260fb40a2827911061a543e3926116120b1473a83f28c3b0a8c5a6866b01020ee4152835706a62a4416181fd03ea08140b093b9016a273430a86130886051434c831885470a8c0879319273a19ac30a88cd06ae097c396451da75a2a4225dc12d10b5000e832906d20de3af430e8002893b3df46c684551ed50fce5118a4f14be29840c28a5887770db45664111a4de229a06eca710a3a116c6cd40af932a281c1d6407d80fa02bc5a683f302220eec8d0860b232a037415c886105860b1c15586ad01022a8c9769125093a185408483ed07ca0b240b8895b0b3a224452d449d82224684163807d07e602bc16182ab0d5a44949768482822301f40578b4d0222032c06182cd054a0aac982808725da041441592c704b243e426493dd225d044603e80af07e609c407686ad02220aa415593050d1644947e18fe71a3604fc3aa8fcc822301f41f980af224a1c8c08081090c2a184c25584890fce1ab4976807b169a09c4076882905960b0c14e8f371e123b8416a849d1f9a100c0888a63126628a43b68a1e8223020403d92b70b8a19b432981110d8a1d8c28a8b1f09751d8e3628197025e1d9c2dc80b4822305143b18c43186a044418d8c169053137c03e80af04e20a9498292271d1a1a4c7e1481d94e63a343258fc28e4701f435692ed0e451f9e03e86ad25da01ec1f980af00aa1c8c25586130c2a27548928fe91b423f0c3b8845d08a629cc7f28fd5166219ba3decfe91b4229cc7f38e8d1f9a173c01793108e470fcc05786d3a24a120a1f9c0af00fa2d34359433f8a9a16245a583ab07420cfc4ac8acf0da6299219fd359128e24ec351894e82bf2aec563894a827304b4097411380aa0ad203ec3f302be044c09c807d015e0b341638115066e184c30a83b710a60cfc377ce7513a10cfe1db88670baa064c083433784b20cda0afc2cf027101f68ca80af020a4b2416782cd058e09640bf839903660e74096885b00fa017485c815f06ca3eac4f4415f82fe1e3c36e8683223e003a09cc723021e4c3408983b7273a185409c82cb0586057c1cb42699a3a3ce414b8fea82bf1bbc85441398272057c1b2413982be1c8c0878615273a044c1db826910a61c8c08784ab05a242c405784af1f6a3a347f4833101da3ed47f38e8d1b423f542e9809908a604e47e190eb1c3d09a60af8723015e045408784af022646541d089e9022a043c5398269067d057e391810f095e057a391c1130e4646941b280af232a4b240d9883b0d651c8e8d280af0226465496481b30f7a12bc39189e88f7b044c0579195259206cc3de92ed13d221f47ec47bd815e102c2c086f7884a17766d08fcd1e6e3f9c74685dd16dd199636e86611105044e05783f302261bdc16686648def044c06583f3015e03b416782cd058e468496481b31d260d947828edb1e5a12740468fb08227044c05783f306ca1ef4165910f0e6a1bda3dec113015e0fcc332c11503c5044e1f983650225078e4f989df13c627d40f189d084d320744fa4113a34a09a41d682d1022602bc8d293271a220afc169860b1546008c79b8fe71d1a4e1c2e981e4822702bc13483ad234a0fcc33292c9228e171418386531cea044a134c21f139a02bc13492ed264e111c1c0cda121ae3f0a134c21f139a46941f980af095e01f48dc826903660e044f5848d1fb11c8e79b808d14e51c5673d8b2a8def23a47498fb48ccb3b847da8f371fce09fc74945818856023451f451d94e23f121f9c3f302bf1b74057932d097e1acc30b8665046208bc39184ab0366210c41e8839107e057c42043f3815e2cf217dc2fb130d0e262b8857515fd0e064f08a1b13b628640f189e6867f4c143ea89f0866f481c1ce42fb932626ba088c3051b6a0c1a06bc92512da250490a8966815f02bc1b980d706ee044495a82cd058e0a9c8d087e70e2a42e4095c13f1575044695a8087020a42e47628abb0db60f9a06bc33706ee1b741b9817f0cc21a0406b811126324c3441a810f07e61ab495a80af273a0fb442e8abb0f5e173409582c30d165054a098b75072e161432a8b890a1904ae55d848902fe0b441538e5b04b6) (ReplayFast.packedGroup 6 0xe541d9c6dd07720eca208c07d00f600640408d030cce4c949c783950dba0ee48b48265076717341f68680876301f45818080872b01f404086670dba006403d86172772299c1ac42b3856624421c3cf4108ce3d12040c0810186032400c807b00fa0b3c0bf884706fa0cda1b7c355275a211a0f8c1f113e1061e42f83ac810301f40c393190032020419b434fa6a6354219bc8cd04620d42111c54b0a9213dc2c4418780f6469400c807b00fa061c111422f9d3236ac8078b6f1e8d088e117801900f601f4993822309561854309844701a6340c3359325011e00ec9768d11066d0cfe1ca82d0866f19ac1dc8145078e206c429859d0a2209d452d42b984d241346e88453204d09a62268874845f006403d807d045e061e2578186845f182c8b4807d04ca4684987807b0772304c01d803f044612ac30a82c50b9a0fb41648511165216244b0422380fa006403d8187a7720df437d415f94c226844aa89a5157504264a5813b13310406a0b89a281ff1394408902e815f00441354019815e12ac3048ec500fa08d4335801901860324423807b058e468405792c719e6258a07dc26710b502be03e83b901f61b7400c80c3046a0324423866b01fe02bc07dc01900fa030c11a80c9108e19ac1dc80fb0c2a03fe30981070bf2051207dc07d0772006406182350192211c335807b059e0df41ab80fb240e0b1c06590f9059a096419b811521aa152c0af40fb846a040c07e805b097604ba00cc01909561824762807b00324b1c255810f152a023402e93b900fa08d4335837d234a42fc1ab8cf30bda464415c85cd058a1d5c01d80ff13a20dac51f4019846a03ec359801881b709940a84063a64e304c01e822c8033018c07d807d046a19ac03d83b9217e036c0808489095e18543098279028a173434684f5030e4c641ab8e5b04ca04241c88b7505a2161488d822306d609a432492851616348400c864115bd088e2c287b30446270c4f8897514ea2da419389d0844727a47eb873c830f469468882d107220c62080c06301f601f411a866b00f64ee408783570c7e469402d82d10202020c510818710d2099418185cc830f46d415f85c52819057e2c28e9313ea27444f8892b26a22812080c06300f6043c8d282d1216201f411a866b01f64ee41ab825925f6036c24f8e5b0202465486a854b07ce061a080ce5b236a176c0af836b1f5604020afc15f0f4622fc4ae415f8ed6276206dc23500fa0ee40af92fb2772043c89b930301b600ec34f415f80fa08d4335807b077218543098279028a2cd4981910f15321d22031c0fb00fa08d4335807b07720b1416591a100c6043c9869319273a0454257861506ae09e40a28cf3104601ec1d089d9075a04fc21a83d880c70b148d080fb00fa08d4335807b00c612bc9dc825906ae46d42e285db02bd07c64aa836f15b9057e04182cb217e07c4659822306d6057c4e84223881604020f8d2fb08160eac89b90d50e922c542a5810106d6104c0afc7d30c3104067f38da11e6e2dbc746406380f64c9c22380fb00fa08d43358a3d00764bb416291a1077204041d68301071a215c0a280630c2a225c24183e702b30dac20889d2820334441d590d5061617143198791236a2d1c2bf901506ad03ee03e8081046a19ac07d84af001e18ac2aa40fb81f601f404086dd068a45a403d83b902024c349ce8279050613d4084839116ea0b4488d910f260611ba098ca6107522682088cacf07522672084d0d50d360c2c297800b215208b2080c6dd046a01ec03e91a5264e0b4411683910602215c14140fb80fa020411a80fb095e003c08783010606020c1d68865226d03ee03e80810dba0d1c1a28235077203ec9ce8283071a042c00983b081f7020436e807b00fa0ee468880fb0c26042c14140fb810202be36e8235001e185c315931481030df403dc07d02220dc404080af02fe03ec255822300f60324061884721e219ac1ac926104be097490385cd1586216c26985470b062e6431b407b82fe01ea07dc07d0102032406180af02fe211c08880fb010e12bc3c7807b06b2097c2e68431109e45b207dc07d0102032406180af02fe211c065811104e203b487c90b90cd601ec50e926106b2097c12e8b3f0b9a216c09f8abb0f322b0c0ca407b8cd60b3406180c906e241fc153810301fa01ec58340af859e020603e811106e20d6c13883b901da1ab4098829f0542020497680af02fe19ac0f8869d01f60d6424484ab0c2a184c084810102b240644238853028a17bc04a8ac30b860b44858939b12c215342bf85850a22067409a815f0fea37043d0802f01821c043a08ca90f8209ec81c41f1815e05fc098807d16ce044415082d108e21ab4976808100f60ee41a38a210fd64354116926f01b214bc11191370ea902be356813125da0204088829f00fa0dc45b382c5015e12ac11191b701f632cc11a90bf03e22d7c1c38aca815f0b14356813125da020408882a1053e01f41b88b67077202bc07d86150c26214c34e8b79045e0cfc04983870b3a298219fc33f2112070c1e3433f891201ac1ad83b90fd605640b086b10b3a20b419f8a60845f040408483b9045e0eb40d18492845f04041dc83ab045e1fac0dd8536845f0ee41a781450bde1f1c58483c70b9615ec34d40fba7721e3c93040af822204c403e83b9068e08d405787eb04b2)) (q (ReplayFast.packedGroup 6 0x17ba131c26310d110d688b81fa876309941d843c9801645221b2c5150a2215dc26e416589be1362040cf471f020ccc701403f8032024400784a3010210a4213840b0492005430a82c50586203401f86b310fe19841f6817b22ba016c044800b004605941b9430da0aa0f2481941658032005416182c5101a185443f83ed0b9a176c35986130f5e19840bd86752162494425d826510ba0afc26f837f0d3213740b2830d1a623fc2186c46f0926114c6ba8daf065e3582061c46f0185059618689d102ca40cc1458ea282cb192c23784ae807f0204161801904920b14406800f0c261854429808106fa006400786130c2a024425190b10852109c01f803b22ba022438b8164807f0204162837d003202440078427095a10a425190b10c2a184c1618249101a10d41b2840b007e132c0d98165056e0f9437744cb86ca0244213805b228e02242e2800b061239d49c387bc886b006400a92510cd6051421a817b04f20d4a21ac019002a19ac21a824900b6022400589a9078e1c1c2bf82bf04ca2b0a21ad15d086912ee1a2827902f512be24984531ae911a632587b0861b3644186864b08d239aa186ce691e7e3c941868f54895750dc0168d70893f3afc325903285c73d747b884531b2502060408019002a1acc17183728927408c75984710c9511be2e8846e88e33acc7ce831d1c7507962e9828b03c911be3df83d488d3192c2298d6485c7006400780810122005435986dd10fe193416886610c26092425184470852109c1dc828307da17340bd826504ce0d2c07582e3025e2154357444d889a11a475284551ad511a622884531ae511366b68e9f08ba3ac2171cb35071d083600c801503db19ac28e4081a34a020487380190122003c2518429084e092422386150c2607b40b2c019002a05941b2838083db003c30986150032024425184ad084e00541bc83b90cd605142f7817b1586220c319862706b207f40fa820d0b3a33d420940818032024400784a3085212b4213840b0492091c8ae92cb14ce016c8a8808900160b44223861503da051404082e3040a20041bc8365089a17543c0938708cf16743de44639d12359c2298e86810318540a280190c2a49441be8247002a11341e3881b0f0226a407b827515860994040444d8f0200fc36b89a9126e2b32222cf331b06114c7974435849200ec1be851c882307d40eb43b38de217021d8c6f10b99093e0bf824e84d3122413441ed8d6e07b21cac6070f690e2601a84da80a318d40284147883e051a19fc57b09950ace95e8ae484271bc440741958d2a0652043c08500fe021c00a802083f7091c0fd40b9842602e2128c5f11fc508ee0c7897c843f111492841f1874a1a8a0dac2850e89068611a8a20807f37ec7978e6508d63cf2007c0190122005401f8039011201740d086dd001e185c2e28b00833307340cc41a1803200fc01c808900b6017402c801503420dec335896902f5068600c8249012200fc01c80892442016c02e80cf059a00543c788e703662a4457c83650fa63f620ccc1c1036905ee00c80150b9a215c2f7403f8032024400a803f0dba003c30b85c50c12299c3da88e7152a294c222882082bf36347b9844f1ed500fe1be803e82570e242b789c0820749fc1c489b4807f00640488249020600fc044922100b61b0c3c78019002a2a441b284471fb2041e6d0844f1fa9040e00c80910492040c223842b011a164a081c01901221b0c304842b0b021f3c04681f11f1e126c7b940fda1a209949c840fb865e0cc471040d981d604ba064c0c50041031e818903509e238b2061cdff1cd20c74792408f8be61402041cf571c0639b42358f80810323944f6407d8a2214542bd84dc80f70064048407591c20ba45184019a56a0062031c2130e05006603e80810cce1b7400c807b00c612bc38f86170c0e01d48e7810f277605fc1ac87b519e62eca03ac0810dba018c257861700fa199c00c807b264a020c1ca8a6701860b3c08180fd02fe2c1a031c07d0102199c00c807b077203b4031808f0956184c03a80c901860b3416790b902fe211c1ac81071cb6031c06c813f1f590366159813f13d1031e03e80810cce006406180c9059e05fc4238359032603ec332407581021b7403e808f0c260a0c031866707724c6498688070256171403a815f00c601d4a0780d9043e01f4040866700324c641ac812b04ca099c04786130dba01ec1dc8735018e443c1168b390a0e1a020afc43510ba1a0203ac07d0102199c00c806326320d6404784ab1cb609441ad930d0dba184c141868d091201ec076807502f6057c4f8417b810201f433386dd0032018c98c825106b603b403d808f091212ac30982830d1a4c341ac8e5b00ea0b2c1d690ed15fa27c47408b5c80eb06640d0807521da0e5c161817a834324e4694419985960eb4876817a82bf057c098c13115bd057e159868b221e057a03ac7b31d262514a038fad0b3e01d43e687cb0e321e4c0bc85bf0d9e118a095c08f00fa020433380632632201c1d9408f80c601f4040866700321b7403d849f0c2e473c08793bb0c12032c87c8359047604ac0d0868080c701f4040866700321b7403d83b9264a4e3c1ca84ab0c260a0c1d88411089a171403181990fd5018e992808f007a4e3c0fe8b3506b20e3c19f8062889b01f403d80190102340c3339325271e) (ReplayFast.packedGroup 6 0x29e23e4caa1159d136653d856b13110d4626c84ed06a1136626c90348f830de453047b596ea20243da47bf8ac615c44c647b587320e5c31893388d97007c5424191832215122acc9c10ab226ea2abc5630aae2a0218bc80916ea435208fcebb1cc63abc08f8e7e832f05fc1cc8397032e202a018c0311add038636583170636038218bcfa9062e3b02365d0111f220c7c74c46c78d7e1b1c3658794825b04b418444e39ae23a8c2298eae86a3138c81542b985720d4475c83331bdd0946340825112be4a2a3d8c5690aa22b6a3ccca2314720db449a41c1839a07041df454b9586152a275c90d14c5139e27387c909d636f23c9c971017e22ba3bbcb2f17f603bc5ad43159e5a344c0778d9886270c4c19683151c110c4e71383131f251db632089f48e8b348c0778da68e671ccc07980f519911cd66c28f4501e2340238ac2090b991bd609283188503006400a86b305520dac1404605a552110a140c6cf050115966c1845d1e710a063028281095a0aa400c8715116215942bcd0cd1b41159614087150c0a12b415486cf0e690a061548605003220bc14085650bca17e44584565850220bc3a242818dea15941408459106514c61a187ce8a5b15e429685308ed703bc69b46058c0a1d9e00c8763802a1aca1afc35f14ad1d5e4ac8a9314762b54564815b2482371225bc6d9255e12da3a8c3910d35181630282a906d51cf669a80ef1b6d1816367860505521c544f4473580320b34163873521ce01d2302c40b0ea21d5c25186050e7a1d443ab84a321620e02302c715055200647978d830e6a0b0c87384530c091d5e38a82a900321d562f288ae8ea31c542058745859a0b1c39a873d9a363b847e18fe7162606d239acf2f1d963cec732863d0bbe2d82391c8b9113222f41d388ac89b702cc26d471f83a6470a16dc2db11391c5e22f8a568e0715a45b445799f8e15e468a47018932125c45c460593ea27c436c88af138e18144f546fb840a2c2237ac2cd05191bbe056812e836b17440da46df94c225541b68adc8daf2dd4221456d8bde220a024c14b037201240104217843a085c44443cb8ada0f2a367cfe71a3610747e146af844a1ab618780ce80eb01d44f442638c16098a351c47701d519fe0a588688567182c1594363898a14421aec35d06c5199e4598a031171188e2bb91168bf312b4219436386c62c622f9c6931f5d149e29383308967006425945c99e6e172470145e5a24e1f5c79a43578cd60d5a20dc8b1093627ea20cd4110836354420c8d348837107c20d90328aab03c4458429999da105c75442818aaa2c9414c82811af515965938fc68ab719ac1a945559b4a331c1428d7686d30f5c010436386d224aa1aec35d12760d8c52345538a060f622a7c68706d5149e4eb8e99064e3b0228ec6f51d090cc67468fb506623fa2094c1290615037606e8a711f7d13ce2ad85650a9d04460888a5a88bf2afc1d489988237046c08e8fa2889738b4751831d1f2910467d28e49063a3af2124c67f056a09221e4cabf1576154c55c4379954a0e9456f43518662471a15cc5e51d2d09a6134849b269109a65a088ea836709a415c81b30bf10b0675d86231cfd092634d87ae841b0d1c1c5812e817b1ff405e41cb88b2112a0e1cf952056407c08f8f14837f2cd40eb41b388ba338a044c1fd082101ee0e781c3025d003e007807a807f12f42a5400f8032003a01cc667160d003e01f80390112003c0e592dd09e600fc1248039019e003c0e592dd0112016402b81bf041a149c1e491a50d0e06cca1289d11a623ed474c83291c49072e1b9803f0072003c044805d00b208343338359039618ac0bd41cb8aaa003a0dfc1cb037e04ba106c03f0072016c00c8088827317cc47a400f827210a40074139827200fc0828813041904e601f82490072033c09c837906d6003c01f80390112016c16083c9059a185430981b313a201547da845f10a617543fe42c1859e00fa106c36b167604e601f8139011a34cc1be820c827300642058138833338041998f78827300fc01c808900b60054124884707920ee41be836b12d20d4428e8f2f06161afc09c887b007e00e4044805b08be066493c8dfb1e720b0427781b30d26399209cc3ab10f504a6094813889e721ec22fc0390372071422f420d807e00e4044805b049208321c4cdfd1e7e3d341c48f2289e3181c2f744b584620d2c032420f80aa083a07fc4f3096a13c407f45bf86fa0dcc36f86670d0111b649786a3123911467eb846d0b7e11446ce46a3924e24a4392893086d30da43a8469f84ca184234ac5d323ee08f2332c28b0d250c1e0a9805502e104b60968129137a0c1a2f9c5f31cca37ec19a8f3c8c93161459b435d86d20d744a1463f9cce1a4c79f462d999614cc7bd44d78a66135a257c4af006a00c46ab461d8b9618da2fccdb308aa406a2f9c62d1bc60cac70345f182f2086c8bd4537a05214dc827436b86d624ac9eb89f28b97049c1f545c385060dca2e0cdcf2096115482e45bf9fae366a270c03709c116862b589b08b031b7c34041a5a00e37440d28e3e8a93359473484531cd5136e5ca84da8a6f114c6e9452fa28609d2272c5670aca26c2230c03108c1138601780331ab1136e8ad890324dd1366270906889a73e047ab84ed1ef9132e8369031081e410a257cd87005a37fa249c6bf0d82))) (q (q (ReplayFast.packedGroup 6 0x111c00b94248397072c22746898cc21a2236bc60115b20b6c24d813085ff41b46a78ebd0b1e410a0d4c2ff035111767f28da108ba3f0a360c1d70169080641a850081ff024c07f4079840201e221fc87b087d1a7e2b58e5c8d0b42c436b460f8c1e1a7a085c6b5021519b633689248ce718344094235846a1a122c6c3b70ce51566205858c842b08d4396407983e601e206ac21501a903f607e8d4c82171b0408544f3936613cc2ac471d8e3a0aa24a6d15108651f4e37d83568ed7202c93c46ef8cd61472366c76b1b71155e12f85ee83bb1e5c0ee41a7829a052c01041a5834e0692079c0f501e6333a28ec6fb06a911e614f8432864f021c153415582aa1bbc22443258aae1f4c53d423f8b9e08fa0d7c247017606ba191d15908f103ee07d8323064a1b346f44325864e0c946fa40fb8a3a03ec74883331bcd251e1b58941a2024492363c6b70d8d24ee36f849b1f1d24c6215843300ba41aa2b8c57102051d263a4893090f319ac2e6887904be0fc42f745f38be63a122f0c80b07390c6e7da8fe906363e32196c32d0bc10c8e19483230656389a49cc753260901a6130806886270c4c7c449359b86377c6b9858f199d24c673a85010c02298a403cfe91f6a0ccc70f46d1900e4342196c32d1c0e0c947a6432d864e0cb46fe45e19e5a3cf41998dfa81a7087c92886d101a50f462f083d1271a37c2494cbe9054d249e3b49248842f1dd410b492587ea147a080c10114c5014e6a58053199922ce4598e3c923f37c47258cdf0b1e38d2459d05b023a3ad46e788b320bd06361f8860d090102d60c680b48bc338942f08e9892371094435491797d24baa3c1cf731c063d847678e6d01023dac95d8783194d24466d5900108aa40320d4d0830041069e0d481a681e334240788d8e8c3f187c2a28267097923d647a8f82921b34f416d8f4691ef19ac41e46699cb642bc43141638cd2058a47acd091cde163c7b148e990d209ba430c247053602ec168903d029606ba1c3c38710c109b60058a8b0b8a09b2472c1c70376080a46fc58b24b910ee005909e86770cec21d47e18242052c45a40358fc221b4a1580351d450e2e162838b07590b9617082e5058e075a46ec0e30909209e1f583ad02460484413839e91ab0b4426d80b3024a021a26dc4db05a1233e7f886931d3123361db8304918b12f42a548c391ee3dca416c82d1d6922fe00a903d018a01221c7c3ad076e0e3a45bd0f105a122d61bb8cb324c122ce2e98b6a887f005433d843e836706cc8ad82d0915b0a7c007489b80ba35f244cc82506e52236679813e8d3b0b7c982438f825e0e3c0a244018d3a10023e2c8d3111a0cf4467477d9ede3e0a39accfb1481191632287c485db0bb46a8437b904a0dea1eac3d51ef51cce166858908d7035c1e5d03108d63af2024c1c5009104ee44588bd117222a444c88b70eea04ec1e586d9075245021d3c8d311aa226c1d388c48d1f1a3c48b45678efa298a26cc7330e69035e2c480930cb249fc08184d90ace1bac06b438b90160e2c180839e83570c0442c41a9835206ac6ad41ad835a1452455c82506ed076e242908903b5229e10f8376914b07fc243489d96fe49ba44bc9ff12e627ea00dc96f13b6277400d89ce8d1f229448d872511bd12de44b8a6c874b086c33c84b7074a1a3c46e48959302247c706898c8f7f38fc43e864689b31efc26c47c58ef6190467d8a428edf1dbc44a41f1915222b445a88bd03e222e22b3c7c50ace15cc5864897927a298c7068a489087210c5ac488985be33ca43bd0b105a10c8643b864b11120ccc1908f909113384418d8e2490fb3dd46e880ef1a8921de7c28f4690eb230c4468e0d11a521ce6d78a2f1fe9192e6ee8d5301de0a8a273cf611efe163c683446b9c9211ac83743d592a603bc27342ef9b0a3cfc2298f4283873a643258ff0806b0bbc01a83d4823f047c34981c31fe1047e08f8e988fc321b41ea8ea3206a3c543f0901e87ab1a4c1ea8eaf2636398a436cdf10d2638b228cc5c517021462418c831260921ae1538371260919fe0a6867e90cf3d5c3498e6c90cb0d149854863967e430c98248619cce3d2c6808f411916216e0278c7a8f6b24ec19e8a5c81b3017c1a580d885bf464472d82131c0a0b7a07fc1110a021ed407f48598e8e175a3bbc66b0eed215612b82a6833306647a2445788ae467c7ba445799a2361c22b8d8a8eef2e24891812106b11dce137837104d5146e85f8850804b146c05d802517f61ddc3b9485191420dda0ebc1ff03ee075a424c2a706f90e2e0fe838b06b11eee3dd82e090873bac6958ff31e22266c80948418ee23e023cdc79b215920fe0568446907b20040a98847024a0d6241ccb750e8e112241ad11f0ca5178e1a383490ff61084097451b876e14021ccc3990a03178c28d85008bc7178c2804655a11a19542864833a12a20c6599916c905f16ac1ac40e381c62942416c693204920ae43c881290531214071844890471a4c226481387f62852408c6c70a45203e8078e991a52163c7fc41bd839206f409748098d3a201e18b90c29003002497447b78c621eda227d023089e36ea3fed253212618cc93c47fb825e0e4c09445d7908e0d6219dc33b0bae174c81c4435886a09aa3f3cd2b1fe6107480947d796223a6c3498ff28ae315c42b7897886a30d4454f47d38aa2) (ReplayFast.packedGroup 6 0x22cc04080dd27c2144404d8035086601fc21584df08160d0c3e7861716be2d3c04390830a0243541e982cd017a070a06ec09b006a10cc042807f04b21e3c2158081116600543c2814f12f632cc09181210fc221c431b839b24c21f3c2e68501224a1b5c1f889011f65026e01a84330856020426f88b30816005457c809b27c214442bd80dd05e30d8c17840dd8f1e09c45c080dd059a02f40e0ce8b10590376044926106ee44944038194813700d4219807f04b21e3c2158081002a069c062809b07ea0fbc599928f0b9a110c2628e1d0c6e08144f292528137020400a8035086601fc0d380c5026a2be4035878f085622cc1a186170cfe1b54841809b0586193414e81c10a9a142c84590d524c2449406e41c1832a065c49d8fb50f8217c45c6419795b228e43558f8f0dbe08742d187cb0fb62b84553842d237506565318ad90e12231c49d87ee8137031416880b307a500d601a84ad0c26185404088b3002a026c9f085110b0a2d7c29a8491104a17341bb912503f60a9416683808137128c25680150f0a111c0ca842f01362ccc3638b0f06ee448c15541958b161e1400a8085084e0fac4bd81ad099204842c286bf0d3223140ca85ef116a45443a4409b8fc61c74153877706ed00d625186130c2a09c404088b3081600540cb80b7059a0b1c06680c521f20a8c9f0809b1122173401a86c707ea4a4a01ac0b7013622440e6857b0a220cec26f80a100fa081400981c105a600d2151c0c5029606bc1934197810200540cb808905461b1c1b1852505e30fd42e642a389460204459819727c215ec22180890a22184c30a801517020a8c03f8085049e07e444885cd05e20a7c94f837685e3022419b912507010a8e3f188510e39065e25184ad010222cc205801502960a8c03f8427010e065c3638e130a3e1bb4292914d2115065e30981350c2a122413884df002a065c1ad82a106ee0b441dc866b057612ec46787c101c20ace5318e2f0f69065e00a814d0f2e052c09a848909be0acc161829d05e202d43e99087224a1ff40cb831b14c6180471787b50f810bc600a84430d0a15ec92f855b224a1172159c2a505a2091c05982bb01761bd473a8a63103a127c33b846920690a8e040814d0296184c4598015085e0a8c59983f507ee0ddc47482a8854702040a6814b026a128c25686130c2a09c445980150fc61c7415382b306b60ddc16183b90cd620941d2835921921bd427a8b81031e1c5428585db0a9a0ebc21783e305461c843258cfb147238bc320884b14890a8e20582a30e420c342e785f70fca1d7417843af8ace1c8467d8a651452289c5fc8932874b1bec2dc908a86f315ac50d41af829606ba1abc5eb13a10ce68d486ae866303c426c850102624aa494243218f660b6c463876f11de23ac4a2867884ab0b6c2a6858516ea09541d343178c2a184c2518825042a1f1c377421f843e0956475888f11da4f3c477421f8f822e3419988ed074a23ba079c0cd018a1e5c01084cd0b0503c643e80f301e105de2b485511229035e1bc8b8d230a1f3438c876502ee0ce40ae88c9121d02a64698d2a810322cc054837d0152035c8a787370c26185414d82c321ce0b343268243116600541bb88f7043e095404083210c9605943228735120d095600a88f70cd6095418b83d484ab0ee400a835907aa05841d786fa81af02a4459801504aa239c06b807f010a0a7c21288e70f1e102c1bb88f7043e0d0c3e783d106621ccc062884714b605941ac433187a2296c0b284db07a5035e00a88b30152095421983e100120a9c608907504b20ddc83f8855045a0e6c0f9818f0b66162406b8d3d0c8e392212ac6150c2612b412a8085053e109c5f48377077219ac47b84bb104a05ec2f780bd158618c452d857f06a10956153825520ea0f840048377054e184c30a825f10aa2094405822c84ab091c05d86130c2a10bc3f185ed0f2a17343189398815302a400782550586453c14091790da21f8a12ac8b301520dac00781151fd20cc427540ff81f6045445440a991660054054824305860b348a7871f0f1e10cc473894d00fe03fc37087cf239616cc8d88ac10686161c0fa87a681ff03fc12a808906ae1b4a12ac40b244623dc8928fd91636095238fd14f059a0b0c1218613095a128c38f829d21ce1dfc49c80ff81ae162407f900c927302241ab91251e6e201c7f48b1314b64554515477fa5ae23dc8928f3716263fa486c8a4126ca290a38fc281085e1c748b785ed0d8e1b4458788e8815322cc00a82ab054a01fc04283e101521e3c47385ed0b9a133c38f8527058e298c36b80c5109e1dfc49c44cf84b21e3c12380bb0dc21f3c13b91cb23621aec1a18587099e430a38fc52714c62b6408fc93b176d02a6155808507c20a94459840b002a185430984ad0946109c293893f21f2047c06280a90e65047e1638563010a0f84138840b002a021c08f83cb0afe2dd40ca8a5b0b9a09d43db81fa823f1c7c96b922306a2047a49fc527054a09c416887bd2162449412f8825078e2b0c2bf492590024b5c12648d381de36b2459c01508791de631885cc8ac7158c53d856f1509158e2b1856914f913ce2798a77091e234a279c49b118d0f5652d83d5118d0c96525832514f64dbc49f41a5834a13cc3df42dd85ba1de224ac6610929204e7f2845b1b411cb64599004889f)) (q (ReplayFast.packedGroup 6 0x137c205842f0bda0fd43ea8373046e14342d585190d32140411742378b0a1a64280863f003622bc11b867b21920ab211bc99f0d261d12117c2ad0035088e31386150c260dea047c64d223610cc04790a90012446c16684a30ff1086e4e2837912f102a60548842811f00d485480092236193416182cd0b0a2dd4219842f1416023a0eed1b313e9023e047939a8387139c73641078206041c1768cec8257010c0954193876e005406c87e304ce064c1b441af8d3e4a144e0855d137506ae87c8876832f0e5c3a38594832b12b43e78343086105de78d8e4920da3af46a79053223a009c88987d08257028c0b9410785120a5c0778d748207376c58b8ccc81ff34a480782971e8d010e0218f7c819f151c31085430162488422340a5857e2dc4055879e814705dc489855d1231026e081927f025501a6246849b11f9010e6a780ef1bb100d601a800f00d200d4459837d00860b3481e80a2810301544484069806a003c03482c7059a020401a88b3002a0df404d80a381f604544e8409b818a033416b81af0372074c0d38281051a439c0f6922109fe1ff487c840d1cea15142094069806a003c021c035010222cc1be836b0086005403484330bca446c07f4069894601a4217911b01f604543de4043806a22cc040910f06d60df400a81150eaa128c0218069884620cc14040438a4e1ef201ac0811166005401a83d700d2026c16682c7020e010c06780a5014606ac5f4842504b20fa41ce8501032a1f3c0368f46832b2fa412c839d0a021e3c11185850a1e065c14f819516ad06ae1eb8015054e0aac0d084ad23961f3c83f84f710e10686153824701760aac19c8376820f0b341eb827109be0674062810717d21094043878f022e06ac1bb80fb034106ae4239261060607720d0c377224a387c7f38fe9047e3a32083c2cd054e0aac83f837704be097407985cc81bb15a42ba898c81af05142f78ac2813701a4040803504e222cc205809b01ba1b848e587cf0aee0e0c036844301ae109408382a1053e1e0a083c709065a298a06bc0dd013622cc3e7806d01ae243206ec09b04b21e3c06b8069010200d41eb88b30816005406e807f084a041c0cb82a1053e0ddc0bd81ab0a0208ba0cbc6d714c603ec161829d02f618d41cc8312820f096400a850f0a9a161425e8223020e0a8414f837705a2136c0d0889c820f1b5c53180fb065a0b0c14e806d16ea439c30b85010daa3ed449d819681bb026c06b8069010200d41eb88b30862041c27b80dd06b634f419040dd85521b5c06e85ed14c62c2c9c880f105b60c4a083c09b086209643c780d700d2020401a83d711660054287858501ba0ddc59982dd054e0b0c5ba850109b2095206ec01505520aac36b80670586298c25e86c901ba070c49d8fb48137035c0348081006a0f5c45980150c2a184c25684290846041c2c2850f01360ddc1dc866b059207762e6819984be05ea04dc4ad0135041e25686130c2a22cc00a809b06ee19ac41285571585035e01a808100d2077c27b808903ba1e3c2be857b03ae137c45980d7084a200c221810705421cb40cac3d109e5041e0ca8a6315b224ec083419581f650b4892880681af00d4040806903be13dc04481dd0f1e148c12c857d0af615341eb88b3002a10c40ca835b06ee0b741ac82a705e608dc16192790546066406b84d9043e389206bcd4101ae38bc476419985460d6c802819900da185c36a8d3d01af1f045c6821b043e035a151cd3d118d065600a82a90556019c16187970d9206540e1893b100d0776040806903be15f42bd803503ae02241eb88b3002a185430984a30852108c04d8377077219ac157882509760d64601825f017a202c1f9409b891222cc00a82a90556091c1618171224a201c04d417184be0c5a034c081006a0f5c27f850500d2472c0ee82cd054605c20eec0350102141403491cb09fe0f5c0ee817184b21e3c00a858b0f0a053c65982250c42112443886370c2e173435e818d02e203ac12d90e702f60b0c93841dd806a020428280692396096427f923f210e0774212880308860ace13485c0845f08bc80785df1dd10776040803509fe01a43c785052116148c12c923f026a0f5c459801508620acc1ad837705ba0a9c1ac823705860bcc93c91cb05e209a48e5801524420e0c0ee86d504220c54806845b1b550c563e083151a7a05da18ac0f101ae231a178d1cb200a1f0418d844320ba0bc436c881485e31f041788b8d067a0c5218dd1cb200a0e0c36a82f10f822e3419e905d062b34f42a8890a85e334f43e242dd86ee41fc8b6863710f10ace8e5801505520aac03382c30f2e1b240e1893b1025070e56c8a6301ba13647c78fb281bb10b45704069810200d41eb88b3095a128c214842300d240f44598081006a0f5c25684a30852108c0348489002a1e140a78cb3044a111c09180dd05860acc1cb81c285670ddc60187768387140400a86ef0c02449453183150d1d03763c2858b12520b4440682dd034501a630986150912141427f801501ba422c408806881bb06bc48b40698296141400a908b210e0374342818f0e2a2794034802081bb1414843908b026a005406e835b06ee0ee433588db0976069c1ac8c0310c202cc070891105661f0206ec2a9048e02ec37a8337224a0c6c04dca630af221d201ac081002a00d421580dd05e2) (q (ReplayFast.packedGroup 6 0x219c49588af13e233ec3c68a3a81e712b43708ac0819f0aac152807f019307ec13740a98b8a084c1329178807f2fa415540359a7a07c2012c03f004a00d400a86b30cb100fe0648015007e0f5c01a84fd0a06009435986530c4e033c85f8a110f5a03cc2148177035e02a449d905c82ef01fc0bb81de815306bc7db80a91fb503ce32982ab05520b0c1668247106a077c05d850103420fb426c8f8e819300fc01a84fd0a0600943d684df2236005435990bf001e0dac08a81e91d1a3ed47f08e1f1fce3f942e9811d16c900fe0128035002a00fc064807f010a1acc32986290c4e03cc28380cf14220694152824701760fb421588bf036506963298625217e0b0c166829d034a0d4c89241a58ca6068458f81f907da120a0d0c1af04023eda079c035004a005406486b30ca6189c31290bf22ea09c401f808500fe137c9f081a1054a091c05d83ed085603cc0d286e104ee0e0c41840f3885635a407982d10112075c8ad8e1d07d24a2a079c2c7018a03cc427875304dd069601a86530c5242fc8ba8025081600542c288c5120606ac21f8501088217cc4a3822c8343009400a80c9006a00fc166829d002a1acc3298625217e0d4c8928483032f194c0c9c05507d9032600a8035004a003c01fc281048e02ec01c85cd07da10ca01cc5ed085d009601a8015004a0be43d6803f0dba0e0c01c8ec5086610ac30383950d622e5c5294039806a06143098035007e00943d682f9007200540d8866d019205840c0c427053e18420b0c7e3054d032601a803f004a0be400a81b10cda176c28384df095a122401c8253211a1b741c186750f5a102c161864d008a0a6c3dd842f07c60fe40cb80c903020584787900f1a523fc477482d5036906067ab8f7f1a0e00ac23741618f8215a43ab40c99efa41b477d90311a9e506c0da403f806a00943d682f90072005432c865322ea42fc312803f086610ac39b847906ee00ec06483b90fc2038c1f488bf11a900fe32986270c2a184c4554025807200d42058015004a060433e86dd04a60e0c32b92e312be189c40c818511ce4c140c981ab054e246c03f808504a24a2c01f81f5095209342bf9159035e05820c9d14f0e6d061602a885c8303009432c803482ef2ba43cb80c50266021a0b0cf7d20da41948188e491d7a13a4332413b9efe3b3c2ef8b908263197c56840b99c7a20b481284e920b5009600a802501720e5476240b9802a00e40128259006a1e3c32981310a0618a41eb80cf239642fc05c813b035e2ba428d413b87ae00d42818035217e00541bb851b10b22ba4280900c817318a414f829b0862019c1ad801506ee02e419081a1066104c63298629217e45d4219842b08f2021428d8377108e07d4102816902c203242d991590c9211041f440a9815204c205cc0f303bd02a624d8320804b00e41ad8035002a122430a8613095a128c09d81770362094c30887ff07c6109c21183f9054e0b0c16682430f7602e4286865503be065c01285010f5e092429f80a9128a2a945308a8f05ea0602054c0a91e9102e600a81b107f20f8c327867d06b618e42a692a10172110c2c28b35037e0224360821103f200843d781330d1a0bcc0c28181946e2b445628a8f1b8a0af492440b98a9a19f431c857b21da00943d985010f5e1a340c28a6112aa23ac382819315f62a6c55889c10b22060405c4193954a268478c8a8e830b2da43ab4177a5ca214a09dc4a3095a184c30a803904e200d400a8247053e0a6c05d87f10356214c2e686750bda098421784fd0a060f5c58e824906fe06140ef82c702761ec456f855d15ad007e00f8551150504ee3d58177027633841978cee827704ec8214185835e0bfa09dcebd0b1e41b2047caa914762b240c28ada807300d401c87ad011e196432b86dd0c4e086c498408f802a00d401c910f0f5a0be428389310c2a184c25181ab011e19f40d8866d027605340c88373001e4b3c12482830fc610bc42c88bf153104ee33687ad126212b428384df081640f400792cf0fc61f543d7813b0d32064a09dc00f035e04ec5ac88230d99023e1118652807300d400a80390cb2195c971895f03c21b74313862b1032023c117861711ce182441080c9a1864e22047c95f236a33cc11784308073005401a808f06fa1b743278ac1094619f41ca8b3503620b5c205800f259e0dcc3d780c902f61ffc172842307f200e40ef8ae90a1a43e441740398d1a0dcc36e80150c9e2b0424481b10bb619f433a84df0a9a15ec2dc869b034a08dc06281cd019a03ac01c423785a202241c88358834b18e416690a91396008c10881a5001e1c844f8830d16d211bc39e88bc834b003c44281a505d228dc5b48a3a834b23ac5b488ee819317b41a28267085e13f428183d70b0603240ef408f806a005404786590cae4b8c0f0862b034a12b43e785b30952239c1b9860903ea45b41ac41a5801e023c2c480350cae18ac31386590dba4b8c117861711ce10cc30482eb223641d43ea84db0cce150c0d2422f8cae189c32c86dd0437184c2e1408f802a023c3e7839506f9023e007808e8327140410d87d6811f023c1be86dd002a00d43278ac1094606ac1ca81b10cfa08bc21184fd0a060f5c30893af06e6183c1a282670c3e089421a8747032508be1be86dd002a0e5401a867d259e0514047864f1582128c0d584890362) (ReplayFast.packedGroup 6 0xaac03f80150bda1734267808507c21964167808f0905000e01a802500d209643c782cb00ca0aac00a801f000603cc16b91cb0a0e0272001c025059600d40328069003e137c13882cf0816000c28480948007005401282cb006a0194034801f09be0964155808500fe0b3c20580a3084a461c2fd86210bba1b7c3d8800281470094165803500ca01a426f8271059e102c04a409d8ac2187204ac11f1059007e01a802500d209643c780650596005400f86e101e609dc2d982d7019e07d41d68301066d007e00a8025059600d4032806904b20aac042807f059e102c04a8653217e18a40518425013a18842ee893b0b2e007c82e40a389be09c4205882d10da24ec7468fc30b321d6a04ac025059600d4032806905560b3c205808f0dee120a047c93b0c3228cc5314069806a00941658065054a091c155808500fe09c416782c50816005424484ad094600fc069817100d2023c09a93211002488c96b8447163a0d4489280a30649023e16582a50556021416282cf02e2109c12380d30c26185401f84ad017609c404782cb08160252047c3ab224a0f942334069802a00d401282cb00ca0a941558085058a0b3c0b8824701a6184c30a803f095a01fc034808f0a1606b42e5879b11d20eac0679125222e14fc228408f8556109c25682a5002a075427d80f70dda023c1d640a388c61a4c7e4831f1f1501a612380bb27c2144444885cd03f61edc29a83ab0b09019601a80a9053e229c0328035015202141f0802501460b3c1d1802508160b2c0328035015202141f080a300fe0b3c32c88e706861f3c00a829f0f1e0ddc41e80950756185c35e82710afe073c1e9853304ea02e4034847f08822c1a034d28b0b8a20fc094859d00d229ea054c025006a028c03282cb054e11e46088659059e0b2c83f8d3d0b3a231a051c065006a00942058015095a185430980a3010a10a4213829f059e015405480c106ee19ac25d883d202a4982060c6590596024c23540a98afe035c33583768147184c30a8065006a00941658015054e091c05d80a30f2a0ddc12f87792185028e16582a7048e02ec3098615094612b432c82cf02c245b460883e10012002c223884d0146010c2b1907f0b39028e2c4857f168e2b0c12f8376811f1a640cd81fb0b19019601a8025059e0054047878f06ee028c14f80650c12181c42b806d071635a4221815e80cb0094162803501460a7c1bb808f04b21e3c16782cb002a1f3c03283ab0d4a4db41f590bf060202a42e64065804a0eb404780350f9e0b14051829f21ce021403f8377077209643c782cf05960054060842502f635a407881030a3601441ac850f0606069c0e3806501c602b41594103840a1bec242844281e30eb46b48377077200540ea81cf09ee027431b83470606055403d80e304d222047b940c18f9e030485f90d50a1600941d6857b01ed0306012808f0f9e0b3c1d18035004a0b3c04783ad09be0d6c13882cb081615340ea857b03820304433844b0d262422060c21f10d9028e1bb8035004a023c1ad82cb002a0a9c12e834504be173496d84310a62009416782c501460eac42f83210b0a06bc07840a3804a1e3c12c82cf05960eb46b484330206142404e80c1082234f405141038c6e17ec27b859d0183007c07888c6811f00d401282cf058a005425186150c260ddc1dc866b011e021414f842701ae12ec22186fb24c1023e00a86150c2600940608377104a1a341dc88530756128c2568489006a0b3c16583a110aa0a9c1a2883104be2b0c3e38103011e04ac051849d020e03bc6a98d0f063e33b2083cddd1b2a0c7c6b8408f811e007e00f86ca820712241d0854d03aa1674047c8c714c208748d9808e8183184c30a84ad006a009416282cb002a0ddc1d683b90cd6209434c885311060e342c2825f0ffe146449482a7104e144a054c78f0c0e17bc938851516be0f4a04ac58901360f2a021c04302e500d600780a9006a00941658115012a00543598639004a0eac01a82cf07420054329865906d6189c16b80c10bca22f444588bb16aa22e2060c6150c2620940f140a9804a005401a849506d60b2c08a82cf015102560608035004a0b2c0078115059e0252060c025006a005430a861301821acc32988530c4a07e41058207071d034e30986150d121e02060c035004a0b2c0078115059e005424a836b015315e44574095801e34f445740358152009416782cb002a0df436e80d30756025412c861710321824303839507c2001c135914b001e1f54333800f0069025601280d306e60ee40ce801501520df433086dd0cea0b3c16584890c2612b42118283097610f434686270c721eb432d885d036205ec59a84df0a060f5c13381d90b0600841088095018227c438189f48183003c6608103123e046c0ca81490e1a1bfc0608107038506563ac8b510b6d034e1be86dd015200940078015034a096430b8819072a0f8400381ab032a034c41041ab8596003c12c88190dba185c30383e1000e09ac3ea8c110c120b3c2c486670ae21efa0d2c01501520df433086dd004a003c16782cb0c2612b4211843d045e140c9678145075a1a640d0c1af025505de6a48dd501de3de2083c2e9020d02a6007843301520df400a822f087902a6012800f059e0b1416583a10816005426f837d0bf210f42178639036217b405487d5001e))))) (q (q (q (ReplayFast.packedGroup 6 0x50844cc813b151219740c4815b01ea055a03ac8e100c62aec10e8a5700ea005436e866104a612fc340816d15120d6c4a5815b17ee2ad4327885715821224381868d0d2205141db8a9c80c728c44708a5700ea0424031825312962a241af815b01aa18242538ec481ab086455c83b51566035424791e9254a1e7455a87192639018e0848ab90aba295c370816d14622af44a580631332088450090ef2362486455a865909122acc3759371086e415c9908685153905b600a86390c8221fc55e410994ae1b8400a88e102da19840b7845f133204242ba80bf02fa1cac40286810c721a9a0b7c6e1033d05b6370819f11c2266405f857514ae117c55e8aed021205f4393872b0fe62014912413b80ea00544708abb106e05b41d0813b14ae3eb435b86b52102063c1ce83010c2a194c16185cd04be126c0bd82a703420ae20b6cabb11c208742b485ac82770ee455e807500da005452b88e11576211410e8aed02760e847d6818f04122b042448341156e19c4876814507921a345b4413b91c22aec10e8abd02ea2ad409d83c90cf104ee4708abb043a2af400a8d69158212241a09237156d046630484b2821b182400c826881bf0ddc42a837c81a322b4902409f842e27d2034d07b0b9a097c18440258a4614842f48404800b1834034808d0c1a12042f682a7011a183424085ed0faa02343068789004a034424083fb0bda0f8c0c6810d1ee63dfc7018f6b181239b47678d07083e00cc1e18227009a24b44fc89fd02de05b495987b90e5e027c08c80050fca04ea034c48107f60ff403440a189be14ba046c18d004a02349768592811b0634306848101be0ff46be40258c1a12041fd83fd0bda037c0c690af05d6023416e87d500d2009437080750e021714050865302ee0ae4875841882ef0b3c45789f30eda05da175c60d09020ff406f818d0bda0bac153868b059a0f4a175d2ed1afa0f4a16fc07105510b7630680df031a0b7403a868b08310b7690285ed24e50a1601b85d3051632248fa90d284970a140148c890e761ba42e9841d04950b068208d4b082e419a15ec2bd0aea15a44d642bd8b422bd20c0c1810f290ace15992ed0fbe00641f386db03423b1415e90cb055e283c97683d2857b45d427c939925e50ace20c868b17e6154c1ee800b1a7e0a9c3c78259003200542f6866910c6396c2e6847d08fe215431b91bd06090abe6be881700ae016438942ad8886164a151c6170c1215620ecc1ff03ee0762149d15b116d0a4686882151a990a3e98288d0851b121c25941f19afa016c0f842898a06195a143ca4724922972141c5510aba286a096c279025903ee07d8a6284ef107c2aa42738abe0ef2137c3e7256e1062133c8f309362b9a12ac50b21d6143a128c829088509367d68f46847f0a541b942398512439211bc1690d3908be2ef852b0e761ba42ec8273083a17da111ccf3058e0b7a10fc5d305224c0464542038d160a0203cc58b00ae001c03c81c50405086e6a99035083a41c210bc9710752274207bc79501ed082e4a783bb14b5081e0bf828f0111080602a838483f30b3496041db83b643e20fac37711b60df20f8c2a5001d04e6343813883d316a428a412d8bc604b20f1c0190005078637085ae839b0b5c25941cb801a00740a941c189c211820dfc06708122cfc00184a5021d06d62bb84c30bfa16bc35f934483671204242820502a906b6001925c8357370418681ab035a114c207903a835b40d478a901f11e23bca075c05701d506ae6af8e3908a638b20d2c89106c9068602e925c833720e44528396832b046c4d840d593322ae455980d5157d060e143848703fe07dc102874d052505760ae8182830319cc56141738a2a1edc28841718576240c224416199e610020a4c93d14da29bc5358bf914d104ae35b8bbc823f05141a686ba823715d42ae89aa820f09e43a8814482070f0402786e681ef10e420340dd890e02c406e842081e708c4033802081e305fc2f040dd8a821122069cd011d9a013479f8d0106ea3d2a067c9270f9902a606e80a881832cfc15340bb912e274a05cc86f16a20d3a054c98f0ad62a12042c085043223aa051c2170eea24ba050c357118d02762bd81de812b028487e84dc811f005442380d906b1021601f895480ff18f473485d31eb5005e00b84c7049901a636e802480cb095c902403f843a1f6201cc8cd0ba900d62238544804b0d0c30b4003804a00fc3618002804b00d40018015004a0b2c01c803f22c63b1448d839511cd00fe001802500720b2c01a803f1252091c05d8015059e2fa421e87ad1982217428184df0cb6108c25183710cea09c42058065089e110c3028529075a0674034891f0eb216d43ee87e50f521d0c6448ebb05821302034c91f02360524385870f0dd21cfc2da82391d7d019601282cb006a00e449482470176000c01f842317d20b3c00a843d095a184c42e865b03620f5c2818261163a09241d581a08073000c00a86b3004a00d400186dd07060054330806504e20b2c20580391d8a10cc5608607072a0214314928b124a12a413480b8807300d401282cb002a184c01c81930b9900e60c08039054d01964598002803f072c29b4003806a0094165801500ca0aac152808500d21e3c12c80030cb2239c2f685cd003e488c96b8636803f009401a80690006239c1658065054a) (ReplayFast.packedGroup 6 0x3f0a04ccfe70002346c0f183dd0d1602640048e8d1faa282c2238c8b1f9a119442d40999d1a045422a8fe5230e387c0008553041a274a000c6cf003209046d0840b1a363f9c56984171f9a26447ea83c301320a0c7f485cf0d1643ac1ec80b90af23a3470f84df11160834000813705ed0a0e36782411b422b4c68d8fe7082e3f344c88fd50816154c22a8fe48483346c1208fc3083a3f9a120c40b217108de11b8b3e844f008c1908cc0836b15dc0da4215820e1a64181420d866a0bb47f4402588f600920cac1951566123c47041958932122c4714129841a04a2037c283067a285a013c8c1143615bc5044001844e009c12087390e821b8c388806f0001046e08d855f0329046e08d8af0841717141854145828a0dda0fec0db06f9059e01d834081b7182c0fc80db003200540d8827c81b7182c76286dd0032005433181670d66036c0f181fd0966188c16c82b706e6099487340db83c61b7400c801510fe1acc3058ec503fa12cc0f081f70766036c1b941fd8b8a07f2103c28b0ba60b720fed2050762096c1b941f98032005476286dd06590686507914282b7109c0c14141a7220cda09ec13f0d16203a06ec1ff01b904260a0813d124501b600c8003040e0ce41a1835b00da1854309912501eb353412f829080db01b483186e1040e0ce41a1835b0032005407a861302120aa415582c30596090c89291ed0cd6097c221821502b50426103861306b60d0c00c80f500da418c11086e10672005486592ed224a0c54880866b1ca62094075925d021207f480a86a90342082a036c35b06860ab419c806d03f24bb43fa8aec83f32364576406d86860ce4036835b055a081c00c80150c2a0a3c06a8349104a19ac72982df04be08545618355040a0a340fc82aa851f0d6c1a183391281081e19c834306b6078c103828f1ee60ab41a686f9220203521a6c3e725da34fa156cb3f04cd0a3e1478019067224ea147c35b0686078c00c80f506721b848318af90b6206041ec82ac840f0d6c1a181e30032096400a834d031e16f41d5927907360b0c15282ab00b641ec92e85cd040e097c147434d86720d6c7b2912486930ce4892434386d60ce61ad876682870ce4475413d827a050c49e4141827a05044c34341824a21a219ec569142507060e08f7c86770a6c67943318bd20ffc00b8020851b102c86592ed08920a341f3431b80ae121a133c01904ce0b7a025c0cd00950bb619482ec85eb4f747b9426ba0fe21220fdc1fb04d50b9e09f842f01a9099e02e82a884274a0415340ad815a082602f82a6815b44b48d4812f015a1a8a0c6c04906f9031e063818d041239220e5c267092e12644824177a3ea05da0e0c1c115ea26b42b98ae6838313944d38aea804b0094201404980921b7400c82f100060b1c16791811d8a180c30390f904de181c00c80150662035447d404980320bc413e80190ece184c0c284df0cfa0b3c1638193002a173400181cb059a003c0e08269042618441b982e7013e031406681cd0092175c42383fd08f6008418d933485cf505406a863e8383072c007827d00321d9c30981c10dba0b3c1638193002a173416685ed027e003c00c800306e605bc17380d513d226dc129cfad081a1c5a0e5c61304fa064c00c801504a60bc41668003058e173433086b303960a7c17a85ee839719d4153869d04b6072a198cfad0ed61c5a082c10505eb109c44d41b5836a1adc35a82f4830711cc02e833080ab0c5c02a8539158614d42f68182867327c41748a36866312cc2dc85a70625042635f810906a9060e5438182865f1f2452d40358a8a11dc01a432d830a21fa193c6dd0705060603686168073209401c405580aa0602157c055055d0c9602a88e481ef015407b41b380aa06ca096c0550259083602a820c834b01540d2418380aa060a08fc055023d041e02a8106812b015404a408f80aa023a06bc05501ad055602a8154814b0154052432180aa1ab2024c055009106f602a81bc863f015437a431b80aa1c4a124c055049104a602a812880f7015403d416f80aa05ba18cc0550fd50c5e02a8794862b0154429431380aa19ba02fc05500bd0c3e02a8438861301541f2430580aa0efa181c05506310bfe02a830e8593015416442b180aa0ac213cc05504f1068e02a81a2825f015409742f995c6123c47942f5a4da130c67242f1800642e2104c4ef04110bb61958e4c85d703547d6838882bb05744f742dd96a617d216cc60b0de20adc8de90e703fe096c2e688830c5e224a15ac0550de2198436e860b0d060ad42e6825b21d2439a15cc2d1000635f213fc37d050109f600c88b284d309c4007888504d20a5c13e8efc84d33544442827f19ed08760ff84770a95086620582d8842f2cfc5cd80f2841313b472641f98d1604fa0f5cd2f01a9072e0e1813f01a9070602a87ae836f1a5c14441a189be135413a418d818e1f0c277906e831322c424789f681a726fc069417d815a038c2234079a4ba015403c41778ba2434a00bc00b002d04263628108810b0f3c0e0403f807e0212085c6c5021505d620a838682df0d2425d416d877212d206cc3b901b1056e9d6851c80930104024415782fe21620a2c1cb107904ee43582aa821318cc3fd40f5859a07e415540d58032018a03ac1eb036d018e55f8075108a2af447080631576087452b894b15da)) (q (ReplayFast.packedGroup 6 0x43408181cb0c5a06ca079c2a7009603ca0adc1ff23e505566c88f4b02aa0b140c341499a7a34fc1b040fd99e6425459f80fd218503e64ed89770f4622e4497802703dd03c61d08fad23d60b6206cc18f01b1038618082be817b09e41648275017a296a06cc39d092603c2056cb85000e09b203ac3a900e9009e056854d01b2280401340d993ea15a44f88077815a0364952807681b34a941b540ad92e215d44fa407786fa000203ac6d900ea03e2020c83b06e619ac3098615104a24ac4fa89e903be02240eb8359025a05bc31985a90b9a27c425983fb02b900ee02081c50372074c0e8817f0076063400c82cd00ee0a7c02f80e1254605248d4825702da02b417f80d9034e128423d83db029b0b9c38d414983a60384951837681c307140dc807700be07440bf814d0082069c96b8307046a063414f8019059a00ec0e9813506b601241bb912d0cb202b486180d901c20644251847b0ac6500c0a4414d831a01dc0e2829f059a0bfc8d4817080ef0124166818d007601dc1098077059a07440e9804124464b5c32c80e106a2296a03bc0c500320b340c68077054d00ee0c682cd007607440bf81b9038a05340ad814d02e20b340e291a905fd053600c81d1038a074c01d920b02fe06e40a6417180920dda0adc209034d053610781e3219500ee0e88019059a010491181e320ea012401d82c701be1064129814781aa3d1a00ec5c71055005e00e801681f7006407d4069846201a2047c08f06dd02561648094818317b40df408d82fe06a203cc40b04dd011e0b88838808b2de4060403b800601e201cc01505c209942e64037911602fc48e403187ce0352006c147011a00e401880450076011c020800d00160024003815b06fa0ddc153912d04be00dc0ea84d30299056e0f1808d028e011c0ad8031007601040048fd10306418c223877105c5060e7e885890381056e01880450076011c26f814d9fa202e44334147811a09f2087c51f218604ec1b9408d811a078c02280410012036c0878b4318ba141c116823b0125043e01d8031008e3f4433a8045008200245ac84571416111c0c288f520c6053415e408d8062011c02086530cb2064c28384568073011c01d80311fa200240118041008e00ec0228031011a045415581e313a600c401d804100723dcc087818920c6106a01cc031008a011c020803916b2152419582e30a0e061201cc0470062011401d8023001a002c0048a0b088e112423284751cda01fc1958311047a1ce4372814719fa18548648038828f051c7a78b211eb5051e34984df028e3e1c30a81130cad051e590824b1ece18543f88656811b045467f8e651e76322439c8a3f088a1b94505844707be3cc2018c1e300620234022803b001a002c0a386130c2a19ac0ad82a7035a060c1be41ad913e232c10a90e68307051c0ad8269007601141538613008e006402080d503f21d3c0a6879282b700c4046803b008e056c1b88183111a03520c1c0db02b700c4022803b01be00c4046834b001a19ac0a386150c26011c00c80450076010400480d502b6097c441822d075a06ec0e3812f096204fa0adc03b008e33cc1734147808e00c4046804500760034003841901aa215412c837d0dba3b1440c86031582179c30380d50626386410c40b78dc209648319231062607aa018c031016e04de1b58000816f2c0c046c045007602341558377011a011401d8047054e036c09b408785f61fb425b8087016d04de98282e6822f081c22640d18c123e82046c37306ba000201bc22d031e202c034839a8063011401d82aa805f00c401b802f1b6500ce33184f0806300c4750402980521d84014803319d900a60198029005e3332019c0190ec60234019802301a2053c2c5812302420c640d640d18066034408b82d100320c940d64117915a08cc00c81ad0022017415f86dd0c1219842b640b181c600840588788811b0c9c0118019011a47c4895408d81ce022a042c0e708fe02342034033a86e00cc255402d810a00b46608117026e006400a80230dfa4c5208bccc1010a045c01641378c0e045e5f48ec4805b13846b5802d1bd502be30586070c1202bc22340b1816204ba081c4890f1623fa07dc60b0c1243f2076d12d01a9032e8928000816f252455794211559021e2cd87250e6101de03c91c30296021a035c6010d0e03ea015c05d063500060008d1b005601360f192ec80573cdc0158e8d0002346c7e1804d1b42117422984591faa3f640ad8fcd050a3f9a026c019009a000468d8003102d013601580011a36032c00181f08057000468d801903c60b3416192ed0fd23cdc6d090e71f86035422e8453244e433c0c18fd480033f9c0158fd900023b8403581e3009a368416682c71d1a0aac79b814711123f32026c02b1fb202dc0f1806b1e6e043c14b827705561a2c5da402b80023b84035804d01da3f0c015841d03c60b0c1668f371e1236842bc82970456025c229845d1faa16ec7e6804f00ee040c1ba8517022e12e426f84d71fc103b6026809983c61a2a026c06b009a078c85c8da105560262026cfc31d1a000477081e301da3f542dd804c81db3a340f1806b00023b842298da10556088c026c21f1f990006123806b05520004123806b1e6e078c0268e8d0d160b0c1668fc3162615e4379404d80d63cdc02685d3047208bc076857905e2) (q (ReplayFast.packedGroup 6 0x114c88e8d7e80ff000c1388f7f00fe17d43f28743191239b2054c07904fa01240168019002a06c42ed8675010e122405482db1a62288c4c280bf14b209cc52f40a985de267c1038872814f100c8318648814b078c001804d0d160a9a04fc0030032005413e81b10c26184402481e3075a0924280809f096608943398473014a0b4434582a10165027e0f1800320c606d40228b790d1601aa043c00301b6005c1bb80258032005433582571195005e309861503c6006400a800304f2173400b82d901ca096c0a8830921aa0814012816e802f0ddc001805520c61854309831500f2078c00c80150cd620940b78087002e027c85c868b02fd027e00c80150c261854412827900aa01e400181e3062a418c0b78087036a1a6c1c9837f0cd6005c08581070b9a0ffc27a83470bb607a4096830527e2022c035871702020b6c10d8fd10e9e02fc0778985066618ec3218cd5048a336a043c403008a004c34581a480ab185430981e30006027c026868b07ba0a9c003811f03c6027c85c868b0c260f74005817f000601341538615062a01e400c801500aa143c16485cd0bda1674054804280ab078c04f90b90d16184c1ee800b02fe000c02682a7048e00242598615062a122400c80150b0a186c29e805517e6152c34c80c104be021c2ce87f714c6225405f83a6813f1854309831500f2006400a85150b0a25ac455405580aa161203cc079013e029c0c286130c2a078c1ec8019002a09d416485cd015a031c2c38535062e0c3c050843b027d02b608487711c99029e03c861303f1028e0248675005a045a04fc0790c2607e403c8a5b030a2b3404f91ad1c99027e3208ace80f3006403c80a70cb2078c1ec8003013e1b84831923103020a8c05140a78006078c1ec801922c63b14301811101460f9c67c813b0596207a051c0d505f23dca03cc1e307b2028c8b18ec50c06181c03c80d50212380a051c1e307b2000c32c80a30dc2060449b40a38b12031a04fc09b0b12078c00c81cb0222296c80382cb1d6d01de0d78585008501be26c80d28083505455a40398b8a097c00e400380820b2c00186e103c6006400a82c5015e184c44c807711120df41b98345069601bc33a80910d7e02bc30982cf058a0e843708015075a43b434b88830072176c04f85a90b02161c5a181b709be089c09f82e702aa030c52b409f8cea024405c80270f2624d203bc041058a439c00c8015015e184c00186e11132418c0f1837d06e607e403785bf03620eb4019838d02c1010603b800303c602bc253806f1cb622b41be86750146027c035813d21d60102051c0af0032078c00184a700ee01bc456837d01b6012472d80ff0e2e0b6c46c87f705d202fc4bf4077815e09a400c806f013e078c00180910b7e01ac0c98185051201dc806406f8006129c0f181cd030a16fa020d3311c4900fe3098f72803718547b94003815e185400c80030232005400d90b9223643ac1ee800b06e60df4412817f007e009c001827d0aa610444e8403f8032000c00d911b0145006e00c80af007e42a4004800309660b0c8c8910f0596024408c837300360cec056819b016d006e00c80af007e006c001809104d201bc88782cb059a0064001835b008222ba037c06f221e00640018585030627a200dc0af0c2a006400a800302320dcc412868d0cd600fc854800b0012443c16582cd0122029c1ad90ed219202dc13488a10112140400d40b78c2a00540018119104a19ac25982c323220b2c166833b0696037405b84770c3604bc0ef8224816f121c0eb85010167505406a82ee807f0064001803f0147024405c403f8032000c05780270166024430a84b30232029c00a835b06e600fc1be882500921a3405183a1013e27a44f881df026a24ac2cf87cd0e3205e403988ae8147000c05181dd232227ec16287e6814707744fd81430ef9006e05180bb08da006c07c802723661c8c0f78978816702bc30a80190006046400a80b3113202dc2c2857f07560754068c0810d3502de00c8015015e000c08c8615113214d429c837d01a20f32059c0af0032000c08c80b306fa02dc068c57b03f102de05780190c2a02cc1be804905a200541b9866b000602442598119052615fc08380b70576034402581d702ae085c24340d1801a07240a580e3045102de00c80af000604641be824904f902ce00c8003012227a404f9414814f006400193dd091218240d4406ba82a418c3708019014e0b34024887b21f202cc309806b062a03547a689b71a7618fa059d0630dc2096405b831302e9029e053923101aa1e1a053c61320c64e6c61f814680d7182c00c82cd0092029c18a91c301be01aa055c0ab0166121a057c78f015e12fc06880af03c60d340acc15900010346057800f03c6006400a818f21721a2c08a86b313e634f47558000815f03440f181a90c16061c057818c81a3078c0c783dd000e03440d4cec506f9064614a8406831f078c12c818f19e6425459f85ed1032228a0c7c00f0502078c12c818f0dba180c187823f0561063e007827e831b003c0f1818f21720634140418f801e078c00c8d3d116206260f1834c830f078c13480af86fa33cc12c80490dba3b140fd80af000e0f741f380d50b25060e88d82cd05961f9c0ef809e82ff1ad40858a99060505c68048fef1d2e0a147fb415d8dc20bd2081cf7327ba) (ReplayFast.packedGroup 6 0x185400c80150006005c1bb8661113e0eac014804d000e0b141658011049205ca014c609000e0b148c880050c2a000c16582a7023e005c1d580110032005401683dd005200e4027c31502e500e63b9833f222d00b63048007058a4644002861500060b2c153811f002e0eac43280110742418c138804b0072076402b87730276176c88b84870a7e19d40e18cc101aa00b43fb82c10eb23afc6a88e4b1e3a41141e2811d012e013c577405780320054001831506ee097c12a82c90b9900e63468003054e219424485530b3a00c653086a114c900a608f83dd01c6008405a844101a100468c883ab0c12006400a90eb001a49740ea81c7054e047c008814b034e038c05a816d0882445c4744011860e11ec23b814c800b18240038017003200540018ec50c2e0044002800d24ba00a416581d5038e0a9c8d4826b04be02c42e69255024e19640954029800e00640018011000a497487580650c123b1420c80d5005219644204029800618240088065000a43ac003801924ba005c762861708320354006801509be052c0d388dd210601547d6829b00dd0016008878f20c6005c00c8015000a17340148169007200c40ef8e1d1692148a01cc1691c3a0f62018c2cb002200a400c8015000a173400180650c123b140b4878f1c3a148c32c80510832035404140298032005400285cd0006004403286091d8a418c0038017080e3d642428251069a07dc6b480d50cb20f6408140058006004403286091d8a1e3c12c9063000e005c00c85c504be00e48ba85ef00520a9c0028085009a432c21d8449141e0684050923f03961cb475a8a5b039e04a470740298006096400b809905420b0c165841924f20162008c6091d8a0dda002c00503221e2a003c029000e0f74008803106ee006400a80030cc209f406d82e700ae06140c981b104c205ea02bc6dd002e2e7430b810d1ee500c6008800707ba005c014806700c205441bb86dd04fa00c420c861701aa00fc5ce810c8063005c00c8015030a07341fe81b08023006400180170052001c1ee837104ba004c13182a705860b2c0188057000e0f740088a0b089210645ba805981aa093202bc0190006005c014800707ba0dc412e801304c60a9c16182cb0062005400888471142146c02b80591012059451a8721159a035467d877b043501660098019002a1e442e683ff00f9015e03080130022001c0a981bd04aa16ac19893908063004c003801503ea075c073817d02a60734173815e8053004400b8019002a000c150829f00ae016402e8151174e00a433588a102f6038431a863305a201ec91f8449078d00a65d3805700060a7c0a880590542005c0148221140201ec0de83228053015c001829f02a2017400ec019002a0ddc36e866104fa05ec0898193021a00c401f401783c60064001801721d640f4006801d11be01ac112858b029e19d40d180fb1d8a12cc23d80e900ee0a6c3b980290bb60b9c03f4077802e078c00c88df001a007411281a300d6053c07d8ec5096603a423d801500060dc433086dd012615b404f406b803a005c0068019207a078c00a8003044a32cc3c2814f06ee068c09181270cd600942eb825f011e0a6c0358863029101ae10e847b00ed00d625993dd03023dca00ec003002e003483186e1003240f40f190eb002a024c9238cb30f0a162c0a78447024604840938811080604fc38b806b058a0b2c1d682a705b20e7c44982e70d7e097c5ac83770a0e160200bc07903c6000c00c801704b200d485c804d01320f741538007010e00747b98055012a486c0a44095803218240ca4087a2c61b741b880c8803b078c00e834d00ab000c15381e30032005459f85ed0b9a44b42628862806b005c03c81e3000600d402a801d07ce0acc36d8ec527c1015600180350542005c03c84df04e2230c4334035802e10640f1801d1ee61c5c00c88e11e8e0b3c6a0401d803203548b1923111c2266452b8abd15762afc24d8df2802f01e426f81e3003200540018087003a005c024827d0362176c01a805505360b0c165809501aa50543a782db017e33ec4bf409580f2137c043801d002e09f400c80150362176c01a80550596012433a81e31efe12bc7e8846f0e2e3cfa02ac003009219d4138813b198204fc1738f7f0d2a11bc7344035802e006400a827d00060dc43308049003a021c309861503c61a2c1ee85530cb604ec00380090016043c0b5805520c60374112812f006a06bc0214055802e09f4001837103c60f74005942500320054330801d0d16021c32d810f001204ec2a980790362176c02486750966111c0f081f30a8a015447a88d90235015666080d50fee00b402a8a6513160bf482340559c9e1154238402d840e0a6200bc0870c26185403c81e3003200540018017062a01541bb90630cd6287401690b90d160f74052800904be2a5a016d3e103d214442bb8094803b021c309861500f2078c00c801517d2007400b831500aa0ddc9f0843b0a22418c4128a1d1035007600c801500f218543098be9010217342ed8003053e0a8404381e304e219d4024866106e209f421d802d0c22027c865942500ba0dfc8768a0b014e145c00e807f015a0b1405440a381462832056c4df09c6081c50684f9015a3bd48118f971c623c5c18e92bb05aa444c3af40ad84f61ce43a587a9015a3e7496c9050815b)))) (q (q (ReplayFast.packedGroup 6 0x78c00e82cb00da3d1c0f18716803f078c34582cd001e005c001801f1ee62d8c00e401f80060a0400b8019002a184c30a84b30a5a007479785650b52111429d8c3f0b72017c41280c8801f005c001804d003e003c01092270c2618540f18c8d004a000c00c803d00464492010c6130c2a078c64680250006006401e8023059a1be40104025802e006400a80030066125408985cc8047005486581ec8043078c00e804d0032000c3d28444801f01340f180170006003c1388021003a00940118f2f1e763994798817704f5009600c801500061aca011c02103c62bb2010c04d002e000c913801f001e000c00c80150d66008c3098615054a005c02687a10042298a011c00303c600640f8804d002e1e8400f800f0c26185400182a50cea00840f18023238a0064865806d0bfd008e30a86130032005416c8a6500da296400391250f321ca433590ed14bd008602d832b06520c4418a8e4d1f520c7c0b3812500d1007e02681e3002e3dcc1f3801c802f000c0f1801704ce007c3c781e30006008c161802080472cfc2f682370d3a05042914021802e000c0f18019002a17b42e68b3f003e1e3c35982ab019647940b480512185007e00b80030032005435981e30c2618541338b3f01ea032a00bc00f03c6000c07e82810406078c00f801700064bb415540178006005c000401f80320054001801f0d66065a00fc04d00060aac057401d803e00740fe80d4803f035406d8159003b03540019101056a1be4000401786b6153a009c13f15d900461558136801b04fc005caed0001001e4c2892106da268a002c001000700140f1801700320054001800b001a01241b880db04fa001c00882591d8a2e740438607165a0072008c1cd030900360058005002e078c00c80150006003430a86130966073418a8221033e0f641bb84430cd605bc01280110fea2102008c5af0032005403182e705420a7c86582af01d608043d0856d057e06aa006c00b000a005c0f18003001a0574008868b05360a8416190e705cd004600281e30006005c006815d001600440268d3f01d9004600281e30006005c006815d0dc24f7400886b900160f9c01780d505a630fc00f81e5110d004600581e30006006416682f1059e0f9c0b880f101a900368d88034801700140f180170016012436e8a25000e0c4c3138259039a195a005c1e3000a396c00b80190006002c16382c5058642c400382a724ba3e8402682e50646088425983d28017078c0028e5b002e0064001837700160a9c022805d08760ae495b8a1d0756082a005c1e3000a396c00b8003059a0b2c1218007080a100c2e28b9f1012287416b830b011a00d2002c01703c6006400a80030c12002c01d800d000e001430a801305360b0c008847308f603dc05a86bf034e07e40a240118006004c14d920505860064005800d03c6005c01d8007011643ac008813f01b20b9c12640138032002c00681e3002e00ec003808b000a43ac00880030c1200541688013027e02ac0d3818503f203b4420401380060064005800d03c6005c01d800701160a9c00286150c1200542f68b3f0b9a064c164802302c5002e00881e3002e006400a8003005600e4239800b059a0bc416380cd018a04148c8801300420a9c43185ed167e13442e6400b8056004401c80170006077c01482430016078c5f483d90aa6008e13e80548017005c00c800300561824014824303c618540088039002a001c07b800b02fe008c00486bf011211cc025829f24c248141bb822d0cea202c2ed807f09c6081c186402983c600ac30a8609002200e400c8015000e03dc346801703be153423983e30912000c831835b07ba093c3cb8211011601041b880db03f209f409d9305013a06c416182490ce60e5c17980471fa200a4a0a802d006233ec51d404781aa1c82020c01903c6001c00b801101160f7401586150c1200e400a80f703be000c831831506ee010404e80810a2201542e6829b0ce61462020c6bf0e0e2d1413a832f008100460f182cf002100e601c80170c1200640158615002a002406681df03ae121c224861b013a20940fc83768073005c30480190006418c0f183dd0072001c0eb808b090e04fc023837101b607e400e809d05360a4a023c02b0c2a000c304801703c6067418a837700ca05bc02382ea8073078c1ee8019002a00ac30a860900060b340248315007217341bb866b033100e604080bc8057418c304801703c6006400a8ec5000a0bc416782c7019a464401583e7090212140ad88dd01aa43c40ed81f7040a15ec97a8103026618ac328402b83c6001400c889b03c60014167800304b2005c16392792322031400c82f1059a1824762819d054e03cc20c826b046e062c0f382ea8027039c0098609005603cc243403180622a3c4a18a8d0db201cc9664031806225544a886d9019e1692018c07326ba04c2016c8d7111e23bc475936f06662da2014ca6114ca1b642d287cd0ed20a1a008c005002e00a40c28003000e185416282cb00220e8424490630c1209f400c801506ee209434680310b3a05fc21d826a8053000c00b8007000a185416282cb00220eac3048019002a00a4026802d06e2013c412402d800a18543048017003200a4865804d00060a7c00382c50596004400a83770cc2227c01680d7158615ec50585db01462d62016c609000a) (ReplayFast.packedGroup 3 0x6007801b0006006400a86b3000a0004251801705561a2c0094001801e006c25180190122000c000800f0036128c00b8019002a1acc09f81588003003c00d84a30c2a182400b8019002a000c85c868b07ba0454004802700461acc3fb844913e60004021806d0aa614cc30d803700a6209403983668037078c00d80170311006e00e8f72801f078c007801f0042007400d803f00060aac0f18115003a006400a86b313e60c54384402383c6007400190eb0556172408a892c8043007c00781e3002e006400182ab00420bc41ec87f7015e04540e687928043003c010401f801e007c0f1868b0043005c09f401f803e)) (q (ReplayFast.packedGroup 2 0x39c00b801925da024492e8d7d00e20a7409c801d244e37040368f8f017e001a000c01b0c2a000c00c80150d66003c30483150012128c00092ed000a129c00b806d219610ec1f58b5f141e026c2654009801e006c251801d0006006400a86b3000a129c30a8609062a1c2457b88f915e6298c03a806d135d) (q (ReplayFast.packedGroup 1 0x12240018019002a1acc00b834d0015000600c801500061acc00d86150006003c30480170002121c2518315000a00343458010800b006c001800f0946) (ReplayFast.packedGroup 0 0x1e30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31770 : (runProg 6 (evenMask 217) (s31770,get4 s31770 0) p31770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h32 h38 h44 h76 h86 h88 h90 h96 h102 h108 h116 h118 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u117 := (R u120 (R u118 (R u86 Z2783 86) 118) 120)
  have u114 := (R u120 (R u118 (R u86 Z2792 86) 118) 120)
  have u126 := (R u120 (R u118 (R u86 Z2794 86) 118) 120)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31770 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R (R Z7707 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u79 Z749 79),Z5286,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1812,(R Z6368 u88 88),Z1812,Z1812⟩,⟨Z2806,(R Z7088 u88 88),Z2806,Z2806⟩⟩,⟨⟨Z179,Z4576,Z179,Z179⟩,⟨Z978,(R Z5577 u90 90),Z978,Z978⟩,⟨Z2024,(R (R Z6582 u44 44) u108 108),Z2024,Z2024⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7224 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z386,Z4881,Z386,Z386⟩,⟨Z1274,Z5853,Z1274,Z1274⟩,⟨Z2172,(R Z6795 u88 88),Z2172,Z2172⟩,⟨Z3378,Z7411,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z621 15),(R Z5102 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1452,Z6110,Z1452,Z1452⟩,⟨(R Z2396 u102 102),(R Z6946 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3641,(R (R (R Z7560 u44 44) u88 88) u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4018,Z7744,(R u65 Z34 65)⟩,⟨(R u79 Z788 79),(R Z5419 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1840 u44 44),Z6414,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2930 49),Z7117,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z213 1),Z4761,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1010,(R (R Z5656 u32 32) u96 96),Z1010,Z1010⟩,⟨Z2061,(R (R Z6655 u44 44) u108 108),Z2061,Z2061⟩,⟨(R Z3199 u54 54),Z7250,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4910 u32 32) u76 76) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1298,Z5970,Z1298,Z1298⟩,⟨(R Z2237 u108 108),Z6828,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3445,(R Z7489 u88 88),Z3445,Z3445⟩⟩,⟨⟨Z677,(R (R Z5144 u32 32) u96 96),Z677,Z677⟩,⟨Z1500,(R (R Z6152 u44 44) u108 108),Z1500,Z1500⟩,⟨(R Z2477 u44 44),(R (R Z6977 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3686,Z7617,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4230,(R (R Z7782 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R Z889 u22 22),Z5492,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1912,(R Z6482 u116 116),Z1912,Z1912⟩,⟨Z2978,Z7157,Z2978,Z2978⟩⟩,⟨⟨(R Z268 u22 22),Z4803,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u86 Z1108 86),(R (R Z5726 u32 32) u96 96),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2108,Z6713,Z2108,Z2108⟩,⟨(R u127 Z3254 127),(R (R Z7286 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z475,(R (R Z4975 u76 76) u90 90),Z475,Z475⟩,⟨Z1364,(R (R Z6010 u44 44) u108 108),Z1364,Z1364⟩,⟨Z2341,(R Z6853 u116 116),Z2341,Z2341⟩,⟨Z3495,(R Z7513 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z706,(R Z5189 u126 126),Z706,Z706⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6211,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2522 49),(R (R Z7004 u44 44) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3738,Z7646,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4528 u32 32) u96 96),(R (R Z7826 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z953,(R (R (R Z5538 u32 32) u90 90) u96 96),Z953,Z953⟩,⟨(R (R u38 Z1948 38) u54 54),Z6534,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u127 Z3045 127),Z7191,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4849 u32 32) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1177 u88 88),(R (R (R Z5752 u32 32) u96 96) u126 126),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2141,Z6744,Z2141,Z2141⟩,⟨(R u127 (R u120 Z3298 120) 127),(R (R Z7338 u44 44) u108 108),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5020 u76 76) u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1398,Z6064,Z1398,Z1398⟩,⟨Z2358,(R Z6898 u116 116),Z2358,Z2358⟩,⟨Z3555,(R (R (R Z7534 u44 44) u88 88) u108 108),Z3555,Z3555⟩⟩,⟨⟨Z723,Z5243,Z723,Z723⟩,⟨(R (R Z1763 u102 102) u114 114),Z6312,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u49 Z2606 49),Z7033,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3797,(R (R Z7673 u44 44) u108 108),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R Z7715 u116 116),(R u65 Z20 65)⟩,⟨(R u79 Z753 79),Z5294,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1817,(R (R (R Z6381 u44 44) u88 88) u108 108),Z1817,Z1817⟩,⟨(R u127 (R u120 Z2840 120) 127),Z7096,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4733 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z982,(R (R Z5598 u32 32) u96 96),Z982,Z982⟩,⟨Z2030,(R Z6590 u116 116),Z2030,Z2030⟩,⟨(R (R Z3122 u108 108) u116 116),Z7230,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z397,(R Z4888 u126 126),Z397,Z397⟩,⟨(R Z1285 u90 90),(R Z5865 u126 126),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2182,(R Z6802 u88 88),Z2182,Z2182⟩,⟨Z3399,(R (R Z7429 u44 44) u108 108),Z3399,Z3399⟩⟩,⟨⟨Z643,(R Z5108 u90 90),Z643,Z643⟩,⟨Z1471,Z6122,Z1471,Z1471⟩,⟨(R (R Z2400 u102 102) u126 126),(R Z6951 u88 88),(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨Z3649,Z7567,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4078 u32 32) u76 76) u96 96),(R Z7751 u116 116),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5427 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1857,(R (R Z6430 u44 44) u108 108),Z1857,Z1857⟩,⟨(R u113 Z2946 113),Z7130,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4770 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R (R Z5662 u32 32) u96 96) u126 126),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2065,Z6670,Z2065,Z2065⟩,⟨(R Z3203 u54 54),(R (R Z7260 u44 44) u108 108),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4925 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1302,(R Z5976 u88 88),Z1302,Z1302⟩,⟨Z2295,(R (R Z6834 u44 44) u108 108),Z2295,Z2295⟩,⟨Z3455,(R Z7494 u88 88),Z3455,Z3455⟩⟩,⟨⟨Z690,Z5151,Z690,Z690⟩,⟨Z1519,Z6168,Z1519,Z1519⟩,⟨Z2495,Z6985,Z2495,Z2495⟩,⟨Z3697,(R (R Z7626 u44 44) u108 108),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4328 u32 32) u96 96),Z7797,(R u65 Z71 65)⟩,⟨Z922,(R Z5511 u90 90),Z922,Z922⟩,⟨(R (R Z1922 u102 102) u117 117),Z6498,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z2986,(R (R Z7163 u44 44) u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u86 Z285 86),(R Z4816 u90 90),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u86 Z1119 86),(R (R (R Z5731 u32 32) u96 96) u126 126),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2115,Z6720,Z2115,Z2115⟩,⟨(R u127 Z3258 127),(R Z7307 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z484,(R Z4992 u76 76),Z484,Z484⟩,⟨Z1371,Z6028,Z1371,Z1371⟩,⟨Z2345,Z6868,Z2345,Z2345⟩,⟨Z3501,(R Z7518 u88 88),Z3501,Z3501⟩⟩,⟨⟨Z710,Z5216,Z710,Z710⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6219,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),(R (R Z7011 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3758,Z7651,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4536 u32 32) u96 96),(R (R Z7836 u44 44) u108 108),Z139⟩,⟨Z964,(R Z5545 u90 90),Z964,Z964⟩,⟨Z1998,Z6544,Z1998,Z1998⟩,⟨(R u127 Z3056 127),(R Z7205 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4854 u32 32) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1188,Z5772,Z1188,Z1188⟩,⟨Z2145,Z6751,Z2145,Z2145⟩,⟨Z3320,(R (R Z7348 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z557 79),(R Z5043 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1408,Z6076,Z1408,Z1408⟩,⟨(R u38 Z2362 38),Z6906,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3575,(R Z7539 u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5258 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1786,Z6326,Z1786,Z1786⟩,⟨(R u113 Z2634 113),Z7042,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3830,(R (R Z7681 u44 44) u108 108),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3930 u32 32) u96 96),(R (R Z7726 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z758,(R Z5302 u126 126),Z758,Z758⟩,⟨Z1822,(R (R Z6390 u88 88) u116 116),Z1822,Z1822⟩,⟨(R u127 Z2852 127),(R (R Z7102 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z192 u76 76),(R Z4741 u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z986,(R (R Z5606 u32 32) u96 96),Z986,Z986⟩,⟨Z2035,(R (R Z6611 u44 44) u108 108),Z2035,Z2035⟩,⟨(R u63 Z3128 63),Z7237,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4893 u126 126),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1290,(R (R Z5934 u44 44) u108 108),Z1290,Z1290⟩,⟨(R Z2186 u108 108),Z6817,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3418,Z7440,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5116 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1491,Z6134,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6956 u88 88) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3671,(R (R Z7583 u44 44) u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4146 u32 32) u96 96),(R (R Z7759 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5454 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6446,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u113 Z2955 113),(R Z7134 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4774,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1044 u22 22),(R Z5704 u126 126),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u120 Z2076 120),(R (R Z6676 u44 44) u108 108),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u63 Z3239 63),Z7268,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4936 u76 76) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1306,Z5988,Z1306,Z1306⟩,⟨Z2319,Z6841,Z2319,Z2319⟩,⟨Z3462,(R Z7503 u88 88),Z3462,Z3462⟩⟩,⟨⟨Z694,(R Z5156 u126 126),Z694,Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6184,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2504,Z6993,Z2504,Z2504⟩,⟨Z3706,Z7634,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4426 u32 32) u96 96),(R Z7805 u116 116),(R u1 Z100 1)⟩,⟨Z939,(R Z5522 u90 90),Z939,Z939⟩,⟨(R u38 Z1929 38),Z6512,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R (R Z3012 u114 114) u126 126),Z7169,(R (R Z3012 u114 114) u126 126),(R (R Z3012 u114 114) u126 126)⟩⟩,⟨⟨Z300,(R Z4821 u90 90),Z300,Z300⟩,⟨(R (R u86 Z1123 86) u88 88),(R (R Z5739 u32 32) u96 96),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2125,(R Z6728 u116 116),Z2125,Z2125⟩,⟨(R u127 Z3262 127),(R Z7316 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R Z5006 u32 32) u76 76) u96 96),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1388,Z6036,Z1388,Z1388⟩,⟨(R u38 Z2350 38),(R (R (R Z6875 u44 44) u108 108) u116 116),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3525,(R Z7523 u88 88),Z3525,Z3525⟩⟩,⟨⟨Z714,(R (R (R Z5224 u32 32) u90 90) u96 96),Z714,Z714⟩,⟨(R u38 Z1723 38),Z6232,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2544 49),Z7018,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3763,Z7659,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4540 u32 32) u96 96),(R (R (R Z7847 u44 44) u108 108) u116 116),Z152⟩,⟨Z970,(R Z5559 u90 90),Z970,Z970⟩,⟨Z2003,(R (R Z6551 u44 44) u108 108),Z2003,Z2003⟩,⟨(R u127 Z3063 127),(R (R Z7212 u88 88) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z366,Z4860,Z366,Z366⟩,⟨(R (R (R Z1208 u22 22) u32 32) u56 56),(R Z5782 u126 126),(R (R (R Z1208 u22 22) u32 32) u56 56),(R (R (R Z1208 u22 22) u32 32) u56 56)⟩,⟨Z2155,(R Z6761 u116 116),Z2155,Z2155⟩,⟨Z3327,Z7355,Z3327,Z3327⟩⟩,⟨⟨Z579,(R (R Z5062 u32 32) u96 96),Z579,Z579⟩,⟨Z1429,(R (R Z6083 u44 44) u108 108),Z1429,Z1429⟩,⟨(R u38 Z2366 38),(R (R Z6912 u44 44) u108 108),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3595,(R Z7545 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5264 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1797,(R Z6338 u116 116),Z1797,Z1797⟩,⟨Z2656,(R (R Z7048 u44 44) u108 108),Z2656,Z2656⟩,⟨Z3858,(R (R Z7692 u44 44) u108 108),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4006 u32 32) u96 96),(R Z7738 u116 116),(R u65 Z29 65)⟩,⟨(R u15 Z763 15),Z5308,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1830,Z6408,Z1830,Z1830⟩,⟨Z2912,Z7108,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z201 1),Z4751,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z990,(R Z5642 u126 126),Z990,Z990⟩,⟨(R u38 Z2043 38),(R (R Z6634 u44 44) u108 108),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u127 Z3166 127),(R (R Z7243 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4900 u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1294,Z5958,Z1294,Z1294⟩,⟨(R Z2212 u44 44),Z6822,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3434,(R (R Z7469 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5138 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1495,Z6146,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6971,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3680,Z7596,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4202,(R Z7767 u116 116),(R u65 Z62 65)⟩,⟨(R Z885 u22 22),(R (R Z5462 u32 32) u96 96),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u38 Z1874 38),Z6456,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2965,(R (R Z7147 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u38 Z251 38),Z4780,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u86 Z1052 86),(R (R Z5712 u32 32) u96 96),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2087,(R (R Z6686 u44 44) u108 108),Z2087,Z2087⟩,⟨(R u127 Z3250 127),Z7277,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z463,(R (R Z4965 u76 76) u126 126),Z463,Z463⟩,⟨Z1312,Z5998,Z1312,Z1312⟩,⟨Z2329,(R Z6845 u116 116),Z2329,Z2329⟩,⟨Z3488,(R Z7508 u88 88),Z3488,Z3488⟩⟩,⟨⟨Z702,Z5179,Z702,Z702⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6196,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2511 49),Z6997,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3724,Z7642,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4514 u32 32) u96 96),(R Z7812 u116 116),(R u65 Z116 65)⟩,⟨Z949,(R (R (R Z5534 u32 32) u90 90) u96 96),Z949,Z949⟩,⟨(R u38 Z1937 38),Z6519,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R (R Z3017 u90 90) u114 114) u126 126),Z7177,(R (R (R Z3017 u90 90) u114 114) u126 126),(R (R (R Z3017 u90 90) u114 114) u126 126)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4838 u32 32) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1154,(R (R Z5745 u32 32) u96 96),Z1154,Z1154⟩,⟨Z2133,Z6738,Z2133,Z2133⟩,⟨(R u63 Z3267 63),Z7321,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z512,(R (R (R (R Z5011 u32 32) u76 76) u96 96) u126 126),Z512,Z512⟩,⟨Z1393,Z6054,Z1393,Z1393⟩,⟨Z2354,Z6891,Z2354,Z2354⟩,⟨Z3546,(R Z7527 u88 88),Z3546,Z3546⟩⟩,⟨⟨Z719,(R Z5230 u90 90),Z719,Z719⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z6296 u88 88),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u49 Z2551 49),(R (R Z7027 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3773,(R (R Z7668 u44 44) u108 108),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z165,(R (R (R Z4552 u32 32) u96 96) u126 126),Z165,Z165⟩,⟨Z974,(R Z5567 u90 90),Z974,Z974⟩,⟨Z2009,Z6568,Z2009,Z2009⟩,⟨(R Z3094 u44 44),Z7217,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z377,Z4866,Z377,Z377⟩,⟨Z1248,Z5833,Z1248,Z1248⟩,⟨Z2168,(R Z6776 u116 116),Z2168,Z2168⟩,⟨Z3357,(R (R Z7378 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z589 u44 44),(R Z5072 u126 126),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6098,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2378,(R (R Z6927 u44 44) u108 108),Z2378,Z2378⟩,⟨Z3632,(R Z7551 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z745 79),Z5271,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1801,(R Z6354 u88 88),Z1801,Z1801⟩,⟨Z2671,(R Z7082 u88 88),Z2671,Z2671⟩,⟨Z3866,(R (R Z7700 u44 44) u108 108),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3876,(R Z7709 u116 116),(R u1 Z9 1)⟩,⟨(R u79 Z750 79),Z5288,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1813,(R Z6372 u88 88),Z1813,Z1813⟩,⟨(R u63 Z2820 63),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z180,(R Z4586 u126 126),Z180,Z180⟩,⟨Z979,(R (R Z5580 u90 90) u126 126),Z979,Z979⟩,⟨Z2027,(R (R Z6583 u44 44) u108 108),Z2027,Z2027⟩,⟨(R Z3119 u116 116),Z7226,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z390,Z4883,Z390,Z390⟩,⟨Z1277,Z5858,Z1277,Z1277⟩,⟨Z2179,(R Z6796 u88 88),Z2179,Z2179⟩,⟨Z3392,Z7412,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z622 15),(R Z5103 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1464,(R Z6114 u88 88),Z1464,Z1464⟩,⟨(R Z2397 u126 126),(R Z6947 u88 88),(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨Z3642,(R (R Z7561 u88 88) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,Z4030,(R Z7745 u116 116),Z35⟩,⟨(R u79 Z793 79),(R (R (R Z5420 u32 32) u90 90) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1845,Z6418,Z1845,Z1845⟩,⟨(R u49 Z2932 49),Z7121,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4762,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1017 u88 88),(R (R Z5658 u32 32) u96 96),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u120 Z2062 120),(R (R Z6656 u44 44) u108 108),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3200,(R (R Z7252 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z437 65),(R Z4911 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1299,Z5972,Z1299,Z1299⟩,⟨(R Z2238 u108 108),Z6829,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3451,(R Z7490 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z682,(R (R Z5146 u32 32) u96 96),Z682,Z682⟩,⟨Z1506,Z6155,Z1506,Z1506⟩,⟨Z2478,Z6978,Z2478,Z2478⟩,⟨Z3688,(R (R Z7618 u44 44) u108 108),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4238,(R (R Z7787 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R u86 Z902 86),(R Z5493 u126 126),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R (R Z1918 u102 102) u117 117),Z6490,(R (R Z1918 u102 102) u117 117),(R (R Z1918 u102 102) u117 117)⟩,⟨Z2980,(R (R Z7158 u44 44) u108 108),Z2980,Z2980⟩⟩,⟨⟨(R u86 Z276 86),(R Z4813 u90 90),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u118 (R u86 Z1109 86) 118),(R (R Z5727 u32 32) u96 96),(R u118 (R u86 Z1109 86) 118),(R u118 (R u86 Z1109 86) 118)⟩,⟨Z2110,Z6714,Z2110,Z2110⟩,⟨(R u127 Z3255 127),(R Z7287 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z478,(R (R (R Z4980 u32 32) u76 76) u96 96),Z478,Z478⟩,⟨Z1366,(R (R Z6011 u44 44) u108 108),Z1366,Z1366⟩,⟨Z2342,(R (R Z6864 u44 44) u108 108),Z2342,Z2342⟩,⟨Z3496,(R Z7514 u88 88),Z3496,Z3496⟩⟩,⟨⟨Z707,(R Z5192 u126 126),Z707,Z707⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6214 u44 44) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z7005,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3739,(R (R Z7647 u44 44) u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4530 u32 32) u96 96),Z7829,(R u65 Z128 65)⟩,⟨Z960,(R (R (R Z5540 u32 32) u90 90) u96 96),Z960,Z960⟩,⟨(R (R u38 Z1950 38) u54 54),Z6538,(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R u127 Z3049 127),(R (R Z7197 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4851 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1179 u88 88),Z5761,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2142,Z6747,Z2142,Z2142⟩,⟨Z3317,(R Z7340 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z551 79),(R Z5032 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1402,Z6066,Z1402,Z1402⟩,⟨(R u38 Z2359 38),Z6900,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3557,(R Z7535 u88 88),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5247 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,Z6314,Z1765,Z1765⟩,⟨(R u49 Z2610 49),(R Z7039 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3799,Z7677,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,Z7717,(R u65 Z21 65)⟩,⟨(R u79 Z754 79),Z5296,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1818,(R (R (R Z6382 u44 44) u88 88) u108 108),Z1818,Z1818⟩,⟨(R u127 (R u120 Z2841 120) 127),Z7097,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4734 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z983,(R (R Z5601 u32 32) u96 96),Z983,Z983⟩,⟨(R u38 Z2031 38),Z6598,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R (R Z3123 u108 108) u116 116),Z7231,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R Z400 u88 88),Z4889,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1286 u90 90),(R Z5868 u126 126),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2183 u108 108),(R (R Z6803 u88 88) u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3413,Z7433,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z645 79),(R Z5110 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1479,Z6126,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6952 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3651,Z7568,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4080 u32 32) u76 76) u96 96),(R (R Z7754 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5430 u90 90) u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z6431 u44 44) u108 108),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u113 Z2947 113),Z7131,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4771,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1022 u88 88) u116 116),Z5668,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R u120 Z2066 120),Z6672,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u63 Z3232 63),Z7264,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4926 u32 32) u76 76) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1303,Z5978,Z1303,Z1303⟩,⟨Z2300,Z6835,Z2300,Z2300⟩,⟨Z3456,(R (R (R Z7496 u44 44) u88 88) u108 108),Z3456,Z3456⟩⟩,⟨⟨Z691,Z5152,Z691,Z691⟩,⟨(R u86 Z1534 86),Z6174,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2501 u108 108),(R (R Z6987 u44 44) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3699,(R Z7627 u116 116),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z4378 u32 32) u90 90) u96 96),(R (R Z7798 u44 44) u108 108),Z87⟩,⟨Z934,(R Z5514 u90 90),Z934,Z934⟩,⟨(R u38 Z1925 38),Z6503,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2989,(R (R (R Z7164 u44 44) u108 108) u116 116),Z2989,Z2989⟩⟩,⟨⟨(R u86 Z287 86),(R Z4818 u90 90),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u118 (R u86 Z1120 86) 118),(R (R Z5734 u32 32) u96 96),(R u118 (R u86 Z1120 86) 118),(R u118 (R u86 Z1120 86) 118)⟩,⟨Z2116,Z6722,Z2116,Z2116⟩,⟨(R u127 Z3259 127),(R Z7308 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z492,(R (R (R Z5002 u32 32) u76 76) u96 96),Z492,Z492⟩,⟨Z1375,Z6030,Z1375,Z1375⟩,⟨Z2347,(R (R Z6869 u44 44) u108 108),Z2347,Z2347⟩,⟨Z3517,(R (R Z7519 u88 88) u116 116),Z3517,Z3517⟩⟩,⟨⟨Z711,(R Z5221 u126 126),Z711,Z711⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6220,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2538 113),Z7012,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3759,Z7653,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4537 u32 32) u96 96),Z7839,Z141⟩,⟨Z966,(R Z5546 u90 90),Z966,Z966⟩,⟨Z1999,Z6546,Z1999,Z1999⟩,⟨(R u127 Z3057 127),(R Z7207 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z349,(R (R Z4855 u32 32) u96 96),Z349,Z349⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5773 u126 126),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2146,Z6752,Z2146,Z2146⟩,⟨Z3321,Z7349,Z3321,Z3321⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5046 u76 76) u126 126),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1409,Z6078,Z1409,Z1409⟩,⟨(R u38 Z2363 38),Z6907,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3578,(R (R (R Z7541 u44 44) u88 88) u108 108),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5260 u32 32) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1788,(R (R Z6330 u44 44) u108 108),Z1788,Z1788⟩,⟨(R u113 Z2635 113),Z7043,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3847,(R Z7682 u116 116),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3978,(R Z7727 u116 116),(R u65 Z25 65)⟩,⟨(R u15 Z759 15),Z5303,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1824,(R Z6398 u88 88),Z1824,Z1824⟩,⟨(R u120 (R u118 Z2888 118) 120),(R Z7104 u116 116),(R u120 (R u118 Z2888 118) 120),(R u120 (R u118 Z2888 118) 120)⟩⟩,⟨⟨(R Z193 u76 76),(R Z4744 u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z987,(R (R (R Z5607 u32 32) u96 96) u126 126),Z987,Z987⟩,⟨Z2037,(R (R Z6612 u44 44) u108 108),Z2037,Z2037⟩,⟨(R u63 Z3140 63),Z7238,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z404 u88 88),Z4894,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1291,(R (R Z5935 u44 44) u108 108),Z1291,Z1291⟩,⟨Z2187,Z6818,Z2187,Z2187⟩,⟨Z3420,Z7443,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z656 79),Z5117,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1492,Z6135,Z1492,Z1492⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6958 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3672,Z7587,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4147 u32 32) u96 96),(R (R (R Z7760 u44 44) u108 108) u116 116),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5456 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1870 u108 108) u116 116),Z6448,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u113 Z2956 113),Z7136,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4776,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1046 u22 22),(R (R Z5709 u32 32) u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2078 u102 102),(R (R (R Z6678 u44 44) u108 108) u116 116),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u63 Z3247 63),(R Z7269 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z455,(R (R Z4952 u76 76) u90 90),Z455,Z455⟩,⟨Z1307,Z5990,Z1307,Z1307⟩,⟨Z2326,Z6842,Z2326,Z2326⟩,⟨Z3463,(R Z7504 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z695,Z5173,Z695,Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6190,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2505 u108 108),Z6994,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3710,Z7636,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4430,(R (R Z7808 u44 44) u108 108),(R u1 Z101 1)⟩,⟨Z940,(R Z5525 u90 90),Z940,Z940⟩,⟨(R u38 Z1931 38),(R (R Z6514 u44 44) u108 108),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R (R Z3013 u90 90) u114 114) u126 126),(R Z7171 u116 116),(R (R (R Z3013 u90 90) u114 114) u126 126),(R (R (R Z3013 u90 90) u114 114) u126 126)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4822 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1129,(R (R Z5741 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2128,Z6731,Z2128,Z2128⟩,⟨(R u127 Z3263 127),(R (R Z7317 u88 88) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R Z5007 u32 32) u76 76) u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1389,Z6042,Z1389,Z1389⟩,⟨Z2351,(R (R Z6877 u44 44) u108 108),Z2351,Z2351⟩,⟨Z3536,(R Z7524 u88 88),Z3536,Z3536⟩⟩,⟨⟨Z715,(R Z5225 u90 90),Z715,Z715⟩,⟨(R u38 Z1729 38),(R (R Z6274 u44 44) u108 108),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2545 49),(R Z7019 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3764,Z7660,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4546 u32 32) u96 96),Z159,Z159⟩,⟨Z971,(R Z5560 u90 90),Z971,Z971⟩,⟨Z2004,(R (R Z6552 u44 44) u108 108),Z2004,Z2004⟩,⟨Z3068,(R Z7214 u88 88),Z3068,Z3068⟩⟩,⟨⟨Z369,Z4861,Z369,Z369⟩,⟨Z1235,Z5784,Z1235,Z1235⟩,⟨Z2156,Z6763,Z2156,Z2156⟩,⟨Z3351,(R (R Z7357 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z586,Z5063,Z586,Z586⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z6084 u44 44) u108 108),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2367,Z6913,Z2367,Z2367⟩,⟨Z3596,(R (R (R Z7547 u44 44) u88 88) u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5266 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1798,Z6346,Z1798,Z1798⟩,⟨(R Z2668 u56 56),(R Z7050 u116 116),(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3860,Z7693,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4008 u32 32) u96 96),Z7741,(R u65 Z30 65)⟩,⟨(R u15 Z765 15),(R Z5309 u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1831,Z6410,Z1831,Z1831⟩,⟨(R u49 Z2917 49),Z7111,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4754 u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z998,(R Z5649 u126 126),Z998,Z998⟩,⟨(R u38 Z2045 38),(R (R Z6635 u44 44) u108 108),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R Z3175 u117 117) u126 126),Z7244,(R (R Z3175 u117 117) u126 126),(R (R Z3175 u117 117) u126 126)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4903 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1295,Z5959,Z1295,Z1295⟩,⟨(R Z2214 u44 44),(R (R Z6824 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3436,(R (R Z7479 u44 44) u108 108),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5140 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1496,Z6147,Z1496,Z1496⟩,⟨Z2454,Z6972,Z2454,Z2454⟩,⟨Z3682,Z7604,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4210 u32 32) u96 96),(R (R Z7771 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R Z886 u22 22),(R (R (R Z5463 u32 32) u96 96) u126 126),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u38 Z1875 38),Z6458,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2969,(R Z7149 u116 116),Z2969,Z2969⟩⟩,⟨⟨(R u38 Z256 38),Z4782,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u86 Z1057 86),(R (R Z5713 u32 32) u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2099,(R (R Z6687 u44 44) u108 108),Z2099,Z2099⟩,⟨(R u127 Z3251 127),(R (R Z7278 u44 44) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z471,(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),Z471,Z471⟩,⟨Z1343,Z6000,Z1343,Z1343⟩,⟨Z2330,Z6847,Z2330,Z2330⟩,⟨Z3489,(R (R Z7509 u88 88) u116 116),Z3489,Z3489⟩⟩,⟨⟨Z703,Z5183,Z703,Z703⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6202,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2514 49),(R Z6998 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3733,Z7643,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4516 u32 32) u96 96),(R (R Z7818 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z950,(R (R (R Z5535 u32 32) u90 90) u96 96),Z950,Z950⟩,⟨(R u38 Z1939 38),(R Z6522 u116 116),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u63 Z3024 63),(R (R Z7183 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4843,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1155,(R (R (R Z5746 u32 32) u96 96) u126 126),Z1155,Z1155⟩,⟨Z2134,Z6740,Z2134,Z2134⟩,⟨(R u63 Z3270 63),Z7332,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z5013 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1394,Z6058,Z1394,Z1394⟩,⟨Z2355,Z6894,Z2355,Z2355⟩,⟨Z3547,(R (R Z7528 u88 88) u116 116),Z3547,Z3547⟩⟩,⟨⟨Z720,(R Z5231 u90 90),Z720,Z720⟩,⟨(R Z1760 u102 102),Z6306,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2594,(R (R (R Z7028 u44 44) u108 108) u116 116),Z2594,Z2594⟩,⟨Z3774,Z7669,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z173,Z4560,Z173,Z173⟩,⟨Z975,(R Z5568 u90 90),Z975,Z975⟩,⟨Z2010,Z6570,Z2010,Z2010⟩,⟨(R Z3096 u44 44),Z7218,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z378,(R Z4867 u126 126),Z378,Z378⟩,⟨Z1259,(R Z5834 u126 126),Z1259,Z1259⟩,⟨Z2169,(R (R Z6788 u44 44) u108 108),Z2169,Z2169⟩,⟨Z3359,(R (R Z7388 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z590 u44 44),(R Z5088 u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1445 u76 76) u96 96),Z6100,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2381,(R Z6929 u116 116),Z2381,Z2381⟩,⟨Z3633,(R Z7556 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z746 79),Z5273,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1808,(R Z6358 u88 88),Z1808,Z1808⟩,⟨(R Z2672 u56 56),(R Z7083 u88 88),(R Z2672 u56 56),(R Z2672 u56 56)⟩,⟨Z3868,Z7701,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3878,(R (R Z7713 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u79 Z751 79),Z5290,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1814,(R Z6379 u88 88),Z1814,Z1814⟩,⟨(R u63 Z2826 63),(R Z7091 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z183,Z4636,Z183,Z183⟩,⟨Z980,(R (R Z5583 u90 90) u126 126),Z980,Z980⟩,⟨Z2028,(R (R Z6584 u44 44) u108 108),Z2028,Z2028⟩,⟨(R Z3120 u108 108),Z7227,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z392,Z4885,Z392,Z392⟩,⟨(R Z1282 u90 90),(R Z5859 u126 126),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2180,(R Z6799 u88 88),Z2180,Z2180⟩,⟨Z3393,Z7423,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z631 15),(R (R (R Z5104 u32 32) u90 90) u96 96),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1469,Z6118,Z1469,Z1469⟩,⟨(R (R Z2398 u102 102) u126 126),(R Z6948 u88 88),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨Z3645,(R Z7563 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4046 u126 126),(R (R Z7749 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z5424 u90 90),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1848,Z6426,Z1848,Z1848⟩,⟨(R u113 Z2940 113),(R (R Z7123 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4766,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z5659 u32 32) u96 96),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2063,Z6660,Z2063,Z2063⟩,⟨(R Z3201 u54 54),Z7253,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4917 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1300,(R Z5974 u88 88),Z1300,Z1300⟩,⟨(R Z2240 u108 108),Z6830,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3452,(R Z7491 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z688,(R (R (R Z5147 u32 32) u96 96) u126 126),Z688,Z688⟩,⟨Z1507,(R Z6158 u116 116),Z1507,Z1507⟩,⟨(R Z2479 u44 44),(R Z6979 u116 116),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3690,(R (R Z7623 u44 44) u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4246,(R (R (R Z7788 u44 44) u108 108) u116 116),(R u65 Z69 65)⟩,⟨(R (R Z914 u90 90) u114 114),(R Z5505 u126 126),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R Z1919 u102 102),Z6494,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2981,Z7159,Z2981,Z2981⟩⟩,⟨⟨(R u86 Z281 86),(R Z4814 u90 90),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R (R Z5728 u32 32) u96 96),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2112,Z6715,Z2112,Z2112⟩,⟨(R u127 Z3256 127),(R Z7291 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z480,(R (R Z4990 u76 76) u126 126),Z480,Z480⟩,⟨Z1369,(R (R Z6012 u44 44) u108 108),Z1369,Z1369⟩,⟨Z2343,Z6865,Z2343,Z2343⟩,⟨Z3498,(R Z7515 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z708,(R Z5208 u90 90),Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6215 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2531 113),(R Z7006 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3741,Z7648,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4532 u32 32) u96 96),(R (R Z7833 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z961,(R (R (R (R Z5541 u32 32) u90 90) u96 96) u126 126),Z961,Z961⟩,⟨Z1977,Z6540,Z1977,Z1977⟩,⟨(R u127 Z3050 127),(R Z7203 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4852 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1180 u88 88),Z5764,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2143,Z6748,Z2143,Z2143⟩,⟨Z3318,Z7342,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5035 u76 76) u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1403,Z6067,Z1403,Z1403⟩,⟨Z2360,(R Z6903 u88 88),Z2360,Z2360⟩,⟨Z3566,(R (R Z7536 u88 88) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z727 15),Z5248,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1770,Z6318,Z1770,Z1770⟩,⟨(R u113 Z2632 113),Z7040,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3800,(R (R Z7678 u44 44) u108 108),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R (R Z7723 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u79 Z755 79),(R Z5297 u126 126),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1819,(R (R (R Z6383 u44 44) u88 88) u108 108),Z1819,Z1819⟩,⟨(R u127 Z2849 127),Z7098,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z190,(R (R Z4737 u76 76) u90 90),Z190,Z190⟩,⟨Z984,(R (R Z5602 u32 32) u96 96),Z984,Z984⟩,⟨(R u38 Z2032 38),Z6608,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z3124,(R (R Z7233 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨Z401,Z4890,Z401,Z401⟩,⟨Z1287,(R Z5871 u126 126),Z1287,Z1287⟩,⟨(R Z2184 u108 108),(R Z6805 u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3415,Z7437,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z646 79),(R Z5111 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1480,Z6130,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3654,(R (R Z7573 u44 44) u108 108),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4082 u76 76),Z7755,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5431,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1867 u116 116),(R (R Z6432 u44 44) u108 108),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u113 Z2952 113),(R (R Z7132 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4772,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1023,Z5670,Z1023,Z1023⟩,⟨(R u120 Z2073 120),(R (R Z6674 u44 44) u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u63 Z3234 63),Z7265,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4927 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1304,Z5980,Z1304,Z1304⟩,⟨Z2316,(R Z6836 u116 116),Z2316,Z2316⟩,⟨Z3458,(R Z7501 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z692,Z5153,Z692,Z692⟩,⟨(R (R (R Z1549 u90 90) u96 96) u126 126),(R Z6178 u88 88),(R (R (R Z1549 u90 90) u96 96) u126 126),(R (R (R Z1549 u90 90) u96 96) u126 126)⟩,⟨(R Z2502 u108 108),Z6988,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3703,(R Z7631 u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4380 u32 32) u90 90) u96 96),Z7799,(R u1 Z91 1)⟩,⟨Z935,(R Z5517 u90 90),Z935,Z935⟩,⟨(R u38 Z1926 38),Z6504,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2990,(R (R Z7166 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u86 Z290 86),(R Z4819 u90 90),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u118 (R u86 Z1121 86) 118),(R (R Z5736 u32 32) u96 96),(R u118 (R u86 Z1121 86) 118),(R u118 (R u86 Z1121 86) 118)⟩,⟨Z2119,(R (R Z6726 u44 44) u108 108),Z2119,Z2119⟩,⟨(R u127 Z3260 127),(R Z7309 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z503,(R (R (R Z5004 u32 32) u76 76) u96 96),Z503,Z503⟩,⟨Z1376,Z6034,Z1376,Z1376⟩,⟨Z2348,Z6873,Z2348,Z2348⟩,⟨Z3519,(R Z7521 u88 88),Z3519,Z3519⟩⟩,⟨⟨Z712,(R Z5222 u90 90),Z712,Z712⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6222 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R u113 Z2540 113) u114 114) u117 117),(R Z7013 u116 116),(R (R (R u113 Z2540 113) u114 114) u117 117),(R (R (R u113 Z2540 113) u114 114) u117 117)⟩,⟨Z3760,(R (R Z7655 u44 44) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4538 u32 32) u96 96),(R (R (R Z7843 u44 44) u108 108) u116 116),Z146⟩,⟨Z967,(R Z5547 u90 90),Z967,Z967⟩,⟨Z2001,Z6548,Z2001,Z2001⟩,⟨(R u127 Z3061 127),(R (R (R Z7210 u44 44) u88 88) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z353,(R (R Z4857 u32 32) u96 96),Z353,Z353⟩,⟨(R (R (R Z1204 u22 22) u32 32) u56 56),(R Z5778 u126 126),(R (R (R Z1204 u22 22) u32 32) u56 56),(R (R (R Z1204 u22 22) u32 32) u56 56)⟩,⟨Z2153,(R (R Z6759 u44 44) u108 108),Z2153,Z2153⟩,⟨Z3324,(R Z7350 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z567,(R (R Z5053 u76 76) u126 126),Z567,Z567⟩,⟨Z1410,Z6080,Z1410,Z1410⟩,⟨Z2364,Z6909,Z2364,Z2364⟩,⟨Z3579,(R Z7542 u88 88),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5261 u32 32) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1789,(R (R Z6331 u44 44) u108 108),Z1789,Z1789⟩,⟨(R u113 Z2636 113),Z7044,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3848,Z7688,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3982,Z7734,(R u65 Z26 65)⟩,⟨(R u15 Z760 15),Z5305,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1825,(R Z6400 u88 88),Z1825,Z1825⟩,⟨(R u120 (R u118 Z2899 118) 120),Z7106,(R u120 (R u118 Z2899 118) 120),(R u120 (R u118 Z2899 118) 120)⟩⟩,⟨⟨Z194,(R Z4749 u76 76),Z194,Z194⟩,⟨Z988,Z5613,Z988,Z988⟩,⟨Z2039,Z6626,Z2039,Z2039⟩,⟨(R u127 Z3162 127),Z7240,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4897 u126 126),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1292,(R Z5943 u116 116),Z1292,Z1292⟩,⟨(R Z2188 u108 108),Z6819,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3432,(R (R Z7448 u44 44) u108 108),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5127 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1493,Z6138,Z1493,Z1493⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6966 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3675,(R (R Z7592 u44 44) u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4148 u32 32) u96 96),(R (R Z7762 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5457 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,Z6450,Z1871,Z1871⟩,⟨(R u113 Z2958 113),(R (R Z7140 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z244,Z4777,Z244,Z244⟩,⟨(R Z1048 u22 22),(R (R Z5710 u32 32) u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2083,(R (R (R Z6679 u44 44) u108 108) u116 116),Z2083,Z2083⟩,⟨(R u127 Z3248 127),(R (R Z7273 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z459,(R (R (R Z4955 u32 32) u76 76) u96 96),Z459,Z459⟩,⟨Z1308,Z5992,Z1308,Z1308⟩,⟨Z2327,(R (R Z6843 u44 44) u108 108),Z2327,Z2327⟩,⟨Z3465,(R Z7505 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z696,Z5174,Z696,Z696⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6194,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2509 49),Z6995,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3716,(R (R Z7638 u44 44) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4470 u32 32) u96 96),(R (R (R Z7809 u44 44) u108 108) u116 116),(R u1 Z104 1)⟩,⟨Z941,(R Z5528 u90 90),Z941,Z941⟩,⟨(R u38 Z1933 38),(R (R Z6515 u44 44) u108 108),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R Z3015 u90 90) u114 114),(R Z7174 u88 88),(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4825 u90 90) u126 126),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1130,(R (R (R Z5742 u32 32) u96 96) u126 126),Z1130,Z1130⟩,⟨Z2130,Z6733,Z2130,Z2130⟩,⟨Z3264,(R Z7319 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R Z5008 u32 32) u76 76) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1390,(R Z6046 u88 88),Z1390,Z1390⟩,⟨Z2352,Z6884,Z2352,Z2352⟩,⟨Z3540,(R Z7525 u88 88),Z3540,Z3540⟩⟩,⟨⟨Z716,(R Z5227 u90 90),Z716,Z716⟩,⟨Z1736,(R (R Z6276 u44 44) u108 108),Z1736,Z1736⟩,⟨(R u49 Z2549 49),Z7021,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3765,(R (R Z7662 u44 44) u108 108),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4548 u32 32) u96 96),Z161,Z161⟩,⟨Z972,(R Z5561 u90 90),Z972,Z972⟩,⟨Z2006,(R Z6558 u116 116),Z2006,Z2006⟩,⟨Z3071,Z7215,Z3071,Z3071⟩⟩,⟨⟨Z372,Z4862,Z372,Z372⟩,⟨Z1236,(R Z5785 u126 126),Z1236,Z1236⟩,⟨(R Z2159 u44 44),Z6767,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3352,(R Z7359 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z587 u44 44),Z5068,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6086,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u38 Z2368 38),(R Z6914 u116 116),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3613,(R Z7548 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5267 u32 32) u96 96) u126 126),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1799,Z6348,Z1799,Z1799⟩,⟨(R Z2669 u56 56),Z7052,(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3861,(R Z7694 u116 116),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4010,Z7742,(R u65 Z31 65)⟩,⟨(R u15 Z767 15),(R Z5312 u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1834,Z6411,Z1834,Z1834⟩,⟨(R u49 Z2920 49),Z7112,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4757 u32 32) u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z999,(R (R Z5653 u32 32) u96 96),Z999,Z999⟩,⟨Z2048,(R (R Z6636 u44 44) u108 108),Z2048,Z2048⟩,⟨Z3196,Z7247,Z3196,Z3196⟩⟩,⟨⟨(R u1 Z415 1),(R Z4904 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1296,Z5960,Z1296,Z1296⟩,⟨Z2230,Z6825,Z2230,Z2230⟩,⟨Z3437,(R (R (R Z7480 u44 44) u108 108) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z671,(R (R Z5141 u32 32) u96 96),Z671,Z671⟩,⟨Z1497,(R (R Z6150 u44 44) u108 108),Z1497,Z1497⟩,⟨(R Z2475 u44 44),Z6974,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3683,(R Z7609 u116 116),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4214,(R (R Z7777 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R Z887 u22 22),Z5484,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u38 Z1879 38),(R (R Z6474 u44 44) u108 108),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2971,(R (R Z7153 u44 44) u108 108),Z2971,Z2971⟩⟩,⟨⟨(R u38 Z260 38),(R Z4783 u126 126),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1063,(R (R Z5715 u32 32) u96 96),Z1063,Z1063⟩,⟨Z2104,(R (R Z6688 u44 44) u108 108),Z2104,Z2104⟩,⟨(R u127 Z3252 127),(R (R Z7283 u44 44) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z472,(R (R Z4969 u76 76) u90 90),Z472,Z472⟩,⟨Z1357,Z6008,Z1357,Z1357⟩,⟨Z2331,Z6849,Z2331,Z2331⟩,⟨Z3491,(R Z7511 u88 88),Z3491,Z3491⟩⟩,⟨⟨Z704,(R Z5186 u126 126),Z704,Z704⟩,⟨Z1659,Z6203,Z1659,Z1659⟩,⟨(R u49 Z2515 49),Z7000,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3735,Z7644,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4522 u32 32) u96 96),(R (R Z7823 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z951,(R (R (R Z5536 u32 32) u90 90) u96 96),Z951,Z951⟩,⟨(R u38 Z1942 38),Z6530,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z3025 63),(R Z7185 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4844,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1167,(R (R Z5748 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2135,Z6742,Z2135,Z2135⟩,⟨(R u127 (R u120 Z3295 120) 127),Z7333,(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z5017 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1396,Z6060,Z1396,Z1396⟩,⟨(R u38 Z2356 38),Z6895,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3551,(R Z7530 u88 88),Z3551,Z3551⟩⟩,⟨⟨Z721,(R (R Z5234 u90 90) u126 126),Z721,Z721⟩,⟨(R (R Z1761 u102 102) u114 114),Z6308,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u49 Z2597 49),(R (R Z7030 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3793,(R Z7670 u116 116),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z174,Z4562,Z174,Z174⟩,⟨Z976,(R (R Z5571 u90 90) u126 126),Z976,Z976⟩,⟨Z2015,Z6571,Z2015,Z2015⟩,⟨Z3101,Z7220,Z3101,Z3101⟩⟩,⟨⟨Z380,Z4876,Z380,Z380⟩,⟨Z1260,Z5839,Z1260,Z1260⟩,⟨Z2170,(R Z6793 u88 88),Z2170,Z2170⟩,⟨Z3372,(R (R (R Z7389 u44 44) u108 108) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z591 u44 44),Z5090,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6102,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2387,(R (R Z6941 u44 44) u108 108),Z2387,Z2387⟩,⟨Z3637,(R (R (R Z7557 u44 44) u88 88) u108 108),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z747 79),Z5275,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1810,(R Z6362 u88 88),Z1810,Z1810⟩,⟨(R Z2673 u56 56),(R Z7084 u88 88),(R Z2673 u56 56),(R Z2673 u56 56)⟩,⟨Z3873,(R Z7702 u116 116),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3879,Z7714,(R u65 Z19 65)⟩,⟨(R u79 Z752 79),(R Z5291 u126 126),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1815,(R Z6380 u88 88),Z1815,Z1815⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z7094 u88 88),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨Z186,Z4678,Z186,Z186⟩,⟨Z981,(R (R Z5587 u32 32) u96 96),Z981,Z981⟩,⟨Z2029,Z6587,Z2029,Z2029⟩,⟨(R (R Z3121 u108 108) u116 116),Z7228,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z394,Z4887,Z394,Z394⟩,⟨(R Z1283 u90 90),Z5864,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2181,(R (R (R Z6801 u44 44) u88 88) u108 108),Z2181,Z2181⟩,⟨Z3395,Z7427,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z634 15),(R Z5105 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1470,Z6120,Z1470,Z1470⟩,⟨(R (R Z2399 u102 102) u126 126),(R Z6949 u88 88),(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨Z3647,(R (R Z7565 u88 88) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4054 u76 76),Z7750,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5425 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1851,Z6428,Z1851,Z1851⟩,⟨(R u113 Z2943 113),Z7127,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4767 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R (R Z5661 u32 32) u96 96),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u120 Z2064 120),(R Z6662 u116 116),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R Z3202 u54 54),Z7256,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4923 u76 76) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1301,(R Z5975 u88 88),Z1301,Z1301⟩,⟨Z2241,Z6832,Z2241,Z2241⟩,⟨Z3454,(R Z7492 u88 88),Z3454,Z3454⟩⟩,⟨⟨Z689,Z5150,Z689,Z689⟩,⟨Z1510,Z6166,Z1510,Z1510⟩,⟨Z2494,Z6982,Z2494,Z2494⟩,⟨Z3691,(R (R (R Z7624 u44 44) u108 108) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4326 u32 32) u96 96),(R Z7791 u116 116),(R u65 Z70 65)⟩,⟨Z917,(R (R (R Z5510 u32 32) u90 90) u96 96),Z917,Z917⟩,⟨(R (R Z1920 u102 102) u117 117),Z6495,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z2984,Z7162,Z2984,Z2984⟩⟩,⟨⟨Z284,(R (R (R Z4815 u32 32) u90 90) u96 96),Z284,Z284⟩,⟨(R u118 (R u86 Z1112 86) 118),(R (R Z5730 u32 32) u96 96),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2113,Z6719,Z2113,Z2113⟩,⟨(R u127 Z3257 127),(R Z7293 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z483,(R (R (R Z4991 u32 32) u76 76) u96 96),Z483,Z483⟩,⟨Z1370,(R Z6018 u116 116),Z1370,Z1370⟩,⟨Z2344,(R Z6866 u116 116),Z2344,Z2344⟩,⟨Z3500,(R (R (R Z7517 u44 44) u88 88) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z709,(R (R Z5211 u32 32) u96 96),Z709,Z709⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6216 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2533 113),Z7009,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3756,(R Z7649 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4534 u32 32) u96 96),(R (R (R Z7834 u44 44) u108 108) u116 116),(R u65 Z130 65)⟩,⟨Z963,(R Z5544 u90 90),Z963,Z963⟩,⟨Z1978,Z6542,Z1978,Z1978⟩,⟨(R u127 Z3051 127),(R Z7204 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4853 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1181,Z5770,Z1181,Z1181⟩,⟨Z2144,(R Z6750 u88 88),Z2144,Z2144⟩,⟨Z3319,Z7346,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z556 79),(R Z5038 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1404,Z6070,Z1404,Z1404⟩,⟨Z2361,Z6905,Z2361,Z2361⟩,⟨Z3572,(R Z7538 u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z730 15),Z5254,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1772,Z6322,Z1772,Z1772⟩,⟨(R u113 Z2633 113),Z7041,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3823,(R (R (R Z7679 u44 44) u108 108) u116 116),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R (R (R Z7724 u44 44) u108 108) u116 116),(R u65 Z23 65)⟩,⟨(R u79 Z757 79),Z5299,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1821,(R (R (R Z6384 u44 44) u88 88) u108 108),Z1821,Z1821⟩,⟨(R u127 Z2850 127),Z7100,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z191 u76 76),(R (R (R Z4740 u32 32) u76 76) u96 96),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z985,(R (R Z5604 u32 32) u96 96),Z985,Z985⟩,⟨(R u38 Z2034 38),(R (R Z6610 u44 44) u108 108),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u63 Z3127 63),(R Z7235 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z402 u88 88),Z4892,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1289,Z5879,Z1289,Z1289⟩,⟨(R Z2185 u108 108),(R (R Z6813 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3417,(R (R Z7439 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5114 u90 90) u126 126),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1483,Z6132,Z1483,Z1483⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6955 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3665,Z7577,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4145 u32 32) u96 96),Z7758,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5443 u32 32) u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6438 u116 116),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u113 Z2953 113),Z7133,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4773 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1038,(R Z5671 u126 126),Z1038,Z1038⟩,⟨(R u120 Z2075 120),(R (R Z6675 u44 44) u108 108),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u63 Z3237 63),(R (R Z7267 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4933 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1305,Z5986,Z1305,Z1305⟩,⟨Z2318,Z6839,Z2318,Z2318⟩,⟨Z3460,(R Z7502 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z693,Z5155,Z693,Z693⟩,⟨Z1553,(R Z6180 u88 88),Z1553,Z1553⟩,⟨(R Z2503 u108 108),(R Z6989 u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3704,Z7633,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4395 u90 90),(R Z7800 u116 116),(R u1 Z92 1)⟩,⟨Z938,(R (R (R Z5521 u32 32) u90 90) u96 96),Z938,Z938⟩,⟨(R u38 Z1928 38),Z6511,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2994,(R Z7167 u116 116),Z2994,Z2994⟩⟩,⟨⟨(R Z295 u102 102),(R Z4820 u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u118 (R u86 Z1122 86) 118),(R (R (R Z5737 u32 32) u96 96) u126 126),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2121,Z6727,Z2121,Z2121⟩,⟨(R u127 Z3261 127),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z5005 u32 32) u76 76) u96 96),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1377,Z6035,Z1377,Z1377⟩,⟨Z2349,(R (R Z6874 u44 44) u108 108),Z2349,Z2349⟩,⟨Z3521,(R Z7522 u88 88),Z3521,Z3521⟩⟩,⟨⟨Z713,(R Z5223 u90 90),Z713,Z713⟩,⟨Z1712,Z6230,Z1712,Z1712⟩,⟨(R u49 Z2543 49),(R (R Z7017 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3761,(R Z7657 u116 116),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z150,(R (R Z4539 u32 32) u96 96),(R (R Z7845 u44 44) u108 108),Z150⟩,⟨Z969,(R (R Z5550 u90 90) u126 126),Z969,Z969⟩,⟨Z2002,(R (R Z6550 u44 44) u108 108),Z2002,Z2002⟩,⟨(R u127 Z3062 127),(R Z7211 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z365,(R (R (R Z4858 u32 32) u96 96) u126 126),Z365,Z365⟩,⟨(R (R Z1205 u22 22) u56 56),Z5779,(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2154,Z6760,Z2154,Z2154⟩,⟨Z3325,Z7352,Z3325,Z3325⟩⟩,⟨⟨Z576,(R Z5059 u90 90),Z576,Z576⟩,⟨Z1414,(R (R Z6082 u44 44) u108 108),Z1414,Z1414⟩,⟨(R u38 Z2365 38),Z6910,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3589,(R (R Z7543 u88 88) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5262 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1796,(R (R Z6332 u44 44) u108 108),Z1796,Z1796⟩,⟨(R Z2645 u116 116),Z7046,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3854,Z7690,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4005 u32 32) u96 96),(R (R Z7736 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u15 Z762 15),(R Z5306 u126 126),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1828,Z6402,Z1828,Z1828⟩,⟨(R u120 (R (R Z2910 u88 88) u116 116) 120),Z7107,(R u120 (R (R Z2910 u88 88) u116 116) 120),(R u120 (R (R Z2910 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4750 u76 76) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z989,(R Z5616 u126 126),Z989,Z989⟩,⟨(R u38 Z2041 38),Z6628,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u127 Z3163 127),Z7241,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z406,Z4899,Z406,Z406⟩,⟨Z1293,Z5954,Z1293,Z1293⟩,⟨Z2189,Z6820,Z2189,Z2189⟩,⟨Z3433,(R Z7450 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z658 79),Z5128,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1494,Z6139,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6967,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3679,(R Z7594 u116 116),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4150,Z7765,(R u1 Z45 1)⟩,⟨Z864,(R (R Z5460 u32 32) u96 96),Z864,Z864⟩,⟨(R u38 Z1873 38),Z6454,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2961,Z7144,Z2961,Z2961⟩⟩,⟨⟨Z247,Z4779,Z247,Z247⟩,⟨(R u86 Z1051 86),(R (R Z5711 u32 32) u96 96),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2084,(R (R (R Z6680 u44 44) u108 108) u116 116),Z2084,Z2084⟩,⟨(R u127 Z3249 127),Z7274,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z460,(R Z4958 u76 76),Z460,Z460⟩,⟨Z1311,Z5994,Z1311,Z1311⟩,⟨Z2328,Z6844,Z2328,Z2328⟩,⟨Z3467,(R (R (R Z7507 u44 44) u88 88) u108 108),Z3467,Z3467⟩⟩,⟨⟨Z697,(R Z5177 u126 126),Z697,Z697⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6195,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2510 49),(R (R Z6996 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3719,Z7639,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4472 u32 32) u96 96),(R (R Z7811 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z948,(R (R (R Z5532 u32 32) u90 90) u96 96),Z948,Z948⟩,⟨(R u38 Z1935 38),(R (R Z6516 u44 44) u108 108),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R (R (R Z3016 u90 90) u114 114) u126 126),Z7176,(R (R (R Z3016 u90 90) u114 114) u126 126),(R (R (R Z3016 u90 90) u114 114) u126 126)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4827 u32 32) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1135,(R (R Z5743 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2131,Z6735,Z2131,Z2131⟩,⟨(R u63 Z3265 63),Z7320,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z5010 u32 32) u76 76) u96 96),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1392,Z6050,Z1392,Z1392⟩,⟨(R u38 Z2353 38),(R Z6887 u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3542,(R (R (R Z7526 u44 44) u88 88) u108 108),Z3542,Z3542⟩⟩,⟨⟨Z718,(R Z5228 u90 90),Z718,Z718⟩,⟨Z1753,Z6292,Z1753,Z1753⟩,⟨(R u49 Z2550 49),Z7026,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3767,Z7663,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4550 u32 32) u96 96) u126 126),Z164,Z164⟩,⟨Z973,(R Z5562 u90 90),Z973,Z973⟩,⟨Z2007,Z6566,Z2007,Z2007⟩,⟨Z3086,Z7216,Z3086,Z3086⟩⟩,⟨⟨Z375,Z4864,Z375,Z375⟩,⟨Z1247,(R Z5788 u126 126),Z1247,Z1247⟩,⟨Z2167,(R (R Z6774 u44 44) u108 108),Z2167,Z2167⟩,⟨Z3355,Z7373,Z3355,Z3355⟩⟩,⟨⟨(R Z588 u44 44),Z5069,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z6090 u116 116),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2375,Z6920,Z2375,Z2375⟩,⟨Z3620,(R (R Z7549 u88 88) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z744 79),Z5269,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1800,(R Z6350 u88 88),Z1800,Z1800⟩,⟨(R Z2670 u56 56),Z7057,(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3863,Z7698,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4012,(R (R Z7743 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u79 Z786 79),(R Z5418 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1837,Z6412,Z1837,Z1837⟩,⟨(R u49 Z2921 49),(R (R Z7113 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z212 1),Z4758,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1004,(R (R Z5655 u32 32) u96 96),Z1004,Z1004⟩,⟨(R Z2055 u56 56),(R (R Z6654 u44 44) u108 108),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z3198 u54 54),Z7249,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4907 u76 76) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1297,Z5964,Z1297,Z1297⟩,⟨(R Z2236 u108 108),(R Z6826 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3439,(R (R Z7482 u44 44) u108 108),Z3439,Z3439⟩⟩,⟨⟨Z676,(R (R Z5142 u32 32) u96 96),Z676,Z676⟩,⟨Z1499,(R (R Z6151 u44 44) u108 108),Z1499,Z1499⟩,⟨(R Z2476 u44 44),Z6975,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3684,(R (R Z7613 u44 44) u108 108),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4222,(R Z7779 u116 116),(R u65 Z65 65)⟩,⟨Z888,Z5486,Z888,Z888⟩,⟨Z1897,(R (R Z6476 u44 44) u108 108),Z1897,Z1897⟩,⟨Z2977,Z7154,Z2977,Z2977⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4802 u32 32) u96 96),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1075 u117 117),(R (R (R Z5716 u32 32) u96 96) u126 126),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2107,(R Z6706 u116 116),Z2107,Z2107⟩,⟨(R u127 Z3253 127),(R (R (R Z7284 u44 44) u108 108) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z473,(R (R Z4972 u76 76) u90 90),Z473,Z473⟩,⟨Z1362,(R (R Z6009 u44 44) u108 108),Z1362,Z1362⟩,⟨Z2338,(R (R Z6851 u44 44) u108 108),Z2338,Z2338⟩,⟨Z3493,(R Z7512 u88 88),Z3493,Z3493⟩⟩,⟨⟨Z705,Z5188,Z705,Z705⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6204,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),Z7001,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3737,Z7645,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4524 u32 32) u96 96),(R (R (R Z7824 u44 44) u108 108) u116 116),(R u65 Z126 65)⟩,⟨Z952,(R (R (R Z5537 u32 32) u90 90) u96 96),Z952,Z952⟩,⟨(R (R u38 Z1945 38) u54 54),Z6532,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R u63 Z3037 63),Z7190,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4847,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1176 u88 88),(R (R (R Z5749 u32 32) u96 96) u126 126),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2136,(R (R Z6743 u44 44) u108 108),Z2136,Z2136⟩,⟨(R u127 Z3296 127),Z7336,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5019 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1397,Z6062,Z1397,Z1397⟩,⟨(R u38 Z2357 38),(R (R Z6896 u44 44) u108 108),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3553,(R Z7532 u88 88),Z3553,Z3553⟩⟩,⟨⟨Z722,(R (R Z5236 u32 32) u96 96),Z722,Z722⟩,⟨(R Z1762 u114 114),Z6310,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u49 Z2598 49),(R Z7031 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3794,Z7672,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z177,Z4570,Z177,Z177⟩,⟨Z977,(R Z5573 u90 90),Z977,Z977⟩,⟨Z2016,Z6579,Z2016,Z2016⟩,⟨Z3110,(R (R Z7222 u44 44) u108 108),Z3110,Z3110⟩⟩,⟨⟨Z383,Z4879,Z383,Z383⟩,⟨Z1273,(R Z5849 u126 126),Z1273,Z1273⟩,⟨Z2171,(R Z6794 u88 88),Z2171,Z2171⟩,⟨Z3375,(R (R Z7391 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z618,(R (R Z5091 u32 32) u96 96),Z618,Z618⟩,⟨Z1447,Z6103,Z1447,Z1447⟩,⟨(R (R Z2395 u102 102) u126 126),(R Z6943 u116 116),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3639,(R (R (R (R Z7558 u44 44) u88 88) u108 108) u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z748 79),(R Z5276 u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1811,(R Z6364 u88 88),Z1811,Z1811⟩,⟨(R u49 Z2719 49),(R Z7085 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3874,Z7705,Z3874,Z3874⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31770 ok31770)
