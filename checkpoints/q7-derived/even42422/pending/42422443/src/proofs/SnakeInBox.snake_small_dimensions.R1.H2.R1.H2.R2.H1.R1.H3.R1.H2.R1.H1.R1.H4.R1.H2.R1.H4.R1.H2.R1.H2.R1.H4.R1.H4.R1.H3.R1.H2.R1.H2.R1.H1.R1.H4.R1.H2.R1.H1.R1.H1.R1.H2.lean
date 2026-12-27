import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s21369 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 4832264227) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 8265105209906579554348) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698537163) (lf 122610311331932) (lf 14698537163) (lf 14698537163)) (node (lf 16577880247) (lf 9003002018643323879512) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624254603) (lf 837764092583575568) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260774) (lf 1008908577555513402) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327403610133) (lf 7674674273965792755724) (lf 64327403610133) (lf 64327403610133)) (lf 2023615)) (node (node (lf 14429642887) (lf 774704901304713244) (lf 14429642887) (lf 14429642887)) (node (lf 30239992635415) (lf 1004384090159480844) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843423) (lf 7969741127546529169444) (lf 1843423) (lf 1843423)) (lf 3359031)) (node (node (lf 8117414157133615939724) (lf 864791188308672552) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 103916399599773) (lf 122608701292594) (lf 103916399599773) (lf 103916399599773)) (node (lf 16040943787) (lf 9002902918560800620594) (lf 16040943787) (lf 16040943787)) (lf 3391869))) (node (node (node (lf 1597587) (lf 107215269298240) (lf 1597587) (lf 1597587)) (node (lf 129204361732267) (lf 9298023799943902789678) (lf 129204361732267) (lf 129204361732267)) (node (lf 120960239304844) (lf 6936714436824497684488) (lf 120960239304844) (lf 120960239304844)) (lf 8389615723)) (node (node (lf 11610988677) (lf 4832264208) (lf 11610988677) (lf 11610988677)) (node (lf 7583670313) (lf 8265123235300205346880) (lf 7583670313) (lf 7583670313)) (node (lf 9076798002144061472918) (lf 6567779561946705330196) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2105569)) (node (node (lf 14564139169) (lf 9298023790048298139676) (lf 14564139169) (lf 14564139169)) (node (lf 1405154423445291048) (lf 1004400583371014164) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 876647) (lf 7969822192339821985828) (lf 876647) (lf 876647)) (lf 3260743)) (node (node (lf 1564823) (lf 113254932742184) (lf 1564823) (lf 1564823)) (node (lf 516143) (lf 122607895412792) (lf 516143) (lf 516143)) (node (lf 16175194347) (lf 990899682509815864) (lf 16175194347) (lf 16175194347)) (lf 3489947664))) (node (node (node (lf 11074183301) (lf 117660831105108) (lf 11074183301) (lf 11074183301)) (node (lf 33538124898341) (lf 5637734452) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843434569) (lf 7969822176946659196936) (lf 62127843434569) (lf 62127843434569)) (lf 68727329366077)) (node (node (lf 82209907356971112272592904) (lf 1135012667535654928) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 102816619585683) (lf 1008919572671791182) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139091) (lf 9002812830075578630164) (lf 138003542139091) (lf 138003542139091)) (lf 3326221)) (node (node (lf 12550627475) (lf 864785690750451752) (lf 12550627475) (lf 12550627475)) (node (lf 138001394393243) (lf 1004403882979688484) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876069) (lf 891802893421166628) (lf 1876069) (lf 1876069)) (lf 3408215)) (node (node (lf 1843361) (lf 1008926169741606952) (lf 1843361) (lf 1843361)) (node (lf 581699) (lf 122609506746448) (lf 581699) (lf 581699)) (node (lf 7852679219) (lf 936857587298205766) (lf 7852679219) (lf 7852679219)) (lf 981891931620196380))) (node (node (node (lf 13356032135) (lf 95660598951952) (lf 13356032135) (lf 13356032135)) (node (lf 103915460059277) (lf 1135026961187029044) (lf 103915460059277) (lf 103915460059277)) (node (lf 102158438002440724053245970) (lf 882786900220477452) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1056891)) (node (node (lf 46731190509573) (lf 1008926169741606928) (lf 46731190509573) (lf 46731190509573)) (node (lf 64324987412517) (lf 13154902111) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725987057749) (lf 1098986071150985236) (lf 68725987057749) (lf 68725987057749)) (lf 3260709)) (node (node (lf 86322065875085) (lf 963865983540641832) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860061) (lf 1004403883113906214) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892551) (lf 107763548913706) (lf 1892551) (lf 1892551)) (lf 3309923)) (node (node (lf 88255274414894044026257412) (lf 7084387488397454164012) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 963883583311200390) (lf 1099000917913403462) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13724936101522781798452) (lf 1098997069488488536) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 119859854393384)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123158389325876) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 837765192095268910) (lf 3825541159) (lf 3825541159)) (node (lf 14027415693) (lf 6789032397843495747592) (lf 14027415693) (lf 14027415693)) (lf 2023669)) (node (node (lf 13624369291) (lf 1008900880973791248) (lf 13624369291) (lf 13624369291)) (node (lf 3154485289) (lf 927847081589669952) (lf 3154485289) (lf 3154485289)) (node (lf 65426915254355) (lf 936856484028481548) (lf 65426915254355) (lf 65426915254355)) (lf 2105473)) (node (node (lf 14563860629) (lf 837755296490618908) (lf 14563860629) (lf 14563860629)) (node (lf 135802102669479) (lf 1004403881369075724) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555800657) (lf 765702103854563364) (lf 53332555800657) (lf 53332555800657)) (lf 3359035)) (node (node (lf 221207) (lf 864793387331960872) (lf 221207) (lf 221207)) (node (lf 139101174472877) (lf 1004418177570586674) (lf 139101174472877) (lf 139101174472877)) (node (lf 1126030764498567338) (lf 9002956961756329164850) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3383707))) (node (node (node (lf 1409359877) (lf 1080971125838446656) (lf 1409359877) (lf 1409359877)) (node (lf 129205167055019) (lf 102260219002932) (lf 129205167055019) (lf 129205167055019)) (node (lf 100949364644900102929465358) (lf 738665112927502344) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16980599027)) (node (node (lf 5301739535) (lf 123151745187856) (lf 5301739535) (lf 5301739535)) (node (lf 4362412049) (lf 981897974504865864) (lf 4362412049) (lf 4362412049)) (node (lf 48934106603593) (lf 7305649324896429572116) (lf 48934106603593) (lf 48934106603593)) (lf 17248821441)) (node (node (lf 972878685320429716) (lf 963856087936303132) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1515703) (lf 122608701046804) (lf 1515703) (lf 1515703)) (node (lf 1925349) (lf 882808892063973412) (lf 1925349) (lf 1925349)) (lf 3457353)) (node (node (lf 8191210140627507527822) (lf 131948912115752) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564847) (lf 1004411581171810364) (lf 1564847) (lf 1564847)) (node (lf 16040943823) (lf 9002947957855609290808) (lf 16040943823) (lf 16040943823)) (lf 13086818320))) (node (node (node (lf 1105927) (lf 138551552344148) (lf 1105927) (lf 1105927)) (node (lf 4094009381) (lf 131948912115764) (lf 4094009381) (lf 4094009381)) (node (lf 62127843434513) (lf 936856483760046088) (lf 62127843434513) (lf 62127843434513)) (lf 114852565098911132447113276)) (node (node (lf 5570207763) (lf 123151745351696) (lf 5570207763) (lf 5570207763)) (node (lf 1089973376620322978) (lf 9298140911126400680014) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956933029675210) (lf 7674674278363839266836) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293461)) (node (node (lf 14698373275) (lf 963864884028997672) (lf 14698373275) (lf 14698373275)) (node (lf 7010609527555859234970) (lf 122608701177892) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2007269) (lf 8117504231320823922724) (lf 2007269) (lf 2007269)) (lf 3391835)) (node (node (lf 352291) (lf 1135030259721961512) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 122610043617368) (lf 1630403) (lf 1630403)) (node (lf 16577896691) (lf 936859786321461322) (lf 16577896691) (lf 16577896691)) (lf 95668450738216))) (node (node (node (lf 79791760605864921497911300) (lf 105557411561488) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103365704237196) (lf 864791189650931766) (lf 103365704237196) (lf 103365704237196)) (node (lf 981902380672499858) (lf 6789140486433576091660) (lf 981902380672499858) (lf 981902380672499858)) (lf 115457138689183988937637950)) (node (node (lf 10537312403) (lf 1135039055815114768) (lf 10537312403) (lf 10537312403)) (node (lf 64325524332597) (lf 860278797419986952) (lf 64325524332597) (lf 64325524332597)) (node (lf 15101305051) (lf 7748569341049868779540) (lf 15101305051) (lf 15101305051)) (lf 3211559)) (node (node (lf 121508719730843) (lf 1135002771930857512) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738221912093) (lf 972882534013272102) (lf 35738221912093) (lf 35738221912093)) (node (lf 16577781959) (lf 7674674294856513683506) (lf 16577781959) (lf 16577781959)) (lf 3244397)) (node (node (lf 1026915284114751620) (lf 864785692092792876) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852103) (lf 1099000918181838922) (lf 48933703852103) (lf 48933703852103)) (node (lf 13724936101521842143284) (lf 8117504250012521594950) (lf 13724936101521842143284) (lf 13724936101521842143284)) (lf 878307491996762156)))) (node (node (node (node (lf 1335429) (lf 107214598111286) (lf 1335429) (lf 1335429)) (node (lf 31338833158153) (lf 1135002771930906670) (lf 31338833158153) (lf 31338833158153)) (node (lf 14832771269) (lf 6567707497755597504520) (lf 14832771269) (lf 14832771269)) (lf 2007257)) (node (node (lf 9887652997286160605194) (lf 864786790262095888) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 4362461225) (lf 1135012667535720512) (lf 4362461225) (lf 4362461225)) (node (lf 103367511432038939215151126) (lf 1098986070614114316) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8657969249)) (node (node (lf 10805747849) (lf 1080949679992504348) (lf 10805747849) (lf 10805747849)) (node (lf 9076653869361651925142) (lf 1004421473555382284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106390194929471084095471648) (lf 7305712384087305895972) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3277117)) (node (node (lf 1319055) (lf 105557948629032) (lf 1319055) (lf 1319055)) (node (lf 1135012671898730668) (lf 1099000916571226162) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 13429788193594314407980) (lf 882808893406150712) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 107215269134371))) (node (node (node (lf 2483200005) (lf 117660831105096) (lf 2483200005) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 927847081589604404) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 131405666967751) (lf 7305658325498614562824) (lf 131405666967751) (lf 131405666967751)) (lf 16846315739)) (node (node (lf 11745222791) (lf 102260219002896) (lf 11745222791) (lf 11745222791)) (node (lf 11215908652483279650832) (lf 119852807913544) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 15101272279) (lf 9002758786880050085908) (lf 15101272279) (lf 15101272279)) (lf 3318163)) (node (node (lf 1269787) (lf 8265123215508996046876) (lf 1269787) (lf 1269787)) (node (lf 67623924949035) (lf 1004418175557320724) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925351) (lf 846766897147379748) (lf 1925351) (lf 1925351)) (lf 3440975)) (node (node (lf 6509830173) (lf 117653516222504) (lf 6509830173) (lf 6509830173)) (node (lf 8657575993) (lf 1004421476776607804) (lf 8657575993) (lf 8657575993)) (node (lf 16040714415) (lf 945863686504464444) (lf 16040714415) (lf 16040714415)) (lf 119859854393360))) (node (node (node (lf 9597689991) (lf 1008926176385433690) (lf 9597689991) (lf 9597689991)) (node (lf 7315365933) (lf 1008919572671742004) (lf 7315365933) (lf 7315365933)) (node (lf 62128917192721) (lf 1098986070345678856) (lf 62128917192721) (lf 62128917192721)) (lf 139105067049149)) (node (node (lf 12013707411) (lf 981897974504865808) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286643) (lf 1008923970718318676) (lf 33538930286643) (lf 33538930286643)) (node (lf 9224371956382669815962) (lf 882808890990231572) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522845)) (node (node (lf 33537050976269) (lf 1135001672419213352) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227823600260169882) (lf 1004418176631062564) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443547813) (lf 9003001990056021557284) (lf 16443547813) (lf 16443547813)) (lf 3408225)) (node (node (lf 1400995) (lf 837764092583641132) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 14966882412) (lf 1630279) (lf 1630279)) (node (lf 16577880275) (lf 114362363510864) (lf 16577880275) (lf 16577880275)) (lf 107214597963816))) (node (node (node (lf 2885787659) (lf 117653515862032) (lf 2885787659) (lf 2885787659)) (node (lf 3154468903) (lf 1135007169977679926) (lf 3154468903) (lf 3154468903)) (node (lf 51133264076883) (lf 738667311950757900) (lf 51133264076883) (lf 51133264076883)) (lf 2105567)) (node (node (lf 5838921751) (lf 837755296490520604) (lf 5838921751) (lf 5838921751)) (node (lf 33538661720085) (lf 107764958429192) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101304989) (lf 7969939277134040809492) (lf 15101304989) (lf 15101304989)) (lf 3326251)) (node (node (lf 121508719763613) (lf 4832264232) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570810925) (lf 1099000915765919782) (lf 68723570810925) (lf 68723570810925)) (node (lf 1974501) (lf 7674692309255023198258) (lf 1974501) (lf 1974501)) (lf 3482023)) (node (node (lf 88858040197222780681601030) (lf 8855301941074556616748) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1477229061658452038) (lf 122609506025552) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 2023543) (lf 9002956978249003581520) (lf 2023543) (lf 2023543)) (lf 1008900885470511148)))) (node (node (node (node (lf 1335431) (lf 107214866645050) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 864786791604420654) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120960239354052) (lf 9002677715489687502856) (lf 120960239354052) (lf 120960239354052)) (lf 2105529)) (node (node (lf 10537246859) (lf 963865983540641808) (lf 10537246859) (lf 10537246859)) (node (lf 7583834159) (lf 981890277923520576) (lf 7583834159) (lf 7583834159)) (node (lf 135804116164807) (lf 7969930265536739541004) (lf 135804116164807) (lf 135804116164807)) (lf 17249050865)) (node (node (lf 14563844233) (lf 9297996768450533867548) (lf 14563844233) (lf 14563844233)) (node (lf 35737953558581) (lf 1004392886789505044) (lf 35737953558581) (lf 35737953558581)) (node (lf 9445746397715736690848) (lf 9002812838871671652388) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3440961)) (node (node (lf 1269903) (lf 981890277923356712) (lf 1269903) (lf 1269903)) (node (lf 1564735) (lf 1004411580903374904) (lf 1564735) (lf 1564735)) (node (lf 7584211023) (lf 891820490707484728) (lf 7584211023) (lf 7584211023)) (lf 94568939094032))) (node (node (node (lf 13221568645) (lf 138551552344136) (lf 13221568645) (lf 13221568645)) (node (lf 3020251173) (lf 1008911876090232884) (lf 3020251173) (lf 3020251173)) (node (lf 8781650092566125265038) (lf 9002812823478508863496) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16846119099)) (node (node (lf 1140957193) (lf 963875879145439248) (lf 1140957193) (lf 1140957193)) (node (lf 32439284441139) (lf 1080987063388209224) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133398278219) (lf 7305712375291212873748) (lf 51133398278219) (lf 51133398278219)) (lf 3326217)) (node (node (lf 10537361555) (lf 783720896249823272) (lf 10537361555) (lf 10537361555)) (node (lf 103916399648939) (lf 1099000914557960212) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990891) (lf 945863684893851684) (lf 1990891) (lf 1990891)) (lf 3162451)) (node (node (lf 1319069) (lf 138546787287080) (lf 1319069) (lf 1319069)) (node (lf 9445602264933595545760) (lf 122608835657798) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16175194321) (lf 1098986073835339836) (lf 16175194321) (lf 16175194321)) (lf 107212853280796))) (node (node (node (lf 11208351879) (lf 774704900767711248) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 131948912214068) (lf 59926403915789) (lf 59926403915789)) (node (lf 16175079633) (lf 936823496532164616) (lf 16175079633) (lf 16175079633)) (lf 1153060609606975676)) (node (node (lf 12013756563) (lf 119852807913488) (lf 12013756563) (lf 12013756563)) (node (lf 33538661834789) (lf 1135030259721961556) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332555816989) (lf 945863683820109844) (lf 53332555816989) (lf 53332555816989)) (lf 3522847)) (node (node (lf 85837127663781805736280084) (lf 864786790262095912) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222026781) (lf 122606553235492) (lf 35738222026781) (lf 35738222026781)) (node (lf 7986798631) (lf 972885282792341542) (lf 7986798631) (lf 7986798631)) (lf 3514795)) (node (node (lf 88253503491431971867082756) (lf 981879282806980652) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 1004417079401119814) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16309182643) (lf 115461875138642) (lf 16309182643) (lf 16309182643)) (lf 13086818344))) (node (node (node (lf 5033517067) (lf 138546786926608) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971431) (lf 8855301948771138011194) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995624981) (lf 882803392895139852) (lf 51132995624981) (lf 51132995624981)) (lf 2056415)) (node (node (lf 1761431) (lf 981870486713860124) (lf 1761431) (lf 1761431)) (node (lf 93089501971846011145191444) (lf 1004421473286946824) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 794719) (lf 1098959680724369428) (lf 794719) (lf 794719)) (lf 3195187)) (node (node (lf 121508719730829) (lf 119852807651368) (lf 121508719730829) (lf 121508719730829)) (node (lf 95509714816837451367415836) (lf 1004423674591936554) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7315742795) (lf 936856486578618418) (lf 7315742795) (lf 7315742795)) (lf 3252619)) (node (node (lf 819750800901554310) (lf 981879282807242796) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979639883) (lf 122609640243282) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023655) (lf 1098992666073202768) (lf 2023655) (lf 2023655)) (lf 963877534318641198))))) (node (node (node (node (node (lf 286725) (lf 13086818356) (lf 286725) (lf 286725)) (node (lf 2751782949) (lf 8265123224305089069100) (lf 2751782949) (lf 2751782949)) (node (lf 8634058124478159274122) (lf 1099000919389798492) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577781975)) (node (node (lf 11476787339) (lf 864785690750451728) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260750) (lf 1135009369000935482) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045589) (lf 828739304498331660) (lf 64327672045589) (lf 64327672045589)) (lf 1958111)) (node (node (lf 14429905047) (lf 7084324429206577840156) (lf 14429905047) (lf 14429905047)) (node (lf 93696104730989123407855638) (lf 1004392886252634124) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827035) (lf 6936741473815424745508) (lf 1827035) (lf 1827035)) (lf 3424567)) (node (node (lf 8117414155484147122316) (lf 100060390408232) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139100906021037) (lf 1004411580500721714) (lf 139100906021037) (lf 139100906021037)) (node (lf 16846250187) (lf 9002920932959310135346) (lf 16846250187) (lf 16846250187)) (lf 3416479))) (node (node (node (lf 7158066364012550996100) (lf 963877535526600768) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102815948431499) (lf 100061195714612) (lf 102815948431499) (lf 102815948431499)) (node (lf 1695823) (lf 882795696045195272) (lf 1695823) (lf 1695823)) (lf 8389615707)) (node (node (lf 11611119757) (lf 113254932578320) (lf 11611119757) (lf 11611119757)) (node (lf 4362444817) (lf 9298140903429819285568) (lf 4362444817) (lf 4362444817)) (node (lf 9076798001593970114710) (lf 6789140490831622602772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105537)) (node (node (lf 14564139145) (lf 85767544700956) (lf 14564139145) (lf 14564139145)) (node (lf 1405158271937314856) (lf 1004403881905946644) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 942183) (lf 8117396144929766834212) (lf 942183) (lf 942183)) (lf 3293511)) (node (node (lf 1826967) (lf 5637734440) (lf 1826967) (lf 1826967)) (node (lf 1581247) (lf 1099000916973879352) (lf 1581247) (lf 1581247)) (node (lf 16175194343) (lf 107764488437816) (lf 16175194343) (lf 16175194343)) (lf 13086654480))) (node (node (node (lf 13221666949) (lf 119859854393428) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 117653516124212) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523123217) (lf 882808890184925192) (lf 44535523123217) (lf 44535523123217)) (lf 68726792364093)) (node (node (lf 1204243) (lf 113254932742160) (lf 1204243) (lf 1204243)) (node (lf 133603213631667) (lf 1135020364117213262) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439131) (lf 6936804515414115024916) (lf 121510733439131) (lf 121510733439131)) (lf 3457297)) (node (node (lf 14698111123) (lf 94562832187432) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109995) (lf 860290893927120932) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852630117) (lf 9002902910864219226148) (lf 7852630117) (lf 7852630117)) (lf 3424599)) (node (node (lf 15101075617) (lf 1080983764853276712) (lf 15101075617) (lf 15101075617)) (node (lf 614467) (lf 115461875818578) (lf 614467) (lf 614467)) (node (lf 7986896947) (lf 972886384317235270) (lf 7986896947) (lf 7986896947)) (lf 1008913529384468508))) (node (node (node (lf 1122313) (lf 3489988624) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 1080987063388209204) (lf 103915460010125) (lf 103915460010125)) (node (lf 102158438020455122562727954) (lf 7674512144379207122956) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 1056879)) (node (node (lf 46732801187861) (lf 1135026961187029008) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412501) (lf 1004379691844468744) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332555767837) (lf 9002902902068126203924) (lf 53332555767837) (lf 53332555767837)) (lf 3309861)) (node (node (lf 103914386186389) (lf 981880382318559272) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738221977645) (lf 860290894061338662) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892519) (lf 990885383758381098) (lf 1892519) (lf 1892519)) (lf 3342691)) (node (node (lf 94569074278532) (lf 9297996777246626889772) (lf 94569074278532) (lf 94569074278532)) (node (lf 1035941177349128326) (lf 1004418179181199434) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13724936101522781667380) (lf 120959433277532) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 123158389325864)))) (node (node (node (node (lf 1106053) (lf 131954482479156) (lf 1106053) (lf 1106053)) (node (lf 2751782921) (lf 864786790262145070) (lf 2751782921) (lf 2751782921)) (node (lf 14832722117) (lf 882782501905465352) (lf 14832722117) (lf 14832722117)) (lf 2023641)) (node (node (lf 13624500363) (lf 1080958476085461008) (lf 13624500363) (lf 13624500363)) (node (lf 4362461229) (lf 105558754000960) (lf 4362461229) (lf 4362461229)) (node (lf 65426915254343) (lf 945863683283238924) (lf 65426915254343) (lf 65426915254343)) (lf 8658067569)) (node (node (lf 12416376969) (lf 864776894657495068) (lf 12416376969) (lf 12416376969)) (node (lf 135801968418983) (lf 1004406080392364044) (lf 135801968418983) (lf 135801968418983)) (node (lf 106390194929471084095537232) (lf 6789203550022498926628) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3391803)) (node (node (lf 86441664369572614215221262) (lf 102259413696552) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 139101174472861) (lf 1004421476105519154) (lf 139101174472861) (lf 139101174472861)) (node (lf 68727060930661) (lf 9002983983354093436978) (lf 68727060930661) (lf 68727060930661)) (lf 3408255))) (node (node (node (lf 2483101701) (lf 1135014321366990912) (lf 2483101701) (lf 2483101701)) (node (lf 129205167022219) (lf 1080966172666970164) (lf 129205167022219) (lf 129205167022219)) (node (lf 100949364644900102929432590) (lf 9002749773083725561864) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16980599019)) (node (node (lf 5301985295) (lf 131948911951888) (lf 5301985295) (lf 5301985295)) (node (lf 7583834153) (lf 1008919572671742024) (lf 7583834153) (lf 7583834153)) (node (lf 53332287348809) (lf 7674584206371291693076) (lf 53332287348809) (lf 53332287348809)) (lf 3162371)) (node (node (lf 972878684649324680) (lf 981870486714220572) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1581241) (lf 1004411578487455764) (lf 1581241) (lf 1581241)) (node (lf 1990885) (lf 7305757420083579682852) (lf 1990885) (lf 1990885)) (lf 3162443)) (node (node (lf 1318945) (lf 138546787188776) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 1004413780195098684) (lf 1581121) (lf 1581121)) (node (lf 16040943791) (lf 9003002001051137835064) (lf 16040943791) (lf 16040943791)) (lf 113262784528400))) (node (node (node (lf 2617319431) (lf 1008923977362178134) (lf 2617319431) (lf 2617319431)) (node (lf 3020201997) (lf 138546787188788) (lf 3020201997) (lf 3020201997)) (node (lf 62128917192777) (lf 945863683014803464) (lf 62128917192777) (lf 62128917192777)) (lf 114852675792886373586534460)) (node (node (lf 5570453523) (lf 131948912115728) (lf 5570453523) (lf 5570453523)) (node (lf 1089971177395601554) (lf 8855446074954330406990) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8191345281055680184474) (lf 8117396136133673811988) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3375389)) (node (node (lf 8043618171440365453450) (lf 981879282806915112) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029098) (lf 1004411579561197604) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876165) (lf 936838889694953508) (lf 1876165) (lf 1876165)) (lf 3539291)) (node (node (lf 417827) (lf 1135039055815114792) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 120959433957468) (lf 1663171) (lf 1663171)) (node (lf 16846332147) (lf 945870284111102032) (lf 16846332147) (lf 16846332147)) (lf 107214061027368))) (node (node (node (lf 9740205152082650513412) (lf 4832165904) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 846771849111306380) (lf 100061195862070) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1089988771729391762) (lf 6936714439023520940044) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2105595)) (node (node (lf 10537312389) (lf 774704900767809564) (lf 10537312389) (lf 10537312389)) (node (lf 31339638464533) (lf 860288693024784392) (lf 31339638464533) (lf 31339638464533)) (node (lf 16980353243) (lf 8117504222524730900500) (lf 16980353243) (lf 16980353243)) (lf 3162411)) (node (node (lf 88521223348365) (lf 100059182432296) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311917) (lf 990896932522786854) (lf 68723839311917) (lf 68723839311917)) (node (lf 16577781927) (lf 7969822200036403380274) (lf 16577781927) (lf 16577781927)) (lf 3309933)) (node (node (lf 1368103) (lf 7896071249239915102252) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 1004418179583852624) (lf 44535120453641) (lf 44535120453641)) (node (lf 16980549875) (lf 936859780415881290) (lf 16980549875) (lf 16980549875)) (lf 107213927120940)))) (node (node (node (node (lf 1597573) (lf 107214598209590) (lf 1597573) (lf 1597573)) (node (lf 3825541129) (lf 7084369475098456277038) (lf 3825541129) (lf 3825541129)) (node (lf 14027366541) (lf 6789068426640514777096) (lf 14027366541) (lf 14027366541)) (lf 2007225)) (node (node (lf 9887652997285959254020) (lf 95662343831568) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3154452497) (lf 927847081992372288) (lf 3154452497) (lf 3154452497)) (node (lf 103367511432038939215052822) (lf 7674737324360576057356) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8657969217)) (node (node (lf 12416458901) (lf 1134992876326256668) (lf 12416458901) (lf 12416458901)) (node (lf 9076653869361651826838) (lf 1004423672578670604) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106390194929471083827036192) (lf 7674647265562168016932) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3350935)) (node (node (lf 1564833) (lf 927847081589604392) (lf 1564833) (lf 1564833)) (node (lf 1135012671898730652) (lf 1004406083345154104) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13429788191944845590572) (lf 8117414170323392626744) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 107212852920336))) (node (node (node (lf 9463472261) (lf 119859854393416) (lf 9463472261) (lf 9463472261)) (node (lf 8633913990596238000266) (lf 105558753935412) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092566125297862) (lf 7674593206973476683784) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16846315707)) (node (node (lf 13892706439) (lf 105557948629008) (lf 13892706439) (lf 13892706439)) (node (lf 11216124835161132335144) (lf 123151745450056) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1777879) (lf 6789203541226405904404) (lf 1777879) (lf 1777879)) (lf 3326211)) (node (node (lf 3959660571) (lf 9298140883638609985564) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665770) (lf 1004421474092253204) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990887) (lf 9002857874867945439268) (lf 1990887) (lf 1990887)) (lf 3457359)) (node (node (lf 4362346513) (lf 119852807913512) (lf 4362346513) (lf 4362346513)) (node (lf 96718788228421268288241696) (lf 105015977803836) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1974385) (lf 972885284268736572) (lf 1974385) (lf 1974385)) (lf 123158389325840))) (node (node (node (lf 10134560903) (lf 1135026965952036954) (lf 10134560903) (lf 10134560903)) (node (lf 7315234829) (lf 117653516222516) (lf 7315234829) (lf 7315234829)) (node (lf 12396716473473078771728) (lf 7674755336560062316552) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 141304224522429)) (node (node (lf 14161191059) (lf 1008919572671741968) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579237) (lf 1135024762163740756) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810525) (lf 7674692292762348781588) (lf 1810525) (lf 1810525)) (lf 3359007)) (node (node (lf 51129237020685) (lf 95661001654312) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548349) (lf 1004421475165995044) (lf 1548349) (lf 1548349)) (node (lf 15369543845) (lf 9002812839971183280166) (lf 15369543845) (lf 15369543845)) (lf 3440993)) (node (node (lf 1466531) (lf 864785690750517292) (lf 1466531) (lf 1466531)) (node (lf 47834058006599) (lf 134153573490804) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577880243) (lf 1098992671441977424) (lf 16577880243) (lf 16577880243)) (lf 107214866432040))) (node (node (node (lf 5033271307) (lf 119852807553040) (lf 5033271307) (lf 5033271307)) (node (lf 25841409253391) (lf 8265123229802647207990) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327403610195) (lf 7674593209172499939340) (lf 64327403610195) (lf 64327403610195)) (lf 2105535)) (node (node (lf 1237139) (lf 864776894657396764) (lf 1237139) (lf 1237139)) (node (lf 64325524299813) (lf 122608700948488) (lf 64325524299813) (lf 64325524299813)) (node (lf 16980353181) (lf 8117513229723985657876) (lf 16980353181) (lf 16980353181)) (lf 3211569)) (node (node (lf 103914386137229) (lf 113254932578344) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570810909) (lf 1004403883382341674) (lf 68723570810909) (lf 68723570810909)) (node (lf 16108011748) (lf 8117414167024857743410) (lf 16108011748) (lf 16108011748)) (lf 3277173)) (node (node (lf 88859811120685952419553314) (lf 9298023798844391161900) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12101460473106039095304) (lf 1099000918584492112) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7986798647) (lf 8117540284307098763344) (lf 7986798647) (lf 7986798647)) (lf 1008913530458210348)))) (node (node (node (node (lf 1597575) (lf 1008913531397734458) (lf 1597575) (lf 1597575)) (node (lf 90068884532266470469812234) (lf 7896071250339426730030) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114362766885004) (lf 6125057697579801018376) (lf 114362766885004) (lf 114362766885004)) (lf 1777849)) (node (node (lf 11610988683) (lf 1008901980485435408) (lf 11610988683) (lf 11610988683)) (node (lf 7583686673) (lf 1008911876090396736) (lf 7583686673) (lf 7583686673)) (node (lf 9076798002144061571270) (lf 8117504218126684389388) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17249050849)) (node (node (lf 14564139157) (lf 864776895194464284) (lf 14564139157) (lf 14564139157)) (node (lf 31339772813353) (lf 860278798225293332) (lf 31339772813353) (lf 31339772813353)) (node (lf 843877) (lf 6936804524210208047140) (lf 843877) (lf 843877)) (lf 3506497)) (node (node (lf 1564827) (lf 1008911876090232872) (lf 1564827) (lf 1564827)) (node (lf 532543) (lf 1004418177973239864) (lf 532543) (lf 532543)) (node (lf 7584210991) (lf 936856486981271608) (lf 7584210991) (lf 7584210991)) (lf 107213926793232))) (node (node (node (lf 10000375941) (lf 113262784577614) (lf 10000375941) (lf 10000375941)) (node (lf 4094009387) (lf 1080969471201902644) (lf 4094009387) (lf 4094009387)) (node (lf 8781650092016033906830) (lf 6936804508817045258248) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9298289549712696230074)) (node (node (lf 44531361882121) (lf 981890277923356688) (lf 44531361882121) (lf 44531361882121)) (node (lf 92484965266054652776169490) (lf 1135030259721961544) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 104576584825608357357961242) (lf 7674647256766074994708) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3178765)) (node (node (lf 10537361547) (lf 94561490010152) (lf 10537361547) (lf 10537361547)) (node (lf 138001394393267) (lf 860278799299035172) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925315) (lf 972885282658123812) (lf 1925315) (lf 1925315)) (lf 3277139)) (node (node (lf 12953329821) (lf 1008923970718318632) (lf 12953329821) (lf 12953329821)) (node (lf 1153027620231151776) (lf 111063829307466) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 140753663541456) (lf 9002947960054632546364) (lf 140753663541456) (lf 140753663541456)) (lf 927848736091652124))) (node (node (node (lf 13355835527) (lf 837755296490422288) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723149) (lf 138546787287092) (lf 59927477723149) (lf 59927477723149)) (node (lf 131956429430990) (lf 9002947931467330224136) (lf 131956429430990) (lf 131956429430990)) (lf 1153060609606779068)) (node (node (lf 14161240211) (lf 123151745450000) (lf 14161240211) (lf 14161240211)) (node (lf 33538661834773) (lf 9298140915524447191126) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725718605909) (lf 972885281584381972) (lf 68725718605909) (lf 68725718605909)) (lf 3178789)) (node (node (lf 85837127663781805736280076) (lf 95662343831592) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311931) (lf 1099000915631702052) (lf 68723839311931) (lf 68723839311931)) (node (lf 6912794663) (lf 1098986072358944806) (lf 6912794663) (lf 6912794663)) (lf 3539297)) (node (node (lf 88255274414894044227608610) (lf 1008900880973856812) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 98531217821732469624815622) (lf 1004418178912763974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224480056519836713138) (lf 1098993770953605202) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 113262784528424))) (node (node (node (lf 9597722763) (lf 783720896249823248) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971407) (lf 9298023806540972556346) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158293) (lf 7674647252368028483596) (lf 64327135158293) (lf 64327135158293)) (lf 2056383)) (node (node (lf 12282159251) (lf 1008892084880736284) (lf 12282159251) (lf 12282159251)) (node (lf 93091568025198314593222676) (lf 1004423672310235144) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 778331) (lf 6789149506826970382372) (lf 778331) (lf 778331)) (lf 3309875)) (node (node (lf 6936696433977169445004) (lf 123151745187880) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557187757) (lf 1004403883919212594) (lf 106115557187757) (lf 106115557187757)) (node (lf 7315742763) (lf 945863685833375794) (lf 7315742763) (lf 7315742763)) (lf 3449251)) (node (node (lf 1035927981531652258) (lf 1008900880974118956) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 50033081278475) (lf 1099000918718709842) (lf 50033081278475) (lf 50033081278475)) (node (lf 2023639) (lf 8117540285406610391122) (lf 2023639) (lf 2023639)) (lf 1008913530592428078))))) (node (node (node (node (node (lf 90119) (lf 13086916660) (lf 90119) (lf 90119)) (node (lf 31338833174565) (lf 9298140892434703007788) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027415749) (lf 134155384815724) (lf 14027415749) (lf 14027415749)) (lf 16577781943)) (node (node (lf 13624270987) (lf 94562832187408) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664227982) (lf 8265123232001670463546) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726248130400632852) (lf 8117414146134136815628) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1958079)) (node (node (lf 10134659209) (lf 9297933718055750565916) (lf 10134659209) (lf 10134659209)) (node (lf 101717107957927) (lf 860285394758287372) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 882798996459175972) (lf 1827031) (lf 1827031)) (lf 3211577)) (node (node (lf 8117414157133615890572) (lf 100061195714600) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139100906021021) (lf 1004413779524010034) (lf 139100906021021) (lf 139100906021021)) (node (lf 16846250155) (lf 7969930286427460468786) (lf 16846250155) (lf 16846250155)) (lf 3539325))) (node (node (node (lf 1089541) (lf 981891934036115520) (lf 1089541) (lf 1089541)) (node (lf 129205167038635) (lf 864793387331960884) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535523139655) (lf 7674584199774221926408) (lf 44535523139655) (lf 44535523139655)) (lf 8389615675)) (node (node (lf 774704907278172292) (lf 5637570576) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583834157) (lf 9298167925027583557696) (lf 7583834157) (lf 7583834157)) (node (lf 1777753) (lf 6936714443421567451156) (lf 1777753) (lf 1777753)) (lf 17248952545)) (node (node (lf 828750302433935496) (lf 1008892084880998428) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953526455) (lf 1004406080929234964) (lf 12953526455) (lf 12953526455)) (node (lf 106994141370981130044981282) (lf 828752498637864996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342663)) (node (node (lf 1564815) (lf 117653516124200) (lf 1564815) (lf 1564815)) (node (lf 1564859) (lf 107764958855228) (lf 1564859) (lf 1564859)) (node (lf 16175194319) (lf 1098986073566904376) (lf 16175194319) (lf 16175194319)) (lf 105564055535632))) (node (node (node (lf 13221798021) (lf 123158389325908) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964965) (lf 119852807815220) (lf 59926403964965) (lf 59926403964965)) (node (lf 62128917192783) (lf 8117414143935113560072) (lf 62128917192783) (lf 62128917192783)) (lf 114852675792889672658288700)) (node (node (lf 1543675923) (lf 5637734416) (lf 1543675923) (lf 1543675923)) (node (lf 133603213598867) (lf 8265105228598277226574) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003542139083) (lf 882806691966943252) (lf 138003542139083) (lf 138003542139083)) (lf 3178773)) (node (node (lf 12550627467) (lf 927836086473162792) (lf 12550627467) (lf 12550627467)) (node (lf 138001260109979) (lf 1004406082002976804) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315693605) (lf 7674755351953225105444) (lf 7315693605) (lf 7315693605)) (lf 3473751)) (node (node (lf 303139) (lf 1135026961187029032) (lf 303139) (lf 303139)) (node (lf 680003) (lf 122609640964178) (lf 680003) (lf 680003)) (node (lf 8255332403) (lf 990900782826750022) (lf 8255332403) (lf 8255332403)) (lf 1135014318951071772))) (node (node (node (lf 40134926016521) (lf 100059182333968) (lf 40134926016521) (lf 40134926016521)) (node (lf 103365704237220) (lf 1135030259721961524) (lf 103365704237220) (lf 103365704237220)) (node (lf 133605361344659) (lf 9002677717688710758412) (lf 133605361344659) (lf 133605361344659)) (lf 1007727)) (node (node (lf 10182981059645083369476) (lf 1080987063388209168) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 33538930286629) (lf 1004384089891045384) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725987057693) (lf 7674755343157132083220) (lf 68725987057693) (lf 68725987057693)) (lf 3326245)) (node (node (lf 121506572230805) (lf 1008901980485435432) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738221977629) (lf 107764958674982) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040911047) (lf 6936804531906789441586) (lf 16040911047) (lf 16040911047)) (lf 3178861)) (node (node (lf 125355869642914) (lf 864785691287486508) (lf 125355869642914) (lf 125355869642914)) (node (lf 1035945575395639430) (lf 1004423676739420234) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13724904574675183108148) (lf 1098999268511744092) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 131954482479144)))) (node (node (node (node (lf 1138821) (lf 138551552344116) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 95663149187118) (lf 3825541157) (lf 3825541157)) (node (lf 13624713357) (lf 8117197971152999383048) (lf 13624713357) (lf 13624713357)) (lf 2023609)) (node (node (lf 1155085) (lf 1135001672419213328) (lf 1155085) (lf 1155085)) (node (lf 3154485265) (lf 1008911876090298432) (lf 3154485265) (lf 3154485265)) (node (lf 65426781003847) (lf 990899679557025804) (lf 65426781003847) (lf 65426781003847)) (lf 8658067553)) (node (node (lf 14563860617) (lf 85766739230748) (lf 14563860617) (lf 14563860617)) (node (lf 7010591510958326464662) (lf 107764958461964) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106389051217826615441096736) (lf 6936777502612443775012) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3440955)) (node (node (lf 1319067) (lf 1080966172666970152) (lf 1319067) (lf 1319067)) (node (lf 139100905906333) (lf 1004423675128807474) (lf 139100905906333) (lf 139100905906333)) (node (lf 110016824881924623630630956) (lf 9003001997752602951730) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3506559))) (node (node (node (lf 1409392645) (lf 113262784528456) (lf 1409392645) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 1135009369000722484) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100949364644899552838074382) (lf 6789149491433807593480) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16980599003)) (node (node (lf 11745222795) (lf 864791188308672528) (lf 11745222795) (lf 11745222795)) (node (lf 7583637521) (lf 1080977167783411784) (lf 7583637521) (lf 7583637521)) (node (lf 53332287332425) (lf 9002749779680795328532) (lf 53332287332425) (lf 53332287332425)) (lf 3285391)) (node (node (lf 972878685320429704) (lf 1008892084881096732) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1531963) (lf 1004413777510744084) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 7674692301558441803812) (lf 1876163) (lf 1876163)) (lf 3293515)) (node (node (lf 2214830097) (lf 1008919572671741992) (lf 2214830097) (lf 2214830097)) (node (lf 4362575929) (lf 1004417078730031164) (lf 4362575929) (lf 4362575929)) (node (lf 16040911055) (lf 891820490975920188) (lf 16040911055) (lf 16040911055)) (lf 13086916624))) (node (node (node (lf 4764803079) (lf 1080981571400237142) (lf 4764803079) (lf 4764803079)) (node (lf 7315234853) (lf 113255335444532) (lf 7315234853) (lf 7315234853)) (node (lf 53331750363153) (lf 972885280779075592) (lf 53331750363153) (lf 53331750363153)) (lf 139105067245789)) (node (node (lf 10134659219) (lf 138546787188752) (lf 10134659219) (lf 10134659219)) (node (lf 1089973376418857106) (lf 9298167932724164952142) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029675162) (lf 828743702544842772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3391773)) (node (node (lf 1286173) (lf 1008900880973791272) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029082) (lf 1004413778584485924) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876133) (lf 9002947946860493013028) (lf 1876133) (lf 1876133)) (lf 3318163)) (node (node (lf 1351843) (lf 7084333445201925619756) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 122610312052828) (lf 1728707) (lf 1728707)) (node (lf 16443662547) (lf 972891881875374160) (lf 16443662547) (lf 16443662547)) (lf 3489988643))) (node (node (node (lf 9195012228) (lf 113254932480016) (lf 9195012228) (lf 9195012228)) (node (lf 103365704188044) (lf 981884780365381686) (lf 103365704188044) (lf 103365704188044)) (node (lf 1089990970752647314) (lf 882795696313630732) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 2105591)) (node (node (lf 85771907383428) (lf 783712100156768284) (lf 85771907383428) (lf 85771907383428)) (node (lf 64325255864357) (lf 1004403881100640264) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832853149) (lf 936830093601931284) (lf 14832853149) (lf 14832853149)) (lf 3195179)) (node (node (lf 103914654638229) (lf 102258474123304) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311901) (lf 1004423674323501094) (lf 68723839311901) (lf 68723839311901)) (node (lf 15503777959) (lf 8117396152626348228658) (lf 15503777959) (lf 15503777959)) (lf 3342701)) (node (node (lf 30239724216359) (lf 8043645201829859950636) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964745) (lf 1004421478118785104) (lf 48933166964745) (lf 48933166964745)) (node (lf 16980549861) (lf 9002947967751213940810) (lf 16980549861) (lf 16980549861)) (lf 963877534184423468)))) (node (node (node (node (lf 1138823) (lf 878307492936286266) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 864786790799114286) (lf 1400875) (lf 1400875)) (node (lf 14832771213) (lf 882786899952041992) (lf 14832771213) (lf 14832771213)) (lf 16443449529)) (node (node (lf 9887652997286160605188) (lf 927837185984806928) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7583686697) (lf 8265069192104676802624) (lf 7583686697) (lf 7583686697)) (node (lf 119311441748167) (lf 7674755338759085572108) (lf 119311441748167) (lf 119311441748167)) (lf 8657838145)) (node (node (lf 14563942549) (lf 7084387479601361141788) (lf 14563942549) (lf 14563942549)) (node (lf 9076653868811560468630) (lf 105012756578316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9445746397716005191840) (lf 7748434241857140441124) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3375425)) (node (node (lf 1826977) (lf 105558753935400) (lf 1826977) (lf 1826977)) (node (lf 9298023808194401632412) (lf 107764958822456) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13429788193594314358828) (lf 846777892263657528) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 10939072528))) (node (node (node (lf 10000343173) (lf 123158389325896) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 963875879145439284) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8191291231262545068174) (lf 7969741112153366380552) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16846250203)) (node (node (lf 13892968591) (lf 927847081589604368) (lf 13892968591) (lf 13892968591)) (node (lf 11216124835160998084624) (lf 138546787287112) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 1843417) (lf 6936777493816350752788) (lf 1843417) (lf 1843417)) (lf 3211529)) (node (node (lf 6107144219) (lf 9298167905236374257692) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 1004423673115541524) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892547) (lf 891820489365307428) (lf 1892547) (lf 1892547)) (lf 3490127)) (node (node (lf 6509830161) (lf 123151745450024) (lf 6509830161) (lf 6509830161)) (node (lf 869299194305118368) (lf 1099000917242314812) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8657969261) (lf 990899682778251324) (lf 8657969261) (lf 8657969261)) (lf 131954482479120))) (node (node (node (lf 11208302727) (lf 1080987068958376032) (lf 11208302727) (lf 11208302727)) (node (lf 33538124849165) (lf 119852807913524) (lf 33538124849165) (lf 33538124849165)) (node (lf 15101206735) (lf 7969930263337716285448) (lf 15101206735) (lf 15101206735)) (lf 139104664395965)) (node (node (lf 12013723795) (lf 1080977167783411728) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579221) (lf 1008926169741606996) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332555817045) (lf 9002857866071852417044) (lf 53332555817045) (lf 53332555817045)) (lf 3408159)) (node (node (lf 85835946946058649289785356) (lf 819750793317302312) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35738222026805) (lf 1004423674189283364) (lf 35738222026805) (lf 35738222026805)) (node (lf 7449927719) (lf 882806693174902822) (lf 7449927719) (lf 7449927719)) (lf 3473761)) (node (node (lf 1351717) (lf 94562832252972) (lf 1351717) (lf 1351717)) (node (lf 43435608825863) (lf 134155385471092) (lf 43435608825863) (lf 43435608825863)) (node (lf 16846315731) (lf 972892981387001938) (lf 16846315731) (lf 16846315731)) (lf 105564055535656))) (node (node (node (lf 2885804043) (lf 123151745089552) (lf 2885804043) (lf 2885804043)) (node (lf 61026049810471) (lf 864793387868880954) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933972369429) (lf 882798994848563212) (lf 48933972369429) (lf 48933972369429)) (lf 2056439)) (node (node (lf 1237127) (lf 85766739132444) (lf 1237127) (lf 1237127)) (node (lf 64325524299797) (lf 1004417075240370184) (lf 64325524299797) (lf 64325524299797)) (node (lf 1135030266232520860) (lf 8117540251321749930004) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3244337)) (node (node (lf 121506572181645) (lf 5637570600) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570745373) (lf 107764958707754) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925227) (lf 9002857882564526833714) (lf 1925227) (lf 1925227)) (lf 3309941)) (node (node (lf 88859811084653856798556166) (lf 981879282807144492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477229061658451976) (lf 1004421478253002834) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 7986667575) (lf 9002983999846767853648) (lf 7986667575) (lf 7986667575)) (lf 864786796906020910)))) (node (node (node (node (lf 1204363) (lf 107215269199936) (lf 1204363) (lf 1204363)) (node (lf 102816082665643) (lf 8265006131814288850990) (lf 102816082665643) (lf 102816082665643)) (node (lf 120960239353996) (lf 6567779555349635563528) (lf 120960239353996) (lf 120960239353996)) (lf 1153056760913395896)) (node (node (lf 95118293049477) (lf 1080959575597105168) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362444841) (lf 1080969471202066496) (lf 4362444841) (lf 4362444841)) (node (lf 8191327264458147414166) (lf 936825695555420172) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17249050817)) (node (node (lf 12416458889) (lf 864776895999770652) (lf 12416458889) (lf 12416458889)) (node (lf 35737953558569) (lf 1004393986301149204) (lf 35737953558569) (lf 35737953558569)) (node (lf 876645) (lf 882806693040685092) (lf 876645) (lf 876645)) (lf 3522881)) (node (node (lf 1826971) (lf 1080969471201902632) (lf 1826971) (lf 1826971)) (node (lf 516155) (lf 972882535221231672) (lf 516155) (lf 516155)) (node (lf 7449927727) (lf 945863686236028984) (lf 7449927727) (lf 7449927727)) (lf 95668450738192))) (node (node (node (lf 11074117765) (lf 963883583041880142) (lf 11074117765) (lf 11074117765)) (node (lf 3020251149) (lf 1135012667535654964) (lf 3020251149) (lf 3020251149)) (node (lf 1712209) (lf 882806691161636872) (lf 1712209) (lf 1712209)) (lf 2072701)) (node (node (lf 5435957261) (lf 1008911876090232848) (lf 5435957261) (lf 5435957261)) (node (lf 92487031301390908245950482) (lf 963883575726997582) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 104576584825608357357895706) (lf 7748434233061047418900) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3244301)) (node (node (lf 12550643867) (lf 819749693805658152) (lf 12550643867) (lf 12550643867)) (node (lf 103916399583387) (lf 1004393987374891044) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990851) (lf 107763146260516) (lf 1990851) (lf 1990851)) (lf 3391829)) (node (node (lf 15100813469) (lf 1080981565829988392) (lf 15100813469) (lf 15100813469)) (node (lf 1153027620231119008) (lf 122609104093258) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990771) (lf 8117540273311982485564) (lf 1990771) (lf 1990771)) (lf 107212853379100))) (node (node (node (lf 11208417415) (lf 864776894657298448) (lf 11208417415) (lf 11208417415)) (node (lf 103915460059301) (lf 1008923970718318644) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728595) (lf 8117540244724680163336) (lf 1728595) (lf 1728595)) (lf 1139548161054572732)) (node (node (lf 14161436819) (lf 131948912214032) (lf 14161436819) (lf 14161436819)) (node (lf 64325524299827) (lf 9298167937122211463254) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398294557) (lf 990899680093896724) (lf 51133398294557) (lf 51133398294557)) (lf 3195173)) (node (node (lf 85837127663780156267462668) (lf 927837185984806952) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33539064504349) (lf 860285396503117862) (lf 33539064504349) (lf 33539064504349)) (node (lf 1958119) (lf 846770195682263082) (lf 1958119) (lf 1958119)) (lf 3162467)) (node (node (lf 88255274378863047984037892) (lf 1135001672419278892) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118211393151111) (lf 1004421477447696454) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727329415253) (lf 990910678431400024) (lf 68727329415253) (lf 68727329415253)) (lf 13086916648))) (node (node (node (lf 10403029131) (lf 94561490010128) (lf 10403029131) (lf 10403029131)) (node (lf 131403384938639) (lf 102260219117626) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672078421) (lf 9002812825677532119052) (lf 64327672078421) (lf 64327672078421)) (lf 2023663)) (node (node (lf 14429642899) (lf 1080949679992406044) (lf 14429642899) (lf 14429642899)) (node (lf 1499191) (lf 122604674187272) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 882796797435887652) (lf 778327) (lf 778327)) (lf 3424565)) (node (node (lf 8117288054694580748428) (lf 131948911951912) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557187741) (lf 1004406082942500914) (lf 106115557187741) (lf 106115557187741)) (node (lf 7181262891) (lf 972885283597647922) (lf 7181262891) (lf 7181262891)) (lf 3187075)) (node (node (lf 1035923583015338118) (lf 1135001672419541036) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175328513094792527882) (lf 122610042896472) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023607) (lf 9002984000946279481426) (lf 2023607) (lf 2023607)) (lf 1080971124630487086))))) (node (node (node (node (node (lf 155659) (lf 117660831105076) (lf 155659) (lf 155659)) (node (lf 22542605918217) (lf 9298167914032467279916) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832771275) (lf 6051162634893771505672) (lf 14832771275) (lf 14832771275)) (lf 16577650871)) (node (node (lf 11476885643) (lf 94563637493776) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 9298239979323086733370) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106587207) (lf 846753703007846412) (lf 48934106587207) (lf 48934106587207)) (lf 9445859000902036996286)) (node (node (lf 12416376981) (lf 783712100559470620) (lf 12416376981) (lf 12416376981)) (node (lf 101717107859607) (lf 860288693293219852) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827023) (lf 8117333094534983532580) (lf 1827023) (lf 1827023)) (lf 3277113)) (node (node (lf 270363) (lf 1080963973643681832) (lf 270363) (lf 270363)) (node (lf 106115557073053) (lf 1004417078058942514) (lf 106115557073053) (lf 106115557073053)) (node (lf 15772246187) (lf 9002947954557074407474) (lf 15772246187) (lf 15772246187)) (lf 3359103))) (node (node (node (lf 872488965) (lf 1008913531800387648) (lf 872488965) (lf 872488965)) (node (lf 102816082649227) (lf 102259413696564) (lf 102816082649227) (lf 102816082649227)) (node (lf 61028331806791) (lf 7969732104954111623176) (lf 61028331806791) (lf 61028331806791)) (lf 8255135803)) (node (node (lf 3154255887) (lf 119852807651344) (lf 3154255887) (lf 3154255887)) (node (lf 7583670289) (lf 9298239982621621616704) (lf 7583670289) (lf 7583670289)) (node (lf 53332287348821) (lf 882795696850501652) (lf 53332287348821) (lf 53332287348821)) (lf 17248952513)) (node (node (lf 972865490509791368) (lf 1134992876326420508) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12953526455) (lf 107764958527508) (lf 12953526455) (lf 12953526455)) (node (lf 1892581) (lf 9002839860469435924516) (lf 1892581) (lf 1892581)) (lf 3424585)) (node (node (lf 1826959) (lf 123151745351720) (lf 1826959) (lf 1826959)) (node (lf 1564855) (lf 122608701374524) (lf 1564855) (lf 1564855)) (node (lf 16175194287) (lf 7748569360841078079544) (lf 16175194287) (lf 16175194287)) (lf 107215269134352))) (node (node (node (lf 7231862348606289805445) (lf 131954482479188) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403964941) (lf 123151745351732) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412305) (lf 891820487486259208) (lf 53331750412305) (lf 53331750412305)) (lf 114852675792889672121417788)) (node (node (lf 3422724115) (lf 119852807815184) (lf 3422724115) (lf 3422724115)) (node (lf 837769598262853778) (lf 8265123242996786741326) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733373595) (lf 7453313349478921994260) (lf 121510733373595) (lf 121510733373595)) (lf 3277077)) (node (node (lf 14698111115) (lf 94563637493800) (lf 14698111115) (lf 14698111115)) (node (lf 138001260044443) (lf 107764958658596) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852564517) (lf 7969930278730879074340) (lf 7852564517) (lf 7852564517)) (lf 3359067)) (node (node (lf 319523) (lf 1080987063388209192) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 118760410701912) (lf 1614019) (lf 1614019)) (node (lf 7718199347) (lf 1098987173883838534) (lf 7718199347) (lf 7718199347)) (lf 94568939094056))) (node (node (node (lf 9740061023700435124228) (lf 102258474024976) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 95119165653132) (lf 864791188845625398) (lf 95119165653132) (lf 95119165653132)) (node (lf 1089990970954113218) (lf 6272631652368769122316) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 974959)) (node (node (lf 83418980840616371454885892) (lf 1135030259721961488) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33538930286613) (lf 1004392885984198664) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725718556701) (lf 9002920916466635718676) (lf 68725718556701) (lf 68725718556701)) (lf 3162407)) (node (node (lf 103914386186381) (lf 1080959575597105192) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311925) (lf 122608701194278) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040911015) (lf 882806693980209202) (lf 16040911015) (lf 16040911015)) (lf 3195245)) (node (node (lf 125355399856260) (lf 7600923344060025405484) (lf 125355399856260) (lf 125355399856260)) (node (lf 8486466157489704943750) (lf 122609103372362) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 112434676543674628493180980) (lf 134153572876396) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 878304193461829676)))) (node (node (node (node (lf 1204357) (lf 878307492667850806) (lf 1204357) (lf 1204357)) (node (lf 2751766537) (lf 1080959575597154350) (lf 2751766537) (lf 2751766537)) (node (lf 14832722061) (lf 6051198663690790535176) (lf 14832722061) (lf 14832722061)) (lf 2105589)) (node (node (lf 9887652990688889487364) (lf 95661001654288) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583686701) (lf 1080969471201968192) (lf 7583686701) (lf 7583686701)) (node (lf 103367511432038939215151174) (lf 107761535647756) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8658067521)) (node (node (lf 14564139159) (lf 85767544537116) (lf 14564139159) (lf 14564139159)) (node (lf 9076653869361651925158) (lf 122608700981260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106390194929471084095537184) (lf 882803394505752612) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3522875)) (node (node (lf 1319063) (lf 1135009369000722472) (lf 1319063) (lf 1319063)) (node (lf 864795044787617948) (lf 1098983324385181746) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 13429734148749317144620) (lf 1098976173398786098) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3539327))) (node (node (node (lf 2483134469) (lf 13086916680) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695816810658) (lf 105557948629044) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 114912858300615) (lf 882796795556839432) (lf 114912858300615) (lf 114912858300615)) (lf 16980598971)) (node (node (lf 13892706443) (lf 864793387331960848) (lf 13892706443) (lf 13892706443)) (node (lf 7583834129) (lf 117653516222536) (lf 7583834129) (lf 7583834129)) (node (lf 15101272279) (lf 882796796362145812) (lf 15101272279) (lf 15101272279)) (lf 3293443)) (node (node (lf 972878685320413320) (lf 1134992876326518812) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 33539064487979) (lf 1004417076045676564) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 8117414159328276348964) (lf 1876131) (lf 1876131)) (lf 3359055)) (node (node (lf 4362346525) (lf 1080977167783411752) (lf 4362346525) (lf 4362346525)) (node (lf 4362543137) (lf 1004418178241675324) (lf 4362543137) (lf 4362543137)) (node (lf 16040911023) (lf 936856487249707068) (lf 16040911023) (lf 16040911023)) (lf 117660831105040))) (node (node (node (lf 4765048839) (lf 1135024766928781398) (lf 4765048839) (lf 4765048839)) (node (lf 4094009357) (lf 963883575726948404) (lf 4094009357) (lf 4094009357)) (node (lf 62127843385361) (lf 990899679288590344) (lf 62127843385361) (lf 62127843385361)) (lf 139105067245757)) (node (node (lf 10403094675) (lf 113255335444496) (lf 10403094675) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 981902372551442516) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029609626) (lf 9002839851673342902292) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490077)) (node (node (lf 33537319477269) (lf 1080958476085461032) (lf 33537319477269) (lf 33537319477269)) (node (lf 9224227824150619963546) (lf 1004417077119418404) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443547845) (lf 8117540260117842952228) (lf 16443547845) (lf 16443547845)) (lf 3375457)) (node (node (lf 1368227) (lf 8855220876281263800364) (lf 1368227) (lf 1368227)) (node (lf 125357547602052) (lf 13154902124) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443662515) (lf 990906280384888912) (lf 16443662515) (lf 16443662515)) (lf 4496719912))) (node (node (node (lf 1006739467) (lf 5637472272) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 1008906378532257846) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 7674584201973245181964) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2105583)) (node (node (lf 1237015) (lf 85765396955164) (lf 1237015) (lf 1237015)) (node (lf 64325255864341) (lf 1004406080123928584) (lf 64325255864341) (lf 64325255864341)) (node (lf 16980386013) (lf 9002947938064399990804) (lf 16980386013) (lf 16980386013)) (lf 3309867)) (node (node (lf 103914654638221) (lf 105557411659816) (lf 103914654638221) (lf 103914654638221)) (node (lf 33538661785629) (lf 1098983323579875366) (lf 33538661785629) (lf 33538661785629)) (node (lf 1974503) (lf 9002839868166017318962) (lf 1974503) (lf 1974503)) (lf 3285391)) (node (node (lf 56628540203047) (lf 8265006130714777223212) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852041) (lf 1004423677142073424) (lf 48933703852041) (lf 48933703852041)) (node (lf 138554908754148) (lf 8117513262709334491216) (lf 138554908754148) (lf 138554908754148)) (lf 981891932693938220)))) (node (node (node (node (lf 1204359) (lf 107214866546746) (lf 1204359) (lf 1204359)) (node (lf 90068884532267570048622626) (lf 7600923345159537033262) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 14832672909) (lf 7674512142180183867400) (lf 14832672909) (lf 14832672909)) (lf 2105561)) (node (node (lf 95118293049483) (lf 95663149137936) (lf 95118293049483) (lf 95118293049483)) (node (lf 4362461201) (lf 963875879145603136) (lf 4362461201) (lf 4362461201)) (node (lf 119311441649815) (lf 7748569336651822268428) (lf 119311441649815) (lf 119311441649815)) (lf 2105597)) (node (node (lf 12416360585) (lf 8855274910680699322396) (lf 12416360585) (lf 12416360585)) (node (lf 1515577) (lf 1099000914021089292) (lf 1515577) (lf 1515577)) (node (lf 9445746397716005126304) (lf 8117369123332002562084) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3408193)) (node (node (lf 1269911) (lf 963875879145439272) (lf 1269911) (lf 1269911)) (node (lf 1135012671898615964) (lf 122608701341752) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1957999) (lf 9002857885863061717048) (lf 1957999) (lf 1957999)) (lf 13086556176))) (node (node (node (lf 11074084997) (lf 131954482479176) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 981890277923356724) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297806) (lf 7674647250169005228040) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16846250171)) (node (node (lf 927837190347636870) (lf 105558753935376) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1466419) (lf 1008926169741606984) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 882803393432010772) (lf 1794139) (lf 1794139)) (lf 3293449)) (node (node (lf 6107389979) (lf 9298239962830412316700) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 122605479493652) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892515) (lf 936856485639094308) (lf 1892515) (lf 1892515)) (lf 3293521)) (node (node (lf 6510092321) (lf 131948912214056) (lf 6510092321) (lf 6510092321)) (node (lf 1153027620231151800) (lf 108864806051910) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584194641) (lf 107764756873276) (lf 7584194641) (lf 7584194641)) (lf 878307490923020316))) (node (node (node (lf 13355786375) (lf 1135030264486920288) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723173) (lf 123151745450036) (lf 59927477723173) (lf 59927477723173)) (node (lf 16174948559) (lf 8117504215927661133832) (lf 16174948559) (lf 16174948559)) (lf 1153060609606975708)) (node (node (lf 14161207443) (lf 117653516222480) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864371) (lf 1135026961187029076) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725987057755) (lf 936856484565352468) (lf 68725987057755) (lf 68725987057755)) (lf 3490079)) (node (node (lf 85837127537679366701088780) (lf 837765192095219752) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35738222026797) (lf 105014367191076) (lf 35738222026797) (lf 35738222026797)) (node (lf 7986798663) (lf 936856485773312038) (lf 7986798663) (lf 7986798663)) (lf 3490145)) (node (node (lf 29140078370853) (lf 963864884029063212) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630687948871) (lf 1004413780866187334) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846315699) (lf 990907379896516690) (lf 16846315699) (lf 16846315699)) (lf 107215269134376))) (node (node (node (lf 2885902347) (lf 131948911853584) (lf 2885902347) (lf 2885902347)) (node (lf 96218744414351) (lf 864793388674187322) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045651) (lf 765688909715030028) (lf 64327672045651) (lf 64327672045651)) (lf 2056431)) (node (node (lf 1499287) (lf 85767544438812) (lf 1499287) (lf 1499287)) (node (lf 64324987297813) (lf 1004418174752014344) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826911) (lf 9003001981259928535060) (lf 1826911) (lf 1826911)) (lf 3162419)) (node (node (lf 121508719730837) (lf 117653515960360) (lf 121508719730837) (lf 121508719730837)) (node (lf 95509714830349899919687724) (lf 1004413778987139114) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7449976939) (lf 891820490304831538) (lf 7449976939) (lf 7449976939)) (lf 3342709)) (node (node (lf 100617059360903) (lf 8043708252224643252268) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 1004423677276291154) (lf 1663051) (lf 1663051)) (node (lf 2023667) (lf 9003002014245277368400) (lf 2023667) (lf 2023667)) (lf 878307492130979886)))) (node (node (node (node (lf 1597579) (lf 927848738507571264) (lf 1597579) (lf 1597579)) (node (lf 96218878664843) (lf 8855301942174068244526) (lf 96218878664843) (lf 96218878664843)) (node (lf 120959836651660) (lf 6789140484234552836104) (lf 120959836651660) (lf 120959836651660)) (lf 2056315)) (node (node (lf 10537246853) (lf 105557411659792) (lf 10537246853) (lf 10537246853)) (node (lf 3020234769) (lf 1135012667535818816) (lf 3020234769) (lf 3020234769)) (node (lf 9076798002144061571222) (lf 9002947933666353479692) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105585)) (node (node (lf 14563942537) (lf 8855301932278463594524) (lf 14563942537) (lf 14563942537)) (node (lf 35737953542185) (lf 1004396185324437524) (lf 35737953542185) (lf 35737953542185)) (node (lf 942181) (lf 7674674287159932289060) (lf 942181) (lf 942181)) (lf 3547567)) (node (node (lf 1237135) (lf 1135012667535654952) (lf 1237135) (lf 1237135)) (node (lf 516151) (lf 1004421476508172344) (lf 516151) (lf 516151)) (node (lf 7449731119) (lf 972885284000301112) (lf 7449731119) (lf 7449731119)) (lf 107214061027344))) (node (node (node (lf 13221601413) (lf 1008919579315667022) (lf 13221601413) (lf 13221601413)) (node (lf 7315234859) (lf 113254932742196) (lf 7315234859) (lf 7315234859)) (node (lf 53331750412361) (lf 7674674271766769500168) (lf 53331750412361) (lf 53331750412361)) (lf 68727329366109)) (node (node (lf 5435957257) (lf 1080969471201902608) (lf 5435957257) (lf 5435957257)) (node (lf 92487031319405306755432466) (lf 981897974504915022) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104576584825607806998102042) (lf 7969795161945964691476) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3293453)) (node (node (lf 14698127515) (lf 837764092583575592) (lf 14698127515) (lf 14698127515)) (node (lf 138001394393259) (lf 1004400584444756004) (lf 138001394393259) (lf 138001394393259)) (node (lf 8929278100447367282850) (lf 1098986072224727076) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359063)) (node (node (lf 1581217) (lf 1135024762163740712) (lf 1581217) (lf 1581217)) (node (lf 1597507) (lf 114362364190800) (lf 1597507) (lf 1597507)) (node (lf 7852679251) (lf 9003002003250161090620) (lf 7852679251) (lf 7852679251)) (lf 963877533110681628))) (node (node (node (lf 13355901063) (lf 94560953106448) (lf 13355901063) (lf 13355901063)) (node (lf 95119232770189) (lf 1008926169741606964) (lf 95119232770189) (lf 95119232770189)) (node (lf 50033618231379) (lf 6789068428839538032652) (lf 50033618231379) (lf 50033618231379)) (lf 1153060609204125884)) (node (node (lf 1220629) (lf 138546787287056) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 9298167939321234718810) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725718605853) (lf 107762072518676) (lf 68725718605853) (lf 68725718605853)) (lf 3227941)) (node (node (lf 85837127663781805736230924) (lf 95663149137960) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860085) (lf 860288695038050342) (lf 68723570860085) (lf 68723570860085)) (node (lf 2023655) (lf 936856486041747498) (lf 2023655) (lf 2023655)) (lf 3260771)) (node (node (lf 88255274414891845003001860) (lf 7084369473998944649260) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035945575865442498) (lf 1004423676470984774) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68727329169461) (lf 118760410021976) (lf 68727329169461) (lf 68727329169461)) (lf 117660831105064))) (node (node (node (lf 11476770955) (lf 819749693805658128) (lf 11476770955) (lf 11476770955)) (node (lf 855780147877691534) (lf 981886979388637242) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133264076821) (lf 6936804511016068513804) (lf 51133264076821) (lf 51133264076821)) (lf 2023647)) (node (node (lf 12282159239) (lf 1134992876326158364) (lf 12282159239) (lf 12282159239)) (node (lf 31339772796967) (lf 1099000913752653832) (lf 31339772796967) (lf 31339772796967)) (node (lf 778319) (lf 7674593222366639472676) (lf 778319) (lf 778319)) (lf 3506485)) (node (node (lf 8117414157133615939732) (lf 138546787024936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139101174472891) (lf 107764958773298) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040943819) (lf 1098986073164251186) (lf 16040943819) (lf 16040943819)) (lf 3219847)) (node (node (lf 1035927981061849222) (lf 8043744281021662281772) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175328519691862294538) (lf 1099000919121363032) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880279) (lf 9003002015344788996178) (lf 16577880279) (lf 16577880279)) (lf 107215269134388))))))
set_option maxRecDepth 524288 in
private def p21369 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aae35580088d9b06c427c85110ea21e0c366813302b21e0431286450e9e1e2438482e3066b0e7419a4337873a0cda25fc4fb097d12ee27d84ba891f13f4247449189fa1242249c4fd092510b627f842c885713fc21543ff87860ffa231c3c508c5143e27c850e8a1713e4285450d89f214321e7c1b71da90ef61e383ce8387070c1de4eb9839e3ae274dc5051d353b060e88ec09d5f0e947574ebb879a3aea744c54b1d11078e0e681e288df17642374e4d8a8a3932720c1d31c8139861ce8e6083cb07340f243db87820f6a719c3a91c653ba62a58e2085030ea4140428787520a1a0f3c1cd03cd10ee283843a845b0744116423183a208c2117c1d1045d132628184c888070f2c2014e1183a6384221ac507086910ce28384328873141c21c430f874e0c3a189c3a706250c561d3831488cf0f342334351874a0d421a5c3a506950d261d2834883ff073c0ff41fb839e07ea100c1cf040108ce0e88232858f074c16342cb83a60b2a234c3cd08d107e60e781f887cb0f241f244a38a0a128a250c5050941127e282849e861b0e9c1864311874e0c42167c1d3059d0b260e982c8859b074c166423583a208d21f1c3c907c50f7e1e483de87c30f241f0446d879a11b224dc50509351276282849c876f0e8c1db43b987460ee21dac3a30769145628085149c27169470944d18a061342266c5030999132e28184ca899f140c26745178a02145a1f3c3c907cd3b5e1948ed69d6f0f3475b4ee78aa239fa2a9c1cd0aa53a360dd8e8c830b074c0c24e45874e39122cac1cf0b291b5636a818a8d931d3436480e48e071dec3814ee5827a05ea771c1bf07753b8674987749dbf016476e81fc84fb1a1c13e81a887cf01842b683e69dbb02c405680229db7004c2968e1e9db314d400d81fc9daf0e9c2fe80f706213b5627c86950a1d3b4e14f82a1117d35666ac8473090233626accdd508f6336a235c3cd08d532be6ac8481195d3b460d7835902660562767c47b1bad1b4638f86d09d9b04dc313845f0975144e27c8512879f00e41e74ecb8b46168429f4ec999c2378423a8dda9d8f19b433a865688d7176423540978276025c0bd4ec58d321962235c0dd08d53b0e34c8e5d1d6a14fa760c3cb0b0e14fa1a6c3a506993afe0c6819702491bc638986f09d7b06540d181249d77034c2364eb980aa07fa75bc5030a0a119a75ac56b0ace1a1a759c21d06950af60e582bc9d6306e40924eaf8c5e0d3272ec6991cb93ab61e6846a8d6f1d3435b4eab81ee0c4a754c3c90ac20f8a753c1cf0ac607ea1a7c3a5069d3a961d2862f069d3a8e09e8180850b0ea41424ea1874606ec1da4e9f85021aa62d785ab0a7d0ef635483bc981302f405f8c089d3b1a2c3224e9b81f2127a74cc18d032e049a0f4c1cd04c607a274bc18d032e04b22a9c553008a079a74ac0c900620bdc23d8e3d0d8f1b1c0724e938e9a1b220f1c03d03c507a601e81e89c2b15b470a4e9181c60562747c6a903860eea746c38b0d3a0eea745c68f07651cee2a1873a9d13153469e4e878b82120406380e5057a1bdc3624e859cda1a5c3434e838792141c28283e69d03183430c868680f301e410c46f78efa1bda73fc1cd0082079a73ec29505562242097cdd10a86374a095c12b031e04ba237c0dd08dd0c0e1cf83029cf7153470f4e79807a387a73bc023027206a273ac4f90a22055c739c7511ce31e0c3664e6f81f204b2736c62b0c5214fa0fec1cf03f938560e78e149cd70e8c3518327077939a61d183bc886f141c05a84369ccf1c6c3abc7590ead39961c486589cc700ec06680229cc3189c09b83349cbf0e9431b8e5d8b421a1a0c2c5d901ba0b2a0c1c183031a06121edc55b009e0f6a72dc1dd00d21ad636e877f0d6939662d385ba9caf18bc3434e5583ba1644729c7690dbd394601380bb011d393e31f84830bcd39360e2802f04b20782725c5790b1d39260dc812882d702940b0816b03511da63bc876882df05bc0524e478c82179a722c60702060c42395c72b0efa1b6a721c111020a06a2720c5d70c720b3271fc47b0192039a71ec54705ee0782363c6e10ede1b1a71dc6090c1e1a1a71cc153012938de22b8e358b4a16ea719c5a7050907962a681e49c6301fc05245198a021462717c60b0c2e1a1a2cac563060e01740ff45918b2a14742c84e2d820e06a2066c0cf019a06a221bc5b1086d0a0e1d482828cbf141c2d8843a8cbb1974335865e9c5712d40964e0f83a6383a714c507086d1c8e3a687229c4f1df439546eb8efa1baa001c003000215ec10c473b8c82164a37cc0f903511ab6356873a8dd31ba43bf86f89c4b164c395877d0ec91cb63bf86e884ff0ea413f46b18d621cb2711c6e90efe1bb2373c77d0dcd38861e383ce9c3f07340f44e1d81a603b270dc7550d871dc43614e1981fa040401140fb81fe03ec0114e1781ea03cc01143bb87460eea70ac06103fd384e2818457080210da708c0d1059531de126824b047231da707c0d10b9e0b2a705c1b901ee04b20eec1c503b938267058e091c1e34cc1698d749c17382c17482d105ca3462707c2d705da3432706c7fd10521e9c703c29b0fed1ff670387fd052e1ed2704ce091c17382c16e82f31a15382e69382d91add382668d8d6505c2365a703c299055e1e7a702c03b01d9301e014802d0062301a701c1b70765) (q (ReplayFast.packedGroup 6 0x2d745b58b6f0b8217925b5c6131f152d8e1d283a7059216f42e785e516dd030e1d283a70186031c1638b5c95d33de459d8ae9041e0e9c1d281931f1a0e8c7c581a1024e3d3c5ae8ae90c262dbc2e08f791676151c0158b69155625b44b781df0dc21dbc2f285e108fa18f41ad8b6b16c605dc1c94f8d8c363e2e0d0819316ca152c7c4ce211f0a010c0924f8792ea0c745194f858a960ef27c1c5cd1d753de67458f790342064c30d854d1dde049a7bcce8b0342064c5afc54d03ce00dc0924aab95562d745af8b3b1ef22dbc1718e8b16352d7e5558b5d05a60b845568b5e9ef32aac5ae81a103263b9c2a88b1b03ce0b5401b8b5f1ea718540934ab9806e15440f34aab874a0e9c5554aad8c262dba555c2c9058e3d3c29585cf001e2c6c0f38b6f05ee2cea53ac3670735289e0c881991ea523264648a2f06b6289a464c35f06ce29d2380c35b01e217d415c831906060e6c380871491872ab44618aab08922322461c451088a230a556c8cb155a111c55c4f5983a2073c14045d38bae174a3a2ccc91b520bdc68f41d98062076239fc08500f6106a399c1b501523d64289466381521d1439f87330e9e10ac3318f78876b06fc1da4f81829218e42664f498d1a3d227bfc6a10c393a961c18ea49efb13bc34d83830cb53dee34684d70a213de60da844d0a251c36381870c8e171c2c3b14f7789ca26e23c2c3610f09398e03f81d11cc53dd626f84dd15b13dce129824d18d13dc6641824b1a49036e08184a281af036c06b81a89edf137c1ff4f6d874a04f40d44f6b827a0d3a7b4c66b0b7510e62d880b508713d0e0788f429ecf3d3c7044f658e161c5a757c13d1d5d3d8e05881f705093d8601980a49eb73d6c0a182c69e8b16c47a24f5b830a3d6c1644f5f8a5607a27aec58504653d6e2eb84cc9eb310a47abc7330ea93d5605183811d450c36186860105993d4e051817a9ea30ae47304f4f81a20b1a7a6c10309413d2e07c84a09e93143c74ace950c893d1e76e828489970f341e584ca9e8b02d41424f438bea0c0a786cf0d0e613d06368815a8f0b04cc312878502b538c601d8e309e7f00ec05246cd89ca1b3279ec39d0e121acc19a80ef056e0c4279dc56d00c20f9278bc37b1e2d3b2605a8ec89e731abc3774f27874a3c9a79bc03500a6008a79ac0f702513cce3a487509e631a6472c4f2f8cee3bf2160c1f70582008a19bc133066d04e609c813b00450cde1b083369e5b19b433a865a9e571b043b64f298bfe1a1a793c633069a174e2e986869e4b06ec35383ba9e47010470f4f218e361d5c2894f1f8b0a08d278ec21d1dfa0664752459d86c2167278dc4e50d1a144278cc69d1dc53c5e771821d0cd619bc1a781991df90cde31283369e2b153c71046f98a0a1be2789c7730e2d3c4639487549e1f03ac07480229e1b1d0c2494f0b84fe0a142d582329e13067c0924f0788b23962782c1c10a29145e22c85169e0703ec1894f01815610aa701c63909a1191e25585f387a617d407884928b3b1894099839d09ca1a340d884f90e9e1d443848e710ee60cdc19a815902b6191c3228e0300e215ec2e080c70b1e1d9437586f70eba086415e85f30b3a1d7a77fc63302820b141a84efd843a0a0a3c2c6470da31b443c24efb8322067c0934ef980aa07f277bc56303f9145e0e085169deb16642144ef39ca6164a778c67d09413bbe01b81e69ddb399c2884eeb8b320f4c2154edf87a60fca76ac05300d93b4e09a862308be12ea766c5a705053b262d882829d8700dc7434eb38ac63ae20f1c26303c53aae31184ba9d3f067c0964e958ee61d420e1c3a303851bc637886d89d170104743c54d03cd39f6359874e80a7014402981a89ceb062c3b045258ede149272ec68d09ca143a727c5a705011c3e387875a9c7b03742ec82cc9c73002c00b80ec9c0719142a186469ab3073c761427d875209f20b5c03b02d51e3e1d38eaa8f1b0ea474f478b83963a1a3c4c1b11ce91e1e0e78ede8f0735647644781805a38e23bfc5431c9d1df614e8ed28ef713ec766462b8c5639723bcc3a91d651dc61568e7c87370e6c7454759838a3a5203cc57d00f11d360188e3c82df00cc0b74735806601b215dc1cb057507660e281d8842f072410b421b8392086a10cc1c90431144627c851083e7071c0f941f5838e07d20f8c1c703e10ff61e183fc86670e7419941df838a077a0edc1c503b507860e281e0857f072c15f471f8736380a1d9c39b076511861e2846087b30f041ec44bd89f612f2214c4ff08511b4e38f86d28e3b1c7c38e470f8e3e1c3a0c5c75903151b3e3ac86ce8e271d6439a40098e260022372c7130dc91b0638986c08d731c4c35c46af8e9a1aba39bc74d0e6d1afe3a686be8e671dc439947298ee21ca237ec77b0df91d0e3bd87428e4f1dec39347738f061e023a4c7830e911cf63c1873c8e171e0c385475f8f121d7a359c7890d651d1e3c487468e7f1e2439f472f8f121cba384c7890e111c063c487008edf1dbc3b947118ede1c42383c76f0e0d1bd63bc86f48d7b1de435e47058efe1c12379c77f0de51d763be875c8d571df435547398efa1ce2334c78f0cd11d8e3c586688ec31e34334475f8f0e19a2292c75f0a491d763ae85248db31d8c29246d78ec214920c5c6d703151b4e36c818a8d671b4c0c540098d660022357c6af0011) (ReplayFast.packedGroup 6 0x3c2c1164f4d80822ade0bb80ec9553033407648e18c0e3d32469c55d0abe1a1a468c07f00f60a0a463c8d1156e231c2238aa89187234c46148d191a211342218ac691a3238421f88d0959719f433b85db1d95239662683eb1b8523560cb818f02f9234e46a88d30886113c56548d391aa234c22088e49ff715fc20148d5889a112c21f88d49ff315941f14ff78d0a19f4282810109423fd602d81a8952b2a542218a8c9fe73fcc16f82f71b0d3fce67782e11975338e7f982e105be338a7f9ccb905ee36027f8c2070d6a019a7f7c5d305993fb66758d4905ee37da7f5c5a90a7d3fa605484490b3210aa7f3c07f04653f9633786770cad1dd63518774877306ec1dc4fe388ea12045ea8b9517893f8609a8fda9fbf129c3bd8f330a193f760d881589fb706c40ad4bc780620bdc5e34fd98b820af27c3c2f705c62cfa506ca0d1259288e7c38a229d4b08747524fd788fe11e45fa4e838a0a140c7414b3d8a0a141c59e4fd5834606540934fd381a203b27e8c00b1c413f3e0b98f3e81cb032423a80e49f9b005c1654fcb806203927e3c5050a0e2e641f38b609f8b01fc11847258e4a0b4c1728b7c8e4b2e4c16c8b7a8d731ae43924ac9957e138456440818a06141c040840297f32f9c25c8bf89f83117c5604fbf88222f6260ec1770a02140c60e4fbd82362d0259ecb3d07ce2d2a73ac5050a0639d25b8c5050a0e2dc41f38be08c2b2db41f38bde877b153c1de86149dc3173c71fc0d105990de62e78378978f16fc5e38e3e9d0711a475b80170a663a0a608c263182139e631f8ad69ceb11a475b800f0a56388230ac6151d79395e2828507142124be2808503125e2b5c26c8ad89c8f140c2838e258116161c2014c1d8caa13d2608c5511cf1303e282850308dd2f1e77085e6962b14142818b14972b173475b4b1581a611a2237c3cd08dd2c1617b81de9423015c1f04a0d925e24ae26b892a941318e40a4834e8eeb06fc1958e688e231a6472b46e9809e07d236cc56304e91a4e34982e105c6303a349cc1105ee30722e2c425119d132631684c88b870e34136457581760252291c0b907fb01cc047410f8242043c0d4437986720b321bbc0730af20ff215fc2f51c8e05443ba8e931c7d09d618281fe840b18bc32c41f3860a0b2a06dc60701b507be03985791c4a0ff20a7cb4708c6030c0a78b7f161a2c9c10d803105be031c5ba81ef178e09d4102827103e50aee37b86da840b030c1028207172a048c57841f385761b6c0ef851f0a360af437481f285771b9c37b852284eb2d1c13a8bc7161a118c5bf80c305fe2e5415d82bf0c2a2f4a15fc0c304362dd40e38483179605e415f82370e9a1b6c3758079081e2eea15fc3a507460e3a15dc0c3161a086c7de4275961a09d42318b7f05be3f120f7cb0d08c62dfc59382df075207bc5068275843609ce5ba8271018507be593848108fe2f4c0f78bca843709845b741ef874a0e8c0bc86550725053e5d28b4708c6064c0cd814f160a05ec16c81ef04da0e941d189d113a60d6448041ef84ae2c520a7cb47164e118c5bf82d901860e941d4814f14122dd20a7c0c700620b647d28fbf17762f3c2ba85290a720f0c2a28fc10db61b9437b81ef0c7a053a0f7c0c3038e0ea42f78bd30b82190436c82bd03de28420a7c03105b22b842a282571f821b6c37086df0dd61bdc3888769029e2dd47e38fbe829f031c0618399065e15ec10b821b057e0ddc1bc82bb0b1a09d413980770b861714349814f060239d27e0cfc101853f261ad89d294130cbc1388a089f8f15d42c9452383e6148c15e446388c62c6c5a34fc5875228327d6c6e703e9118e15b84630a8e3eb27c9c3a5074e3e4a7cdc01d058d118e7e18b0d08c62c9a363c47b01921b1a231c0311f362f0c15b80c304063f1411b81dd0dbe1da42318b7504c23efc5d28bcf0aea0bc42c986431796030c10184151f7216dc5df4e4788f616fc72344638186080c01882b71f362f0c7e2823703ba1b843b786e31d261b6c39c86eb0192071c138807917763f1c17b847b0b7e38fc2f3846309be103c5e54fc7856e3eb27e2cb6f16ea08e43ac8fac9f870e941d38f4e9f83080c0ef4fbf874a0ea47d54fbd84e22dd27ddc25903b93ee60ed8fb79ca6163a7cbc0b91f2e07727dac20f03b93ece578802716193ec614682a3143d030e1d380c307523a9a7d7c1a1032604b2391c07100e62dd47d28bba8daf1c8c36b493992720a5c4a04fad874a0e9c5e98f9316fd3eae03f82349f5305e41324fa780e2023a7d2c3a507521c862c3808b04691ab635687208d6b1ad40ee4fa38ada01841004fa1802a08027cec0731f393e7e02b83e49f3b1b8c35f80929f370e941d38f9981ba17641674f978d7a023a5b7c3a507522dba7cac1a1032604927c9c5cf059128b61ac8a2c9f2302e40474f8f8c2204b235ec6bd0dbd3e360218f149f17023c00280669f13010c7744f7982ea3812484c90b12120d6c4894b6f80fe08b25aec03116b92dae2a581a103263e225b4c49516cb15841f24b638b8e032c2304b5d8d8e077a59dc1e10bca1dbc3704b1b874a0e9c16482c70a562ba600781e6955b010c71040c39ef22cec7c58f8d16d22ba408b8b1b16ba030c2a38aac96bb12045b28b6f1557153c1de40c39f162ba408b8b1b01863de459d803115560394749877516c6))) (q (ReplayFast.packedGroup 6 0x14660e084b50d421462830ca5914660abc452505f8ac215ca82ec20f1a013dd606480c71af531d61e48c749e0323cc4cf8361131124de1ad89369d5f272426f88fa978f151c5e342bf805a0afa682c59f1e0134062a28f748adb15b46804c6b870a3aba364c0c90d91159e2b38c6a98eb159429f4c6d8aba152c2b9424798da09641238d0498db31d41228c6ca0b7015c7fc491d9536247426c8a98a0af015482b4c8b88f6322a378c76d0b2115f62b381fa80f315f43788078a0b315742a685729bff11d423f8dfe99e7120423e847319e507360e881cd04c9415e2b381fca0ab369423d8d9c98973054628847b1895179e2e085e6a09f34e4653847b1a7d3fde1ef8ff9209a413c2618ff6a0a709e481250519c2e04b2827cff9209a005c2364ef384b23bca06ec5d901b911a606b8468a09b19f42b2810120593f7609a84d91fb91cae121872aa097087409e8381069d1c3e78d870f066d0cd60c48334a08b411445150498946208a544c447151130266048c81017230fa823c4431575411621f88a0a08738f406d4a7986ce29e242dc85b10ba0d84457504186ba0d7c490503f8f661fec14b882690b70d6c1b6885aa07b0bc4677503b836e144a53cc35f14f1386e70d851081bb037423650399a6e0bb46e950378726099254ac44d152940d60e085188d6b1ad40354f11952a22f21f9cf1107e540ce6c382d91a9935c66968d7105c236ea48fc5cf059524464888a3b14f20d7448f50318cee09841a6902e9cb700ac72d502f8b0208d2472c8e51b9940b62b283de9adf0b6c6b7502b954e247c1b08a789acb365c66182e31ac90a2e49c828a92330d541b28367123140460e881cd04cd2446808891106b228aa808c36506aa245a100c6850cee1a0c337820080fb01f403d81a885430a8480850298016003405b502790ea10fc436405b80b60f8a812c5810461133615c8f4288cb11942665023810e06a2100ceb504013dce11f8d029ee33dcc7b850218cee19bc32c4cff8eea21ea389c7130e3530ce619820f19fd3d5e21f83d31eae144a805c55d0ae53d5e7ab8f008da302ac21f86d09fe7338c0c383eb0a49356622c8518986b083c61a4c7789c231da18ac6850cee1a0c33e8ecb1ab207440e9831481ff0c4418780ff03f90c567f9831482b3139c0ac4ff3832e0d427f8c1cf03a60c3a7f5c5811f891d8e3a487629fb716b47f54e778bd6195a70cc3731205126e70b8e768203127c24d810107c524e61e683c909351fce25586d08fe31fc43f9853e851738642504289a026169c3ba828b12720a227a6c0d11e993c3605b81a885171dd480985a7051512162ef80e3090930ae615850c9953020c11846d181e232a20acc6450da20562654c3d30bea32a263bc3671ccd273622e80da847b31dc11e487b92720a2c144c87b053a0a24448487b91060a4443d428b9272217c430828b10d124e649c829f05520a4c4e6493992720a8c14689589ddb040c18a449181e21242671cff31a9a32ac1718d12985739cc7ed4187830e30aa150d00b05423fc2654cf0d085527c6272836d1ccd273e34a8eed0e3d222e348850a8a4b338c654428f8a4a179a04ac28f012a222c4e789f0a03f10fc790501d829205042364fdf80963f7a7d6cfad0db51d962078dce80071d943b686eb0dca000c0ee4e1b9c360302374c55b0dd1406e0d7836d07353e9e3a487168e5700bc3498fa68d7b00bc00086938d7a07720c3c1d50d26306416f8c3882bf1cac1ff415d82ba061c0af501982ee107a809c7751fc13fc64a182a710d53f863be8fe11fe11b3634686cc9f630f8c058827e98d734040308c6a9a8721dc43682a5888a21d2147cfb1054a0a9c147889098cf01740ff4987930e0c644be4c1b8426082460d423d98ce08f2654cd4319520b8c688416780fa059a129cd3d04a631b2801d013054e0a3c15088608efb400c3be82a5054e21a280bc4eb0cad40560a483509a0301840fe4c71984e082c680423d9a1208f46384c6784a608fc6334c2b8d2630aa809d01310ee0a2444e5013851a0a7c4b3449780be125c1f2501193520a7c4654fb19f6222fc145889ca007400c3be88769fe327c47f8894ea01f353416b8d129c470ce47f3416782ce02920face2303e9403669d8c2307da34d2790c1b71e41402e4a182ad110940260308ea8a00f251480389429e233c44289500787a62522733c3cf1cce1c7a790c6951e421c7a04ac09505360a644414095939a0abc43d40918d7e0ff2000c09500020242802c0571d51400e151829f13393fc6154888a9fc33f8444182ab10bd3f8615682af1281273e14b89ce93c73f841b3835513c53f864f0835f13e539ee02b83e298d716c47fc443188623fe2127cc6b04a2093c6384c6b98d6094c69840e7808239ea049c0e7000e024a7ecc0c71fb13f361828fcd04e93f7e0158ff09f7315147dc4f698cee3da2160c1d305811f1e26a8fde857f150c15f4575804e15d2331c4430cc51cce22387328d9b0d7c366478b85c61e2a3ccc7c70f313eee26c8fe09eeb00bc7dd4711874a1c42775c4d91ee911062208eea9da713747694ffd848e3ff2800c6a71cd13df63178f7c9e3706c478d4079839201e23a6c1c50e991c7e34a871e8f8f0a4c14687c68f331e5414487989fff0e441cb813d06a12f1e23d8bc69ffb01c42bd82189e17) (q (ReplayFast.packedGroup 6 0x8b42c2834c86ef04d431183768edb17ec24f473d8e7a0a4c14888b68e7b286415488968ddb14e4376473b8ee21cec1498291117d1cee44e82a9143d1cb6136807f04c91b2623a86c88e5703e42fd84b3093d1c8e79d84388e1b03dc63346ef8c0e3bb20a7c14f1a7d1bb6110878c8dd70d7c15c8f510e1a3d0a360c1a9023a0c4235dc57121051ac60ff8ea700b20a0a217c42f07c51aae17082f305ee32d2334c66905be0bc46ba466999aa0b6466045c78bfa41fa0adc13306c2056a2dac6a31dc5164e8218e448b1b14a429c85ee8ab3156443c82af133d156615582ad11811556484891920822452291c03d03cd14761388ffc897b14147944463882a09b2211c5d3059d0ede01a909887331cf43a843778a223ccc25e43318d4e0eda197c389212d0c0658c8f8716b50afe29385330bdd09ce11680832045096e2608466848f415466242438a6214e416680fe8437032c15d85c68433096c634421782ee09b20a7c1d5211a35fc16f8ce080ef17f41884075848e358469e8243191d000e06183a50752185410d8b7504e60afc586846316fe0ddc578820b065e030c1bb8af10416012c15f846316fe2c345e7821b16ea15ec1398615046e2b841d2839907520e8c5a3814f04ca1514001802b02e608640ee8fad072601dc03a86db0ab2155431e86eb0dce163410b81f10b6a0cc418082b90cd2241c50581af0da50dde1bb821b04e60e941d4895704360afc2318b7f04e60e9c1d489550572254a197c263174a0cbc4ab43778186080c2c942bf84361854061808d04ce0afc1058ec315e10afe10d8b75179e09cc7fe86ed0e5a030c3748bb7057e2eec10d8615011a099c34283770a3a10bc802437784362dd45e782731ffa1bbc35f8723011a185411b8af11f663e4215fc21b16ea2f3c1398ffd0dde1ac435f808d0c2a08dc1bb8423200a2bc47d985228437086c58682bf01722bc42c9821b161a0afc05c8af10d761aac1d483a50e422eec5e780c31a021b6c3738e270dd20ddc5db842320090afe15f86bb8186082c101859315e11aae06183a707461aac149829103da22b2355c21b161a0afc14d80b915e22f3c10d8b0d0c2a08dc1d483a50e422eec2bc83c30b273b0c5a343c38a8a3edc68042bf84362c341d483a50e422eec30a8237179e0afc5a38d01005e024604886e2857f0ea41d2872117762f3c10d8b0d0af2185411b825d174a0afc5bf8ec31f660f0c1fe8bd30d821db439d42bf874a0e9c7cc8f931f862f0c5e982bf164d0f0e1d483a50e422eec5e7821b161a1c8c1e18615046e030c0e38af11f66012c1fe86bb1c4e1aac1ff80cb018e12dc5e18f83164d086e061861504be2d1c101821b174a02342318b7f05b208dc5e7854503b61b7c3b483a9074a1c845dd85791f72164c2db8643177e10545e5461587520e8c43d421996ea030c1398203043114762b0854d0ae61a7c2dd4165806a2aa40b28e42811f2f34047855316a9023e28e808f179a1404283841311862fba290c5050a0e051a28ecbcd011e104c34186710b75146e02a8734811f023c57d8f851799023e589808f1806151c28d8be5041e2f347238b79080a1cac05d8bee8a37023c60185471626083c039802f0a423e5a047cb13005e14840e2820f0172146c5ef83c10a922db45f28073179a023c30a86bb0d5614745568b3496db391c5bc872b0a8a300228dc20f0c2a00bc29085050a0e0f9c5b68b8d17ca391c5bc82710a352e3603980b9005e148404786bf0dc6417460046158a0a141c025804d0c2914861268c008a3b03240638b8d181e2fda28dc0710433148428e851b03eb07d410c452183ba3eb436d85210dd608627d6cfad03b942ae2b680b5201142a627281b11e911d0626d877a8b5f1d243a043df875216bc34341478ac20f7a0a1c1470285429e0058ea8a14b03e4851c1b9024d3d067a08644a14315242f7509f8b9a3a6a0a1c1430045380e2d2900a8293052470146318c6218d429f509d8b4a38a22afc55f0bfe14fa84dc6990b7500fe01f8e20a133034c01145c78b8e0af219ac4f30669425e34e83b687ff15e41ff507b896641ea03cc1c900f1273e0db89cea12b00dc849c05500d942461d385fd0d0d423e2b8856f0a7d423684682f705c232da292c6030941061e0c383ed0a493d7619f8f5ca11b329c1718d0ea117174c1644b3b8a8e2cea844c015015a07fc71945d18baa174434350878bfe1a1c2ea84a29bb3337c6f184791bb1421612e81e49ecb3aa42b0805b00c238ca74ac56303fd17262e585c90d0d0cce7b28332973f1a7c72c450b8d1a13842ef86251d2a142a5cecb9f173a06a2841c5f90bee14fa840c0f7038217f476b832902523b847bf507f86521e3a83ec6970cad41ee2fd84a0a0f300fc77449678a6214e4236801707c50a6614c896710ee0a5c4ce507782c609b274cce9902f941d60758ee8853341d4157829910c141d64ac829b10d106f60de84f120e540b679d82850b6240b2839c6a1096a145209dc0eb01d20ea476e81a902763c3a405c7ff055e202a838cf5900463b7402a8284a0df3e1420f506d86be0d9c53b506b87960f1c20f506981ee0492833c3cb078e10627e4c5cd08cd278e299805a93a3278c4e88fc913b9419602b806c866b0e3432e43038e321c543818709066a0c0a78cc3891e31418e2b8856f1cd9) (ReplayFast.packedGroup 6 0xdfc2da453b8a76215a03cc77500f114ee26c88528993354468b82d71a4512761e583cd09910ace0c88ecc854f0a9c26f84e510a10a9e3e184d70f81090607c849c827f17ec49c40c1a12217ec4078823094e03c473e850c80f301e42d987a70a2e207c054826f078e0f2c0ad8827036a111c153841f011a207409f87e901461edc060882b0d1a13942c540c1866e0f2c1e6863d018213643f740c1888e06d4054850d0eaa1b0c06080650bba0acc2c886f30ecd04fe03c815b104e0f2c1e382a70f4e207420f801f00260f3411b80a5029a04fc41286891056208412084d502e6376411b852d003e14ec0098251049a08fc59a83851c3e08cc6834689827e20940468517103e111c0da80a90d1a135c2c5c58b1c3517761e38de28aaf04fc41242a78a2e207c3d3807902b6209c22381b5054e13cc276882b104a3dec3a987270bba155c40e45dd8f4e20742c5c0650fad0a9e2698517103e1e9c03c815b104e111c0da87b7054e3964798868910561fb428842a78f4e105415380b900f2056c413881d0f4e06d428b881f088e11043a98727104e207428b881f0f4e111c2abc3370a2e207c1e68edf095f1cac411444189a6143419bc4ad10410a9e40e87a700360f1c00987d700da0194605415b8d4a3c1a0acc45920cd01e63d387890f6220a41e383cb00f2107c27484f109de20943db882b104204d431187d50d16202c0aac0e30bbe056203cc7890f4e1ec441482a70fd2145c40f80a9011a028c03c882b1efa20543db881d0a2e207c414882102660e7427f83c9079a1ffc1ae80e302aa1b2c39786b3088203bc41184af093901e641487a7054e1fa405187b70f1202343d88517103e09bc1e583cd0d1601e440a8149104a1ffc09a84df0c460dcc7a085df104101e63db88290f4e0efc4108361026618941ce868b0b32112405484ff09ce056c3c28f410d96162c384872f0ebe177419b8ef51fd2155c03c478990521e9c28b881f0892209c0da87cb0f6e1fc43c4882b1e361fb63a88e7109ca0f1c1e583cd0fda106a3c4c8290d22145c40f8449078e0f2c20c841b09a613ac0468825104204d43c480e310151fc628b845a8fdf132441247ed811a056c40a8149104a1ffc1b98fba8fab0dcc40547cb836a20a415387e90a2e207c22483c70796028c3e584d3083d1f2e0518691078e0f2c28887510ee6107c27984ed0ffe20ac41288210c46177c74e835306be09a410e88148f77070483947b1835a1e7e0de87b68a2f16c428b4793902a188c0a488248c8f0f4c32384ab0cc5145e1e483cb016a10ea265c4cb05520a443cf44cb8f2e0a5c3e5424189961f5428b8f2506ae1e4c12087b10f761fbc59a861b078e1fb46f147ef878e37923f6c3c70c823684174880c8fcf006c009806c8f770f1c6ee47b18a7a14b42f7479b879a1caa1abc3cd095a12a4395884a84830f1c1e58419087a1a6432d862f003e14ec3c98f2d06ae12b43d882330cba04fc76d86111b7a24e46a7879b0482095c6b1479b8fde1e6c3f387ed036a1f1a1abc82706ae1ec6051906a86af206c29e852d0a760f1c29a87f106ae36d23c9c13f0a7a14b429d83c70a6a0f2c3c9885109b6215c20f80a30f661fc474682a3104d1e4e09f83c70796138426a8853083e028c3d887ef05463a34412451789961f541e583cd0f86145c27084d50f8a13243e0451789961f0c3ea8793089a12b41e483cb168e37cc6f485170f7610ce2d28432968f132c3e187d5095a0f1c1e48ddd1b8a145c22b87ba8a2f0f4c25987be89971a9428b413f827e132a59ac3c71b690a363d387e9051a1fda3eac7bd20d61f5441087ad01460a8c3f547d59e4a1f5257dc45708651f563d680a3108e0a9c3f5465f816a197a360c3270bfa0c440c78e6a861f17f4187856301fd181e1948f348ad3395c57d83a9168e1f545aa85690d3e1a1c3608b6c8ad315a43038e7b142338547a249e583723db2360ce150c0e1f5459a85850d81221644282a913c91b063ea8b3514220ea472b86c0966b393c85582828d8342ac70a8103166a08cc1a183470d8128b61b685549233155448c8a2c96eb2a6c15488da96ab2bec5a38b5514212db67a2900494233cec7a28a1096ab1f545aa80b520092d567198efd164e38525a3cafb0ac240147cf8f45016a16c475990131dfa2c9a59ac00d20c90cce3128332964f1cac71e8ed696272c4c179866896272c4c65682dd19412c4e16d82f51a312c3610e839304d92bee5868afb0eea1cea586c77505322bee34f87d50b76115c802495b93220a5c4ad4af18e42107a570c965052e266a4c5c3811dc9181e2b486071f3d23d6721817c8d9b23d4366898a954f15a42fd8f9e953b161419f82348fab169482d414fa11a053a3cac7d50f2a0a5c3e44a8780fa3c3249dc96f10c60a5c4a9487d93a621f4154893a926f25d445282a91465245649b8a3b122a22aa53dc975055a229249bc937113e0ab44b7493785560abc43148e991d20aa45534917855622da389d02b0e26245c1b68a868e270d6449b442d8e2610b250fc9af088e271a2f5c5eb0bda14fa50cc3871d410dee1bd8ee0922b0aa44be4907837204ec09448dd91ba241c4db49099b6633442408db8920f0aa454e48bf855a0abc4ca489d86e629ea07ec0fd093d225e33b8280840b1a74102477199c211f466e422d8462)))) (q (q (ReplayFast.packedGroup 6 0x332c59a82f5100903be19481190b8e3b6428b83c9079a036c296801303ce01e41e383c91b3230f468e820f01dd03c62fa80f0826710540bd40a9838213bc8394079866e01e43cb842905561ed203cc0090026006c03c806d02aa132c28b824107620ebc18b813307960f3415487db0e5612d422180a901de1f7c3f187dd0cc6191c28987d10e9e17f4397842b0cce1994249848f0312117c79e86c288531a7c0048013003601e403681550996145c1d883af079a1e5c3d5872b096a084c3d787b307a617741f940798fb210a403c8ed90b8e204418d880288530c7c40143fb8e0a1b721cfc37d0771062e418845f0d11056631783831d8904fe07885af0e8103c622f849081cb06e40bd40c58f52111c228882d0aae20da004c4a5027e03c42528009018a2114072815881e303c40ac40e5895220d2004c00907f6062c3ba80e5082a2e7c81f40e581ca03c4214418b81ca10a40c584ab106e0e7c3d4418b87f6062a214c43307f7002420a851886af06e40bd80a7832e04a2004c0a70011062e4228357106900261fd800901e312ac253882e8013062c07883fb00120adc76b8835094a006c1e3853500260f241e587e303fe106c22b87b300da20fc032900d07a6080c618418b831603c41fd8855095620da20cc3d31a09062e078818b08321fec14d87b2883303c40c58079055e1eca0c5c3fb03160e7e1578336831712ac3d440f187f6002427782b7083212a4269884909e213a476b8519093a1104409845908aa04d4311839f01e21eb4423883b035a1a2c05485990315106627e84ef09e213a441c882f093a110476981350e963b5c28c881108aa0e7c07887a9105a06b405486d287f703940acc1591096146422c884d0f5e0abc14d841882b32104256883081831b3c7ee400981ca056400487bf108213c4214400982b2030425184af091200241fd44af895e129c27987bc895f13cc3e1448990ae129c42440098b6a00241b38809094e1222251c4f1093b1ef425487b8891316d400483671009110642184a91065106603c87f882b303940608441091221040a68419093a056220cc021078e004c20c80ed19a112761b684ef109d122622080c1091216d4004836906da0d6424e88190fd63df4424449d86da12a42778838891303041fd444181ca030421983fb088216d400483651009110625385b500120d944044433908210a61ab883088330f1c1e684751b610fee1e383c9079a36c42438dac831713ec0c586d50ec21d2424441598b6a0022072c4a5027d0306252813f01ca030429e80210a5a056442083fb0bde10a41658329083110a6214843305ee1102230c5fd0c390fee060884109de0fea220c3c9079a36242438d8088670f241e68d15090e3442214c3c9079a32f42438cb881cb12940728429027e201a214c4a50a7a008421482cb100612ac40483290bfa3dfa214c3c707920f346bd84871aed106625283c9079a036c07b8841025207041fdc845095620ba072c0c10a7a00840ac80e505960ca4252801b002601b409540e58c260f1c1e683fb0832121c6878c79196e359c0178f7501ca1b1439c84610a3e08345ae4419878e0f246bb43fb878e0f346bd40c180420f1c00983cd01822adc25740c18a7a14b406043d5833a1a1a1dfc13d06910eb60368154874328b448c43378eea0022146c7e702a905660108013156d055e01585451f6e07720aac3c7189a14b40098155041e079c69d4155878e0f246e1852d0a6a1f64472857308ae04fc077413386a60eb41da800881df1f7c1e987da81c314b429a8572818b1a8478240c18caa17ba053c52d0026079a046cc71040630d200fc6750cd61872004c0791c1a01e43fb87a7014e04cc41583a1078e0f241e583cd0d320554410815909a613cc27584ef0f6e209441381ad026a13ec27c80090836115c40f881d08821d3c39786b3085603bc1e988230a0a128c33a867d018100263d381331056004c00f815909e620842d9808d082a02942198237103e2074099882b09de209c27c84eb104a13ec27987b7026a06b4269815500f21fdc05383a10f220efc1e384410e9e1d4439786b31ce210ac214815707aa0fec06280e100121bc46e84159904204cc415815500f21fdc3d380a707420f1c1e483cb079a12748358159083220940468827087a115c27d81b509aa207c40e828d066e1edc286813518561d3c1a9872f0d663cb421580ef07a64122146c079051912be2528782826714ec09984ae8aaf115c21941338b36209c09987b709a6135c2ab453b8b36209c3d384f9887a114422388290866207a257c1330f6e01e4146859b104e1a343d381b50a221d3c41086690b36209c3d381b500f21fdc34684f90a760e841e383cb079a055420d875f08ae17c440f881d0c4a3d5c257428d81460a32244c4890975189625284a71272208a219c3c9079610ca2cdc1330f3d14ee1e583cd0c4a1e4a0aac0790fee0f241e585970b36167c4148afb103d04ce29d882703621a341e583cd10421aac0a4881502660d8431281550ffd1aae410853b104e0f3441284af0a1f13940d8868d094e3b4c799850e8a7714ec334c8290f4e01e4703453b88b21462153c2a70a761f1227fc6ab0cd109061e483cd09f213f427f883f107a12c412046c38fa605243f0468987960f3440b81491065177621e8e588b17) (q (ReplayFast.packedGroup 6 0xe741d983e713fa3d541c38a8314b62a7c181831f13710c0e54f850515a6296c34a8627036e0c0c538871f0e2a1c2473082b71dad0f9e0c0838d07160eee4f488870552251a1d9c9fb071a2b621cec18106a6134c2808505032a067427b850709ae188c4fd8ac115a2028c7aa838702fa2a0452b8a9b162a0e7409b868f07661bac53785c703d60f9c379848d07760c1436a84271d162cf4170861316e1109e24384250916109c3b184be891b0e740d184f70cfe2e6c1888fc7056e109c246870b1cc11bce282850707ce2c543798bdb17b212e45eb840517711bce282850115a2141c56083d315651b565c4848717050eee1828e8b02362d4c30986d48767140418f89b48303134c0ca819d0a06060405183b30e060eec37989fd09ae27e2379c4e109aa28121ddc19d09a606540c083b30de61c0c388870509c2135433881950a0629841b183bb15451c160ce84d3032a06041d986f30e061c44338870509ae296c1b183bb153d1c162818ad706e22952381c6f3033a134c0ca818101461c0c22f87050e232eb42098ba688bf140428285031402280c22f89fa8e0b0ecc381865b0a020dc438284db14ad1c16280850314bd1c0e37984d3032a06740bf8b1503022fac2098bc48de70ecc2698195033a05fc58a8181014614042fa86f3175e1c4438289fb0e062b62388c5010a06280c56f837114bd1c16280850709b62b3482388e68de70ecc2fa85010a0a140c28386f3158e3f0456246f3876617d428086f311b6110c559470386e2295a379c5f50cb61404281850709b6231a32dc5010a0a140c56e8adf08be2b622fac5070bea135426b8ac3088e237a2fac5030a0e17d42238ac88beb236427088e28767134c33c86710cb50c0e2fa831905720c0c1d946f197562e140b982df16591bb65a684b916a11b5636a8bfe8dbb2d4c7de8b18860314142818b15181e3f2418046d7802a01b236ac2e117151b4e5fd82f716a11b463688b3916320b8459046d19f0e2e4416f8b5a8d9716fc2e08bc5181e2e02362c3290b8e158c77c81fd0256382c71c46458bbe139c32246c386b6399a35dc29705522592359c56d11c115762ae854b1fa20f8a344c775076209bc34446ab85ee32ca354c62d202d1a2e2fd861c826b137c09a46898d121e5414887a48d130ec413782930f2919ae26e81268cd3290c52384a71481017e02f8ff48ccf022c2c382308cc705d413646619a660b8c68640b38166008a32ac961052e21c2325c2a310d504d609a8eab1f4e406a224c43720110a9622482a48123092c05c802b012241721ecc6d707b119262b882410b3e052a318c5451fbd18962b181cf0a92183c71d85c90be3161426643c98ac615ca078c3c901e1002600489068bd700242f545dd80123d1a2d7c0090d7516ae00486ec876f00241db459f801218c22afc0090abd050e00481428b3700248384139801204e22ccc00920c5159600490828277002409d455780123c0a29fc009211d14f600490508a7700247ed431580120c5229bc009159514d60048f0e8a5f0024731452d80121aa2160c0090581145e0048f368a1b00243c344fd80123b2a27dc0090f1913e60048e8489e3002473640fb801203ea26ec0091c2d008e0048022899b002429f436186da406c7898360893700241d488d109363d82265c63f0b2112be13c82670511128e125824d191d06262e08188879b0f3420d43d583360f5206dc47d01b50e861d583a0893b0e0c78e449386a62c4a219c07f0865062e255818a89231a5481d425b8baa096a247c6a71cb1122625a9080877b3e341de40e180fe038222ac00904de0ec476e44418aca3fda219d0311fd50a8611b82a0885712046ff442986aa41021e6c42109da100a0e6c1cd0f320ec21e5c0f920f50ec61d881cf03a2393c29785370ae50f262d7877a827f17d409f43c79ee634c21d8c7750fea1e7415487c8875f36fc69782e11ae50eb62d5828686c3192c3308648866f0d341a485851f890cb65588a7d156a2abc3758a6a854f06440cc817d02fe02741c84299807201b2146c15511c9090600486330c6e423a0c4c2e1167505560778c4707d23122077c3ed07de370206dc4731bad031623e84711bb501e626e84e709c62b7a010c3611479006e39d82988027237445f891710dd002619b800900260abc3d1400980120a34010801b096a004c22580c48037006c00480790519031622787b280f301e41e3861b1b3500863cd80db01de14f401083cd0796052416684b709a6004c03c800910621a242748835018a222c3a98703099a3b5c40840ef80120a3425a88350f36006c004828d106220cc417845f018a01e41e6861b1b4d036e833801b80120a3425a80130b66116c28b87fd066d004e06d8013003601b4004815500f20f1c30d8c3c81b7036c00483cd00c6055439584b501de1f943e887df03121f8a0c5c59f0da106263ec87970c8e155c3ed40ef8036036c29a81ff01de0024031861b02a903be1058079078e3552070c2611eb9036e004801b002603841d685fd06523b5c2e3833707920f3406d8079001214f401084b51db2169c0778835105e0b34401832d18ee062c41c8b9b0e2103be00d801300da03bc2e38ed90b4e12d434f85fd06523b5c07b83a700f214f401083c7079a3ac475e8687059a39043088711067613d415382471b4a) (ReplayFast.packedGroup 6 0x6542a48129091a0c5c040808f0cf2068c0ce867f05a230747f883110626173c7708563099a1b14114834e891b123425c4181862e060226bc04317a912fe2e790a0897312e45ad82ef163112e617582ed167112367c48b4905da2f52245c03501d90b4618b8081011e383c60e8725167e0b445a2447181be0492233c19516bd117e282850707c1109e24383870d5a2d8a1dec3bd17910f9e5a982eb16650ece1d98af907d62fb21edc32b07250c0e1818bb505b22e421dec3ed15e50ece1f683e915e90e7626b88f887173b840be4387890e0f6a181c2e105e62df2147c9d913b6135c4ee42458a061414368846f0da62cc20e5c54705c2179a0c0c1a3032a04b2040c28f0102072c30981eb034e1a0c14282450ce20654734873c810309140e58387030218441818081034619c428081950a0639a448e8129063e00d48498b60870f072c0d181951f1e0c0e30981ca860308a41c7428f848a0204280850311ee26d426c89b2848b072c122847908e20a3c308854f155a2cca151cb85170e10945c1428f848a11c45e48611039509160e58b95178a072c5ca854f048a2ab4598424583962e541de8fd683af010c07641cb8396134c33c86710cad072e04081d7039624ba0ebc5010a0601e40eb84d509b624d20ebc5030a0201e449984e11261072e04085010a06072c495892c8397140428184e509be2b520c0c0810a02140c52b8a5509b2243a040c4d30cf219c4280850303020ecc040848d14ad02060eb818101022fa40e58303046e0bdc0f28b4c810306040e584d3033a06541c3817d013e0c0c11b814d0102103429485391c3e3adc5ea8bc517a22d2431f8bc68303075c0e584d3033a06541c3817d172a060423c8be3081a2f120c0c4d3033a06541c3817d03022e540e583030a0e091414783e70546117c1268bf9010210242c68bf1071622dc2238a928547134c0ce8195070e05f40c08c11048a0a3c0eb8b4d08122d3c284861116a50a3e18181810a020e72122c4d3033a06541c3817d030230440eb8303046e0d4c280863d0b1a02045a68be7051e091452b8b771c461bc20ebc4d3033a06541c3817d0302140c28381d7084e119c1808c1105462afc46c8447169e104c5a4430188ce075c21384d3033a06541c3817d030219e4338850309160c04246ca5509ae195c52d448b83ae109c1fb83030302122c5ad86ed07ce18fc5ac448b89a606740ca838702fa078c0c0446783ae109c1fb84d3033a06541c3817d030219e433885010a06295c56a84b905460c045fd8bf90cae18fc56c43018a0a140c2338f5f0601109e0e584d3033a06541c3817d030211e41d98b9518222d42151c1d707ee134c0ce8195070e05f40c08b9518221bb20ebc3030a02140c21382a309c2136c52f81d713810a8e18181810a02122c151848d14ca075c4e4448d8a020e2c51c81d713350a8e28082a31152075c43a448b8396109c23f818106a61404281850709aa122c47188a707160bac45d88c71e41122e18182a309aa0c0c0c085030916075c4cc81810a060e2c4e2448b94c20e2c51b44278606060421383e7084e072c18181810a020e7422f848b0716296c0eb89b8891728cc0eb899488bf117c15188a488bf0d4c17582df0e3e1c543848e610546237c1c288b0873b236c56c838b0739109e1818501051e295c0eb89b4873b0a8c54d428f8606140c26b845e8397134c0ce8195070e05f418181810a060e740e58b31051e304458c8427165a12e422fca5503ae26ca213ce47163e091459b43e78a06236456b838b05462a62147c38703962cc41ce84d30cf219c42818b39051e2cb425c8b370cae39e2147c38716720e74269819d032a05f433c86710a02102459b8657165e18fc2fa8ad883970e74269819d032a0e1c0be809f060608dc28085050a06141c6078fc908ce3a0c5908b390b7a14e42958b2b0396020470f83c1165a1b4458c8a5314ae2954526854709ae0f5c1fc828e873b134c0ce8195070e05f404f85050a060f9c5988fc907390f9e23b8b391e2a2ca21d9c387073a120c23c8bfb1cea2f521cecb3908ee2cc473a8b28870f0c0c0c08173046e039c1c384d3047a391c556841e870f134c2a5841f1c8e08f2181c38706060ecc26d839d09a619e43388501032a06740be809f0146281c22f8657172a3c545e24387873a0c0c0c08501162a0e1c1c6838b08be276c4f783e717360c7c4a643e78c26186c5fd847d17e90e1e58a818106060ecc26d839d0a02281c32d8a65070e109c5cd83e702362fd21f3c47d07cd109e2808aa5063e27221d9c39d060606042698501032a06742818a0301463d541c3838d02fa297c55083b3063e27021d9c5030a02297c56f85df162a0ecc2388b9b07cf184c5fd43b3834e068c0ca819d07662e743088ba28767140c2808a5f150a0ca408d8f4f14e60ae45c5439d8606060428184e109aa0ecc1f3839d084e28141c38aa2884f0e341c589ec87cf14142818adb071a27fa1d9ca61071a27621cec303094e13540c08353073a0e34281850713ee0ecc80f89f48767140c18f894a873b0c0c25384d509c206041a985030bea3c8418f89c48607060426985010a0a0654281850706062b544fc8abf159e3d541c3838d14fe295454c8ad7036e1c0453689b3063e171c19481eb1f8e0f4c558430383020d4c2698501032a))) (q (ReplayFast.packedGroup 6 0x23e0ce8b0f011e2f540408ec31692151c0c080c10a0e28fc72b8bb90a0a290c1eb88010a0629140d386cb07f21d7436d8e4d17a1060604081811792395c5dc81c900c6030433881950a0e048c0f483d3048a0fd43948755092239a45184245810206045e48e571772048c0f483d303920304283844d114507a604081811cae2ee40e485070a0a0304527843f0102018c338819507ea1ca43aa84911cd228d20d1c5330a5615ca0c0c08f056e020406085050a0e40145dc82a314a6140428384ab07a62b020a6c55b0eb9023e308808f17922e545e28507010240145dc8487018214042828a5d14a612b4334408f955602060a6831701023e2475e408195e606040a681a3042200ac18b80c10102023c28085031d7a3e245ea854703be1b843b786cb0bc218f427a8177174e19045e84181830207a47c68611179107a60a683171d79060625281810299068e0a683170346065423881e916323e245a441ef93a6399c4ed414d829a186c122419d81021054047414d829a07bc0ce8bc883df07a45a980c10102023c0f786e31792105c5888e4d17f907be5f681e916a62be40f786b7041e14845ee804d00560204047806901762c4420b8bc883df07bc290819d07662f720a6c245029a0b443098afe85a3068c0ca812703d22b9c2a380c1162a2bdc2df84730bca1ddc3728af303d22b9c0608081011e105c5718e4d15f90ade5ea8fe308e62ca458a8bc4829b053406085010a0a19a2151c0c114810536040808f07da0fbc0a685211f7d09160d1819508e22c8c7c48b9683d33a2c0f48ebc83df0ef40a641e99d16068c0ca81d78c36049a0e4c0c10a0214142838a5107a629720e2c971019328bc15488a08183030476180c901823a2c7ea41a787822ee2060c0c10193186c064419d81021044047414d8a422ee2060c14d0102023c0d18195038a049c0bb80c1033a07a406880ed0016117c5dc419d829a0204047817703de010c07680d10a422e0a060c14d0102023c0d18195038a049c0bb819d0392069c0f785050a0e0f4406081d70816010c20880ed01a22e445c486d5054611cc55e40c1829a0204047817701be07240d3835303de0b4428085050a062d6c5a882f908e6121c37f8acf15a2030449441d783ae07a60f78b8083af0534040808f03460654093817701920344076800b0db22d9c1de8af3178a0adc35c8386833b05340f78081011e2e2c0ce8b3302ee034407680431791071606481d7038a045c59941c583ae069c064850703d21b441228b3916320f142df81c50a8e401416d8b2b163a013c2ad8b290a0e40145958081011e10442058b37165e2cb42bc83e9084a0f620f4c1170191075e0e481a70a0e1b4c0ce900503ae121c5f082f71695075e0d381c90da611d42828aaf0a0a14045688507157a05341a980c905a2020421f89cf06562a5a0cec1a717fe0bdc5a9414d834e067406481ef0102023c0eb8b5b17222ed41788b3901a209247bc8b17022e2bfc0f484d701da05345ea8411180a2fcc2a280bb0d7907a60eb819d041e2d6a0ebc19d019207a45a282f7164a075c08d8bb083af07a40ce8b4505ee2c94064811703ad0b6e02a86d883af075c23981e90102023c2828aef174e148420b841117522c2c5d684870176235a15bc02b0096081c03541e983ae06741798b4905e60bd458c80c905a202040478417022e1b7423985bc83af06740e48b5117f60bcc5d741c988ba2e5458a8244833b06742a98bd5034f184c064419d8aa6067417a8ba6833b3a2c2a98b2881930b440ce8ba301922e4c17982f516823a2c59140c985a206745d181ef16f6020404780c916820bdc59180d102ee075c5cb40c9a10a0b447618aed03de2dec25c8b230052140c282846f173603242a681e916120f1434181a716e62e8414181c916c2158c1f381e6839301c40e4804b0a3906760d18195033a1844094419d8a920b440f78b7b0b9e074c040808f0cf2068c0ce867f183a383c77084f7062507be16881a3032a07bc16e82db05b20adc3098b411d8604b40f782db05b20b7430882b78a122ce20f7c1ef05be0b8c15b82d1034e068c0ca819d0cfe0c0c1888ba316822e542a88b9b0c222e7423a842716c23a5400581e6884f0b447618aed172a2e6c2908b9907da109a181c1ef05c6037c1818ec30aa62f540d181951ea50c0e06f82b7091907be15b82d1060607bc5918467091b184c36844678d06069c761854d03ca421457281e9091a0a0c58f8b0104e2082c05c886083df0b440f784671d162d0228ecf390a39119e040808f183a07bc2848e8b08ce153c7458b1516a211cc08b8b490b7b2b9c5818081011e141c208840b0a422d3c5a68b4b017617122a7c081011e3a2c20b8b488a133a2c5ad41ef85c202040478c1d02ee14042818509162e13d4040808f183a18f460282590a8a02040478bd50822102c2908bf317d207bc5f045098102023c60e8081011e105c5ea446785a21b72181cb2508ce0c0c7458b4488cf0b443098b9283df10940f742d185a2153473f8466897302047a6808e88cf0c5c0d1846705a112362a68683034e2c74592856304ba079c14183e7801607f2168c48d05a2184425c83e685a312342a483170102023c33c81a3033a19fc1688c1d1fe20c4418985cf1dc213de2b184cd069e184411486c48973129424683170346) (q (ReplayFast.packedGroup 6 0x260a0c5c97712d6254c4bd818b12e50dbe4d289a3094e269a117d089045d0d8e1b1836f06e2248233cc67f06210e5635c867905da33ba14ec29d05ae0bbc65d429d99de0b546c34253837e4002052c0a50eea1df211ec19f0b2a0a12052c775014908e62ca8126814b0a743448239046e21ec1d485a70ade1a7c2b880a5047a1bb4129860b08ce02b41ca8f5d0e1a09dc0dc849a8ddb15c434f856f0c1a0a8c28e839084a70a7411b823910f6029411e85710d3e169c1d486ed1c66124430e85fd1d2a3f4412946ed8322067c058812d025200d403640a58b4e0ea44688fcf014a186c37686ff0de23b32052c5a711a23f3c1d48701014a1bcc76647018322067c0588735024d1bfe058873509fd02960528033025502b61d482850502119c0568f5c8ddb0ea4376828089d313a471246f98d4a07046ac45898b121332379c0e1056d0e562b7851d05460e52378c0e100fe414c23346ed81c2119a372c67d0cde187236ec5610a491b661d281a90b0707a42c143518c660d42368c5850da11b5631c90148da718dc1f346d1867e08ba365c4251d590486090811b02f9017e02f83e4891f194424746378cea0cec188460587520a0414180590b35180e02c81fe853f005414f46019a4e342c1718ca28b8b1a5c1f343b18b4e09bc1d883a90d3e15940d4459b85a207fa184c3090351160e31984cc853f002c14f44bd897a180c26644eb9dfe0d4431b84cc89473894275842081af035c756448f8ca606a2243cda10906369223fc48108fe3792237c6050c02133219ec26f07620ea4113833d09ba069a224c5830351094e2518252878f06e423742a19186338a11cc239053b08dc0f2425180b60a12127cdaf18860fac6d6424d810602da125c109022a069a124c6970cb108e6127823908260924694824f0472104c12482511a7904e60ff813901f6069a11cc24f078e01fc11c83a9046e0a741258033049a3d147b081bd118638cc0cc819107e90a7e00b859a849b093c1258033078e01fc11c81cd046e09dc13c848684970a7411c824d0542123c125829e854308e47a288c31d1e1df214ec2491a5a09446a5424d878e092411c8279054216ec247869904960a741268c210b8a34b2126c2511852352c05f824c8497093c1248239089209446108d2d07d634a41258d2a889330a46a583eb1a7a3504125c40d04950a86127824904720a843658251184234b41f58d29089234aa365cd3d1d1200fa360cf11087e22d21e3c2490d960f1a35cc6791955093e124824e849b23341b588b2849710dc7b24249849a09241258c871b6e152c35c45c5817e21aa224c40d0891121e02a8f610372121a14fc5c5053b0a7414f88b28d3706e437c464b9b2e0bdc66145c58c962642162c2c5099908fe2e28dba847715941514239847e094411c869b049e08dc11d8d091f8a3fac5ab86c0847f08e434d824f046e34c411f8d031f8a3fac5a186c08d9708ec1288d088d8b047408581a68473092c126823904921a6c11b8d5d1766321c7f58fc50d83161415b46bd801e16f235cc03f1b6d1ab61778d32821b047c08681a68d3708dc43d833120051a4e06880228d0f1a5c341c4f10cad029634480a509ba3922340c53905910766175820d03b119fe336867d0b75024e0168e930d7e024a33cc2eb05de3532338c2930552282a334c89b052222f2330c54700622c12315c24b0c55196e72984ca8c9315142a38cf88c5702f401786930c4f00bc1fe46258d0219cc30e41018bf60402311c2590af20f0a0afc57902bd0226044808507ad17d62d085ba8be3351c6fa82e11b09179e3ba801a8bcb38cc63682848bc321d443584ab10e1174e43683d310e1174644988b3052221aa2e4d0451151171617b8cd28b7b0ef41654019802e006400a856f0c9115462c184028a9f21ac22389a08a5f2a244594347868e08d2290c2930552286a283c50713a914761d282410351145e354814a828b051401145158352195c1d283928a130b7c1758d6a8a0f276c25589d68a0b409c221844d135913fe0c88f0889870e9c07b81a6898313fc3308ca489333b0420d44318932130426181a900be10c2281c69b09de1452280c05d00b2069a27cc2e31fb113de1ec8161034d135e2fd84b30c3912e666e8cd908ee338224dc087034d06ee0dd813d06fa05ea0edc3a30d820f9c1de85f080eb15140ed405f80ea017a248c0750c49123603a908a890f01d424d447180ea2a1a237c07511e911a603a89e4801301d4004446780ea38ba087c075021d09ce03a8272884701d421143df80ea0f7a0b2c07502c9117e03a8468888b01d4843442780ea3fba09dc075027501f603a807c884b01d42e843f980ea17221fac0751da90f9e03a909087b301d455443d780ea390a1e2c07511a50ef603a85d2876701d47b6438780ea14ba06bc07501ad0c4e03a8516860701d4793405380ea014a13ec07504f905ae03a816a85f301d431542d180ea3ad215bc0751d010a8e03a84f8848b01d471d41e980ea397a0e4c0751c59033603a80cc835301d434341a780ea06a20cec1b911aa04a20cac291052622e20c0c5650c39030603a805f07c5020602a8ef680eb01d47c28080811f11444d6407581821a0c33885010a0e06045238a3f00ea2f0422285bb149101d60408ec3030203040ce808f177a391c03a826713a9) (ReplayFast.packedGroup 6 0x1be407f41e18dba13342af849e82d715147db81e081ff030c09583151f5e05ac2b18571074e03fc0fd85b91d9a18943b0416b82563e24344856f0ae205ac09583a7062a38cc1298faf1d2e1624745874b06e20dbc2f0801701a20f94806828d127616e417682d30951178674585e107ca017c00581b901d917861b885710d3e1a24806828d127616e417682d30b7a12a63d98d8a86df15bc2b8816b09520dba2c4cd9f02563a2c3a5856f0ae205ac18a8e3304a617841b7858915c11ee67c4812a86a30d44130834c8e1f25ec4bf88ef0e1e25b238fc209042630ba07fc5710d1215bc34f8b9f0cfe16ec75380ff0e3e18723b0c69f0d12007c30e83e70b5e1d840fd47b792b621aa3b6c20d0426309201ec03d1d0d1d8611086b08b57169c2d5465b987a082c6aa43fb8a8a196c0ee414b802e052a061c3fb0186070c7f043fb8186116435280c286470c8c1fd81de8c7721ac4c882af135112f62c2863a888b03e425e84450cfa427c63a47398f6e35a2397c985132a0c644ba454f8a9e269a061c77501863f82312c1d10f6512a62c489bb095226d22c4c4ab095a26c2061c31501863b3467f43a78d121a7c76b85fd0c3a3b842e7872e82d71a2434f812b01f239bc2fd876d09ae064c2e687611f05030e34485710d3e030c1d385c71dae17f430e871f0921030e09580c3062a05ac2c4862508ae029428346258ae22e7c33387a88b131a2434f80f91cde1db426b819304aa173429f4507929a24f44a4885f1286191c4a2434f8cea17dc2c4416b83a200ec03f8b6f09ba05aa18ac1911d3d030e809812b01ce1d2c2b1870d025a06e40c881cf0eea3a5c34f857101863b340fd8ed70bfa187477085cf0a3a09041a78315072d030e14485070256039c3a585630e1a04b40dc85710d3e030c0e787750922007c1f386251d4d141e09580e70e96030c39c80a505121a7c0e780e70922007c26b861d07ce16bc75382291ece141a02fc56100bd1ebe3728549201518961c78397045218922cec59d03611ce639c87af04261ce23a5c7550e96306a358c5630d611ea6556841a829700540a585008bd315341e445e38a960f2212bc0ff1d4d09562c085850489086610c87a904aa349210cc7a904ae086228fc5e90a3e178a3dbcda905c2347a3dac5011ded090e77b801704851ece307860905460fe485047b18b96193485047af841a309a3d6c54907911a9e2a5905e8c97192c68d43b98d4e0ee23d5c0d505991ea663f8d1b04b2365226ac07909c213523c9c79315220dcc48d44c58842106c26285508f270d9c1b289268a630bcc81e423f847e34b2235c46b09710eb62988eb9075913066e982e11af111ce2398db08927124c26044a38946106a268c17102d2069a0a1c14309a11bb646f835b1161008e01180d581aa1bb23bdcfe11c6621ea25cc77b0972120c3c94701961a099a06cc91f0b9e036406a8701059115fe133826d07061c82224c57f08911e9e2a88ffb07cd1e9653d8a588b370b741798d1286eb0f9c2cd436986ea0da451e429b85460e4a14ac29512fa218c14d8952852b0a5414982ad141d0a564558295111d1e163c682cc888b3bc42224771942210e2392cead0f05126629885290931176e29885290ae514ee27184e1124d0aee33e86770bb614ea152c2bb09f1023e6a18a1f1a860a9404746458a5a0a1228ec69f0a39121627384848bbb0dcc322413b837204ea1b1c3630e4916ae7ac85dc89f714a42d5433b8d1213ea158c0a505610ad605282b481871e1406142d18bae0cea0d8c1b11cb907ae0f582d0878709641e1450b86be142a178c1b91d310b1617882f3199d05060a082c488ff1e9423f87708f4b37746f0848319b51e8e66284751b39162634485888e8b1cf43a244998a7212623a2c7a313290e561ca87448f4721bc14b895e8de31bc420d46a58d4a40d22e8c5d105260aa450a46d7801a1b5a3cfc2f305ba345a3cec99707a6264a3cdc20f18a91e661888ff101f51e5e34f85b9003206a23cac2670f1a08d23c9c4791bb51e4661f820f1a3d1e36133833904d9155e7f88556893f109424f4625847617ac3124789870608d23c3cd1b041e30ea162c1cd058a0d3a376c0d9034d030e061820b15d50ff61fe8f2b1c950fa61f486ed1a8e0b4c6c246ed8dda0b4c6be43e987d234dc1698d7887d31bb41f482d31aed1e1610480c28d7b1af40f34201a05e005410042c5844a0b141a6402180422892214c4291139162627e85888efb021c11a477b9bca3b3c25c4777921a28bc1b68a4a8ecf0e84780432d865a29023b1c3cb01f212cc802812c8ec3167c27e81a88ebf0fac6cc44bd897a06a23aec599056d1ca64ee872913a51c963928e1913e51d563a58c1f041633ea3a5c203041e0834616433b86760b223a4cc5d041e353a39dcd910c82369239ccc41041e3482397c1e90a7d1ca61b689008e4b0d9c1b289048e3f173c27e471587d634d236acf8108d61b52377c1eb03f60b4606182d08d671acc37747119eee23da1b5c36312160dac489470b89ca248a384c2cb1ffd149627184e111fd1116222852509991c162d390568e07159428e4701874a069a37fc1cd0bd6196226ac4d512651bc620184c708411bb669d83e91a6911be1d384cd08de0ef407f46b98b0a06a212ac2551905095e12b825918fd0dc64b889910632))))) (q (q (q (ReplayFast.packedGroup 6 0xf542c28346828b17e40a2868105da0b4c6bf4145a0721ce2066c10903a20334125814504e50d8e1b183688df32d9414646818ebe30f21b4c3690e51149629289708ce30e540c545058f1a1a043ca418b831625c21b5c6710a090da61b4836a8b7b31bc64f82f718c515f62be85bc85033b3430182808d9b1db43c845158a2a1d844e4456598b602e464f43df8bd615941ef4141803a050411a4195832a2262338c67112751416431889f0522223a05ec0bd0a091af662280b91909093613b824c8d7334bc6b982d31b25196e1628e3f1c1119162b8865a8bf317e469b463b9ece0b121a8c63306a10dfe3448644840b0dfc10244fb8d1213ea2c0c5810c751a4e0e986928273073c09c41db8d46076a356cb1b0d79066e0cd87968cb71a7c38144f7807613da26ac6970dfd086650684d50431192e1628e111c1102f605f80bd181918ee13d8ca88c2b14b414145ad9ec607dc33e8556858b0b142d686150d5a329230ac2e905ce32b2162c64b058a349c17a8ca2847f087411f45ad85d60b941768cd488971be46b244359c5210d42d683e48537112c14d8a488bff17fc241847719d10a6602a829885b3385432f82d8805b1854016803118dd1856655802f18c515662ac88e9139511ee2ff8def08f633aa2ffccef1be211e46fb459d99ea380423d8dfa84eb17fc74d41f3801e07cc29982748b3705b40b180528983130469b444b889622ac2268a628897113c22588a88afb0e941634507843e141a2afc16502f515567d183599d920d621f0d02d016202d41f0453786763bfc283435986b240242938fb08a6b082c1018c248a63002c743452593561b344d345158a4a094a283c45504fd141664d80b918ad13ae2ef89aa88e711cc6dc43af8c760ebc46582ab1165136e62780b9191911461aa88f08853292c5178a4713e224321dcca331e42295a1d7c2ad05522a3a1d0c7130ece1564156885a86b33b24804833b13c609fa1a5c45505050d164508a2f055e2922010c0210aaa0e8421442d98ada07e42be8059087500861d080210aa9078e43589a908a2269a059c44d089621da057c0af0165039e0738e3f03c50a6e4508451148d078e0f18d70851f3d3c70885d71ed5036e0d383450f55031606280da81ff41b454f83551505031606280ff018a3782129c711136908fe50480dd047d036e6ee80db1bc908fe1a583490baa407210cc93509b624c20f7ce11059603cc093413f827e0eba0f1c59b206504fe3cf8d5105b2363207fc4771ba9039e11f85311a9a0bd465540ad92da23bc1ac896e80fb094c2b8807d0d3e171c07f84b3096a184407381e3015a39fc74383710e5e13fc7ca800f1c6604fc0c286cb0b4a16e41d3829d031504fe3bb8c4b127602e4434831910c902b60f180ff0c22182c12985710ade01f4344813f0b7202b400182a2815b03fc30586890b8e01f405682530c22039c0f1813f0b721474133826d0d3e0dc41c981ef1c66087c27f80b10a6907be0dc872103de40647ca41ef8e42184425a84b308ce12342c28a9d0efa020c02f824b0876053c0c5416b8af205aa09fc4b5027d078e38f807c81cf03fc30880ad04a601f434f85c70d12039c0f785990cb241f40f1837104c2393c20a84b509661a7c71a83a72072062a0f7c03d000603fc305868903de16e428e80e70c2212d425280ad04a608dc34f85c7091a028c344851d0b660a6c704855e83df039c07f8611096a094c03e813f8d3e38d472c83a7207224ea073c03d0e9502b612980ad01ce196a056c1ef04a616e40618611096a12cc34f85c70d121d2c09f85990cb202b443d413f8c161a2428e84a50ae215bc10c8467034a029409f8e130a0d0866252859f014a04fa0f7c69f0ba101f61dc8e8b077207bc03e826d04ce086407480eb070205dc2d58af084331d2c03e80ff096a07bc129826d06a6182c252869f043216ec14d843d160e0a3c575421981fe12d410c429b8ae215bc344851d05350ee67ca84ff04a603fc25a84b30c221a7c1dc8e331d0e003c3a284bd048e109410cc5a50b7216720f7c0ff0c1612d4252856f0c2215c403e85c70d12185435c8f2304a613ac28e84670546167c1c882191ece07ba275c5b91ee2141203ec03d00fa028c03e80ff0c22182c2b8856f04a61a7c34483b900761cec1308e051c3a033c06884eb0a6e0e4c2dd8599082a145239dc0ff0c2215c42b7869f0d121b743aa8d911b46369468e873b05e625fa1dcc0ff0c22094c2e384ff1c661d2c3a2893b048e06140a7407d8186185403e81b90ef603a40758173021213dc1dc845510f51dee03e86890ef501f630a80c30d72045403e477b81323ac23bbcc61191632423b0c4e711f51c560518e8b04d91be637c82ef05ae32d237cccd505aa35d236ec4f10cb11ae6129865b89fe1dea24dc083093517e638a8c228133027c04c84dc80fb042403e8f3e8bc3034421345d1851216ea09fc93d12a224fc4a3894b027e252225ecead048d04ce099817e86870d0c25e434f8bf20d3a2cec65b074e366a2c4c69f0d121474213455f92fe25b44bd87cd0f9e1674477428f8172157a0f7c9d1051e07ba2afc8691e4221d22a7c7930eed14be2438cc48a0b1d54604885e89532dbc35c8fe6893f14bc54643a78a0a153a16ec2dd05ea32ca1cec4e5073903f61678f9901f90dbe2e887b681ff) (q (ReplayFast.packedGroup 6 0x6a04ac6850ce616ec2098002811709ec133408988ea34ea042c1b9074a04f404280230112049c234812900a60cac306808b037204f41d283f50066262c7f0408b8d1214742d285a70dae02da044c08500461a24044808b0256183404a82890a3902560118089010a022c095832b1fc1022e0428023011203cc0cf809f0372181c0858eb3003e1b9404c837d070a025414387090bee022a04ac0850046027c085809906fa1b940dc86071d6602240cf8689012a00340578645045221ea057c5db050a08c204ac0850046027c085809901120df4372819f03721a2426e833d0456191404a409982161a2404c8356813f008c0dc80850c2604a40448607033e15241d2868901b231ac15f82890f65025e23a82eb05a632da044c1b90d120e044c58097013a137203dc0830ecd008e011810708d201ec07580e908aa0e9474380890702198c1d28023020e11a407580e908aa01ec04481b91ea9022604185810bfe0ada03dc023065203ac074810708d2115419580cd070221ea011c3a5027a02bc1eb80230372021407480eb013e01ec044906e815f02bc0428e0b019a0e0406140af83720e9409e808501d203ac04f802300fe020c11183c70185027e34483130a79008e07580e9010a04f41d281b90d1205dc04f80cd01ca0d340c28e0f059609d43728121021e02bc1d9805f01ea008c21d412182ea05dc07580e9027a0e940dc868908aa089c2af853c821f05dc066817501d604f41d281b90d12043c1d9855f09ba088c061410f862a020c37f40e5874a19dc00f863306d1033609e828f0691027e07580e9010a04f40dc85c71c16130c22a808081171a2414480e4810b06e4344808501160ecc04c81bb1316182c04f80cd01cb147404a40cd8d12022c0dc83b3010a02644c58288813f12cc0878085074a04f4045868903720ecc04c898b01ca017c21c809f0452089c19f846704f217941e6409f85120a0a045c085019a048404f80b501161a8c04a408b810a0334090809f016a022c04a4121813e1a242d2852c813f0214066810f0d12027c34f82890bea191204fc1b9010a04f404f817f06fa03347f0409f821e021406684ed013e05e41be8133074a0482099cfe1173e40a42b88e2082431cfc20d84c51ff6119a04fc1b9010a04f40bd809f074a186c1fa84fe819b0e045134085821e04f41d281b90d12042407480eb049602bc09084ed02ea021424d80cd044a3e241e640858966043c075813d074a092c07484550d1202bc04281b9077e0a3c3da85c6819b389406685290f510486259810f01d604f41d2824b01d2115434480af010a04240dc8ea31eaa11c419b80590b8e0a3c7088539019902161c0817302ee107404286670daa100c21085291559043e09e83a50d12043c0e9810f08ae06e409e813306fa04841c080948243043c25a812109661c42087c4b5027a0e9422d810f0232046c07480eb04963e2403e85630a19043e25a845b027a0e940dc817d08220e7c1d9810d0986043c07a86319d2a01f21cfc39f096a116c31886d70dfd18c634485a70a5b182c28e417d827a0e940dc868902fa05fc7aa809908d2059c1cfc61b09fd048609e83a503721a242028409080e04840be811901d203ac1258455015e021405b845b00b201f20e9c0e901d61dda045c32b073d008e0e98fa50116008a230c6a3064e11821f2cf2f0ef10c860c8819f0ec108460c8819f0251077e17e832082df151c01582ed0422077a070c0e11aa605bc61c83e51b0e02fc2968d19014a18c46c74555814a02fc3cb43e59afe03846a9852d1a32080c0528413080a104463e8d8f1b06363468085450af201cc3b686db07aa389c7b740e181c231f40b7872f187103863cf80e107ca36040268d8f0a5a346410780a50a8a396c05f87a287cb03842968d19041e190c05289430ada42ac2b38261050503863218b8f0f6e3604070856d2156159c379828281c31edc6c080610ac60f948048643171e39147d185550b62038403f82610f7a3f3c66047bd80c6037c233812a8f6f0fac3d1cd7f0826361a3cfc51b1871190e6c78d75014a14b468c85451afe104c7c284171b0e30e46c685b70056083c3218e548f2f0fac72d47938d7e3942397cd8f017214b468c820f014a00ac2e1d05d0dc61adc35f8f8a8a6314c477b452d8aa635fa0b7cf851afd059e01981670dae05bc1fa45018d3a1a647f0438d8a023a5216ec2dd1ade333a19ac52d205d09ce139872e83070e342e180a3066a3b9c0c145c38146170a3c8cf691d89012e02582070d691df601983f48ef73e0c75d86290cad1dde057824a8edb00bc7ce87128ecf3d742c081a88ec300d4094475f9d5a0312082c10502751d5629585271f9911d669c8475194d1cee01b90648e5306147c08f5a8e43070425885028a2b23ac42c82a90eea240a0fac55b03e9094e28a8252885f1584217471f85120d2c43d444182261102389c02f03b91ad601586b4819b042407580e9037207443898015010604ec0664713846608c422a84688e230f8432f418389e6060a381c00f002e01b237fc051016d0c267a285b106111a06279865c8bff1614118447b8bfe11ea1a1c3bd068606a20fac271009e07d20e4c163039114d629a8c328c9b1e8c6cf43d58a8a3bcc6804369a14219341224347a0b2099a139ca23063e0c6c5344087810e) (ReplayFast.packedGroup 6 0x14040f2887d05121a041c286890b320f1c08782a31f0a053a1e9c889055225321e3c59907cd0b866d58d2305c235b2083c107157624942738ab2820f14ec3858ab4812b041c08980948433152410c84cc877b17ec1de43c58c1e42843d883370bd50a4e35d899b052628721dfc0a51f690ef62588e9b1e96070435087bb056e14620e5c63f08fa072a1ddc04d0aa903fe07f8a3314520d6c52d43b38d12115410f83b2812f3ea4133408986d61934044809705a6142465f43b389ba033a1d4ca33153e2a5c54c8a770dd629a213ac85d04ea227a1d2c1a30bee02621d1c6092142152430785cb1c06034a1cfc1c10a050e463ba874482430e440908cf300e50b7e300839f00e60b7c070439f85c21aaa1cbc0b90f010e46090859d00e611dc678400380061b121c7c0030b350e36001877c82cf000c0b3438b80060e32184c0030611072600181c88687000c1a14387800616221bfc0030bc1078600181e083a7000c0e9437d80061b2a1bac0030f55017e001805e8297000c0a5417b800605ea12ac00304a9035600180d486d3000c26840d78006035a1b1c00308910d4600183748627000c3ae42f98006123a125c00304950436001810c857f000c34d42b7800610c211dc003047504e600181388183000c06042a38006123213ec00308cd09ee001842282cb000c0b2425f8006117a122c003084d08a600184248433000c1fc420780060fd20f6c00307b1078e00183d683a3000c18940538006014a0d4c00305f1069e00182b68287000c151414180060912069c0030351033e00181a68157033c34f8e35173e146405581430156146434f8e35173e3da40e8895901a61bbc509853502823a1c85383ca83a3074405585190d3e16ec71a8f690526266c4c981e3132e0f4c20c84ab0e621c9c1f841e380061a242b884fd0b421a7c1e584b30e563aa422285d9132a002c256896f1d0e17c20e8cb9f06dd034e19480d28287401404083cb0b8e05044c08293142505060a08a15143628743238a168283050414989931336191c4c841418a42265a055c5190d3e16ec2cb8e35173e22cc44888bd116a02ac0a0900501020f2c2e388b90fe622b20a0cb9f0d3e21a47b480d3112221a419486ef115a14d40f685531aad034e36680af9d0e154c00580ae819f1a7c71a8519019e1b0424f40cf952a127a047c00304f2124203fc003043209f401d8fd30a92095476b807f03c609841da825f042a074415f80ed1c7242840e981ff01a6033c0a085cb06a216c413d83b1032608a410383d7028607043a5836304a6023c35c870e86c7105428c84f484fb03dc00181d100fe00cc26e84bf057e163430885492142074c09485cb031a10cc1d885728433028c0f1407984323bac03c8ad709ca2b520f1c07f0b1a3f9c0428e311ec203de308812a81b70bb403940b383c602cc43a844f138d01662e38ed70652036c02c8ee10c22183c13e812a80b303dc02c85b51fc2000c76b85c701b6185c13e83290bfa1a242b883631c7e14fc27e84ff0376119c2c2828286c7000c14483bc84fb000c38182cd084e1c140d140f780b216d419485fd01323f8206dc0590b6a17f434482890a3a3f8202cc77501ee0ca402c80850c6e0e5c14485c480b3000c07b85c71dae0ca41c8838f0d2e13cc0dc80db0332016413e867706c6109c381906884fb000c34b85fd0d120f9c0f5827d0cae05e42d484710715036e00186970f56036c73b436380061b4c2f043579dae0ca42fe86a1096a122430e82c321410d36154888c821f000c08743498cea160a19fc00d003a141a0bfc5a71cd605fc159433d8b4e40ba19bc00307890cd632b862d0ef5064e010819306c50aee001811f07e90a7e3ba836a851f1d540f342879b6636b41f68c42839b068c1bf801a8283073426682350c6605020ebc07d0035068610e8536832708741a4819907c9000e00182871f0a152c0d08193155a075a143cb6b000509d61ae88ae84af158c12b425b8a4609a205fc0b9017e327212cc0b907f9093612d878284872dd415486ed139d08c654589a305522312090c1210856120c23c8dfc82a328844cf82931181053664481511b5d04f61e0814c805304f46558029184908ae0528885128508a633b840f08ca3fea0d2c6e300620bdc3644095812a13da03dc1a500f5089e0e8833481b719ec06d4207812a0e1a100c279040107e602c824c83b707fc29981cf0a4e18540fc41d38a921eca0ddc2431d4d05fe0e881da81b7175c06d417d839a1b720bdc5490c4905e62f5907c82eb291c51f84471141057e05283ba827b00ac0188c16826709b43c48266816702cc0f1412188561672079c4b707fd01ce670813301e61014673841119ee33e42098c65027a192403940f399de03cc60c854b0242154c65683c91962029405f86491fbd04f60798c190a96048410383c9196101ce0398d0102be15e412c876d09be0f52090cce101e630640908c650172009c0528cf90aa632b410785c28243338409081338aa632b2090c0f31832083c05286490056077436f876919f216cc0908e4b19cd04862068ce0821f119c15b80c282170a7c03640f586de00dc84a87030b560eba079cf8519c10396203865e81b30b4c07040cd8b92110c2268a50816f067c1888602815f3bdc03e409f857610ea04cc69f0c39025604a83a90746))) (q (ReplayFast.packedGroup 6 0x1bc400140558c1a15c42b7869f034e1b6478f805384ce018a00ecec300c6014c0288f850ae21a243ba802104ce015437284fd003a1734044874480ab099c2b881970b8e008402887031f0a15bc34f817b0436053c14f40539d8609b40298051014e084436b870300b23acc34f80211e16409411683030595014e761826b00c5014601a806d0222014c36b8f850ade1a7c34481e300a218240c983630b4a16e43784051845216d408b803500da078c76180550b8e014408c85710d3e1a240c083a50c96161c1d6836a84531c0c01a806d071e03b20f1c03500da01447c2841f0222059202bc117006a01b408c81e30f5e015a0f1c5db006a01b402881e30dae116c37840d981b21ce210ccd37005e32220e4c1c905c107fe0bd861c82eb3b0c093405780ae05d207cc0f901f612820fdcee7157204aa0efc1df0309074e03e905e839f158424b41c9862e036426441af85d20b9c039419780aa0f240108ef682c71464461415f8ac6073c0e9414b8ac61c3209dc16302da033a09bc0630aa61a242dc827d0482166430d8f851f121044209826d0eea0e4c46a8eb0824f09b403140d985da036205dc61b0041013e027855b04063eb2048c0a304cd00de019803704d900865cf8019087a15c42b7869f0b4e1a240488317047a0c4c3068613034e14742cf80bb0502161429f819703c208a41f08775004206e4093813b1d1602c40e4826c824f06f40dc823d062e049c11c8f8502160a143c182a701fe0ea426989cf048626d2010c393004209b476185531d161e0c143832c821f052c0ff40bb865202462b8869f0b4e1a2404885fd078e0f9c04c85cb0bdd02462b8856f0b4e1a24140817b003e0ec4110810f1d66042c190828480cb12cc756403f9d8608241068cfc804f1dd41d74005804e33340328c13194600fc62f8005199202446628405198d00fe662800508263322002ccc50a96001401f8c5e80df3e140954005800a304c032cf85198900160028ca3004f154c6624005800a15146664005841e029405d8027077e0eec31586e30dbe1afc39b86f50ed233342db80051ca215d42c78591056a0fbc0378577035e0db44f8839b085a114a031c77500c614047f0887b0d120a2403d85710ade16641e3823b02821814180824880c7057c0fd8fe1014a0194117827500ca07ec7f0887b0d120a2409b805904560864031810f8d3e15c42b7810f05020d242c2819684331a540db843d014a0fcc1e883cb08ae401a09bc0650d2a06dc0fd843d0a261d6c38e80a504320aa4270813700b221fa09bc31d20361b0c28a8085110101960fd843d1fc202944f98941110608cc4f7868d036a138428887530e8609d41158065026e277c21e80a507e60f441e5845713d617cc4f34137814a220c4a0806504ea06d434681fb087a1384288874f0e8e3f8434f868905120f9c30f85710ade09041f9859f13c20f444f68741026e12ec4e689ea84eb12b4115423383f611647f0422f88b20f4a10cc0a5069a27ca0fdcfe1173e21ea0f4c79b1a8d066e27f8f8900f9064e30483630431001605d85450e26396c37180050f25063613a841e827f166413e40a7831a029a094c2930cd221d2080c0a5072d0396072845a81f71a2407c8e6f1d3604a402b86d7076d035e06b8782818325c44d583671321006600c84130d3e1a242dc80c101f6393c719819903220e3403e810f0c1a090425440fb8ade146c08786750202016430140c199fe006634f8689014615bc2dc8019043205ec304869f03d206a401e813e803300642dc809b0142028c22c840908ae105420980c10d3e10f407d851b0e6a042c37f87750b8e064c30e819b0005064e01e86890ae216bc306834f044a098431d836a81f700f407d81930bfa1834753807c83271a7c34485710ade1a0c069851d1e3e04fe1328775072503ee01e869f0d1215c42b7868301f6147430e828b027e09941408327072504fe344856f0ae21a7c069859f0a3a00f4341821504c208841a1853f0baa031403c813f0e1e290452b8a5309561d2207dc5710d1216bc110834e80331a7c20a86890ae215bc34185b9013602840518459082610f430d827d0c1609042cf801900fa00f40dd80fb054607fc358814b042a098411083b50c76064c29f870f0baa04543c3817f897209ca07dc56f0d3e1a2407d807702fe0d0c81b41bb83f606ec23740198b7209f439a80190575040634f86890b4e0a0c28e84a88183040430d840908260302080c4572012104c802807c8183115c804869f0d1215bc2b885b9200a051c060810100fa07840d3863512cd065e1178232831f16942ae417580a210ea060c197031e067c0ba80c0813b374c6e383eb18a1011e04e804684371e3413d40db85d6036a0bac45721390336066817480eb0b4c10d807484eb38dc2a840ad86a6089c0568911055a0aac13a42279fc2006c10e8264815b02b411388f306ba2622113c36508a100762e7833906f2007411343358a920cdc2b941eb83d607f2125c30b0ad607fc00b827a83cb1a2427e407b830601ec3448e8d05123f84082c5990281030e349879880f70794340817700f6060c746850102be0cd408d8f89018901ee34081830a023a340c181e502ee3b1c32b807b01d203ac38f407b82c61a2403d86d11eba0054082824b018508e6759823883cb02940c18e8d1fc2) (q (ReplayFast.packedGroup 6 0x41208fc141213605e40ae81410d3201ec3088fe50f22105c0d4807d0dae1c0c0198167023e081c0ac85168353186c0bcc1410d3216ec34485990ade15c40a086990b4217ac0c0817909aa0c5c26983530eea02ac2d385a50a3204a473389cf087e12b422688ce820b1a24082415d82821a2434c8e351cb216ec2d085a30bd61aa40ae841b1ff60034743857f00c50576774800d0aa619fc34c8e5900b217420a0c5b90d121a6400c8599078e04fc0108313003e050432b8ea7082201f20a4c0231d6104d604c80190cfd04c601182f081f312741b740e38046122a070cdf9193e35343118dec816725c427589a2810b038c4e580e111fa02144c681bd138e26dc4d480b3095a142c4be40e3835e03864be80e3136e03844de80f9138e129c43b813113961a341b9850f0bbe06c44e190a908ba052433283f708021ccc4d7413181c626dc07089bd01f2271c25384e310ee06b42c5899d079e02941b28751129e39c400d8e9102623a92071c9b701c226f407c89c7094e138c4c6897d01c606a43ba899c81f31dd425a899d01f20e7c1ab898681f31eec2698775133a12d40e089b712fa03e428189ca81f30d94071868f2036177c38c871b0e2e0d8437e86cf0ee60bec0ae85dd0c420f0a070c0e103821dd4258899d037e272c39585fb08ba03e418b8135077a270a0dfc72101c3271c0e489cb038e25f4259872b0bf607440df80e083a326dc07184e3133a02940d4894f131a006c1c1823e839307244be41c7938e071c4db41c9938e26dc395845d0362071e25689a8836306c41cc8484835f01ec47e41a99da239cc1e7419d801600540fb8556832f3c6448a419589e21a7473241778a720b0c11a41738d12183428e41618046428a076c4731b650346068802301d903ee147800b03e503861e5832b01f5036639c80d9201d035e16f80d705da038208ec11d089500d601a838a81d729e40bb402380c63a2c01180e984ca05cc13340239d16018c07480eb0372008c1d9816120ed008e0ca819702e641d40118af0832f1c5403141959d16018c0748f79042d064e186878e82ef28ec1ad8a2a82eb177c04e41658cda092a09ec00b0b59049e0e3813c823b06bc16e4111814a0762086c02b077d04262dc8c6c81ff02940fa40f18a420652070c2d705de328206bc07301c20b5416f40cf9e8a006a044c5470a8a37e2036c5b9028101660d481328083219c4c482af131900ee210842f083d00d61838277019d004607580110082018c01d80d70e020104031803b04da099c0068a9d00da00d402c869f0b720f9a008c06300760104133826d00da0164008800d0d320e0c19e83c680ab1d7c0094035806a00ec044805900c60104021800d001609b4210811b02ee0c94133826d01e21e3410e80550d661be2078c49908420e4c11a84a30ca2194c18440898112035e02c81bf1cd5022602c8041006a010c01d800f0016022406b807d06163bdc257838681af022403180410076003c0d18784814f0f2419d4089806a022402c80410086002c72280a7075e245400d86f907c218440a240a781120164021803500fa002c77b867902120082044c0591dae01b434f80890b720dfa044c063008200ec3c6406d80b23b5c031804100761e3476b81a31c7d01663ba80630082010c01d800b04da099c03680eb003608741c98e9504ce3d14054805880f31a5c32785ed07bd01b601a8043001618c4031803b0082099c136803500860034005811b00422a7403681a70b4a3fe2036c3cb034e16e437c836e80b3116c25140578cea18dc1bf831080ab018c10e836e80a3146400fc01f003a3e1430b860f00a2015423f86a30025015600f866f0c2e186400e86a108b6014410884070ad210ea028c03500da38e41c78174807f377c66f84811bcd007e01f801d0346176c3818f850d1201543dd83c5003e045c194832b00a20b2c7618f85029e418200fc689003a068c2ed80550f760f140e0803f0dae1c0c00f86e50d160f9c02b819903a2084202bc703003a068c16581c10d12176c3dd83c51d863e140b280d7029e1e9202ac01d08b63b0c02a83350746193c0934055803a015402b832b0025015e02b8055003a116c761803f0bb61c0c21e86890422060400f86e50c3a149c1f3857d154e10ec1fb8407080206740bc80790392229452b8a5914aa243c52d81ad0d220dda02bc055003a3b0c01f81a30e0600d408b806d01da007c372838f07ce16d4325906080ab007401f81a30e063e14028811700ae1a2c203875e80a31c943c1847f0796135c236811d056d00fe00e84b508b600fc2d885e6807f1c0c00e81a300ca184408c8f85096a09f401f86390c5e021427a84b908b63b0c02880b5072101460868341024d00fe00e84b508b61c0c0d182cd1dae3acc7a285e6803b1a2434f8f850e06014400e84a50c2212d4259860b0c361dd402c80550b7204fc13e837d007e12e42b7869f0d1215c436c8f851d860e1c07f8ed704e6053c1dc403f8ade15c4344859f00c6134c34f85b906fa15bc34485710db20e1c3ba8f851dae3b0c1368353029e00fc12383b8807f3acc7c2803f04e625e44b5896d01e225da02ac01d0dae3e1434f8e3500a9016634f843d1c6a10f400e86d71f0a015634f85f5173e1bc437f810c803b00742b88eef0dae3e14344802100aa16942d085b90dfe) (ReplayFast.packedGroup 6 0xc143a682a5186d00966558f850d9a14d401486130c363a9c6a681e905fa0c143c58d128007000c2b48c49004a09bc2b08063014a0d641f0821d0062373401985410a5615242a68dd31ba234dc015820f021a1b6c37086e70ede17ec026900907c6016c6ab8049050a07c437282fd01fa35e40e581891b9e1104072404d800615840128031006615340268dd10a92374c03183e10ee23d1405a84370206118402a85590c7e19046e78daf081e0da4380404d804a00c40104033804215ca018c02500c6000c1ac821f07c2184424a8dcb00621dc47a283dd05fa00cc69b8b9f0bd100ce6e980030ad2312405281d50056083c2a381dd0db61bdc019804b0eb2335a025c0110d2500ce6e985bf1af2130406582bc8063000c01283e1092a372c0318359043a087c2b48c490ac202948048f6507c6355c2b981a30c36005c09e820b1ba215341678d9b1a6e35e417f8074804b00940018031062e15a42b681d6804b00c418b80251a6e000c031803305da0bac17282d31ba6335c6d7837b1af100ce2b4856d00fa0a52018cd9b0062186c6e64031800615b46ab80251a6e15a46248613025e029402584a50bce1dd43528129095a1d12012c00300c61cec62480251b36019c14f402580061cec2a683170ada074a001c0030bce000c33f80251b9a1dd47a586a502520dbc25580ab01e21952012c775004a048c62486131ba6000c031811b19ae0dac03382f71a6d00960018d9b004a00c430881191ba6335c177829e8063366c00180250102355c1048081003a00cc09a402580060094146877506dd009603e80031dee005433f82571892366c2d98dd100c602943088dd3004a14a42a68d370f2a00ac176816f0dbe1da4030402580fa000c77b8015001619fc12b8ea71b3631241098f690b6600940f2827c804b374400180a502ee357c743857b02ae34da001c003004a3b0c62440259b82013400180310782018c0528e87007a3a2c309800b004a322466b8dd30172019c43187a10416355c07d8e951af2013c06386fb0d5e1afc0388d5f04ba053400040678c26374c7458cd7007a32246e882e305ea35e46d780fb04ba03fc6af40318006366c01e8c890062312410980b91b36218c7458cd705de03dc6e940319d86000e69b800300ce00c41378dc101f2366c1068cd702221b6c37386e90a36355a033c0311b36000c6e880a51b8234dc624804d005608342a281dd0d6a1b8c36f828d0d6e1da430880671ba640e403482af064501a6052806189961d94030404f85fa0c1427c8d78806300c46248dd11b8234dc2a2810d041e1b8c35b804d005601ac30d828c806334dc6e8854504de3704052811719ae00c4034804f1aad01a628d80039a6e10e40318c890432043c210841b04ce09b42748e2506a6131c034820f040631246ab81f9000501a66e8843904de370468086db0dc61b7c37386b70dea1ba46ab81f9062e37040018c49009a02e403480ef10ea3c84158410f8872043c3ba8d371b3608346448dc1022a312414680b90c2240e44314115803a0f2c042879d055e174a087cd371b36043c6cd806314323c5c19781c31a6e0834292410f841a322443583af0172007462440ff9aae15ec03882150172082c07f82711b820d644304105994e120469f40f98e06038a072cdcd1ba6120466b4057a022158c25780570285036e12d8264806718443098775007a19fc010807d006641943c783710e060dac48f83e880db01b474586890b96099c2c2853e81a7116c20a87ba80cb184c308807d0042095a030cdc902d634da02bc05100aa0ca4753405580aa0ca40284055823e01441c4854b0a563a5470a83cb0ae2183430d801700ae09e417c805480af014474a80170016047c1c485710eaa15340c1834b1d92099c7f2841509de38e403082a1068901462b8811f00a209842a68389020a015c20a80d280af3b2434b814b1fca41f435887bb08b6230c02b83951229014608f869700ca0e2407c854b0a9a14ac2b1818300a23f94763907d0c3a18b406d82c9021e045429780d7126d036e0a580570a5e004a028c11f0d2e19440288e150ace0f9a028c051023e04141c480e501a701841d74051829601440e08e2a80cb047c1c4806500c215c41d740a981b6413a032c0650a9a02a4133811f071203e42a585630ae2041413c86970bfa034c17c870d1dae015c71e84b9002501962a680a904ce047c1c480f90a9614ac294856303063acc10081331d2a319c70a86970ae2019430e812d1d8e07040724065802e182c03282f91c7205fa099cfa1026502a608f82610032041476480a908b5047e81080f90a9a14a413682651f5609dc08f909b0a5605143aa80950926065a0a2d0970cb6245208fc65d0a9a118a07cc383023e408410280f8823f0e0c32e854d08c60182082c52b0d2e3bdc753830f002e0b3431783830cb1018602c85e30ac61a5c03086d70a363be475983290d52106c26b87230f4d018634b81051e763854030856706a218bc593410580b217a40d1828d0c3604141c1811f0712245208fc09d0bf2051417682f71c7e0012082c059051a186c04e85f9049e0bcc197891480b3047c0a08563020a018c7988ef7002a3be4753856d0d121a642b886870bfa05f40ca84d30a620d4c0558059082e055404e85f909de0dac09482ed1ccd041634485eb0b42)))) (q (q (ReplayFast.packedGroup 6 0x15c42b7802f0c1a184c30d8005003a1a7c8428a9d0686021c00a808303fa0234018805f030d0036134826d001a3c7a000c69f0002396471a800500b61dd405582910552225421f85191135016e34f8e35000214641d340598d3e0a5c02c80010126001202cc059004210f40444059800a0a5c4a98297010201644b48019013e06cc2b7869f00c615c42dc801d013202bc133821502f607fc03685fd044a255402d8956813316e42b8843d03660a5c2b783ab062e069c1cd802f0e36258c3ab8f7b0131027e1d5836b06ca0d9c476807b12d1020614b83ab0102254a04cc4590525024e21e84431cb238d44ae40898ae2186c0028059096a15bc0008019026e16e400e807d04fa1c340178149000e13d426d408181120d9c0404089896a06cc14b856f0966001434f85710c1601644df89b912d227242d3844d04fa0194017898f0f8e2712040c4b5052e15bc34f84a50c7a001430d85710c1602042d38b9f04fa019400c8137005e007403e870d02920e4c12984f50d7902060948391089a142c00089570b72019203cc27f0506076c33e80c2801b00347434075851a0012039c7831c7a053a037c68900f101b6344818080d71a240dd40698d120782032c6890db10126344866a80671a2412040098d120022017c6890b3d00b6344853c80531a242664007809227141ce89c08007006404c806d0255000603182370b6601940178003000e00ac01680011a9635246128d4d09961dac35f810100510006001802d0056001c03182370112009438986e30d7e00cc01481530002159417b8483012500ce0018025005a00cc01780651fda000c015802f017a218a001d079000500a6032806300063e140198029004a00bc11b85b319d632ac67683fb00e500be035806f00d2018c11b85b3000e00b401780890006009401981dd19da1b7c3b48e4b08163392037c06900ca00cc6554069805601a4035c417000501a60318237000e0194016806918b2352c6fc874d00061b8c20586bf1bd602fc313406980ca00b400385b30006009420580e100d20f0c17b857918a602e443140698a860194603800700c608dc2d98c2504b23512032c553000500b601680538c2618440108ab9015d00b63448053003a00b42e782550a7d00b630986110cfe1ee40324007993a00cc6318069193e00940358c6f0cc21b8c74985bd005a32642408fcb018e31ec00386e10ede1b6c71381a5192e322428f863f1936102c64a80f301b901ae2a98c8880d300cc0348c62805b1844644802d0aa631ba016cc9f004a32240ea806b192e3e24631802d0b7a1b1c330406b99123e240ea8c9f004a318c33086db0b7a1b843b7806b0e0e186c0ef8c8080d73ba40058b6919261bdc7c48c630a8e31ec2e084f9193a1dfc17e8c9b081632542bc81271d2a31ca034c06900d6184464c406b81be1294309812a80d32aac6444045835606dc7348868808712641e6401b9f1200e419580370f76006c22d80691dae101416c80ce803700e42a9832b00d23b5c00d877100c224543098ce280733e240378f850072073c09240398c2200e401b87bb080a116c0348043087619dc25986890a963e1404f8ebf099e097a021cf8509fd00e67748043006e00e40958045001e01a43dd861101ae0a6c63686170c2212cc1be847b0f4901a6034804301a101a6034861b00d501c632b82d10cb901ae7c2806909fe41a406a854b0c2e402c2be40698c0e01a42e78f8503dd01a60378607006e0cac0c28121002500de01b85530652186c7c286190c26152c2089035082e2ab40348e0318da063c2d383cb00d601c40668ff3000901c60128ce3031501ae031850504ce088c7cd405f83720afc02f4069806e069c03484111ed101a601b861b1f0a152c5568efb0656178c2f2801a806f00dc2a58aad00dd00de25984b50aa63ba47c28f890c22185c208800b09fe102c21a80370cee31b42d381eb0b8e1d2c1d38670806f12cc2088f851f1213fc774800b081610d42a980370c2201841ca8775122900de7b4827c800b1dd4002402781760cc4800825d05650016002802701760dba002c027000a00dc07a855300f900de1b780270042018c0028e4f043a38cc0e28611033e066c381811903260b1c06b4005804e0dbc0ad8069004e0dbc2d38689027e01c4013806904621a7c252836f0b4e01ac0e28005010221ac4c88371134e03040d983e709c2187c7a44005804e0dbc034856300ea1c341188005006d020634f8689063e0c6c4598a8d14ce06d427083e70c3e3d2412088c880e301c44d5406b846202cc03885df019100de083854f004e08c4252836f085201ac01b85df00e101d62d3815e80e32a4415488cc80d7169c6d58d9709ea0e4c31c827c806f26444d58c77134d0016013836f0b4e018c0118149000a03d428d82990216121c01b826704ee0da2034c36f0042009a033c21d112e412a02dc2b906320d541998a74809f016c027820f18a230542408c4c80b7016c091806900ce32ba034cd5b00cf3acc16d8ed680b7080c02d4061887a058a02dcd1d009e048c1058c22809f041469d404d88fe004a024c4b71d5e0e7426c88fe80673e24001403180460f6a012c0031f12000c2a98025000600ac36685350a96186c2b1803280573e1400140258006154c0128f85041e02943668535182e184c7538c5b05fa) (q (ReplayFast.packedGroup 5 0x13ec308806f03f602b4136907901a601846d740038012018c005863d0006152430881fb000a084400881a10e020e4c03f80da800b000c2a4800b00020732001c63d0012000448a800b1e8a018c0d18061000606440e0827f050a116c10e90590726039a001c00b1e8a018c19f8001034600e43b189150026177c0018ec30e06038c75680a90979000e3b18147000a000401c809d01a6116c25a8003002200b2004c001122a002c7a2807b0ab2005c004861709ae06f40dc803900c2001422d8147002600ac0ba4009802e002c3728285033e02c4004401780f600042a481a30bdd002e00085e90eea002c00087ac8017018c0058267002e0044074809b1c72158c03c8e950096006200bc0630016099c00e809b002d0076000806300a20f2200bc00100c6008448a800b003a035c133839301420b0474a801703460b2a00ec09100c5002e00089150042018c2b1821f0442087413c827704c2007401485e300aa1c0401380d702ca0b241ba819d02e200ec2c9800a804f004409d816d00ba04e2010c00100c616d448a8021044e1cb4132808f0cb60b14704863b0bee00440ce8692804300042f4401d8002068a00cc5fd016d00560d180a6801b03b4009400b88d6004a001c519096a007c0954001800602ec000877500b5000634f80010282000c010860b0ae215bc2dc827d005e006403180bb003a04dc03e801506860034005802704ba3a2c08e896f00b2218a00ac5b900ca018c1338ecd016e2ba4122400d8ade05ec0298266800700042dc8571001610f42b7869f002a000c30d860b04fa12d42598065005e21bc43a887110ce21cc02287c6800700040a0800b002a21e43ba8019003a16e42b8856f00c6000c18b81a702e60ca40178867001a218c4328873072600c437590a510e100563ba8001003200742dc81410ae2002c2b7806300b2054400a8003062e069c0b98329005e00344c4829f130226641c980310dd642944cb40038002006400e8063000604ac2fe80111d4e3ba403e40158002006400e85b90ae215bc34f861b0c1604dc032806b00f9002e3ba80150066002c02dc69f0002050401085710ade16e413e802f00c60064133801d026e01f413b821f04da1c040a583690319002e00085b9002a00cc01085710c16006400e813700fa079c005800f1d2a0e1c0a58076806700540008019003a16e434f803307ce3a9c03e85530e9500ce00c801d0b7215c42b7869f0cea00cc057806b0e9500560008019003a16e40a0877500c6186c05d8613034e05cc0068393002a099c2a98e8b02624294126873c802b00040a085b902e6018c00c80bb034e00343ba839306d6) (ReplayFast.packedGroup 4 0xc309806300021dd4004800f00161c0412e854d0029002e004800300c6003c0058007000a00043ba804d0c1a0be41a38063122a0e0c84280730025003e004800b0eea001c00280030002018c136826904421864743854d001e004481082490c5208f4034872500250046004800500c60004005877504d2087400383a1001900263ba8001001200f405640098006184c3ba80010016001c0028003001200364848012801301340318263082a004c18b804f007e0024072400b802238743ba800300c6184c3068e8b00163d1405a80950031002e00181130006001c194800d209a002a006c0010eea000c74580ad0c26001c002800d000e0014001811700ea3a2c306861300221dd4000801703d9006602b8700802f018c00980c5082a1c0404582f8801738542b08f4504a1001e30d8002800b000c1948f850002000c30d8f891df6001408485e305090016000801b038206e43ba8003122a001401b8f890c2618642a98439001600947f68ce300e21ca4003400b8002230a004c5b70109001600086a680071dd40048001122a002c7a28063067e171c00185590d2e001400b84b508b6230c00c85531d16153482c86ad053a366a00cc39501b238e4025401780161b9414281990322084418a8011040d001600080030ab200240058f4500c6))) (q (ReplayFast.packedGroup 2 0x7c0214017809a05c40318015043e011c024401580c603a404b804c80270024003800300c6004c12e8e8b1d86005477d827e802b16540b0401380021dd4004807b0ab20044005800f000e0014745800c802300243ba800100c60e0403385e9044d003e309800280172454075835f06ce010415688ae8013) (q (ReplayFast.packedGroup 1 0x3c02680030012004c00a801100f61564005800d02e205a401a80630012000400280070eea003c009807b0ab20044005800d0146005410f8f45002e) (ReplayFast.packedGroup 0 0x42f380090046000400280070eea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21369 : (runProg 6 (evenMask 217) (s21369,get4 s21369 0) p21369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h34 h72 h76 h84 h88 h90 h100 h102 h106 h116 h118 h124
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21369 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4381 u90 90) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,Z5404,Z969,Z969⟩,⟨(R u102 Z1899 102),(R Z6696 u118 118),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z3057 127),Z7845,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4787 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1177 u88 88),(R Z5689 u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2152,Z6975,Z2152,Z2152⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z556 79),(R Z5074 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1355,Z6032,Z1355,Z1355⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7183,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3572⟩,⟨⟨Z721,(R Z5236 u84 84),Z721,Z721⟩,⟨Z1534,(R Z6412 u34 34),Z1534,Z1534⟩,⟨(R u113 Z2739 113),Z7604,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4528 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1053,Z5463,Z1053,Z1053⟩,⟨(R (R u102 Z1976 102) u118 118),Z6753,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,(R u63 Z3126 63)⟩,⟨⟨(R u102 Z292 102),(R (R (R Z4816 u72 72) u90 90) u100 100),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 Z1195 24),Z5743,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2240,Z7040,Z2240,Z2240⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R u76 Z610 76),Z5147,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R (R Z1418 u12 12) u60 60),Z6120,(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨(R u49 Z2514 49),Z7233,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3647⟩,⟨⟨(R u79 Z752 79),(R (R Z5269 u84 84) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6488 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2834 127),(R Z7648 u34 34),(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R (R Z3993 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4652 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1081,(R (R (R Z5544 u90 90) u100 100) u106 106),Z1081,Z1081⟩,⟨Z2036,Z6824,Z2036,Z2036⟩,Z3195⟩,⟨⟨Z375,(R Z4858 u72 72),Z375,Z375⟩,⟨Z1273,(R Z5819 u106 106),Z1273,Z1273⟩,⟨Z2327,Z7106,Z2327,Z2327⟩,Z3380⟩,⟨⟨(R u79 Z656 79),(R Z5197 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1483,Z6188,Z1483,Z1483⟩,⟨Z2541,(R Z7263 u118 118),Z2541,Z2541⟩,Z3718⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5303 u84 84),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6544 u34 34),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2921 49),(R Z7734 u34 34),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4769 u72 72) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1110,(R Z5580 u90 90),Z1110,Z1110⟩,⟨Z2107,(R Z6891 u34 34),Z2107,Z2107⟩,(R u63 Z3232 63)⟩,⟨⟨Z477,(R Z4894 u72 72),Z477,Z477⟩,⟨Z1297,(R Z5915 u34 34),Z1297,Z1297⟩,⟨Z2360,(R Z7136 u34 34),Z2360,Z2360⟩,Z3493⟩,⟨⟨Z702,(R Z5216 u84 84),Z702,Z702⟩,⟨Z1510,Z6248,Z1510,Z1510⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z7451 u34 34) u118 118),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3773⟩,⟨⟨Z889,Z5352,Z889,Z889⟩,⟨(R Z1813 u100 100),Z6600,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2987 u60 60),(R Z7762 u34 34),(R Z2987 u60 60),(R Z2987 u60 60)⟩,(R Z4236 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4408 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z975 24),(R Z5419 u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u102 Z1954 102),Z6719,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u124 (R u116 Z3099 116) 124)⟩,⟨⟨(R u65 Z238 65),(R Z4795 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1183 24),(R Z5709 u100 100),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2192,(R Z6994 u34 34),Z2192,Z2192⟩,Z3264⟩,⟨⟨(R u76 Z595 76),(R Z5103 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1376,Z6056,Z1376,Z1376⟩,⟨Z2465,(R Z7200 u118 118),Z2465,Z2465⟩,Z3589⟩,⟨⟨(R u15 Z731 15),(R Z5247 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1541,Z6428,Z1541,Z1541⟩,⟨(R Z2750 u118 118),Z7622,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4544,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1064,(R (R Z5525 u90 90) u106 106),Z1064,Z1064⟩,⟨Z2001,(R Z6762 u118 118),Z2001,Z2001⟩,(R u127 Z3151 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z4822 u72 72) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1199 24),(R Z5763 u100 100),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2244,Z7044,Z2244,Z2244⟩,(R u127 Z3300 127)⟩,⟨⟨(R u76 Z614 76),(R Z5172 u106 106),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u124 (R u76 Z1430 76) 124),(R Z6132 u34 34),(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨(R u113 Z2526 113),(R Z7238 u34 34),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3656⟩,⟨⟨(R u79 Z757 79),(R (R Z5274 u84 84) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6500,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2846 127),Z7672,(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R (R Z4012 u72 72) u100 100)⟩⟩,⟨⟨⟨Z88,(R Z4672 u106 106),Z88,Z88⟩,⟨(R u24 Z1087 24),(R (R Z5548 u90 90) u100 100),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2040,(R Z6841 u34 34),Z2040,Z2040⟩,Z3202⟩,⟨⟨(R u1 Z415 1),(R (R Z4864 u72 72) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1283 u90 90),Z5831,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2342,Z7111,Z2342,Z2342⟩,Z3418⟩,⟨⟨(R u79 Z660 79),(R Z5202 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1494,(R Z6196 u34 34),Z1494,Z1494⟩,⟨(R u116 (R u113 Z2569 113) 116),Z7274,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3735⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5309 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6552 u34 34),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2940 113),(R Z7741 u34 34),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4194 u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z4773 u72 72) u84 84),Z164,Z164⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z5601 u106 106),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R Z2131 u106 106),Z6905,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u76 Z486 76),(R Z4902 u72 72),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1301,Z5966,Z1301,Z1301⟩,⟨(R u102 Z2376 102),Z7152,(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3500⟩,⟨⟨Z707,(R Z5221 u84 84),Z707,Z707⟩,⟨Z1514,Z6274,Z1514,Z1514⟩,⟨(R u113 Z2634 113),Z7571,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3813⟩,⟨⟨(R Z915 u90 90),(R Z5366 u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1823,Z6628,Z1823,Z1823⟩,⟨(R Z2991 u60 60),Z7778,(R Z2991 u60 60),(R Z2991 u60 60)⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4432 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z984,(R Z5430 u90 90),Z984,Z984⟩,⟨(R u102 Z1961 102),Z6735,(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u124 (R u116 Z3111 116) 124)⟩,⟨⟨(R Z271 u38 38),(R Z4802 u72 72),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 Z1187 24),(R Z5716 u100 100),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2212,(R Z7000 u34 34),Z2212,Z2212⟩,(R u63 Z3272 63)⟩,⟨⟨(R u76 Z602 76),(R Z5112 u90 90),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1390,Z6084,Z1390,Z1390⟩,⟨Z2478,Z7218,Z2478,Z2478⟩,Z3602⟩,⟨⟨(R u79 Z744 79),(R (R Z5258 u84 84) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1548 u90 90),Z6448,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R Z2777 u38 38),(R Z7633 u34 34),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3930⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4568 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1072,(R Z5534 u90 90),Z1072,Z1072⟩,⟨Z2009,Z6770,Z2009,Z2009⟩,(R u127 Z3162 127)⟩,⟨⟨(R u79 Z343 79),(R (R Z4842 u72 72) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1203 24),(R (R Z5769 u100 100) u106 106),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u76 Z2275 76),Z7067,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3326⟩,⟨⟨Z618,Z5183,Z618,Z618⟩,⟨Z1465,Z6148,Z1465,Z1465⟩,⟨(R u113 Z2530 113),(R Z7246 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3683⟩,⟨⟨(R u15 Z762 15),(R (R Z5292 u84 84) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u24 Z1624 24),Z6516,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u127 Z2852 127),(R Z7691 u34 34),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4696,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1091 24),(R Z5562 u90 90),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2050,(R Z6847 u34 34),Z2050,Z2050⟩,Z3213⟩,⟨⟨(R u65 Z440 65),(R Z4878 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1289,(R Z5839 u106 106),Z1289,Z1289⟩,⟨Z2347,(R Z7118 u34 34),Z2347,Z2347⟩,Z3458⟩,⟨⟨Z688,(R Z5207 u84 84),Z688,Z688⟩,⟨Z1499,Z6212,Z1499,Z1499⟩,⟨(R u113 Z2576 113),Z7289,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3759⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5328 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1765,(R (R Z6564 u34 34) u118 118),Z1765,Z1765⟩,⟨(R u113 Z2952 113),(R (R Z7752 u34 34) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4204 u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4778 u72 72) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1130 24),(R Z5637 u106 106),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2137,(R Z6915 u118 118),Z2137,Z2137⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z531 15),(R Z5061 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1305,(R Z5990 u34 34),Z1305,Z1305⟩,⟨(R u102 Z2389 102),Z7158,(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3525⟩,⟨⟨Z713,(R (R (R Z5225 u84 84) u90 90) u100 100),Z713,Z713⟩,⟨Z1518,Z6292,Z1518,Z1518⟩,⟨(R u124 (R u116 Z2684 116) 124),Z7581,(R u124 (R u116 Z2684 116) 124),(R u124 (R u116 Z2684 116) 124)⟩,Z3830⟩,⟨⟨Z938,Z5370,Z938,Z938⟩,⟨(R (R Z1839 u34 34) u52 52),(R Z6648 u118 118),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨Z3018,Z7822,Z3018,Z3018⟩,Z4298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4488 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1046,(R Z5457 u106 106),Z1046,Z1046⟩,⟨(R (R u102 Z1971 102) u118 118),Z6747,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,(R u124 (R u116 Z3115 116) 124)⟩,⟨⟨(R u102 Z282 102),(R Z4807 u72 72),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1191 24),(R Z5733 u106 106),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2229,Z7017,Z2229,Z2229⟩,(R u127 Z3292 127)⟩,⟨⟨(R u76 Z606 76),Z5137,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1395,Z6104,Z1395,Z1395⟩,⟨Z2505,Z7226,Z2505,Z2505⟩,Z3616⟩,⟨⟨(R u79 Z748 79),(R Z5263 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1553,Z6460,Z1553,Z1553⟩,⟨(R u63 Z2814 63),(R Z7643 u34 34),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z3986 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4588 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1077 24),(R Z5538 u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2028,Z6817,Z2028,Z2028⟩,(R u127 Z3166 127)⟩,⟨⟨(R u24 Z365 24),(R Z4853 u72 72),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1236,(R Z5783 u100 100),Z1236,Z1236⟩,⟨Z2300,Z7098,Z2300,Z2300⟩,Z3359⟩,⟨⟨(R u79 Z645 79),(R Z5193 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1478,Z6168,Z1478,Z1478⟩,⟨(R u113 Z2534 113),(R Z7251 u34 34),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3697⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5297 u84 84) u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1655,(R Z6536 u34 34),Z1655,Z1655⟩,⟨(R u116 Z2891 116),(R Z7696 u34 34),(R u116 Z2891 116),(R u116 Z2891 116)⟩,(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4752 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,(R (R Z5569 u90 90) u106 106),Z1095,Z1095⟩,⟨(R u102 Z2070 102),(R Z6867 u118 118),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R Z3225 u118 118)⟩,⟨⟨(R u65 Z449 65),(R (R Z4884 u72 72) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1293,(R Z5849 u106 106),Z1293,Z1293⟩,⟨Z2352,(R Z7131 u34 34),Z2352,Z2352⟩,Z3467⟩,⟨⟨Z694,(R Z5211 u84 84),Z694,Z694⟩,⟨Z1503,(R Z6228 u118 118),Z1503,Z1503⟩,⟨(R u49 Z2609 49),(R Z7357 u34 34),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3763⟩,⟨⟨Z885,(R Z5335 u90 90),Z885,Z885⟩,⟨Z1788,Z6576,Z1788,Z1788⟩,⟨(R u113 Z2958 113),(R (R Z7757 u34 34) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4216 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4783 u72 72) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1168,Z5660,Z1168,Z1168⟩,⟨Z2143,(R Z6961 u34 34),Z2143,Z2143⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5068 u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1309,Z6012,Z1309,Z1309⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7172 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3555⟩,⟨⟨Z717,(R (R Z5230 u84 84) u90 90),Z717,Z717⟩,⟨Z1525,Z6336,Z1525,Z1525⟩,⟨(R u49 Z2706 49),(R Z7590 u34 34),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3854⟩,⟨⟨(R Z964 u84 84),(R Z5398 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1885,(R Z6668 u118 118),Z1885,Z1885⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7832 u118 118),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,Z4348⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4384 u90 90) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z971 24),Z5408,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1923,Z6700,Z1923,Z1923⟩,(R u127 Z3061 127)⟩,⟨⟨(R u65 Z232 65),(R Z4788 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1179 u88 88),(R Z5692 u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2155,(R Z6980 u118 118),Z2155,Z2155⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z557 79),Z5077,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1364,Z6036,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7191,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3575⟩,⟨⟨Z722,(R (R Z5237 u84 84) u100 100),Z722,Z722⟩,⟨Z1535,Z6416,Z1535,Z1535⟩,⟨(R u113 Z2743 113),Z7611,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4532,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1057,(R (R Z5514 u90 90) u106 106),Z1057,Z1057⟩,⟨Z1977,(R Z6754 u34 34),Z1977,Z1977⟩,(R u63 Z3127 63)⟩,⟨⟨(R u102 Z293 102),(R (R Z4818 u72 72) u90 90),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 Z1196 24),Z5746,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2241,Z7041,Z2241,Z2241⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨(R u76 Z611 76),(R (R Z5150 u100 100) u106 106),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R (R Z1420 u12 12) u60 60),Z6124,(R (R Z1420 u12 12) u60 60),(R (R Z1420 u12 12) u60 60)⟩,⟨(R u49 Z2515 49),Z7234,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3649⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5270 u84 84) u100 100) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6492,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2837 127),(R (R Z7650 u34 34) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R (R Z3996 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4656 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,(R (R Z5545 u90 90) u100 100),Z1082,Z1082⟩,⟨Z2037,(R Z6829 u34 34),Z2037,Z2037⟩,Z3197⟩,⟨⟨Z406,(R (R Z4860 u72 72) u100 100),Z406,Z406⟩,⟨Z1274,(R Z5822 u106 106),Z1274,Z1274⟩,⟨Z2328,Z7107,Z2328,Z2328⟩,Z3395⟩,⟨⟨(R u79 Z657 79),(R (R Z5198 u84 84) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1491,Z6190,Z1491,Z1491⟩,⟨(R u49 Z2546 49),Z7264,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3719⟩,⟨⟨(R u79 Z794 79),(R Z5304 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6546 u34 34),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2927 49),(R Z7736 u34 34),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z4176⟩⟩,⟨⟨⟨Z141,(R (R (R Z4770 u72 72) u84 84) u90 90),Z141,Z141⟩,⟨Z1119,(R Z5581 u90 90),Z1119,Z1119⟩,⟨Z2108,Z6894,Z2108,Z2108⟩,(R u63 Z3234 63)⟩,⟨⟨Z478,(R Z4897 u72 72),Z478,Z478⟩,⟨Z1298,Z5956,Z1298,Z1298⟩,⟨Z2361,Z7144,Z2361,Z2361⟩,Z3495⟩,⟨⟨Z703,(R Z5217 u84 84),Z703,Z703⟩,⟨Z1511,Z6250,Z1511,Z1511⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z7484 u118 118),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3774⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5362,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1814 u100 100),Z6608,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2988 u60 60),(R (R Z7764 u34 34) u118 118),(R Z2988 u60 60),(R Z2988 u60 60)⟩,(R Z4240 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4412 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z976 24),(R Z5420 u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u102 Z1955 102),(R Z6721 u34 34),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u124 (R u116 Z3105 116) 124)⟩,⟨⟨(R u65 Z239 65),(R Z4796 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1184 24),(R (R Z5710 u100 100) u106 106),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2197,(R Z6995 u34 34),Z2197,Z2197⟩,(R u63 Z3266 63)⟩,⟨⟨(R u76 Z599 76),(R Z5104 u90 90),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1382,Z6060,Z1382,Z1382⟩,⟨Z2475,Z7215,Z2475,Z2475⟩,Z3591⟩,⟨⟨(R u15 Z741 15),(R (R Z5248 u84 84) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1542,Z6432,Z1542,Z1542⟩,⟨Z2764,Z7626,Z2764,Z2764⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4552,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1069,(R Z5529 u90 90),Z1069,Z1069⟩,⟨Z2002,Z6763,Z2002,Z2002⟩,(R u127 Z3152 127)⟩,⟨⟨(R u15 Z320 15),(R (R Z4823 u72 72) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1200 24),(R Z5764 u100 100),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2247,Z7046,Z2247,Z2247⟩,Z3317⟩,⟨⟨(R u76 Z615 76),(R Z5173 u106 106),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u124 (R u76 Z1439 76) 124),Z6136,(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,⟨(R u113 Z2527 113),Z7239,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3661⟩,⟨⟨Z758,(R (R Z5276 u84 84) u100 100),Z758,Z758⟩,⟨Z1606,Z6504,Z1606,Z1606⟩,⟨(R u127 Z2847 127),Z7684,(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z4020 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4680,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1088 24),(R (R Z5550 u90 90) u100 100),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2047,(R Z6842 u34 34),Z2047,Z2047⟩,Z3203⟩,⟨⟨(R u1 Z426 1),(R (R Z4865 u72 72) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1285 u90 90),Z5832,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2343,Z7114,Z2343,Z2343⟩,Z3451⟩,⟨⟨Z669,(R Z5203 u84 84),Z669,Z669⟩,⟨Z1495,Z6200,Z1495,Z1495⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z7276 u118 118),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3741⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5311 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6554 u34 34),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2943 113),(R Z7748 u34 34),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4196 u84 84)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z4774 u72 72) u84 84) u100 100),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1127 u118 118),(R (R Z5610 u100 100) u106 106),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2133 u106 106),Z6906,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u76 Z496 76),(R Z5057 u84 84),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1302,Z5982,Z1302,Z1302⟩,⟨(R u102 Z2382 102),Z7154,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3517⟩,⟨⟨Z708,(R (R Z5222 u84 84) u90 90),Z708,Z708⟩,⟨Z1515,Z6278,Z1515,Z1515⟩,⟨(R u113 Z2635 113),Z7573,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3816⟩,⟨⟨Z917,Z5367,Z917,Z917⟩,⟨Z1825,Z6632,Z1825,Z1825⟩,⟨(R u124 Z2992 124),(R Z7801 u118 118),(R u124 Z2992 124),(R u124 Z2992 124)⟩,(R Z4288 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4444 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z987 24),Z5432,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u102 Z1963 102),Z6736,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u124 (R u116 Z3112 116) 124)⟩,⟨⟨(R Z272 u38 38),(R (R Z4803 u72 72) u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1188 24),(R Z5725 u106 106),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2214,Z7002,Z2214,Z2214⟩,(R u63 Z3273 63)⟩,⟨⟨(R u76 Z603 76),(R Z5114 u90 90),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1392,Z6088,Z1392,Z1392⟩,⟨Z2479,Z7220,Z2479,Z2479⟩,Z3613⟩,⟨⟨(R u79 Z745 79),(R Z5260 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1549 u90 90),Z6452,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2778 u38 38),Z7639,(R Z2778 u38 38),(R Z2778 u38 38)⟩,(R Z3980 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4572 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1074,(R (R Z5535 u90 90) u106 106),Z1074,Z1074⟩,⟨Z2024,Z6772,Z2024,Z2024⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 Z344 79),(R (R Z4849 u72 72) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1204 24),(R (R Z5770 u100 100) u106 106),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u124 (R u76 Z2278 76) 124),Z7095,(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,Z3327⟩,⟨⟨(R u15 Z621 15),Z5186,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1469,Z6152,Z1469,Z1469⟩,⟨(R u113 Z2531 113),Z7247,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3684⟩,⟨⟨(R u15 Z766 15),(R (R Z5293 u84 84) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1629,(R Z6526 u118 118),Z1629,Z1629⟩,⟨Z2859,(R Z7692 u34 34),Z2859,Z2859⟩,(R Z4036 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4708,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1092 24),(R (R Z5566 u90 90) u106 106),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R Z2054 u38 38),Z6856,(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3219⟩,⟨⟨(R u65 Z441 65),(R Z4879 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1290,(R Z5842 u106 106),Z1290,Z1290⟩,⟨Z2348,Z7121,Z2348,Z2348⟩,Z3460⟩,⟨⟨Z689,(R (R Z5208 u84 84) u90 90),Z689,Z689⟩,⟨Z1500,Z6216,Z1500,Z1500⟩,⟨(R u113 Z2577 113),Z7331,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3760⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5329 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1770,(R Z6566 u34 34),Z1770,Z1770⟩,⟨(R u113 Z2953 113),(R Z7753 u34 34),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4208 u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4779 u72 72) u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1141,Z5643,Z1141,Z1141⟩,⟨Z2139,Z6925,Z2139,Z2139⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5062 u84 84),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1306,(R Z5992 u34 34),Z1306,Z1306⟩,⟨(R u102 Z2394 102),Z7159,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3546⟩,⟨⟨Z714,(R (R Z5227 u84 84) u90 90),Z714,Z714⟩,⟨Z1519,Z6304,Z1519,Z1519⟩,⟨(R u116 (R (R Z2696 u84 84) u100 100) 116),Z7584,(R u116 (R (R Z2696 u84 84) u100 100) 116),(R u116 (R (R Z2696 u84 84) u100 100) 116)⟩,Z3847⟩,⟨⟨Z939,Z5372,Z939,Z939⟩,⟨(R Z1843 u52 52),Z6652,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u63 Z3036 63),Z7823,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4500,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1048,Z5458,Z1048,Z1048⟩,⟨(R (R u102 Z1973 102) u118 118),Z6748,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,(R u124 (R u116 Z3117 116) 124)⟩,⟨⟨(R u102 Z283 102),(R Z4809 u72 72),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u24 Z1192 24),(R Z5734 u106 106),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2236,Z7018,Z2236,Z2236⟩,(R u127 Z3293 127)⟩,⟨⟨(R u76 Z607 76),(R Z5138 u100 100),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1396,Z6106,Z1396,Z1396⟩,⟨(R u49 Z2509 49),Z7227,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3618⟩,⟨⟨(R u79 Z749 79),(R Z5264 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6472,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2815 63),(R Z7645 u34 34),(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z3988 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4624 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1078 24),(R Z5539 u90 90),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2029,Z6818,Z2029,Z2029⟩,Z3175⟩,⟨⟨Z366,(R Z4854 u72 72),Z366,Z366⟩,⟨Z1256,(R Z5785 u100 100),Z1256,Z1256⟩,⟨Z2318,Z7100,Z2318,Z2318⟩,Z3372⟩,⟨⟨(R u79 Z646 79),(R (R Z5194 u84 84) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1480,Z6170,Z1480,Z1480⟩,⟨(R u113 Z2535 113),(R Z7252 u34 34),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3703⟩,⟨⟨(R u79 Z787 79),(R Z5299 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1656 u88 88),(R Z6538 u34 34),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2909 u88 88) u118 118),Z7717,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z4160⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4756 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1096,(R (R Z5571 u90 90) u106 106),Z1096,Z1096⟩,⟨(R (R Z2081 u72 72) u100 100),Z6868,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,(R Z3227 u118 118)⟩,⟨⟨(R u65 Z450 65),(R (R Z4885 u72 72) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1294,Z5856,Z1294,Z1294⟩,⟨Z2354,(R Z7132 u34 34),Z2354,Z2354⟩,Z3488⟩,⟨⟨Z695,(R (R Z5212 u84 84) u100 100),Z695,Z695⟩,⟨Z1504,Z6232,Z1504,Z1504⟩,⟨(R u49 Z2610 49),(R Z7361 u34 34),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3764⟩,⟨⟨Z886,(R Z5336 u90 90),Z886,Z886⟩,⟨Z1789,Z6580,Z1789,Z1789⟩,⟨Z2961,(R Z7758 u34 34),Z2961,Z2961⟩,(R Z4224 u84 84)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4784 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1171,Z5662,Z1171,Z1171⟩,⟨Z2146,Z6964,Z2146,Z2146⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z550 79),(R Z5069 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1314,Z6016,Z1314,Z1314⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7176,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3560⟩,⟨⟨Z718,(R (R Z5231 u84 84) u90 90),Z718,Z718⟩,⟨Z1528,Z6404,Z1528,Z1528⟩,⟨(R u49 Z2707 49),(R Z7591 u34 34),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3861⟩,⟨⟨(R Z965 u84 84),(R Z5399 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1886,Z6672,Z1886,Z1886⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7833,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,Z4356⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4396 u90 90) u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z972,Z5411,Z972,Z972⟩,⟨(R u102 Z1951 102),(R Z6712 u118 118),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u65 Z233 65),(R (R Z4789 u72 72) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1180 u88 88),Z5698,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2159,Z6988,Z2159,Z2159⟩,(R u127 Z3261 127)⟩,⟨⟨(R u76 Z593 76),Z5087,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1369,Z6050,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7192 u34 34),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3582⟩,⟨⟨Z723,(R (R Z5240 u84 84) u106 106),Z723,Z723⟩,⟨Z1536,Z6420,Z1536,Z1536⟩,⟨(R u113 Z2744 113),Z7613,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3879⟩⟩,⟨⟨⟨Z35,Z4536,Z35,Z35⟩,⟨Z1058,(R Z5521 u90 90),Z1058,Z1058⟩,⟨Z1978,Z6757,Z1978,Z1978⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4819 u72 72) u90 90) u106 106),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 Z1197 24),Z5749,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2242,Z7042,Z2242,Z2242⟩,(R u127 Z3298 127)⟩,⟨⟨(R u76 Z612 76),(R Z5153 u100 100),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u76 Z1426 76),Z6128,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2524 49),(R Z7236 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3651⟩,⟨⟨(R u79 Z754 79),(R (R Z5271 u84 84) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6494 u34 34),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2840 127),(R Z7651 u34 34),(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z4006 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4660 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1083,(R (R Z5546 u90 90) u100 100),Z1083,Z1083⟩,⟨Z2038,Z6835,Z2038,Z2038⟩,Z3200⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4861 u72 72) u100 100) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1280,Z5824,Z1280,Z1280⟩,⟨Z2329,(R Z7108 u34 34),Z2329,Z2329⟩,Z3412⟩,⟨⟨(R u79 Z658 79),(R Z5200 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1492,Z6192,Z1492,Z1492⟩,⟨(R u49 Z2548 49),Z7265,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3721⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5306 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6548 u34 34),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2930 49),(R Z7737 u34 34),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z4188⟩⟩,⟨⟨⟨Z160,(R (R Z4771 u72 72) u84 84),Z160,Z160⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5583 u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2128,Z6900,Z2128,Z2128⟩,(R u63 Z3238 63)⟩,⟨⟨(R Z483 u12 12),(R Z4898 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1299,Z5960,Z1299,Z1299⟩,⟨Z2364,Z7145,Z2364,Z2364⟩,Z3496⟩,⟨⟨Z704,(R Z5218 u84 84),Z704,Z704⟩,⟨Z1512,(R Z6254 u34 34),Z1512,Z1512⟩,⟨(R u113 Z2632 113),Z7567,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3810⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5363 u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1815 u100 100),Z6616,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2989 u60 60),(R Z7765 u34 34),(R Z2989 u60 60),(R Z2989 u60 60)⟩,(R Z4244 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4420 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z981 24),(R (R Z5424 u90 90) u106 106),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u102 Z1957 102),Z6727,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u124 (R u116 Z3106 116) 124)⟩,⟨⟨Z247,(R Z4798 u72 72),Z247,Z247⟩,⟨(R u24 Z1185 24),(R Z5713 u100 100),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2203,(R Z6997 u34 34),Z2203,Z2203⟩,(R u63 Z3267 63)⟩,⟨⟨(R u76 Z600 76),(R (R Z5105 u90 90) u100 100),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1388,(R Z6062 u34 34),Z1388,Z1388⟩,⟨Z2476,Z7216,Z2476,Z2476⟩,Z3593⟩,⟨⟨(R u79 Z742 79),(R Z5255 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1546,Z6436,Z1546,Z1546⟩,⟨Z2775,Z7629,Z2775,Z2775⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4560 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1070,(R Z5531 u90 90),Z1070,Z1070⟩,⟨Z2003,Z6767,Z2003,Z2003⟩,(R u127 Z3153 127)⟩,⟨⟨(R u79 Z340 79),(R Z4827 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1201 24),(R Z5765 u100 100),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2253,Z7052,Z2253,Z2253⟩,Z3324⟩,⟨⟨(R u76 Z616 76),(R Z5174 u106 106),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1447,Z6140,Z1447,Z1447⟩,⟨(R u113 Z2528 113),Z7241,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3668⟩,⟨⟨(R u15 Z760 15),(R Z5288 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u24 Z1617 24),Z6508,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u127 Z2849 127),(R Z7688 u34 34),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R (R Z4024 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4684,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1089 24),(R (R Z5559 u90 90) u106 106),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2048,(R Z6843 u34 34),Z2048,Z2048⟩,Z3209⟩,⟨⟨(R u65 Z434 65),(R (R Z4867 u72 72) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1286 u90 90),Z5834,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2344,(R Z7116 u118 118),Z2344,Z2344⟩,Z3452⟩,⟨⟨Z671,(R Z5204 u84 84),Z671,Z671⟩,⟨Z1496,Z6204,Z1496,Z1496⟩,⟨(R u116 (R u113 Z2571 113) 116),Z7277,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,Z3756⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5316,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6556 u34 34),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2946 113),(R Z7749 u34 34),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4197 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z4776 u72 72) u84 84),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z5633 u106 106),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R Z2134 u106 106),(R Z6907 u34 34),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3249 127)⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z5058 u84 84),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1303,Z5984,Z1303,Z1303⟩,⟨(R u102 Z2383 102),(R Z7156 u118 118),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3519⟩,⟨⟨Z709,(R (R Z5223 u84 84) u90 90),Z709,Z709⟩,⟨Z1516,Z6280,Z1516,Z1516⟩,⟨(R u113 Z2636 113),Z7574,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3817⟩,⟨⟨Z922,Z5368,Z922,Z922⟩,⟨Z1827,Z6636,Z1827,Z1827⟩,⟨(R u124 Z3002 124),Z7802,(R u124 Z3002 124),(R u124 Z3002 124)⟩,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4472,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,(R Z5454 u100 100),Z1023,Z1023⟩,⟨(R u102 Z1965 102),(R Z6738 u34 34),(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R u124 Z3113 124)⟩,⟨⟨(R Z273 u38 38),(R Z4805 u72 72),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1189 24),Z5728,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2217,Z7009,Z2217,Z2217⟩,(R u63 Z3274 63)⟩,⟨⟨(R u76 Z604 76),Z5127,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1393,(R Z6094 u118 118),Z1393,Z1393⟩,⟨Z2503,Z7221,Z2503,Z2503⟩,Z3614⟩,⟨⟨(R u79 Z746 79),(R (R Z5261 u84 84) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1550,(R Z6454 u34 34),Z1550,Z1550⟩,⟨(R Z2779 u38 38),(R Z7641 u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩,(R (R Z3982 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4576 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1075,(R Z5536 u90 90),Z1075,Z1075⟩,⟨Z2025,Z6774,Z2025,Z2025⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z346 79),(R Z4851 u72 72),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1208 24),(R (R Z5773 u100 100) u106 106),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u124 (R u76 Z2287 76) 124),Z7096,(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,Z3352⟩,⟨⟨(R u15 Z622 15),Z5189,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1470,Z6156,Z1470,Z1470⟩,⟨(R u113 Z2532 113),(R Z7248 u34 34),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3686⟩,⟨⟨(R u15 Z767 15),(R (R Z5294 u84 84) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1653 u88 88),Z6532,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u24 Z2874 24),(R Z7693 u34 34),(R u24 Z2874 24),(R u24 Z2874 24)⟩,(R Z4040 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4712,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1093,(R (R Z5567 u90 90) u106 106),Z1093,Z1093⟩,⟨(R u102 Z2058 102),Z6864,(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3222⟩,⟨⟨(R u65 Z446 65),(R Z4880 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1291,(R Z5843 u106 106),Z1291,Z1291⟩,⟨Z2349,Z7127,Z2349,Z2349⟩,Z3462⟩,⟨⟨Z692,(R Z5209 u84 84),Z692,Z692⟩,⟨Z1501,Z6220,Z1501,Z1501⟩,⟨(R u49 Z2607 49),(R Z7333 u34 34),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3761⟩,⟨⟨Z864,(R (R Z5330 u90 90) u100 100),Z864,Z864⟩,⟨Z1772,(R Z6568 u34 34),Z1772,Z1772⟩,⟨(R u113 Z2955 113),(R Z7754 u34 34),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4210 u84 84)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4780 u72 72) u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1142,(R Z5653 u100 100),Z1142,Z1142⟩,⟨Z2140,(R Z6936 u34 34),Z2140,Z2140⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5063 u84 84) u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1307,Z6004,Z1307,Z1307⟩,⟨(R Z2397 u106 106),Z7163,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3547⟩,⟨⟨Z715,(R (R (R Z5228 u84 84) u90 90) u106 106),Z715,Z715⟩,⟨Z1520,(R Z6310 u34 34),Z1520,Z1520⟩,⟨Z2700,Z7587,Z2700,Z2700⟩,Z3848⟩,⟨⟨Z940,(R Z5377 u100 100),Z940,Z940⟩,⟨(R (R Z1844 u34 34) u52 52),Z6656,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u63 Z3037 63),Z7826,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4516 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1051,Z5460,Z1051,Z1051⟩,⟨(R (R u102 Z1974 102) u118 118),Z6751,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,(R u124 Z3120 124)⟩,⟨⟨Z290,(R Z4810 u72 72),Z290,Z290⟩,⟨(R u24 Z1193 24),(R Z5735 u106 106),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2237,(R Z7020 u118 118),Z2237,Z2237⟩,(R u127 Z3294 127)⟩,⟨⟨(R u76 Z608 76),(R Z5141 u106 106),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1399,Z6108,Z1399,Z1399⟩,⟨(R u49 Z2510 49),(R Z7228 u34 34),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3619⟩,⟨⟨(R u79 Z750 79),(R Z5265 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6474,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z2824 63),(R Z7646 u34 34),(R u63 Z2824 63),(R u63 Z2824 63)⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4628,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1079 24),(R Z5541 u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2030,(R Z6819 u34 34),Z2030,Z2030⟩,Z3177⟩,⟨⟨(R u24 Z369 24),(R Z4855 u72 72),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1259,(R Z5817 u106 106),Z1259,Z1259⟩,⟨Z2319,Z7101,Z2319,Z2319⟩,Z3375⟩,⟨⟨(R u79 Z647 79),(R Z5195 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1481,Z6172,Z1481,Z1481⟩,⟨(R u113 Z2537 113),(R (R Z7255 u34 34) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3708⟩,⟨⟨(R u79 Z788 79),(R Z5300 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1657 u88 88),(R Z6540 u34 34),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2912,Z7723,Z2912,Z2912⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4757 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1107,(R Z5573 u90 90),Z1107,Z1107⟩,⟨Z2083,Z6874,Z2083,Z2083⟩,(R Z3228 u118 118)⟩,⟨⟨(R u65 Z452 65),(R (R Z4886 u72 72) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1295,Z5859,Z1295,Z1295⟩,⟨Z2355,(R Z7133 u34 34),Z2355,Z2355⟩,Z3489⟩,⟨⟨Z696,(R Z5214 u84 84),Z696,Z696⟩,⟨Z1506,Z6242,Z1506,Z1506⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7442 u118 118),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3765⟩,⟨⟨Z887,(R Z5339 u90 90),Z887,Z887⟩,⟨Z1809,Z6584,Z1809,Z1809⟩,⟨Z2971,(R Z7759 u34 34),Z2971,Z2971⟩,(R (R Z4228 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4785 u72 72) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1174,(R (R Z5665 u100 100) u106 106),Z1174,Z1174⟩,⟨Z2148,Z6970,Z2148,Z2148⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z551 79),(R Z5070 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1341,(R Z6024 u118 118),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7178 u34 34),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3566⟩,⟨⟨Z719,(R (R Z5232 u84 84) u90 90),Z719,Z719⟩,⟨Z1529,Z6408,Z1529,Z1529⟩,⟨(R u49 Z2719 49),(R Z7592 u34 34),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3866⟩,⟨⟨(R Z966 u84 84),(R Z5402 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1894 u38 38),(R Z6684 u118 118),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7836,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,Z4360⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4400 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z973,Z5414,Z973,Z973⟩,⟨(R u102 Z1952 102),Z6714,(R u102 Z1952 102),(R u102 Z1952 102)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u65 Z237 65),(R (R Z4792 u72 72) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1181,Z5706,Z1181,Z1181⟩,⟨Z2191,(R Z6990 u118 118),Z2191,Z2191⟩,(R u127 Z3263 127)⟩,⟨⟨(R u76 Z594 76),(R Z5088 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1375,Z6054,Z1375,Z1375⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7198,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3585⟩,⟨⟨(R u15 Z726 15),(R Z5244 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1540,Z6424,Z1540,Z1540⟩,⟨(R u113 Z2745 113),Z7617,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4540,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1063,(R (R Z5522 u90 90) u100 100),Z1063,Z1063⟩,⟨Z1983,Z6759,Z1983,Z1983⟩,(R u63 Z3140 63)⟩,⟨⟨(R u15 Z308 15),(R (R Z4821 u72 72) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1198 24),Z5751,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2243,(R Z7043 u34 34),Z2243,Z2243⟩,(R u127 Z3299 127)⟩,⟨⟨(R u76 Z613 76),(R Z5156 u100 100),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u124 Z1427 124),(R Z6130 u34 34),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u113 Z2525 113),Z7237,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3654⟩,⟨⟨(R u79 Z755 79),(R (R Z5273 u84 84) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6496 u34 34),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2841 127),Z7667,(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z4008 u72 72)⟩⟩,⟨⟨⟨Z87,(R Z4664 u106 106),Z87,Z87⟩,⟨Z1086,(R (R Z5547 u90 90) u100 100),Z1086,Z1086⟩,⟨Z2039,(R Z6839 u34 34),Z2039,Z2039⟩,Z3201⟩,⟨⟨(R u1 Z414 1),(R (R Z4863 u72 72) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1282 u90 90),Z5828,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2330,Z7110,Z2330,Z2330⟩,Z3417⟩,⟨⟨(R u79 Z659 79),(R (R Z5201 u84 84) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1493,(R Z6194 u34 34),Z1493,Z1493⟩,⟨(R u49 Z2550 49),Z7273,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3733⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5307 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6550 u34 34),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2932 49),(R Z7740 u34 34),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4190 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4772 u72 72) u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5598 u100 100),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R Z2130 u106 106),Z6902,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u63 Z3241 63)⟩,⟨⟨Z484,(R Z4900 u72 72),Z484,Z484⟩,⟨Z1300,Z5964,Z1300,Z1300⟩,⟨Z2367,Z7151,Z2367,Z2367⟩,Z3498⟩,⟨⟨Z705,(R Z5219 u84 84),Z705,Z705⟩,⟨Z1513,(R Z6256 u34 34),Z1513,Z1513⟩,⟨(R u113 Z2633 113),(R Z7568 u34 34),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3811⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5365,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1817,(R Z6624 u118 118),Z1817,Z1817⟩,⟨Z2990,(R (R Z7768 u34 34) u118 118),Z2990,Z2990⟩,Z4268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4428,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z982 24),(R Z5428 u90 90),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u102 Z1959 102),Z6731,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u124 (R u116 Z3108 116) 124)⟩,⟨⟨(R Z270 u38 38),(R (R Z4799 u72 72) u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1186 24),(R Z5714 u100 100),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2210,(R (R Z6999 u34 34) u118 118),Z2210,Z2210⟩,(R u63 Z3268 63)⟩,⟨⟨(R u76 Z601 76),(R (R Z5108 u90 90) u106 106),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1389,(R Z6064 u34 34),Z1389,Z1389⟩,⟨Z2477,(R Z7217 u34 34),Z2477,Z2477⟩,Z3596⟩,⟨⟨(R u79 Z743 79),(R Z5257 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1547 u90 90),Z6446,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2776 u38 38),(R Z7632 u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4564 u100 100) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1071,(R (R Z5532 u90 90) u100 100),Z1071,Z1071⟩,⟨Z2004,(R Z6769 u34 34),Z2004,Z2004⟩,(R u127 Z3154 127)⟩,⟨⟨(R u79 Z341 79),(R Z4838 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1202 24),(R (R Z5768 u100 100) u106 106),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u124 Z2274 124),(R Z7058 u34 34),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3325⟩,⟨⟨(R u76 Z617 76),(R Z5177 u106 106),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1452,Z6144,Z1452,Z1452⟩,⟨(R u113 Z2529 113),Z7244,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3680⟩,⟨⟨(R u15 Z761 15),(R Z5289 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u24 Z1623 24),Z6512,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u127 Z2850 127),(R Z7690 u34 34),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4692,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1090 24),(R Z5560 u90 90),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2049,(R Z6844 u34 34),Z2049,Z2049⟩,Z3210⟩,⟨⟨(R u65 Z437 65),(R (R Z4876 u72 72) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1287,(R Z5838 u106 106),Z1287,Z1287⟩,⟨Z2345,Z7117,Z2345,Z2345⟩,Z3456⟩,⟨⟨Z683,(R Z5205 u84 84),Z683,Z683⟩,⟨Z1497,Z6208,Z1497,Z1497⟩,⟨(R u113 Z2575 113),Z7283,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3758⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5324,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z6562 u34 34) u118 118),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2947 113),(R Z7750 u34 34),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R Z4199 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z4777 u72 72) u84 84) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1129,(R Z5634 u106 106),Z1129,Z1129⟩,⟨Z2135,Z6910,Z2135,Z2135⟩,(R u127 Z3250 127)⟩,⟨⟨Z512,(R (R Z5059 u84 84) u90 90),Z512,Z512⟩,⟨Z1304,Z5988,Z1304,Z1304⟩,⟨(R u102 Z2388 102),Z7157,(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3524⟩,⟨⟨Z711,(R (R Z5224 u84 84) u90 90),Z711,Z711⟩,⟨Z1517,Z6290,Z1517,Z1517⟩,⟨(R u124 (R u116 Z2678 116) 124),Z7577,(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩,Z3823⟩,⟨⟨Z935,Z5369,Z935,Z935⟩,⟨Z1836,Z6640,Z1836,Z1836⟩,⟨(R (R Z3016 u90 90) u106 106),Z7819,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4476 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1045,Z5456,Z1045,Z1045⟩,⟨(R u102 Z1968 102),Z6741,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u124 (R u116 Z3114 116) 124)⟩,⟨⟨Z281,(R (R Z4806 u72 72) u106 106),Z281,Z281⟩,⟨(R u24 Z1190 24),(R Z5732 u106 106),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2224,Z7016,Z2224,Z2224⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨(R u76 Z605 76),Z5135,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1394,Z6100,Z1394,Z1394⟩,⟨Z2504,Z7223,Z2504,Z2504⟩,Z3615⟩,⟨⟨(R u79 Z747 79),(R Z5262 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1552 u90 90),(R Z6456 u34 34),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨Z2806,Z7642,Z2806,Z2806⟩,(R (R Z3984 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4580 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R Z5537 u90 90),Z1076,Z1076⟩,⟨Z2027,Z6811,Z2027,Z2027⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z349 u72 72),(R (R Z4852 u72 72) u106 106),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1235,(R Z5779 u100 100),Z1235,Z1235⟩,⟨Z2295,(R Z7097 u34 34),Z2295,Z2295⟩,Z3357⟩,⟨⟨(R u15 Z634 15),Z5191,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1471,(R Z6164 u118 118),Z1471,Z1471⟩,⟨(R u113 Z2533 113),(R Z7250 u34 34),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3694⟩,⟨⟨(R u15 Z768 15),(R (R Z5295 u84 84) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1654 u88 88),(R Z6534 u34 34),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u24 Z2875 24),(R (R Z7695 u34 34) u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z4148⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4720,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1094,(R (R Z5568 u90 90) u106 106),Z1094,Z1094⟩,⟨(R u102 Z2059 102),Z6865,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R Z3224 u118 118)⟩,⟨⟨(R u65 Z447 65),(R (R Z4883 u72 72) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1292,(R Z5846 u106 106),Z1292,Z1292⟩,⟨Z2351,(R Z7130 u34 34),Z2351,Z2351⟩,Z3465⟩,⟨⟨Z693,(R Z5210 u84 84),Z693,Z693⟩,⟨Z1502,(R Z6226 u118 118),Z1502,Z1502⟩,⟨(R u49 Z2608 49),(R Z7355 u34 34),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3762⟩,⟨⟨Z875,(R Z5334 u90 90),Z875,Z875⟩,⟨Z1782,Z6572,Z1782,Z1782⟩,⟨(R u113 Z2956 113),(R Z7755 u34 34),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4212 u84 84)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4781 u72 72) u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1167,(R Z5656 u106 106),Z1167,Z1167⟩,⟨Z2142,(R Z6944 u118 118),Z2142,Z2142⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5066 u84 84) u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1308,Z6008,Z1308,Z1308⟩,⟨Z2401,Z7169,Z2401,Z2401⟩,Z3553⟩,⟨⟨Z716,(R (R Z5229 u84 84) u90 90),Z716,Z716⟩,⟨Z1522,Z6320,Z1522,Z1522⟩,⟨(R u49 Z2701 49),(R Z7588 u34 34),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3849⟩,⟨⟨Z960,Z5392,Z960,Z960⟩,⟨Z1871,Z6660,Z1871,Z1871⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7829,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4524,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1052,Z5461,Z1052,Z1052⟩,⟨(R (R u102 Z1975 102) u118 118),Z6752,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,Z3124⟩,⟨⟨(R u102 Z291 102),(R (R Z4815 u72 72) u90 90),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 Z1194 24),(R Z5737 u106 106),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2238,Z7021,Z2238,Z2238⟩,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨(R u76 Z609 76),Z5145,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1405,Z6112,Z1405,Z1405⟩,⟨(R u49 Z2511 49),Z7231,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3620⟩,⟨⟨(R u79 Z751 79),(R Z5267 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6476,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z2826 63),(R Z7647 u34 34),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z3992 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4636,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1080 24),(R (R Z5543 u90 90) u100 100),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2035,Z6822,Z2035,Z2035⟩,Z3194⟩,⟨⟨(R u24 Z372 24),(R Z4856 u72 72),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1260,(R Z5818 u106 106),Z1260,Z1260⟩,⟨Z2321,Z7102,Z2321,Z2321⟩,Z3378⟩,⟨⟨(R u79 Z648 79),(R Z5196 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1482,Z6184,Z1482,Z1482⟩,⟨(R u113 Z2540 113),(R Z7256 u34 34),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3716⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5302 u84 84),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1659,(R Z6542 u34 34),Z1659,Z1659⟩,⟨(R u49 Z2920 49),Z7729,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4768 u72 72) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1108,(R Z5577 u90 90),Z1108,Z1108⟩,⟨Z2084,Z6889,Z2084,Z2084⟩,(R Z3229 u118 118)⟩,⟨⟨Z459,(R (R Z4888 u72 72) u106 106),Z459,Z459⟩,⟨Z1296,Z5865,Z1296,Z1296⟩,⟨Z2358,(R (R Z7135 u34 34) u118 118),Z2358,Z2358⟩,Z3491⟩,⟨⟨Z697,(R (R Z5215 u84 84) u106 106),Z697,Z697⟩,⟨Z1507,Z6246,Z1507,Z1507⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7446 u34 34),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3771⟩,⟨⟨Z888,Z5341,Z888,Z888⟩,⟨(R Z1812 u100 100),Z6588,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2984,(R (R Z7761 u34 34) u118 118),Z2984,Z2984⟩,(R Z4232 u84 84)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4786 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1176 u88 88),(R Z5688 u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2149,Z6971,Z2149,Z2149⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z555 79),(R Z5072 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1343,Z6028,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7181,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3569⟩,⟨⟨Z720,(R (R Z5234 u84 84) u90 90),Z720,Z720⟩,⟨Z1530,(R Z6410 u34 34),Z1530,Z1530⟩,⟨(R u113 Z2738 113),(R Z7596 u34 34),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3868⟩,⟨⟨(R Z967 u84 84),Z5403,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1896 u38 38),Z6688,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3056 127),Z7839,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4380 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21369 ok21369)
