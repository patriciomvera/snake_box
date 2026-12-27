import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s30604 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178813) (lf 91270471270436) (lf 57349)) (node (lf 128105521160357) (lf 1117005970372755534) (lf 128105521160357) (lf 128105521160357)) (node (lf 59929625468941) (lf 7379535391378320605224) (lf 59929625468941) (lf 59929625468941)) (node (lf 9150666052578913616040) (lf 1135024762163740748) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 13624270987) (lf 3228009) (lf 101166210285606) (lf 13624270987)) (node (lf 3154452497) (lf 1080958476085461008) (lf 3154452497) (lf 3154452497)) (node (lf 8043744303020015894674) (lf 8855256905078282829868) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16309182643) (lf 891789696731439116) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 15033982992) (lf 9002947954557074407474) (lf 1237015)) (node (lf 66524279136309) (lf 981902372551442448) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733373595) (lf 1008916279371300910) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255135803) (lf 14093639762) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269911) (lf 123156980588590) (lf 16375513176) (lf 1269911)) (node (lf 1630403) (lf 8043708243428550230044) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 1008916279908171830) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 134149814779916) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 3342667) (lf 7674647265562168016932) (lf 1204359)) (node (lf 6862972516324592599178) (lf 123159932780579) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8191291231262545068174) (lf 1080956277062467624) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110016824881924623630630956) (lf 8043744299713359953998) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 774704907278172292) (lf 3539315) (lf 9002947947960004640806) (lf 774704907278172292)) (node (lf 1089973376620322978) (lf 102258474123280) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12544308438262711230484) (lf 954857684640301100) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 139104664576213) (lf 122605479493652) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12349259924) (lf 927848736091652124) (lf 134152767569976) (lf 12349259924)) (node (lf 94905178124558541550665770) (lf 756690502795198492) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605853) (lf 963870381587218484) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792886373586534460) (lf 1099000918181838922) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1351717) (lf 131948911951907) (lf 1098992666073038928) (lf 1351717)) (node (lf 118211393167559) (lf 1117015863360159772) (lf 118211393167559) (lf 118211393167559)) (node (lf 7852630117) (lf 1080966172667117626) (lf 7852630117) (lf 7852630117)) (node (lf 3391773) (lf 6936714443421567451156) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3195219) (lf 8560136017098110894116) (lf 10000375941)) (node (lf 3020201997) (lf 1135043458626453624) (lf 3020201997) (lf 3020201997)) (node (lf 12396576851988690042896) (lf 1117015864165466152) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040911055) (lf 9150566961834990714964) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973581) (lf 3391869) (lf 11409227818) (lf 1140973581)) (node (lf 64325524332597) (lf 1116992771199516688) (lf 64325524332597) (lf 64325524332597)) (node (lf 103367511432038939215151126) (lf 8043744281021662281772) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 14966636582) (lf 16712130775) (lf 16712130775))) (node (node (lf 8043618171440365453450) (lf 107213658619944) (lf 12617351228) (lf 8043618171440365453450)) (node (lf 1548349) (lf 9297933718055750565916) (lf 1548349) (lf 1548349)) (node (lf 139103322218653) (lf 1117002666804314164) (lf 139103322218653) (lf 139103322218653)) (node (lf 115457138689183988937637950) (lf 7453223273088327909388) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 30239724216359) (lf 954870335869190202) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101532535098593321030) (lf 8855211866882985787432) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16040911047) (lf 8043708267617806041160) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 6789203541226405904404) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1646727) (lf 3490139) (lf 936838889694953508) (lf 1646727)) (node (lf 103365704188044) (lf 954855485616750608) (lf 103365704188044) (lf 103365704188044)) (node (lf 63227623530515) (lf 9150368781461153497132) (lf 63227623530515) (lf 63227623530515)) (node (lf 140753663541456) (lf 1117015867520909402) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 7748434236364146507923) (lf 94568939094032) (lf 9002839868166017318962) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 119852807847952) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549287205854937160) (lf 900815587817979950) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 113643749955258445145505848) (lf 1004406083345154104) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121506572181645) (lf 981891932693938220) (lf 13556875338) (lf 121506572181645)) (node (lf 16980091037) (lf 9297996768450533867548) (lf 16980091037) (lf 16980091037)) (node (lf 141302345474257) (lf 963886874261880884) (lf 141302345474257) (lf 141302345474257)) (node (lf 17249050865) (lf 9002812825677532119052) (lf 17249050865) (lf 17249050865))) (node (node (lf 2751782949) (lf 1135017070347386952) (lf 2751782949) (lf 2751782949)) (node (lf 129207314800843) (lf 837761893560385576) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803303) (lf 9298276015816687157320) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391797) (lf 114359142055956) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548869) (lf 3211591) (lf 6567806592340562624548) (lf 548869)) (node (lf 1400875) (lf 123159530078243) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 9150422822457658785832) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 1135026961187029068) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 3178861) (lf 108862791794726) (lf 7453250302387237781643)) (node (lf 7583670313) (lf 819750793317302288) (lf 7583670313) (lf 7583670313)) (node (lf 1744981) (lf 1008908582655574060) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 122604942622732) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237127) (lf 136352529055760) (lf 9003056040948131495986) (lf 1237127)) (node (lf 1405189058262892584) (lf 123159932780560) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 138003407790235) (lf 1116988373153185838) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980598971) (lf 14764728412) (lf 16980598971) (lf 16980598971))) (node (node (lf 1826967) (lf 1116999921649516590) (lf 15570141288) (lf 1826967)) (node (lf 47834058006599) (lf 9298086840443081441308) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892515) (lf 7896161326730020814902) (lf 1892515) (lf 1892515)) (node (lf 3326221) (lf 7748542315054057996300) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3408207) (lf 801730900873592868) (lf 1335435)) (node (lf 8633913991695749628042) (lf 1117012567442522202) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1712209) (lf 7896161319033439420456) (lf 1712209) (lf 1712209)) (node (lf 110016824881924623227781164) (lf 9298140911126400680014) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 774704907278172292) (lf 3277173) (lf 1098969576329019430) (lf 774704907278172292)) (node (lf 33538930286643) (lf 116553870114832) (lf 33538930286643) (lf 33538930286643)) (node (lf 134705007206549) (lf 1116987273641558060) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664461525) (lf 1004403882979688484) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3959644179) (lf 123155771842588) (lf 936849884811231288) (lf 3959644179)) (node (lf 103916399648923) (lf 756690504405811228) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718491165) (lf 927843783054671924) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304224719069) (lf 134155384815704) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88255274378863047984037892) (lf 138551552344116) (lf 9003002015344788996178) (lf 88255274378863047984037892)) (node (lf 127008023109831) (lf 9298275991627431346204) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241445) (lf 9150539925943575281722) (lf 15638241445) (lf 15638241445)) (node (lf 3522845) (lf 8560027921910960783380) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3342675) (lf 111061680865316) (lf 4765048839)) (node (lf 7315234829) (lf 85765396856848) (lf 7315234829) (lf 7315234829)) (node (lf 132506252353743) (lf 9298275998224501112872) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 9150666041026793046100) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 3539325) (lf 8560226092389193351210) (lf 3422724115)) (node (lf 33538661720085) (lf 123157785034768) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804116164759) (lf 9298122878036193493036) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781975) (lf 14966669354) (lf 16577781975) (lf 16577781975))) (node (node (lf 85835946946058649289785356) (lf 1080956280485314600) (lf 111063962566726) (lf 85835946946058649289785356)) (node (lf 33538661785629) (lf 837755296490618908) (lf 33538661785629) (lf 33538661785629)) (node (lf 9298167940976811344028) (lf 119852807847988) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2105567) (lf 738667311950757900) (lf 2105567) (lf 2105567))) (node (node (lf 88859811084653856798556166) (lf 1080966176089964602) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638077641) (lf 6715398561528040243240) (lf 15638077641) (lf 15638077641)) (node (lf 15503777959) (lf 9150539933640156676168) (lf 15503777959) (lf 15503777959)) (node (lf 3244331) (lf 7674647256766074994708) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13490266245) (lf 3277149) (lf 90167201955876) (lf 13490266245)) (node (lf 96218744414351) (lf 1134999473395925008) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438002440724053245970) (lf 94563100688428) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 1135039062526099568) (lf 7852679251) (lf 7852679251))) (node (node (lf 29139004465157) (lf 13086654480) (lf 846774593728774194) (lf 29139004465157)) (node (lf 135802102669479) (lf 138546787221520) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549304248486494280) (lf 963865983540690990) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 141303956283625) (lf 12617244732) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 990878240020267148) (lf 123158389948460) (lf 120960238452816) (lf 990878240020267148)) (node (lf 516151) (lf 8043681221830785957916) (lf 516151) (lf 516151)) (node (lf 140752589668560) (lf 123159664312372) (lf 140752589668560) (lf 140752589668560)) (node (lf 17249018081) (lf 828739304498331660) (lf 17249018081) (lf 17249018081))) (node (node (lf 7046766631) (lf 119859854393420) (lf 7046766631) (lf 7046766631)) (node (lf 981897982089117834) (lf 954855485616848936) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905372803301) (lf 123159127375948) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408183) (lf 127553281785876) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286739) (lf 3342663) (lf 7674611236765148987428) (lf 286739)) (node (lf 90068884478223274941366282) (lf 1117009268907638868) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912858300559) (lf 1008916278968647720) (lf 114912858300559) (lf 114912858300559)) (node (lf 15772246187) (lf 1117024657037197388) (lf 15772246187) (lf 15772246187))) (node (node (lf 24740957921293) (lf 3309933) (lf 11140792358) (lf 24740957921293)) (node (lf 1369155862324903952) (lf 927837185984806928) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 64327672045651) (lf 7600959372857044434988) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727329169461) (lf 846758100181942292) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429642899) (lf 878294296783290396) (lf 108863999754296) (lf 14429642899)) (node (lf 12416639145) (lf 131956428636176) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029609626) (lf 9298113871936450363438) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 884831) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 303139) (lf 107214866432052) (lf 1044943972181147718) (lf 303139)) (node (lf 47833655336967) (lf 9298113862040845713436) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990851) (lf 1008923976489680950) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 1098955282677694476) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7158066364012550996100) (lf 3539279) (lf 7674674287159932289060) (lf 7158066364012550996100)) (node (lf 3020251149) (lf 136354475827320) (lf 3020251149) (lf 3020251149)) (node (lf 62127843434569) (lf 9298113868637915480104) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927759) (lf 9298239990318203011150) (lf 7449927759) (lf 7449927759))) (node (node (lf 5301739535) (lf 3408249) (lf 9002812842170206535722) (lf 5301739535)) (node (lf 33538661834789) (lf 131948911951888) (lf 33538661834789) (lf 33538661834789)) (node (lf 1098999269653364884) (lf 1008919577772015660) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1117027414004498644) (lf 1004411579561197604) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10537361547) (lf 1135014318951071772) (lf 1044936275868319800) (lf 10537361547)) (node (lf 138001394393243) (lf 9297915703657241051164) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890978005) (lf 123157785034804) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153060609606975708) (lf 7453151215494289850380) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 125905692598437) (lf 123158390030390) (lf 127550597431384) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 6862963506918730334248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449944167) (lf 1117015865373425722) (lf 7449944167) (lf 7449944167)) (node (lf 3522847) (lf 91269397528596) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1368199) (lf 3490135) (lf 127554355527716) (lf 1368199)) (node (lf 103915460059301) (lf 774711497837576208) (lf 103915460059301) (lf 103915460059301)) (node (lf 131955422773448) (lf 7379481350381815316524) (lf 131955422773448) (lf 131955422773448)) (node (lf 7584194641) (lf 8855419057754612645974) (lf 7584194641) (lf 7584194641))) (node (node (lf 10403094675) (lf 3441023) (lf 1044928579286925354) (lf 10403094675)) (node (lf 93091568025198314593337380) (lf 927851479636181008) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951382) (lf 1080987067414872108) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 846774592856358962) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736230924) (lf 1135014319756378152) (lf 127556637229126) (lf 85837127663781805736230924)) (node (lf 95509714816837451367415836) (lf 981870486713958428) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1826911) (lf 138546787221556) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 747674511205515276) (lf 2023663) (lf 2023663))) (node (node (lf 127005338443943) (lf 109964249628744) (lf 127005338443943) (lf 127005338443943)) (node (lf 58829979639883) (lf 7600842277067709333544) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129453998121) (lf 9150548940839411433544) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359023) (lf 9002812830075578630164) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2885787659) (lf 3514795) (lf 1044925280752042020) (lf 2885787659)) (node (lf 96218677297294) (lf 837764092583575568) (lf 96218677297294) (lf 96218677297294)) (node (lf 133605092925651) (lf 123156845461548) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577896691) (lf 1004392886252634124) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981059645083369476) (lf 107214866432016) (lf 114361155321906) (lf 10182981059645083369476)) (node (lf 135801968320663) (lf 1080977167783411728) (lf 135801968320663) (lf 135801968320663)) (node (lf 104575551798932480008470554) (lf 819750794793762862) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153058410315284664) (lf 990895278490615868) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 270363) (lf 1135014320024813612) (lf 14093582418) (lf 270363)) (node (lf 17181409464) (lf 927827290380402716) (lf 17181409464) (lf 17181409464)) (node (lf 876647) (lf 1080983764853276724) (lf 876647) (lf 876647)) (node (lf 2105569) (lf 108861046964236) (lf 2105569) (lf 2105569))) (node (node (lf 7046897705) (lf 136352529055820) (lf 7046897705) (lf 7046897705)) (node (lf 59928820162635) (lf 1080956277062271016) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905372803241) (lf 981901273039798348) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522871) (lf 9002902902068126203924) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 6789203550022498926628) (lf 1204357)) (node (lf 129204361732267) (lf 123159665205334) (lf 129204361732267) (lf 129204361732267)) (node (lf 113813078204559) (lf 927833887450169384) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727060930637) (lf 1008922878588649550) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 81000834017446539126980612) (lf 3408241) (lf 134151559610406) (lf 81000834017446539126980612)) (node (lf 92487031301390908245950482) (lf 1080959575597105168) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133264076821) (lf 1008916279237083180) (lf 51133264076821) (lf 51133264076821)) (node (lf 112434676543674628493180980) (lf 1004413777510744084) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1237141) (lf 107212853116956) (lf 12348751928) (lf 1237141)) (node (lf 2039993) (lf 1135039055815114768) (lf 2039993) (lf 2039993)) (node (lf 68725718605909) (lf 1135030263077634094) (lf 68725718605909) (lf 68725718605909)) (node (lf 68726792364093) (lf 1099000917913403462) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1351843) (lf 116561319460916) (lf 990902974870650954) (lf 1351843)) (node (lf 98530627489893313900199942) (lf 8855419025868775440412) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 9150666024534118629430) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 6125057704176870785044) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3260753) (lf 828752498637864996) (lf 2483200005)) (node (lf 59926403964965) (lf 1117024662070427760) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388905489) (lf 9298122875837170237480) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194319) (lf 9150548947436481200212) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222791) (lf 3506553) (lf 103365502009386) (lf 11745222791)) (node (lf 64324987412517) (lf 100060658843664) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254355) (lf 1008922876306948140) (lf 65426915254355) (lf 65426915254355)) (node (lf 8121147447) (lf 122606553071652) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111123) (lf 92369915904040) (lf 114361826410556) (lf 14698111123)) (node (lf 1126003273486450858) (lf 7895981168451274506268) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 121510733455517) (lf 109956263641140) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056863) (lf 6567779557548658819084) (lf 1056863) (lf 1056863))) (node (node (lf 8412490009117514285188) (lf 1135014320695902262) (lf 1098999263142969436) (lf 8412490009117514285188)) (node (lf 48933703852103) (lf 7822194198753371848744) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040927463) (lf 981894675969966152) (lf 16040927463) (lf 16040927463)) (node (lf 3260709) (lf 6567806583544469602324) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208417415) (lf 3277145) (lf 891802893421166628) (lf 11208417415)) (node (lf 846771849111306380) (lf 837761893560287248) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728595) (lf 7895990184446622285868) (lf 1728595) (lf 1728595)) (node (lf 141303419314385) (lf 1135030265761988694) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14161207443) (lf 95668450910254) (lf 7305739413381651562546) (lf 14161207443)) (node (lf 31339772796967) (lf 1080973869248479248) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882133) (lf 9298239971626505338924) (lf 66526426882133) (lf 66526426882133)) (node (lf 66527500640313) (lf 1004418177570586674) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 103914386186381) (lf 878301994438541356) (lf 115462277578826) (lf 103914386186381)) (node (lf 103916399599773) (lf 1134992876326256668) (lf 103916399599773) (lf 103916399599773)) (node (lf 1843423) (lf 123159127375924) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 765688909715030028) (lf 8658067577) (lf 8658067577))) (node (node (lf 8486285992611741450374) (lf 981894683016511560) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99739700883462732043010058) (lf 8855220874082240544808) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108807456308923179341512744) (lf 1117015866312949832) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162419) (lf 7674692292762348781588) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10403029131) (lf 3309923) (lf 97867675353126) (lf 10403029131)) (node (lf 1071952929991475342) (lf 954857684640038928) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 133604958691475) (lf 7379517379178834346028) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577880275) (lf 1004403881369075724) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312389) (lf 116561319460880) (lf 127555295051826) (lf 10537312389)) (node (lf 1107986675685179542) (lf 123159530078224) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 121510733439179) (lf 837765193303277614) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 13556768842) (lf 2056315) (lf 2056315))) (node (node (lf 221199) (lf 837765199141748782) (lf 134154512400466) (lf 221199)) (node (lf 1597507) (lf 1116978477548535836) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 138553498501172) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 9395961868) (lf 3285391) (lf 3285391))) (node (node (lf 12416524455) (lf 981897981551394894) (lf 12416524455) (lf 12416524455)) (node (lf 59928551710733) (lf 819747496258879528) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150666052579048063144) (lf 1135023662652096588) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3391803) (lf 9003056024455457079316) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 747687704002871332) (lf 90117)) (node (lf 15637749925) (lf 1135020368882270286) (lf 15637749925) (lf 15637749925)) (node (lf 12249124504285802504204) (lf 837761894768394280) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 7315742795) (lf 123159932780620) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476885643) (lf 3260777) (lf 103365233573926) (lf 11476885643)) (node (lf 7583686697) (lf 1116987273641295888) (lf 7583686697) (lf 7583686697)) (node (lf 8929188018558074372242) (lf 9150404810258172526636) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9224480056519836713138) (lf 1004413776973873164) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691175943) (lf 131952334995472) (lf 9002956961756329164850) (lf 3691175943)) (node (lf 66524279136297) (lf 123159664312336) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003542139035) (lf 8855337970971087274030) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599027) (lf 14966997074) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269903) (lf 1080959579020197934) (lf 127558113624156) (lf 1269903)) (node (lf 1663171) (lf 1008919576698273820) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 8855337975369133785142) (lf 1925351) (lf 1925351)) (node (lf 3457287) (lf 7453376395475658784780) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1335431) (lf 3391821) (lf 7748434241857140441124) (lf 1335431)) (node (lf 8633913991695816810658) (lf 123159933378650) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8781650092566125297806) (lf 1116985074618302504) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016382146554406048989228) (lf 1008923978100293710) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 85771370446980) (lf 3178869) (lf 1044926379995103270) (lf 85771370446980)) (node (lf 1089971177395601554) (lf 109955995041808) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134705007206611) (lf 963864884029259820) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028069) (lf 1099000914557960212) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1269787) (lf 954870333855924252) (lf 936849883469054008) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 6715371533333206204444) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556749) (lf 1080963973643681844) (lf 68725718556749) (lf 68725718556749)) (node (lf 139105067245789) (lf 1099000918584492112) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 29140078370853) (lf 131952334995508) (lf 1044949470007853136) (lf 29140078370853)) (node (lf 127007486189767) (lf 1135030261869674524) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693605) (lf 1116994970222952506) (lf 7315693605) (lf 7315693605)) (node (lf 3440925) (lf 90169885884436) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074117765) (lf 3227987) (lf 846766897147379748) (lf 11074117765)) (node (lf 7315234853) (lf 756690501989793808) (lf 7315234853) (lf 7315234853)) (node (lf 101553901283135817486237712) (lf 1135030262674980904) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040911023) (lf 1080987070099226708) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 3416479) (lf 127554758180906) (lf 5435957261)) (node (lf 31339638464533) (lf 900822184887795728) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215052822) (lf 1008923975818592300) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130743) (lf 1099000915765919782) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286173) (lf 954870334661230632) (lf 134153036005436) (lf 1286173)) (node (lf 33539064504349) (lf 783712100559470620) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053717661) (lf 1135017065582231604) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105595) (lf 7674584201973245181964) (lf 2105595) (lf 2105595))) (node (node (lf 30239321546759) (lf 963877535123947578) (lf 30239321546759) (lf 30239321546759)) (node (lf 1477237858288402505) (lf 9150359772062875484200) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 16040911015) (lf 1008919579651063880) (lf 16040911015) (lf 16040911015)) (node (lf 3260711) (lf 6936777493816350752788) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13490266247) (lf 3539291) (lf 9002947946860493013028) (lf 13490266247)) (node (lf 1433647) (lf 123156576927760) (lf 1433647) (lf 1433647)) (node (lf 63228026216531) (lf 9297942734051098345516) (lf 63228026216531) (lf 63228026216531)) (node (lf 1153054011731804368) (lf 1135030266030424154) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1220629) (lf 107213926793232) (lf 103366038880306) (lf 1220629)) (node (lf 101717107957911) (lf 15033008144) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549304248486510676) (lf 95662612316206) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 113643749955257345633878072) (lf 12348809272) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 121508719730837) (lf 123156845396003) (lf 134153975529546) (lf 121508719730837)) (node (lf 139100905906333) (lf 900805692481929244) (lf 139100905906333) (lf 139100905906333)) (node (lf 123709958095056) (lf 123159530078260) (lf 123709958095056) (lf 123709958095056)) (node (lf 17249050849) (lf 101164465455116) (lf 17249050849) (lf 17249050849))) (node (node (lf 31338833174565) (lf 113262784528460) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410416439435) (lf 900812289283096616) (lf 120410416439435) (lf 120410416439435)) (node (lf 132506789404873) (lf 954876376337989708) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424565) (lf 115458653700116) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 90119) (lf 3227975) (lf 6789167521225479897124) (lf 90119)) (node (lf 32438747504683) (lf 123159530725460) (lf 32438747504683) (lf 32438747504683)) (node (lf 100949364644900102929432590) (lf 9297996775047603634216) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 131956428636236) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 3195245) (lf 111061815083046) (lf 1155085)) (node (lf 7583670289) (lf 837765192095219728) (lf 7583670289) (lf 7583670289)) (node (lf 51133264076883) (lf 8855274919476792344620) (lf 51133264076883) (lf 51133264076883)) (node (lf 68727597867061) (lf 1099000914021089292) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1499287) (lf 138549404860432) (lf 1098976173398786098) (lf 1499287)) (node (lf 12416639145) (lf 1080983764853276688) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029675210) (lf 1135002771931103278) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 14967079004) (lf 16846315739) (lf 16846315739))) (node (node (lf 1826959) (lf 1135002774548742190) (lf 134155988795496) (lf 1826959)) (node (lf 56630151028807) (lf 7896161312436369653788) (lf 56630151028807) (lf 56630151028807)) (node (lf 1990891) (lf 8855392018564662329398) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 936825695555420172) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597579) (lf 3440975) (lf 9002812838871671652388) (lf 1597579)) (node (lf 1417261) (lf 1135026965952036954) (lf 1417261) (lf 1417261)) (node (lf 44535523156041) (lf 1008922876038512680) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 1080987069696573518) (lf 1957999) (lf 1957999))) (node (node (lf 94568470126724) (lf 3309941) (lf 6789203553321033809962) (lf 94568470126724)) (node (lf 31339638579237) (lf 117653515960336) (lf 31339638579237) (lf 31339638579237)) (node (lf 134155184283858) (lf 1135001672419475500) (lf 134155184283858) (lf 134155184283858)) (node (lf 9298276040563618513108) (lf 1004406082002976804) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3959644171) (lf 123158389817372) (lf 9002947957855609290808) (lf 3959644171)) (node (lf 138001394393267) (lf 1008898685977034780) (lf 138001394393267) (lf 138001394393267)) (node (lf 12839492372788973043788) (lf 954865381221548084) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 141304224719037) (lf 134155384815724) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88255274414891845003001860) (lf 878304194132918326) (lf 9003056058540317540434) (lf 88255274414891845003001860)) (node (lf 118211393151111) (lf 6420241649148895789096) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443547813) (lf 9298113878533520130106) (lf 16443547813) (lf 16443547813)) (node (lf 3359007) (lf 738671709997269012) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9666409167489918418951) (lf 3490133) (lf 114360215797796) (lf 9666409167489918418951)) (node (lf 59927477723173) (lf 954848888546885648) (lf 59927477723173) (lf 59927477723173)) (node (lf 132506252353737) (lf 783720896652492844) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 9298239993616737894484) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570207763) (lf 3359103) (lf 936842188229836842) (lf 5570207763)) (node (lf 64325524299813) (lf 1080966172666970128) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804116066455) (lf 1008926174841880620) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 1004413778987139114) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736280084) (lf 1080971124227833896) (lf 114362497499206) (lf 85837127663781805736280084)) (node (lf 68723570810925) (lf 85767007666204) (lf 68723570810925) (lf 68723570810925)) (node (lf 1135030266232520860) (lf 15033008180) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056439) (lf 9002749775282748817420) (lf 2056439) (lf 2056439))) (node (node (lf 88859811120682653817520134) (lf 1080971125435793466) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127557309112518) (lf 6862972514117985091624) (lf 127557309112518) (lf 127557309112518)) (node (lf 1908841) (lf 9298113886230101524552) (lf 1908841) (lf 1908841)) (node (lf 3260715) (lf 7748434233061047418900) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1646761) (lf 3293533) (lf 1098968476817227812) (lf 1646761)) (node (lf 131403384971431) (lf 783720896249823248) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438020455122562727954) (lf 927836086473228332) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679219) (lf 9298276037806919712880) (lf 7852679219) (lf 7852679219))) (node (node (lf 46732801187861) (lf 100066497314832) (lf 9002857882564526833714) (lf 46732801187861)) (node (lf 100617327796375) (lf 954876376337989648) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 123156979679278) (lf 1794139) (lf 1794139)) (node (lf 136905641238713) (lf 14966816828) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 990895282651873428) (lf 1080958479508570156) (lf 127557308317776) (lf 990895282651873428)) (node (lf 516143) (lf 1008916278163341340) (lf 516143) (lf 516143)) (node (lf 843877) (lf 1080981565829988404) (lf 843877) (lf 843877)) (node (lf 2105593) (lf 9002839847275296391180) (lf 2105593) (lf 2105593))) (node (node (lf 3825541157) (lf 15033720908) (lf 3825541157) (lf 3825541157)) (node (lf 1053955576127045770) (lf 963862685005807656) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132506789388489) (lf 1117005965339246668) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424567) (lf 9932996628) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375433) (lf 765702102512386084) (lf 77978150488493595035746308)) (node (lf 90068884532266470469812234) (lf 1135023667417153620) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405666967751) (lf 8855337967672552390696) (lf 131405666967751) (lf 131405666967751)) (node (lf 1126030764498567338) (lf 1135039055815114828) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 42333143965709) (lf 3342701) (lf 120957419880486) (lf 42333143965709)) (node (lf 1466419) (lf 954858784151683088) (lf 1466419) (lf 1466419)) (node (lf 51132995624981) (lf 7822320301741961707564) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582389332) (lf 1004406080929234964) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12282159239) (lf 878296495806578716) (lf 111063023042616) (lf 12282159239)) (node (lf 16711622839) (lf 136354475212816) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956382669815962) (lf 1008926174976098350) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 1826924) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 109964249595956) (lf 1044943972449714246) (lf 319523)) (node (lf 56630687948871) (lf 8043744272225569259548) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990819) (lf 1008926175512969270) (lf 1990819) (lf 1990819)) (node (lf 3522833) (lf 1044912086612508684) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1089541) (lf 3178833) (lf 828752497295687716) (lf 1089541)) (node (lf 7315234859) (lf 138553499082876) (lf 7315234859) (lf 7315234859)) (node (lf 44535523123217) (lf 1008923975550156840) (lf 44535523123217) (lf 44535523123217)) (node (lf 7449731119) (lf 8043744303011894837332) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301985295) (lf 3424633) (lf 101166478721066) (lf 5301985295)) (node (lf 33538661834773) (lf 136347495333904) (lf 33538661834773) (lf 33538661834773)) (node (lf 134155184283796) (lf 8855364991469339918380) (lf 134155184283796) (lf 134155184283796)) (node (lf 1135041812513980628) (lf 1004413778584485924) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12550643867) (lf 774711505823563816) (lf 9003056044246666379320) (lf 12550643867)) (node (lf 102816351084699) (lf 6420241642551826022428) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218715) (lf 1080966172666970164) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606975676) (lf 666609717912698892) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 125905692565637) (lf 1080963977066709046) (lf 1099005860212703320) (lf 125905692565637)) (node (lf 8486466154191170060422) (lf 7379472340983537303592) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 9150666026733141884986) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 8560036929110215540756) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1630343) (lf 3178841) (lf 11006738468) (lf 1630343)) (node (lf 95119232770189) (lf 783718697226534928) (lf 95119232770189) (lf 95119232770189)) (node (lf 131956429430990) (lf 783720898263105580) (lf 131956429430990) (lf 131956429430990)) (node (lf 7584161873) (lf 9298140915524447191126) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013707411) (lf 3473791) (lf 1098971775352274986) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 954873077803057168) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553853078) (lf 1117015864433901612) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528306077785) (lf 11946156082) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 86322065875085) (lf 783720904101576748) (lf 13288439878) (lf 86322065875085)) (node (lf 12685107373) (lf 123155771719708) (lf 12685107373) (lf 12685107373)) (node (lf 778331) (lf 954876376337989684) (lf 778331) (lf 778331)) (node (lf 2023647) (lf 6567806579146423091212) (lf 2023647) (lf 2023647))) (node (node (lf 100617059360903) (lf 927851487487967304) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033081278475) (lf 7822203205952626606120) (lf 50033081278475) (lf 50033081278475)) (node (lf 66527500509225) (lf 1008926176720928840) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211569) (lf 101165002326036) (lf 3211569) (lf 3211569)))) (node (node (node (lf 5033271307) (lf 3162467) (lf 9003056033251550101540) (lf 5033271307)) (node (lf 130853629149350) (lf 900814488306286608) (lf 130853629149350) (lf 130853629149350)) (node (lf 118211795902611) (lf 1080958476085526572) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846332147) (lf 1004393985764278284) (lf 16846332147) (lf 16846332147))) (node (node (lf 83418980840616371454885892) (lf 109964249595920) (lf 115460666966066) (lf 83418980840616371454885892)) (node (lf 828762948696850582) (lf 1117005965339246608) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 104576584825608357357961242) (lf 7822239238048180518958) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531563521933496) (lf 1099000917242314812) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 270359) (lf 95668450787374) (lf 120960372670546) (lf 270359)) (node (lf 17181409464) (lf 954848888547278876) (lf 17181409464) (lf 17181409464)) (node (lf 942183) (lf 1135026961187029044) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 111060070252556) (lf 3162371) (lf 3162371))) (node (node (lf 101716168335525) (lf 138551552344140) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535388921869) (lf 1116985074618105896) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789159081) (lf 123159530078284) (lf 132506789159081) (lf 132506789159081)) (node (lf 3277113) (lf 9002947938064399990804) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 6936777502612443775012) (lf 1335429)) (node (lf 102815948431499) (lf 1080981571400237142) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405532717199) (lf 954855485617045544) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727060930605) (lf 8855392031758801862734) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 81000834017453136196747268) (lf 3457393) (lf 8560199068592405823526) (lf 81000834017453136196747268)) (node (lf 92487031319405306755432466) (lf 1116988373152940048) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327403610133) (lf 8855337969871575646252) (lf 64327403610133) (lf 64327403610133)) (node (lf 112434676557187076642734132) (lf 1004418175557320724) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12416376981) (lf 878301993364799516) (lf 120958627840056) (lf 12416376981)) (node (lf 1531963) (lf 1135043453861691408) (lf 1531963) (lf 1531963)) (node (lf 51133398294557) (lf 9150666020136072118318) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419772) (lf 1004418179181199434) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1368227) (lf 117660831105076) (lf 9003056054142271029322) (lf 1368227)) (node (lf 98531217785703672605851654) (lf 9150566931048665137180) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315726437) (lf 1008916280176607290) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 6272631656766815633428) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1155205) (lf 3293521) (lf 9002839860469435924516) (lf 1155205)) (node (lf 59927477723179) (lf 1135039058432458864) (lf 59927477723179) (lf 59927477723179)) (node (lf 62127843418129) (lf 1008926174573445160) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194287) (lf 9298122900026426048596) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706439) (lf 3187075) (lf 846770195682263082) (lf 13892706439)) (node (lf 64324987412501) (lf 954863182198259728) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106587159) (lf 8855392013067104190508) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986667575) (lf 122606553235492) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627467) (lf 878301994170105896) (lf 115461338054716) (lf 12550627467)) (node (lf 1126003273486450842) (lf 1008900885000323100) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103053766813) (lf 954873077803057204) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007735) (lf 6789140486433576091660) (lf 1007735) (lf 1007735))) (node (node (lf 1026913085091496068) (lf 900827140340645946) (lf 1099005860212736104) (lf 1026913085091496068)) (node (lf 57729796874311) (lf 7895981175048344272936) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 123158724706376) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 93468420816916) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355901063) (lf 3342681) (lf 9002902910864219226148) (lf 13355901063)) (node (lf 103365704237220) (lf 900812289282998288) (lf 103365704237220) (lf 103365704237220)) (node (lf 50033618231379) (lf 8043564137036567134252) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153054011731804368) (lf 9150666042126304673878) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12013756563) (lf 107212852920336) (lf 7674674294856513683506) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 1117002666804314128) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882121) (lf 9298276000423524368428) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445950943288) (lf 990889780932476978) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121506572230797) (lf 878304193461829676) (lf 13556711498) (lf 121506572230797)) (node (lf 139100906021037) (lf 8855256896282189807644) (lf 139100906021037) (lf 139100906021037)) (node (lf 1827035) (lf 1080977167783411764) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 97865930522636) (lf 8658067569) (lf 8658067569))) (node (node (lf 8486322021408760414342) (lf 123158725419080) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99740291179273090748661770) (lf 9150368779262130241576) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807751456828358694338600) (lf 1135030264822464584) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227955) (lf 9002857866071852417044) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11476770955) (lf 3342691) (lf 8560090982201348735014) (lf 11476770955)) (node (lf 3154485289) (lf 963864884028997648) (lf 3154485289) (lf 3154485289)) (node (lf 133605361377491) (lf 819749695282135084) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880243) (lf 1004406080392364044) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295474325) (lf 117660831105040) (lf 11946262578) (lf 14295474325)) (node (lf 1107986125593821334) (lf 1080980466318344208) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 138003542139091) (lf 7822257252446690033710) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615731) (lf 14966931530) (lf 8389615731) (lf 8389615731))) (node (node (lf 778267) (lf 107214061273134) (lf 14764703832) (lf 778267)) (node (lf 581699) (lf 1134992876326453276) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 1117024657037197364) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 120955675049996) (lf 3293443) (lf 3293443))) (node (node (lf 128105521160359) (lf 123159128072270) (lf 128105521160359) (lf 128105521160359)) (node (lf 59929625501773) (lf 1008906383363850280) (lf 59929625501773) (lf 59929625501773)) (node (lf 8855486620552901755048) (lf 981902372551442508) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440955) (lf 1098959680724369428) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 747687705345048612) (lf 155653)) (node (lf 15637881001) (lf 963886881576763476) (lf 15637881001) (lf 15637881001)) (node (lf 1695823) (lf 1008908582387138600) (lf 1695823) (lf 1695823)) (node (lf 7315742763) (lf 1080983764853276748) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624369291) (lf 3309929) (lf 846767996659007526) (lf 13624369291)) (node (lf 7583686673) (lf 1135001672419213328) (lf 7583686673) (lf 7583686673)) (node (lf 8929206032956583854226) (lf 837764093791649836) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2007157) (lf 1004418175020449804) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 131954482479120) (lf 8560280139982768406578) (lf 5838921751)) (node (lf 66524279119913) (lf 1117010363385823248) (lf 66524279119913) (lf 66524279119913)) (node (lf 138003407855819) (lf 123156979875886) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 778328) (lf 16980599019) (lf 16980599019))) (node (node (lf 1826971) (lf 1080971124630487086) (lf 14764834908) (lf 1826971)) (node (lf 1728707) (lf 8855364982673246896156) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 123157516746806) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 7748524300655548481548) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597575) (lf 3490125) (lf 8117369123332002562084) (lf 1597575)) (node (lf 8633859947400709554314) (lf 123159933640794) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8781650092566125265038) (lf 1134999473396219944) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016824881924623630434348) (lf 1008926177123582030) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 94567463469188) (lf 3195253) (lf 1044926380263669798) (lf 94567463469188)) (node (lf 1089973376418857106) (lf 5100699664) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510330785941) (lf 123156845658156) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028053) (lf 1004396186398179364) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3959660571) (lf 963877533110681628) (lf 8117504242315940200504) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 6862945485923151052828) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51132995575837) (lf 1135007169977434164) (lf 51132995575837) (lf 51132995575837)) (node (lf 139105067245757) (lf 122609640243282) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 88253503491431971867082756) (lf 131948912074804) (lf 9003056057440805912656) (lf 88253503491431971867082756)) (node (lf 113812943986823) (lf 9150666010240467468316) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852564517) (lf 1135009369000869946) (lf 7852564517) (lf 7852564517)) (node (lf 3473693) (lf 7305649324896429572116) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074183301) (lf 3277139) (lf 9002857874867945439268) (lf 11074183301)) (node (lf 4094009357) (lf 774704900767711248) (lf 4094009357) (lf 4094009357)) (node (lf 123709085573321) (lf 9150666016837537234984) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040714415) (lf 1117015867118256212) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035389081661512728588) (lf 3441021) (lf 11409391658) (lf 10035389081661512728588)) (node (lf 64325255864357) (lf 102259682131984) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 8855401020266358947884) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 1004400584847409194) (lf 16577880279) (lf 16577880279))) (node (node (lf 33537050976269) (lf 123156577935400) (lf 9002947960054632546364) (lf 33537050976269)) (node (lf 68723570860085) (lf 1008901984511967260) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266232520916) (lf 113254932774964) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105591) (lf 738667310608580620) (lf 2105591) (lf 2105591))) (node (node (lf 56628540153895) (lf 981891933633462330) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399367) (lf 9297933724652820332584) (lf 14027399367) (lf 14027399367)) (node (lf 16577781959) (lf 1008922878185996360) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 97866467393556) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1384581) (lf 3178845) (lf 945846088949710884) (lf 1384581)) (node (lf 3154468903) (lf 1080956277062172688) (lf 3154468903) (lf 3154468903)) (node (lf 102158438020456222141603906) (lf 819749693805723692) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140753663492304) (lf 9298276025712291807322) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 29139004465171) (lf 107214061027344) (lf 7674692309255023198258) (lf 29139004465171)) (node (lf 135802102669491) (lf 131948912148496) (lf 135802102669491) (lf 135802102669491)) (node (lf 12691900403601495457864) (lf 927837185984856110) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136905775554793) (lf 14966784056) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121508719730829) (lf 123156846370860) (lf 115462680232016) (lf 121508719730829)) (node (lf 1135011022429847708) (lf 7600959364060951412764) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 140752589668572) (lf 1080980466318344244) (lf 140752589668572) (lf 140752589668572)) (node (lf 2105597) (lf 828739303156154380) (lf 2105597) (lf 2105597))) (node (node (lf 57727112241189) (lf 116561319460940) (lf 57727112241189) (lf 57727112241189)) (node (lf 129207314768011) (lf 92364077432872) (lf 129207314768011) (lf 129207314768011)) (node (lf 136904835915977) (lf 963883575726948428) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506485) (lf 9932832788) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 155655) (lf 3260743) (lf 6936741473815424745508) (lf 155655)) (node (lf 32438613270539) (lf 123159530987604) (lf 32438613270539) (lf 32438613270539)) (node (lf 114912858300615) (lf 900812289551695912) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846250187) (lf 136354475212876) (lf 16846250187) (lf 16846250187))) (node (node (lf 15944059559947) (lf 3244397) (lf 114360350015526) (lf 15944059559947)) (node (lf 7583637521) (lf 900815587817930768) (lf 7583637521) (lf 7583637521)) (node (lf 64327403610195) (lf 9150422824656682041388) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528306044981) (lf 1004392886789505044) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1761431) (lf 138551552344080) (lf 103366441533496) (lf 1761431)) (node (lf 1515703) (lf 1117012562409111568) (lf 1515703) (lf 1515703)) (node (lf 8191345281055680184474) (lf 1008922876441165870) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 15570108511) (lf 16846250203) (lf 16846250203))) (node (node (lf 122056126677134) (lf 1135014320159031342) (lf 16375513196) (lf 122056126677134)) (node (lf 43435608825863) (lf 1008922875233206300) (lf 43435608825863) (lf 43435608825863)) (node (lf 1925315) (lf 9150539923744552026166) (lf 1925315) (lf 1925315)) (node (lf 3408145) (lf 1044912086343942156) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1335443) (lf 3457359) (lf 6936804524210208047140) (lf 1335443)) (node (lf 3020251173) (lf 131956429054064) (lf 3020251173) (lf 3020251173)) (node (lf 62127843434573) (lf 8855392010868080934952) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211023) (lf 1117015866715603022) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171471) (lf 3252619) (lf 97867943788586) (lf 1171471)) (node (lf 31339638579221) (lf 119852807651344) (lf 31339638579221) (lf 31339638579221)) (node (lf 120960574963860) (lf 7896134299634698403884) (lf 120960574963860) (lf 120960574963860)) (node (lf 1135043461982863588) (lf 11006631972) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 6107389979) (lf 1080971123422527516) (lf 8117513249515194957880) (lf 6107389979)) (node (lf 103916399583387) (lf 8855193845887406506012) (lf 103916399583387) (lf 103916399583387)) (node (lf 12839352759550854397980) (lf 963872580610506804) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 141304224522429) (lf 6051198665889813790732) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 88255274414894044026257412) (lf 107214598144054) (lf 120953527566424) (lf 88255274414894044026257412)) (node (lf 8486466157489772093634) (lf 774711498374479912) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 134155989721252) (lf 1008923976758116410) (lf 134155989721252) (lf 134155989721252)) (node (lf 3408159) (lf 9002749779680795328532) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1171591) (lf 3359063) (lf 115459727441956) (lf 1171591)) (node (lf 59926403915789) (lf 1080949679992307728) (lf 59926403915789) (lf 59926403915789)) (node (lf 1080987069898670280) (lf 6715398563727063498796) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129722695761) (lf 9298276022413756923988) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570453523) (lf 3383707) (lf 9002947950159027896362) (lf 5570453523)) (node (lf 64325524299797) (lf 1116994970222805008) (lf 64325524299797) (lf 64325524299797)) (node (lf 1108007568553951430) (lf 8855419034664868462636) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577650871) (lf 122606955724842) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280076) (lf 1116985077504344104) (lf 115462009143366) (lf 85837127663781805736280076)) (node (lf 68723570810909) (lf 927827290380206108) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135028616763703452) (lf 131948912148532) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056431) (lf 6567788564747913576460) (lf 2056431) (lf 2056431))) (node (node (lf 100617059377319) (lf 1116999922454822970) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 7379481348182792060968) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 8043744296414825070664) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309867) (lf 8560090972305744085012) (lf 3309867) (lf 3309867)))) (node (node (node (lf 109962438164612) (lf 3342685) (lf 8560280132286187012132) (lf 109962438164612)) (node (lf 131403384971407) (lf 94561490010128) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438020456222074355730) (lf 954857684640104492) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7718199347) (lf 122609103093823) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182836931262867980292) (lf 107214597963792) (lf 108863597101106) (lf 10182836931262867980292)) (node (lf 135801968418983) (lf 963883575726948368) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 1080959575597154350) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956185273) (lf 1004413780195098684) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 990895282651873420) (lf 1080971124496269356) (lf 13959528528) (lf 990895282651873420)) (node (lf 17248526521) (lf 8855337961075482624028) (lf 17248526521) (lf 17248526521)) (node (lf 876645) (lf 1135024762163740724) (lf 876645) (lf 876645)) (node (lf 17248952545) (lf 103363488743436) (lf 17248952545) (lf 17248952545))) (node (node (lf 7046766629) (lf 15033983052) (lf 7046766629) (lf 7046766629)) (node (lf 1053962173196812426) (lf 981877083783725096) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136904835899593) (lf 1135020364117164108) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473719) (lf 134150351650836) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1106053) (lf 3490121) (lf 765702103854563364) (lf 1106053)) (node (lf 102816082665643) (lf 981902379597906006) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912858267791) (lf 9150485872852442087464) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727060930667) (lf 1135043453861691468) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 42334217707533) (lf 3285391) (lf 127554489745446) (lf 42334217707533)) (node (lf 32439284441139) (lf 981880382318559248) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158293) (lf 7896107278036934131756) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676557187077582258228) (lf 9932890132) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14429642887) (lf 783715955829489692) (lf 114361557975096) (lf 14429642887)) (node (lf 1515689) (lf 138553498501136) (lf 1515689) (lf 1515689)) (node (lf 1810525) (lf 1080987067549089838) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 16375513183) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 352291) (lf 13086851124) (lf 936859780415881290) (lf 352291)) (node (lf 47834057990151) (lf 1008923974744850460) (lf 47834057990151) (lf 47834057990151)) (node (lf 1597603) (lf 9150566945342316298294) (lf 1597603) (lf 1597603)) (node (lf 3178773) (lf 9003056020057410568204) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3211601) (lf 8117396144929766834212) (lf 1409392645)) (node (lf 33538124898341) (lf 1117024657037197347) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843434513) (lf 8855401018067335692328) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194347) (lf 1008923978502946900) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 3449251) (lf 828755797172748330) (lf 11745222795)) (node (lf 64325524299827) (lf 138546787024912) (lf 64325524299827) (lf 64325524299827)) (node (lf 1761367) (lf 9150512896649229615148) (lf 1761367) (lf 1761367)) (node (lf 1135043461982748884) (lf 1004417077119418404) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14698127515) (lf 878296496611885096) (lf 1098979471933669432) (lf 14698127515)) (node (lf 138001260109979) (lf 774704901304713244) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709890977949) (lf 1116994970222805044) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609606779068) (lf 6125057699778824273932) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 774711505958748292) (lf 1116992774085738550) (lf 134148204101720) (lf 774711505958748292)) (node (lf 8486466157489704943750) (lf 774711499985092648) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274535) (lf 927851479636213832) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 747678909252026388) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3211609) (lf 134151425392676) (lf 11208351879)) (node (lf 103915460059277) (lf 92362466721808) (lf 103915460059277) (lf 103915460059277)) (node (lf 1080987069898670280) (lf 7600842279266732589100) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 111225898279995991999184976) (lf 1080987070233444438) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14161191059) (lf 3506559) (lf 6936804531906789441586) (lf 14161191059)) (node (lf 93091568025198314593222676) (lf 981894675969933328) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798001593970114710) (lf 1135030262943416364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077753) (lf 14966734898) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 103914386186389) (lf 878297596391964716) (lf 134153707094086) (lf 103914386186389)) (node (lf 12685107357) (lf 1080949679992504348) (lf 12685107357) (lf 12685107357)) (node (lf 778327) (lf 963883575726948404) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 93467883945996) (lf 1958111) (lf 1958111))) (node (node (lf 6715398561535624495238) (lf 954873085252239432) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 58829979607051) (lf 7895990182247599030312) (lf 58829979607051) (lf 58829979607051)) (node (lf 108807751488355205487820872) (lf 8855419050058031251528) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3244337) (lf 7674674278363839266836) (lf 3244337) (lf 3244337)))) (node (node (node (lf 5033517067) (lf 3195235) (lf 1098968476817391652) (lf 5033517067)) (node (lf 130853629149326) (lf 94563100622864) (lf 130853629149326) (lf 130853629149326)) (node (lf 133605361361107) (lf 1116987273641361452) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662547) (lf 1004396184787566604) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537312403) (lf 13086851088) (lf 11946098738) (lf 10537312403)) (node (lf 1107986675685277862) (lf 1135020364117164048) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 104576584825608357357895706) (lf 1008906383766503470) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315186360) (lf 13288333382) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 778273) (lf 107214061076526) (lf 127557442535506) (lf 778273)) (node (lf 2097340) (lf 123155771916316) (lf 2097340) (lf 2097340)) (node (lf 942187) (lf 131956428636212) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 114358605185036) (lf 3187075) (lf 3187075))) (node (node (lf 11342766245) (lf 954876383787122766) (lf 11342766245) (lf 11342766245)) (node (lf 59929625469003) (lf 1134999473396023336) (lf 59929625469003) (lf 59929625469003)) (node (lf 136904835670185) (lf 1080980466318344268) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326265) (lf 8117513229723985657876) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 97867541135396) (lf 1597573)) (node (lf 129205167038635) (lf 1117010368419266646) (lf 129205167038635) (lf 129205167038635)) (node (lf 131405532684431) (lf 963862685006004264) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129722466349) (lf 9150539936938691559502) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 95118293049483) (lf 3482023) (lf 8560226090190170095654) (lf 95118293049483)) (node (lf 102816619585683) (lf 1135002771930857488) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045589) (lf 9150485875051465343020) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028083) (lf 122605479329812) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1515671) (lf 900827138327379996) (lf 127555697705016) (lf 1515671)) (node (lf 33539064487979) (lf 6346436651858344083484) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605901) (lf 9298239972726016966702) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672658288700) (lf 111057922768959) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1400995) (lf 119859854393396) (lf 1044949469739286608) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 9298140883638609985564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 8855337977568157040698) (lf 7852597349) (lf 7852597349)) (node (lf 3326229) (lf 6567779561946705330196) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1220741) (lf 3342673) (lf 103365099356196) (lf 1220741)) (node (lf 59926403964941) (lf 1135039060579942512) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843385361) (lf 9150566937645734903848) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040943823) (lf 1008926177526235220) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892968591) (lf 3219847) (lf 111062083518506) (lf 13892968591)) (node (lf 33538930286629) (lf 123157516566544) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106488855) (lf 9150539918246993887276) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130803) (lf 1099000915631702052) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111115) (lf 837761900606865448) (lf 12617187388) (lf 14698111115)) (node (lf 1126003273486385306) (lf 8855211860285916020764) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 139103322218709) (lf 123158724673588) (lf 139103322218709) (lf 139103322218709)) (node (lf 1007711) (lf 6936714439023520940044) (lf 1007711) (lf 1007711))) (node (node (lf 1026915284114751620) (lf 107214866579514) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745223) (lf 8043555127638289121320) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257863) (lf 1080973869248512072) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 765693307761541140) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 7748542328248197529636) (lf 13356032135)) (node (lf 95119165653132) (lf 92364077334544) (lf 95119165653132) (lf 95119165653132)) (node (lf 63227757764691) (lf 1008901985585709100) (lf 63227757764691) (lf 63227757764691)) (node (lf 140753663541480) (lf 9298239994716249522262) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161240211) (lf 92369915805712) (lf 7748461271151486107698) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 1135017065582231568) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426865737) (lf 819750793317351470) (lf 66526426865737) (lf 66526426865737)) (node (lf 113643749955258445950812216) (lf 122607492759602) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121508719730843) (lf 107213927055404) (lf 120959835799626) (lf 121508719730843)) (node (lf 12684992669) (lf 8855274910680699322396) (lf 12684992669) (lf 12684992669)) (node (lf 1827031) (lf 1117005965339246644) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 8560090967907697573900) (lf 8658034801) (lf 8658034801))) (node (node (lf 8486322024707295297670) (lf 123158725681224) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233316286277107722) (lf 9297942731852075089960) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 108807751488355205487591464) (lf 9150666034429723279432) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3277107) (lf 108861583835156) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13624254603) (lf 3178857) (lf 801732000385220646) (lf 13624254603)) (node (lf 3154485265) (lf 981879282806915088) (lf 3154485265) (lf 3154485265)) (node (lf 120410953375891) (lf 7822239236948668891180) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315731) (lf 9396019212) (lf 16846315731) (lf 16846315731))) (node (node (lf 14295408773) (lf 119859854393360) (lf 134152364916786) (lf 14295408773)) (node (lf 1515577) (lf 1117009263874179088) (lf 1515577) (lf 1515577)) (node (lf 121510733439131) (lf 1008908582789791790) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615707) (lf 13959422032) (lf 8389615707) (lf 8389615707))) (node (node (lf 778263) (lf 954870335063883822) (lf 15570108504) (lf 778263)) (node (lf 614467) (lf 7822347314543632957468) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 1135039055815114804) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 127552744914956) (lf 3318163) (lf 3318163))) (node (node (lf 15637749927) (lf 123159128334414) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140365) (lf 8855256902879259574312) (lf 51132727140365) (lf 51132727140365)) (node (lf 9150634525732254580904) (lf 123159664312396) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3506491) (lf 6567788577942053109796) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 9002758795676143108132) (lf 286725)) (node (lf 1044936279962468516) (lf 981901280086278228) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535523139655) (lf 8855274917277769089064) (lf 44535523139655) (lf 44535523139655)) (node (lf 7181262891) (lf 1117012562409111628) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624500363) (lf 3342697) (lf 9002857875967457067046) (lf 13624500363)) (node (lf 3020234769) (lf 95661001654288) (lf 3020234769) (lf 3020234769)) (node (lf 8929206034056095482002) (lf 7822257251347178405932) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306159669) (lf 1004423672578670604) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1237139) (lf 136350381572112) (lf 1044932977333436466) (lf 1237139)) (node (lf 11511308765289750364200) (lf 1135024762163740688) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 120410684874907) (lf 1080959575597350958) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 1826904) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237135) (lf 1116988376039227438) (lf 134155183489116) (lf 1237135)) (node (lf 1630279) (lf 9150512887853136592924) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 1080963973643862070) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 891789697939456012) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3359055) (lf 8560090981101837107236) (lf 1204363)) (node (lf 8633913990596238000266) (lf 1080983770423492698) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092016033906830) (lf 1008919577503580200) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016824868412175078228012) (lf 8855419053356566134862) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 94568470126730) (lf 3228021) (lf 9003056034351061729318) (lf 94568470126730)) (node (lf 8929061901273685835922) (lf 113254932578320) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704470319253) (lf 1080958476085723180) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641205973) (lf 1004400584444756004) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 6107144219) (lf 981891931620196380) (lf 8560226100085774745656) (lf 6107144219)) (node (lf 103916399648939) (lf 7379454319987958022172) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718556701) (lf 102259682132020) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067049149) (lf 1099000918718709842) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 88255274414894044227608610) (lf 131954482479156) (lf 990907372917162066) (lf 88255274414894044227608610)) (node (lf 127008023060679) (lf 9298239962830412316700) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 8855392020763685584954) (lf 16443580645) (lf 16443580645)) (node (lf 3490077) (lf 7674584206371291693076) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3293523) (lf 108862657576996) (lf 1105927)) (node (lf 7315365933) (lf 783712100156669968) (lf 7315365933) (lf 7315365933)) (node (lf 132505178595529) (lf 9298239969427482083368) (lf 132505178595529) (lf 132505178595529)) (node (lf 8855513644349823500462) (lf 1135030265627770964) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1204243) (lf 3506557) (lf 134151828045866) (lf 1204243)) (node (lf 64325255864341) (lf 954865381221548048) (lf 64325255864341) (lf 64325255864341)) (node (lf 118211661586583) (lf 9150548925446248644652) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 11409285162) (lf 16577880247) (lf 16577880247))) (node (node (lf 51129237020685) (lf 123158389915688) (lf 9003056046445689634876) (lf 51129237020685)) (node (lf 68723570860061) (lf 8855220867485170778140) (lf 68723570860061) (lf 68723570860061)) (node (lf 1008927827197329564) (lf 116553870311476) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105583) (lf 8560027917512914272268) (lf 2105583) (lf 2105583))) (node (node (lf 88859811120685952419553314) (lf 123158390063162) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15638012103) (lf 783718697629237288) (lf 15638012103) (lf 15638012103)) (node (lf 16577781927) (lf 8855392028460266979400) (lf 16577781927) (lf 16577781927)) (node (lf 3195179) (lf 7305712375291212873748) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1646725) (lf 3244381) (lf 1044925280483475492) (lf 1646725)) (node (lf 91277957943849737030778894) (lf 1116985074618007568) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102157552558725185994768402) (lf 900814488306352172) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1990771) (lf 1117024664016584816) (lf 1990771) (lf 1990771))) (node (node (lf 46731190509587) (lf 10939170832) (lf 8560136024794692288562) (lf 46731190509587)) (node (lf 101717107859607) (lf 136347495530512) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248486510664) (lf 954858784151732270) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 136905775456441) (lf 1099000916973879352) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 846763051944411276) (lf 123156845584428) (lf 13959364688) (lf 846763051944411276)) (node (lf 516155) (lf 7822320292945868685340) (lf 516155) (lf 516155)) (node (lf 1153045214564942032) (lf 1135023662652096564) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17249018097) (lf 8560117989505461846028) (lf 17249018097) (lf 17249018097))) (node (node (lf 3825541159) (lf 117660831105100) (lf 3825541159) (lf 3825541159)) (node (lf 1053962173398212802) (lf 927833887449972776) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 128108608430249) (lf 981897974504865868) (lf 128108608430249) (lf 128108608430249)) (node (lf 3359031) (lf 120956211920916) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 93469494558756) (lf 155659)) (node (lf 58827831877675) (lf 1080980471888609364) (lf 58827831877675) (lf 58827831877675)) (node (lf 131405666967755) (lf 7822320299542938452008) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250155) (lf 138553498501196) (lf 16846250155) (lf 16846250155))) (node (node (lf 15944059559941) (lf 3260781) (lf 115459861659686) (lf 15944059559941)) (node (lf 1369155862459154472) (lf 95662612267024) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 48933972369429) (lf 900814488574951468) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528305913909) (lf 1004400583371014164) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282159251) (lf 756694358065217564) (lf 9002857885863061717048) (lf 12282159251)) (node (lf 16711622839) (lf 1135026961187029008) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675162) (lf 9150539919346505515054) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 15571083368) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214830097) (lf 107214597963828) (lf 909835983628353606) (lf 2214830097)) (node (lf 56630687899719) (lf 9150539909450900865052) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925283) (lf 9298113876334496874550) (lf 1925283) (lf 1925283)) (node (lf 3457297) (lf 76973062422540) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597587) (lf 3490127) (lf 101166076067876) (lf 1597587)) (node (lf 4094009387) (lf 131956429316208) (lf 4094009387) (lf 4094009387)) (node (lf 44535523155985) (lf 9150539916047970631720) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584210991) (lf 9150666037728258162766) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154255887) (lf 3375481) (lf 801734199408476202) (lf 3154255887)) (node (lf 64325255864371) (lf 15032811536) (lf 64325255864371) (lf 64325255864371)) (node (lf 134154714497172) (lf 8043708252224643252268) (lf 134154714497172) (lf 134154714497172)) (node (lf 1135043461982863572) (lf 14966620196) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10537361555) (lf 1116999920441557020) (lf 1044936275599753272) (lf 10537361555)) (node (lf 138001394393259) (lf 9150341751067296202780) (lf 138001394393259) (lf 138001394393259)) (node (lf 12839492372788973043740) (lf 981886979388424244) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139104664395965) (lf 81373255860236) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 95119098552453) (lf 963877534855512118) (lf 1098999263142838360) (lf 95119098552453)) (node (lf 7896134315035445444742) (lf 6715389554328785485864) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 9150566947541339553850) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 6567788569145960087572) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1237127) (lf 3424599) (lf 11006574628) (lf 1237127)) (node (lf 59927477723149) (lf 1116978477548142608) (lf 59927477723149) (lf 59927477723149)) (node (lf 123159329751240) (lf 6862972516317008347180) (lf 123159329751240) (lf 123159329751240)) (node (lf 7584194665) (lf 1008926177660452950) (lf 7584194665) (lf 7584194665))) (node (node (lf 10134659219) (lf 3408255) (lf 990885382684606506) (lf 10134659219)) (node (lf 64324987297813) (lf 1135009369000722448) (lf 64324987297813) (lf 64324987297813)) (node (lf 999917328870719638) (lf 9150566939844758159404) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9150697582724241866934) (lf 122606955888682) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663780156267462668) (lf 1134999476013858856) (lf 13288276038) (lf 85837127663780156267462668)) (node (lf 11658900734477227950124) (lf 954848888547082268) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1135030266232471708) (lf 136347495530548) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2056415) (lf 91268860657676) (lf 2056415) (lf 2056415))) (node (node (lf 96218610196615) (lf 1135014320964337722) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033081294923) (lf 783718699239850024) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642281) (lf 1008923977697640520) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326251) (lf 801722104780570644) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1138699) (lf 3318163) (lf 9003001990056021557284) (lf 1138699)) (node (lf 131403384938639) (lf 819749693805658128) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410953392339) (lf 981879282806980652) (lf 120410953392339) (lf 120410953392339)) (node (lf 111830139851395719213236274) (lf 1004384090159480844) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10182981046450943836164) (lf 102265520603152) (lf 111062620389426) (lf 10182981046450943836164)) (node (lf 135801968418967) (lf 123159127375888) (lf 135801968418967) (lf 135801968418967)) (node (lf 67626206978131) (lf 1135002771930906670) (lf 67626206978131) (lf 67626206978131)) (node (lf 1153058410315284712) (lf 1004418178241675324) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 990895282651824268) (lf 1116999921515298860) (lf 134154378182736) (lf 990895282651824268)) (node (lf 1540280) (lf 9150485866255372320796) (lf 1540280) (lf 1540280)) (node (lf 942181) (lf 123159932780596) (lf 942181) (lf 942181)) (node (lf 2105585) (lf 846753703007846412) (lf 2105585) (lf 2105585))) (node (node (lf 57728185999397) (lf 131954482479180) (lf 57728185999397) (lf 57728185999397)) (node (lf 8634058124478159274122) (lf 123156577026088) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803273) (lf 963886874261880908) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506487) (lf 7453376399873705295892) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 9002776810074652622884) (lf 1138821)) (node (lf 96218878664843) (lf 123159664943190) (lf 96218878664843) (lf 96218878664843)) (node (lf 131405532717255) (lf 9298059825442386935848) (lf 131405532717255) (lf 131405532717255)) (node (lf 68726792478797) (lf 8043735292514105196622) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 42334217805837) (lf 3375473) (lf 11140956198) (lf 42334217805837)) (node (lf 63225878470707) (lf 123156979630096) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327672078421) (lf 8043681230626878980140) (lf 64327672078421) (lf 64327672078421)) (node (lf 112434528969722038816768052) (lf 14966489108) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429905047) (lf 878297595318222876) (lf 115461069619256) (lf 14429905047)) (node (lf 16711622825) (lf 1117024657037197328) (lf 16711622825) (lf 16711622825)) (node (lf 51133398294605) (lf 1117015864568119342) (lf 51133398294605) (lf 51133398294605)) (node (lf 68727329366077) (lf 16376389748) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 417827) (lf 113262784528436) (lf 945866979670638666) (lf 417827)) (node (lf 98531217821735768226848834) (lf 1008926173768138780) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8929278100447367282850) (lf 1117015865104990262) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195157) (lf 1098955282677858316) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 8560118002699601379364) (lf 2483134469)) (node (lf 24741897609229) (lf 1117024659922944112) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418185) (lf 9150548923247225389096) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194343) (lf 8855401042256591503444) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 3473785) (lf 9002839863767970807850) (lf 13892706443)) (node (lf 29140480991253) (lf 900819985864507408) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106587207) (lf 7896161321232462676012) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 1004418176631062564) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627475) (lf 783718705078321192) (lf 108864268189756) (lf 12550627475)) (node (lf 846779546229620890) (lf 774704902915325980) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 139103053766869) (lf 1135009369000722484) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056891) (lf 6272631652368769122316) (lf 1056891) (lf 1056891))) (node (node (lf 1026915284316102818) (lf 1116999922186387510) (lf 9003056064037875679324) (lf 1026915284316102818)) (node (lf 1646665) (lf 7600833269868454576168) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 954873077803089992) (lf 6912794663) (lf 6912794663)) (node (lf 3227941) (lf 9002758786880050085908) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3227993) (lf 7453376408669798318116) (lf 13355835527)) (node (lf 103915460010125) (lf 819747494782369808) (lf 103915460010125) (lf 103915460010125)) (node (lf 131956429430984) (lf 7822203208151649861676) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507192074449) (lf 1117015867252473942) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013723795) (lf 3539327) (lf 101167015591986) (lf 12013723795)) (node (lf 1499191) (lf 123158724673552) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 9150666019036560490540) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528305946681) (lf 1004413779524010034) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 121506572230805) (lf 107213926858796) (lf 114362765934666) (lf 121506572230805)) (node (lf 16980091067) (lf 1116978477548339228) (lf 16980091067) (lf 16980091067)) (node (lf 778319) (lf 981897974504865844) (lf 778319) (lf 778319)) (node (lf 1153058960071049438) (lf 7674611223571009454092) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 8486322024707362447522) (lf 963880284506996808) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99740291233317385855918146) (lf 1008901985317273640) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 108807751488355205487820840) (lf 1080987069293920328) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326257) (lf 103364025614356) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9597722763) (lf 3260771) (lf 93469628776486) (lf 9597722763)) (node (lf 130853629116558) (lf 927836086473162768) (lf 130853629116558) (lf 130853629116558)) (node (lf 120410819158163) (lf 1135001672419278892) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662515) (lf 1004400582834143244) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295408787) (lf 113262784528400) (lf 120958225186866) (lf 14295408787)) (node (lf 1107986675685277846) (lf 963886874261880848) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 104576584825607806998102042) (lf 8855256906177794457646) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153058410180968632) (lf 14966898758) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 221207) (lf 819750800632234030) (lf 14093746258) (lf 221207)) (node (lf 2097336) (lf 1080949679992700956) (lf 2097336) (lf 2097336)) (node (lf 106994141370981130044981282) (lf 136354475212852) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 115458116829196) (lf 3219847) (lf 3219847))) (node (node (lf 128104447402149) (lf 963883583041880142) (lf 128104447402149) (lf 128104447402149)) (node (lf 51132458688525) (lf 7379517376979811090472) (lf 51132458688525) (lf 51132458688525)) (node (lf 9150666052579048063176) (lf 1117009263874179148) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359035) (lf 9003001981259928535060) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3293515) (lf 7305712384087305895972) (lf 1138823)) (node (lf 102816082649227) (lf 1135024766928781398) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092566125297862) (lf 123156577222696) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68726792233005) (lf 9298113889528636407886) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95118293049477) (lf 3506545) (lf 936839989206581286) (lf 95118293049477)) (node (lf 837769598262853778) (lf 100059182432272) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102762974726248130400632852) (lf 9298059827641410191404) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641320661) (lf 1004423673115541524) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1515669) (lf 107212853313564) (lf 12348915768) (lf 1515669)) (node (lf 94902964506261946789871642) (lf 6420223628153316507676) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398229021) (lf 837769590141796404) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672121417788) (lf 122609103372362) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1466531) (lf 15033983028) (lf 114356457766992) (lf 1466531)) (node (lf 98531217821735768159698950) (lf 1080987066341130268) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258149) (lf 123157785182266) (lf 7047258149) (lf 7047258149)) (node (lf 3375389) (lf 6789140490831622602772) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1351813) (lf 3162451) (lf 7674692301558441803812) (lf 1351813)) (node (lf 4094009381) (lf 1135043456478969976) (lf 4094009381) (lf 4094009381)) (node (lf 12396716465226540220488) (lf 1080987067146436648) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16040943791) (lf 8855419056655101018196) (lf 16040943791) (lf 16040943791))) (node (node (lf 927837190347636870) (lf 3375485) (lf 114360618450986) (lf 927837190347636870)) (node (lf 33538930286613) (lf 1080963973643681808) (lf 33538930286613) (lf 33538930286613)) (node (lf 65426915254295) (lf 9298113870836938735660) (lf 65426915254295) (lf 65426915254295)) (node (lf 16712130791) (lf 11140849702) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698373275) (lf 878304193193394216) (lf 127555966140476) (lf 14698373275)) (node (lf 1126002723126591642) (lf 9150359765465805717532) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709890928797) (lf 1080973869248479284) (lf 123709890928797) (lf 123709890928797)) (node (lf 1007679) (lf 90169349013516) (lf 1007679) (lf 1007679))) (node (node (lf 1368103) (lf 927848738104918074) (lf 1368103) (lf 1368103)) (node (lf 57730333810761) (lf 1008900885805629480) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257831) (lf 1135017065582264392) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 9002776801278559600660) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384583) (lf 3391835) (lf 8560226089090658467876) (lf 1384583)) (node (lf 103365704237196) (lf 927833887449874448) (lf 103365704237196) (lf 103365704237196)) (node (lf 63228026200147) (lf 8855220876281263800364) (lf 63228026200147) (lf 63228026200147)) (node (lf 132507124957392) (lf 1080987070501879898) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 14161436819) (lf 107213658325008) (lf 828760195219259442) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 116553870311440) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691900403601495457864) (lf 837765192095268910) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 113643491687329514818043960) (lf 1099000916571226162) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 103914386137229) (lf 954870334929666092) (lf 127556905664586) (lf 103914386137229)) (node (lf 16980091053) (lf 9150422815860589019164) (lf 16980091053) (lf 16980091053)) (node (lf 1827023) (lf 1135020364117164084) (lf 1827023) (lf 1827023)) (node (lf 17249050873) (lf 801717706734059532) (lf 17249050873) (lf 17249050873))) (node (node (lf 1384489) (lf 1080973874818842696) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385788735498) (lf 819747494782468136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108807751488355205353373736) (lf 9298239987019668127816) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3375413) (lf 111060607123476) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11476787339) (lf 3211625) (lf 9002812839971183280166) (lf 11476787339)) (node (lf 7583686701) (lf 123156845395984) (lf 7583686701) (lf 7583686701)) (node (lf 8929206034056162730178) (lf 1008906383632285740) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315699) (lf 14966423564) (lf 16846315699) (lf 16846315699))) (node (node (lf 954848892909928580) (lf 15033720848) (lf 9002902918560800620594) (lf 954848892909928580)) (node (lf 31339772813353) (lf 1135023662652096528) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003542139083) (lf 8855274920576303972398) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615675) (lf 14966980688) (lf 8389615675) (lf 8389615675))) (node (node (lf 86441664369572614215221262) (lf 963877534318641198) (lf 884824) (lf 86441664369572614215221262)) (node (lf 680003) (lf 7896134290838605381660) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 1135043453861691444) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 9396125708) (lf 3326211) (lf 3326211))) (node (node (lf 12416524453) (lf 1080977173353726030) (lf 12416524453) (lf 12416524453)) (node (lf 59928820162573) (lf 9297978760649094119464) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052579047833768) (lf 1117010363385823308) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3522875) (lf 6936723459416915230756) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p30604 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b561c292d4a58b067496245958b2a4b82995c5ab24f9484e2ae9212a4a7067c9294629833618a2994c28718e94c9e2d386aca64b07540ed85c304e91eb63d6817ea64718ec1395321823e0dda98fc0d5019e4acc93a531d8b4e17e498dc5850d594b9608692e490a321c442847eb916a1faa8f7d1ef05314c6631d865ca62f04cc0b341bb83aa075c00a8579037522ae3cd88aaa62b1d5c137818ca62701742e483b4a62302e405a8030a61f161c01281d8a61b1b0c985c10b05ed4c2629e8564a60f4c1c246849b1fc54c1e8b884951fc9120e1c28482a60b424424d8fb0a5cf04349735303824a052a980c49522e51ea640287a8a5ff04b4380845b09e54bf63848338a5f7136461952f98b7e17f297bc6370c6a165a97ac10b05e54bce0978030916722d445952f18b7e17e2977cfed2302123c8bc44838d02120a976c385095d4bae098809d02cd4ba63b08732a5cf157436483a709a54b962ae91db25ae1b24269448381be120a971c3830c22165a970c587004a076a96fc5590ec6159296ec60500e215dc108887b0f9f200c3e752db81aa121296cd2d325af01440ed52d58ab6157423f52d38b8e170c3ab4299832e0a62968c38501aa120a92cc76124b14b3e3b28372a59b0e1424152cb82160be2964c19b0b7e075a963c70906794b163088087044d4b0e3ac868b0e3906f60cc85ab03794b06302860722c14afe13992bd8c8618fc2cb52bb832a01c4109456988961db42b452b98ee20dda95bcf7b1efe0fd47b947858f8a1e1295ac75b0e394ace08684d08efb0df4303877d255d4ac61fb9184a55f065403a8212a55b066412b92a4a5571abc33a84aca55316ac356479b90de1e6a953c04303694a9602181bc8f3b200c3ce52a38b06161438852a18af615f438851db8b92476a94fc0eb02954a763b88372a5371d9439a52998ee20dd294bc361252b1d941ba52938b421c5c31352918f8a1eca947c5a920a54a36328904aa51719ac24d80c901e20a64944c7d90f294a1e0dc875f0ead4a161c0855f0aba0ed2941c77123fd1b9e37386ed0ead4a0603a82108fb322ec3ec527fa4fe186c30e8e0ea4ff329430c8cd4a4fb066402281baa4f749ec2d285a3231949ee82985a120a949e68b685a122dd49de06f848685bb0da416e40ab8b5202aa93ac38100ae02f41da527385c2476a938c043015549be03e83e88fa304d409883e88f4323343e8470391861e820dcc7050e06165a055c1990371029e0538017015507660cd81d8a4db01f41f551db8336476a935c76b061e0dda932d16d24ca455a934c60d07d60f9c014870b0b2d499e09384f4a4cb0fe47ba526380fa0fb2930c70b08ea143a92fd16d08023dd292ec35f0e65496e380812d0645496631a8756a4af156429f8564a4ab156c3878756a4a71a0406f82a2a4a319c42cb86bf0d6148f62bb923d0c4d493e2cf81aaa49b16dc024839ca4970f2403652498c761982923c2cb049606b2922c03b01451bde06582cf01e11bce37b87450de5490e44687b6a4831c542008626a47f15fc2bc83c5076148f644488bb10e548ee0f69032a473064401b824d035948de3018622a46b057c0505233865a0632446c8ad111948c60c6922f82b20282916c2cb24571c5c34c52298c9e1762913c1ed035148960b092238082028a910c6cd022e0bda90ec0792439487e3278622a43b01dc90dc1190319486633f870f0549485e24a80cb01e548562d282cf0359484e366811709a1484646088c30f19483e3dc8799912a1e623bcc7b90ef21e64078520d82fe217c46187ac902f205c45d87848dd31b943748756a41718e433052098c7609da903c6e10fce233445752058e0e143a901c5a9036d480603d80a0a3ff15642b44665870647fa314c5bf03f60b9c02c81da8c4b18a42b686248cbf197c3a38664a3ff184404383ea8ae715cc2ed51fd8ae21762863d0b30daa431a067c0d1019e06328fdc23323d947be3ec88bb11451efe8f787bea3f3191413b51f78abe191421351cb833e472a8f5c009000647aa211c55f084547d62d485ab2315203e437880e900f22ec40b47758eea201a8f9c199037547c600380010b6a07228f7c8bb10f91f1645d87c4a3db001c001860504211fd6086818c8f031e043fa487f8c0a180c85e48458ef221123bbc77710fd1f763bc87dc90131ddc40451eb8c060f6a8f4c81b115a210a3bec3db0efa1f328f3c627102e22ec44447c1917a1f0240fc5a923111df63be881ea3cb1f0445e87c6a3bb477479f51e391761efa3edc5a922bd1f263ed88ad0f9147860cc81bca3bf16d42ed51dd8b523df23c7c89d0f1d044e08881150061043e089810f0061042608481070061476e02e81daa3b30d541ba51d78fee233445f51d581a60a8a8e9c7470d6b085c13a46af8d6a15f43574f59848609041168f589e8b41a41248f44a3a341d41248f4aa39f44642459116a39b194c3289130a397034c33b82a2a38f04c409a83eca21f444c1fc911ea05b060c0b641a9832206a2154c2a9205a471c82282ab21d50aa688782c105520af481551c98e8604cc19d51c7855e0b1480d502da05a443e88782b505964062887d03b05624382816d02d21aa0ae488751c3a38e470c6dd84311bd1471e7058dd7238b10e42158aeea38710dc2168dc2a3831d248dfc05500b206328dec04101fd) (ReplayFast.packedGroup 6 0x4df60c18510a6f70c546225379839a09dc0c382f8a4c30a8414f80db24c14b761a992dca65b02f499653778ef61f32979c55f084a06341d292f2a6eb00f40278030a6e717141d9537188b212ba9b7c815024e1bf40bf84bb09e54db62c586b0853b086c14e4d7b87420f2a5f9c03b01492ace3b691fe8f1b2acc3c693551af60dbc1468bf2a5bb4b741ba429d853a00c299bc763266d4d4e0929352a6d704bc0988030a6d304342695353868e4d4a9b3c85f10514d963628756a6c70f3c9b0c63308114d7e33d8756a6bb01148f04bf3862a2fca9adc5db26b31ddc3da53578ce21ac29aac76f06e94b7610a87430e8e0cf40c192dca6a71bfc19247f58aba1fd29a8c0f901ea00c29a7c82f10f14d3642784c2a69714d42b253498ee235fa9a3c46f25654d1613882770c7e089a99dc701079e13d2998c0b308154ca63b78d7ea5cb1c3c2894d778a261444237854e8f1b35dc3b8878ca5bb085413a4f578c321d6c29481270dfa0f3c38f933b09e91e363c68d7f862a0dda6aec85d0f3d1c0e38187ac9a9f1c7c6a0c7a9119134d61268f5698eb08a412e4b5780a207623c6cd7726621e32411c5bf03b11e366bf928317e6350496e8d4f156611246ae80b10f1a2d5c1ae93288f1b0d04294818f012603143c68703104605340928d3525ca0d4c63a52e58c3e100a6a0cd4f25ca35029a1c429250535066a0843915654d0609a8510a67f18b4204533d8b920eca99dc815118d189e12692392486189a99cc13f0e1e144296ecd7b25ba2fca99bc5410ac94cd60858120a6632fcc559828726614cce01f928aa6630d7c63a43c187120f02413c04f00d91e4e3c988628f17209c3c5532f8c7609d2996c64504e94c96029806ca61316fc96b47a584ae4a9a3c7c78f0f494bfe1a982a4a5df22a443d52e597e615a46bd92dd851a2aca96cc5150ac94ac63e787aea51716a48f9404f809a013c0c647ab8ef61eaa940c17f10f149a61d084d2a4cf1bf444e525f8c72198a92cc03f0369493e06f86810549490601f91f2a46b1c742d0871ea45b065496e5215808248d246bc19b264923560cd92e491a7066c96c48d1832e4a2a467d30725dd23362d2922c9197168492048c3a4be45a2460c559261122f62a992fe91770fe495847058e0a49623bec0750ef922d63039280915b1dbc330489d8aa6499a438c039242921be0c8924e90c30e0c93448058076492a0d2c1910349084e0ca82128423065410843df86fa0f7a1cbc37b072d0e761bd839c85bf0da416f41cb8326072a0e3c193038d07260c981c887b70df41ed42db86d20b6a190c3670641099e1b58266835706440d541a78322069a0d6c19103590a6e0cb829a88d30dfc234439986f60e621cdc37b07350e7e1bd839e88cb0dfc232446d86fe11b2233c37f08cd13c62a984f089eb154c27a44098aae10223c1c8050f051ffe40287fe8fe320143f84793900a1e4a0bfc87102fd212e438884a8f4f21c43d3482590e22092417c871105d205643888608f2321c43c8480390e22052009c80300251f5e40187d68f7b200c3de478990061e223bdc86f0ef521ae437886a907721bc41d478790de1e1a423c86f108d012e44e804a9137227444d482d913a20b23f1c8b50fc5213e45a884e9153230c460485f9186217a411c8c310451fe646187f88fc3230c3f04875919a21d23bfc8cd0efd2176466885c909b23344264827919a209a3fbc8cd0fed1f9e46687e6912b22544544869912a21a242cc89510b11fce44a87f290cf22b44334837915a20da40dc8ad10351f5645687d490ab22f442a4835917a20d23e9c8bd0fa51ec645d87b08ee722ec3b9483f917620fa3a0c8d30e81228646b874090f7233c3a0487991aa1d0243bc8d10e8121d646587408cdf2284337457790ee15da439c8750aed1ec643985768f5f21ec2bb47ab90f215da0bfc7af02fd1e0e3d8817e8eff1eac0bf404b8f06012a009c77f00251dee3bd80128ee71dcc009524783221684923431f86ce0c7a191c36706450c961b3832489ef154c27b44f38aa613ca260c5550981130e2aa84c28817155c20543d986fa0f621eec37d07b90f5e1be83d688d70dfc23552058ab648122b4c5590ad14b5e0cd92d6a567157495952e3833a4b8a96dc38525b549ce2e49272a54b066495252a783324a9a957c607255d1f461c187d0a4df0e0c93752778d0249da931c38324c548e62d19238a47f014c91f5219833e486292dc36724b5480e0cc9202a4db0e0c936524d86f64932930c55b24c106d60cc81b4836f06640db44278abe109a110c19d044108960ce822484470674111450b8ab6142a1f7c38307dd0fa61c183e887cf0e0c1f351d5833e4752210c55f0841107e2af841e884b157c212447f870a11fa0edc19b03b5075e0cd81d683bb066c0ee4227833a089a14fc19f053d0a8e0cf82a2890f0e142434481870a12020eac19b03a90ece1c083b289ab157426a44d38aba134a268c55d09a1474e05a91d2854f067c15342a1833e0a82152c19f054908a60ce8228876b0e041da43b187020ec21d6c38107590ebe1c083ae87d70e0c1f543ed87060fb2242c385090913362ae84cc899f157426745658ab21592289c55b0a25143e2ad850e8a1b156c28645118ab614428e3c383238d158e2ac85628acf15642b3531387024c4a970c3132619)) (q (ReplayFast.packedGroup 6 0x4902a61c03f23c153062ad855f24dd485e4598876873701242db839a915719a44559216a97f07d4a4c54bd84ae52d2a5dc0532509232e11e88caa973156c2af80870c220fba2a4c72f0a9152de33b82a4a96b16ac95254b38aba156ca5048ab91561a62a58c045037952be3aa87490cb952b638093c5275152ae146828b062a2eeaa54c0d5090d529e44a8882a94b0adc73b54a38aba156ca5152d58cea4b52a51c0d5090152861c29276a93f014c1d7549d86320dda99ec05d2679526e2238424a9330c4417c5289819219ac15d80f125120a6aa08c59d2821525e02481c8a92b16fca3c5493849a21c2a0ec0730c065072a48c5bd0761523ea158464a91b1b4c26f548b8e0e142aa44c58503b5521e34986190ba9521636985d4a90718441f6548187fe1934311547f8aea0f7aa3ec5750c4150d6301864d286951ee19382a487b701cc30183daa577181411e92baa8f30b840ed5477859e3ce21edc3f907b551d617082a2a8bb517442447798ef248e2a39c10d099d4eee36693baa8e3014c1da51e780e6180c1fc91e707b551be10d813b066d071606682b1053607140d647cb80720c7406482130f961f143ee87b3053651b62b781aca8d7009c05454698f821ed2a33c4f925b5083e1028120841b009c05241c58fb21eca0e1c20f041a064c0e181c50f555196066866d08d5518e007829aa8c31f64400545f89f20fa2a2ec79d01e1516e2bd858b0d5551668f181c8a8af181431153f7919a4fdc9235455804e0a7a915c4950cd248aaa29c265051d514636a8696a89f162c150544d8032009c051544b849a06a2465c6051195490e9218622a893194c2ec54478b661762a22c6752599510e30392b1255d175e3bb85d6a883162c356543f8cea035425392cca87b00ec03e8165014550ee0b2825aa87301c404c54378c22021c114543587e2188aa19c6050f6150c60618ae4a85f07cc93e542d8b060faaa13c59d0576509aa15c845101950a62cf935b10dd509e3359410a84b47146e1842f15ad508e2e4805d03b950862f786eea83f007c051541d8f661eec3db88070f0e22341ed8099086a188aa0dc40d0cc950662d98396a4c713e4931541780a60ecaa0ac0730135504e3bc81aca8231b4c24d8696a81f037c34082a6a81b166c90f540b8cee0a82a04c07d0145501e2cd864f0bbd50162d386b0a80705848de54018da61e329ffc6d70f194ff633680cd08d14fee3bc81aaa7f306b434b93f7912a1ee29fac03f0b5647ca9f9c05103a94fc62248ab2a7df0d9c37f8874a7db06740cd8272a6bf19fc9af53eb8d720a5418082da8e3f1bfc38f53e99faa44ac16790308d6b00c498886b4a7cf00e40d253e58126063c0a653e3821a15943a284d2a7c30604289536181664d829efc7450ea219729eec13f0e1e143a9edc75f0d4a1bc29ecc7690de14f5e29f93d58ed215929e9c1250dfe0c8a963c35b258d4f463b4845123fd4f3e1ae8374a79b1d1c8e08276a7971aec08282dea7930c5c9e053c784ee4d143a391d89a9f14a46a753c58ff221ea9e1c7bd0f5d4f063b583769a9f0d1c6a7527f8226134a8ddd1bb24fe33429dfc5210a36391a7a3c24904863d1a79dc24904863cea7b4cf69048240e29ded07104823e4a8ddd27f1cd2187c7054f8f9f1e44c436b91ba9f1f1b4c36c91349e8b3d1412182411f1d4eee08b84d4a7731adc36e53b7825e059a8aed2b7117645729dac0dd01b206329d9c61d0c32336a9d8c46f09994ebe1e485fea75b04cc0c6539982660cf2733ce67162610d471653978c8a02f4212538f820a4e5a300c6770d6117fe2ff85790c014e1e08286bb02fe1fbc16e41d38172074c13b526181ee03f401850e980760282646c46f09a12e8603e8bf295832b046468ba09b6319149cc4c8d991a0d5494c93869b2f1dc42b24ccf8c1e089a646d3ad0c321e341458c8d0a2a148c28e8ccf19a6366465e4ccf8f1a0d7494c8db1271e39147308d9724c20a548744c8d85161d6c9d792990ee24ae41ae8c8d27461bfc185871f190622fc14a87f724b64d2c66753af8516334c146835d06de0c5462053ad851a0a2c6118ca906ba4b6618a836e97432e845604d998ee2495a5d0ce6725320d7466b8771050e35fc6224ac18f1a36645d08a4f15ce2b045668b1325324ae41a98a8305120c545334ac18a5218643ad86ff024a1c7c45f87f706460a5456093ab16252e866cc8ba1270e4a6495c8353062a4e8a6d9c6fd0e3d2e866cc8ba10ee24b645d087711afe0a346d9537ba70a052a6d9c75b18462cbc6d98c0897434dec5d085291c194dee3ad8ba11b6238346d9c18f0c32024c6a74d998f1a2c5c5d28e111b3236cc733929925720d4c66b828726f536662948093031e049437f814d0f3e1fdc19182951b32399c9d5c30d257148663a5921905ed4ea614a925aa74304149d053a781a60a7a9d2c11709a54e8e146828b17854e862aa83670d760a5416e939f8fe222829ced31104ed4e6e1c283830a194e6605e8276a72f1aec16e4ff78d2203ac7fb534da69a20aa9cac78310614e4e08286bb25014e4609c818ca71f0a341428c4126f2345a9c6c18308454e2e37f86fd1b5d4de618583770e8a1d1c9bc53899a8205329c3c2850516345c96e8cd2a70b1e9c3fe4d4f824a1bfc6a7814ca70701040505381821a49a29bfc8150ff9) (ReplayFast.packedGroup 6 0x54920dac0450369549e3a38374aa4b09ac0ec801f0449548e1418c9aa90304bc07041c58cda07123bcc0370ef11f2e15987caa83b0fc4a0e544386fa510a35ad3ed0d694e1e2aa9386a45b08f491654518b3a5142915c2cd24554ef62cd94809e8f3d1c9de4ff78a4e3fda468c2bb11a15476a8f951ca89700dca2554df8072537a8f7c2bb23dd524e0c89492a86b166ca1a53cd81724f329b1c0b326c54cee096933a837706640dd551b847a546aa90c76f06ed4b5624492d4a9a31494a68549982165262a4dc63929354f4e1a393d2a1931d8c46048b5832a22d2438c19110e102ae01f80aa838f038c0e3509da192099484e551f850209f4499551d91ba09ec47048ab892a22aaa8dc0710c0a0842a8cc4f907d9545e022951582c603faa89c0cf01fd544605b8420a74b1b349d2550f8b7216ec3ab550b8a72542a16ec6b905b9543603d807704e9542e23795088157080c0555509826a143aa83c7510e9a1a0c97b5505830205a2a81c5c1076154063a8855d022a134ca7fc057031947168e28ae3086637a2a7ed4fd162210dc57154fd887a10e470554fb8b6a0722884d109056e0b3c88051099fe60ae47e44ff1a2120ae415b8ff0a2133f1c16790fe9f9b53ec88482cf1f9953ee15c82b71ff14cce1019332a9f34b4c8df81daa9ef4d7c15254f58aaa395a7fac45b0a363fd2a79c29505a553c631e8596a9df1d3421154ed816210d4316840aa9d7021428083eca9cf01ec113549d8e8e1d3439853918ab64e429fdc76b29394b56247849b25aa3c5a455c039059e22aa753c2cf05763a9a761c11f244d3a2e25b93fc8e7f13cc39f877e9ba30c340904c378aba156c33a848687a30f44760855d0ab637447818675090e30dca698eae986f031ca73859f00723b0c61b4dd187a2539c76094d31d5e3b0c2cf80cb007230de0f693fa87a33c1c1e885cb1cee3a5c7578e8b1e0612dc1e88e791e0e1d242ae87530b96047c37a8ee50db207bc61b806b1ba153a633b86aca9bf0b0c0d541f38b5607cc8f9529183ea01b28f7c0c90cd647bca134ef3832221c494888b49d87062c16782c905860adca748ec31de63b9c76f805103f20b8617094790b0a537aa74c2b705860b247608eeb1dca3b540fc86770eaa062c02882e103aa0a841938274a9cf539c78b849b1e0d539ea73848925ab4b5478154e7891e3c1aa72c80f0f75538e94892aea9c3034c07f54df85420c9c46b54dd80720b240d643d18aba157c1e854db8ab23912a6cc03b00f6028aa6ac4950d2d534e0fa93f4a94700e4078544982c2151aa19c18901c60482a17c1f925ad4e5608f8e96a55b0654117826511693a7e2ae855f293d3a2e25394a29d0f0b841504e7b8b3e07b4a244e779d2e071e0e38e7702c21d3c3a485590ab6151c2a584a90e66095c0534e79877a3c1a73bc0071cfd39d673a94b91d0539ce0ca859b2865071e0038f0f0e9e1d240c28e9f1cf61c4c39887350b564caca588251255a077c11592c71cea3a24a6586050b36193c73b86211112478c0ff8e79038e07d473941c78b6a099416c81c69cf73a7c0039395244e39ec743874906e93a1e3a48d7f0f4939ee787875503161d242ac8e871d121c5438c8e8b1cf616aca588251285e09d473a865d1ce609943278d14a98f0a8c19f53959e1e1d543a4865d272a193c78953958ab239a290fd21f244f1d241bb521f808a07fc0da4ecf9e3e13b47924e9f9d3e3a840038e6f1e1e1d543a485590ab6157c9378e9907ea19743278e0a946b128c96a46158c2a1752448c7a911410f763478e4a832f093411b8ece800f001c3aa87490cba15642ad855f07d20f9c00f8583250a114c3aa87490cba15642af83cb23863bfa04dc7bd001300dc2cf8241244d001e0cb8e9701363c3c3aa87490cba3a747898f030b36002400180070aba3bec6ca860307f2193c124921f1112201c3d883dd0cd2118c22f8f17095238da04dcf131d2e065c7878a35013612a478b409ba72a0fe430180730b3615642ad8249243e22443c3809aa72b1d24790854906e9026e04d81430a8d28d69ca824914694e563018efa946b3bec3a986850e92065c74b86ef0eaa19747878e9d06fa0fe42cd8f031b2a3c1c33486d3243e193c4448a350f6149de2cf81a88a93058c2ac855b0952152274ec4a529450fde39786b2832f531c0cb8e9f1d320fdc7518f0f0e9215643a98e9d0dde1b4c7064e41a72a10226cac55d0abe16d42d983d19d824c4c77b41979e16531c78787490aba1d4c2af86ef1df63c5c78384970da6065c7608d9509da0f4478183b7077a52a477b85850759365676081890aba1d4c2ad8e41145212ac93b8ed505f6047c6ca82d91dc90f462da81930da616741be84ed1e0652a41e886670afa21cc3bb85db03be0794a6b41979e2e3c1c36984970b3a0df42ae855b0abe4c4c77b85b3077a534ca6a84ed1e060e1493b94a91daa0f44333857d032e21cc3d887771146176c34b81df0572535e9208eaea9ab06242ae87530ab6390451484ab24ee52a42c2811f00d60bdc96b54d38ab23762a67c11f1dcd0f462ac855f07a238b2a54c55d0ab652a2a63d4c71e16533c77d54d18ab2156c28d8e02a99f0fdc96a85590ab63c0ca66c4ed1c05531ea638e96a99719dca64c0d30549531e25385590ab63c0c77d8f0b09da22ec70154c583fe))) (q (q (ReplayFast.packedGroup 6 0xa947af4ff99ff63fcc32793af1ff1442eacf8bf09f7b0e1c2694fb7847e090c1208f6e9f671d1c1bb88130116317c17e95270682442c7de81ed03c23edc34285a72a86568c0d18fb3167a4fec1868cd719021ae486986db0eb23364668928f8e5e365a7d9c57d0af20d540ac928f1f660adc83d830d0541550e34281e103da0d0417e808b05120a34536954b268a4fec186955d14de1d74aa1554b94da169c885857f0af615e41b0835502b20594a7383190d5e4a3c1388fb3017202d415b803b006241ec06f84aca51f1d343aa87470ea20b9c98a4fb79f7a07840f6952706820bf40458fb72b46068c9478b3d0632335caaa954b061a3204aa1c6b92a17434c36d528f8e8e05942b28cd09f6f3ef40f081ed2a4e15f4144828d1f6e029a869c8b9115e1e9c3f382db05be0adc0b9955a9f6f29b462f910b06c20d54a9b83192aba1a2cab8830d1f6e42a485382a1056e19449d791009f7b317ca93910b21a64a3c5f88bc1048608b47de80a6a15f0a548574fbd8d0a0d042bd836106aa311ca738c071f7a1bfc18c82b7064231143fb8759274322fc38d528fa1a61a1462f9527221615ecacf928f048608b414580a706820d841aa8a6929ce29643ad8fbd0dfe0adc38d91d706414a3ea9380a70e8e05949475383975e1ae49d088a117761ffca8593a917794a3e2b28bbea1a7317ca93910b0af6550c5f890d31781442e3aa815f2706046c05a80790319434e121822d2b520b3c15b90d3251e442aad4cffb1f7a0ae4a7383271f9d550e053959f2a4e15ec1aa815f29ce550c121822d1f7a0b3c8695543aa4e057c1aa83612b3e0bf462f86450afa18ac5db95a12a6e155caa1955d061a569e345875b17620a845d786b9052a4fbc88588af2b4b193c36d55438afa0c3c150910908a217b4aa155a398e60a1c55855a194a210d45db559f975a0a2c52a553f97660a2c52d5345a68a0a24a9f534594860a2c58e4c5faafe4d145e08a810502317aacec4a52805566e1d880b904e15666ac5805d0c8a540a805c2332015204e4099558ab2f346c13e8b16ab27299c1458c44ab1f554c229552b9ed6092489a51cd85160a245305129a39a44a43279126909b01640ed4813909a549c409952b2a9a081479b95250eaa55fcac4c26d2ad6561e08e818c9e6f3cdcac3552baa4e213401d954d0af63cd4809505b85763e6a7d2d05b1f4a0aec80f523f8a62365a809d58f20a5401668e827d1631204ea8088129e6b539c1aa9200986b04c409d83649027204c91f95272a9a21343a687550e8e1d44abf864508a20c64186811d00ce234c269956b031a09b405a9013014a3d1cac48c3503d240141248f34986b29946228c3509b230fc61690c92a56308404a8f48aaff55fc145827f0512294a409d527109a5534409957f2b261d5401d95712ad604740c680b501495656a989052ab27414c1248f3eab2341841248f42ab1f08cc8074dbf8c3618746df558d81921eaa6decddf0c3e36f2ac5c05d03b10b9e02c82e6a02741a41199012ab133d1c3279587a02a08c47a45561816a5582ac2cc2d050e2bea79bc24904663cdaac1d06104664042aa9c74d0e8e554a1eec68b07b955ae0c1956b04e1560609f813506c955feabf8a6504f62a62abfc27d050e2f62abecab104fa33b2abdc329054955e6609828715b155de3f187a2aae7193c8b65565852a0b728cfd19d0c9e467a64fc645193d21364269558aa031d1c6bf484d8e8e35fc4264f418eb21a2c36e484d909a0c647a093af250633427a0c84d2a4e559418c8bc10af61d1c540828118be191465985ad19a2159465395010e5e1abc92b8531167a33341f38093079e3d02801d06703d2400a946c629031921363a383772aca2134ab983c925194a3e19394e6a51b4a34947557594fe0a345df53b3a76632a2ab9d0530c9e4142ab7cbb9051a29e2a80c0a702ca365a9a2d56f05060a34535484d909a479618a83190bfd327ea8183ad003e02e4a809345065a09c2426c315109907268f281c8909b55944098751247e21343278c9f098555c63a687550e8e0c34469507184ca48b264fd3fb023a557483384d309b652ac53d484d902648fc8389059109a1d343aa87471766173c0f48c9d200a0c3c46942e785ce076a647cc9f0c32323aab7ca51050a2eaa409d56f0ca2204aab7d0710ca6418282fc079245d21361de90689027193c82f44c397660a3453943c187120f04261884d1025559e5db956717651e163c29438aadb1dd41ce556b865a020c9a25569865a089aab3c389177555963a3954d06ed555e3a687472aad558e3aa82a305420ca406b818caac301ec138555f86ae0a92aaed3a31505556e0bb8148aab31d1c1bb55578d1e1a2c65d955319b155563ac8cd906c2029aaa5c74d0e8e1a2caa58cd8aa6b54d445b55538a7a1cc28dac6d5236955461428c6099b7312c1428a6c9583336c5608a82aa9f31b465f868b197955360ff9258aa971cc4aa4c165014d551e9da8486aa8b0a342e78a82aa871d1c3a886eeaa83103c332553f851a2912a9ec6b90dc154ee1e3953980a65242a9bcbc5051a2a12a9ac89b0ca954ce82483f91e7d54c61ff8f3eaa5f01ec052552d81ae0a8aa95cbc11842187c623552980a60ec279ec66b01920a6a122cf3d048e09147a44f3d9e7a0924821523f882648faa92c57b0af2) (ReplayFast.packedGroup 6 0x18e4994874706ee0bf418695d50786200c5e28bb7177e2ed45d78bb32b721ae492b8a4508162942401cbab18ba31546268c4b18c631442ab83690d721d6434585d31b2e1b6c2988c5a8787046c31d932927f61d1c1bb830d2baa0bf431c86af0786200c6338c7118ee2eb4adb8c789007046c31d863926524fec3a3837705fa0c342bc81d72baa0f0c35783750682485c40186e3050229cc63cc281023618ec2bc93290e8e0ddc18681d70ba629bc0e090a70cae4a0a371c7470c562f145db8bb517722ecc3ac85570a46137463c86e323b222e458e884b01d61282401cbbf18fe070484c43c39756314c62a8c57189a318c62885d309ba1d64215953d1172200c1e152178d1e553a62dd21718b557562b495d3ab4e2efaae8cbb7176a4d8c5de55cf821a54a42694c79975e2ec435c86ff27de22fc96146e38dc61b7435c8c790ba62ebaae6c281176129165228b1cab9729e41408bb8ab47568c5e2554388b2144a70ac4011ef1378626995430999372e03f82249a8737846e5868f1a85354670a868f1aa14d9e6588ca51912332c99d936726c55726289818109a9570612195c0ab8f02cc9a6c1052699571638e8d410295570e348878c9ff71a447fd55c1a19608b483055bf8d161a245f4534d87121aec9a655bd8daa4672addcc99196210ac65255b9976e2ed42158bb2a8b322a4a2c55b78d161a2463655b583da41aaad9d24f095d51663ac868928b13d661118f379eb23cdaaa9c6a92aa54d0629d93409fe33fc436e50af841642baa56c55329594846227865e9ebf14a430f8721242203123c5cf5f04663d4a205c093031e02bc3ac868b2b661b7436d83bd08161e2c06255b38126063c05788b90f220312ab1c2a32ac656c60138021017d527628a8525293a1aa465c55af951a09ec52d42fb822e0beaad6ca6304fa2f5aad5d5ab050e09ec54355ab94aa09f45e355a997ba09f453455a794fe0a0462e55a594da2eb41408c4a98c32f0c541828118c1291652282811665568e542828118c5567eacf910aab27564c59655a1988e0a1c58c54ad86d252b2acfc28d14d9566613f828b150d07360e68206ab272cf41438a4cab1f2c441438cd0ab13297c1458bb6a04f557414495929f9b44243298fa99f9a3ea48139072a21344248318fa705764082abdcc45050e2c5a64fd599193d54fead1910a8987130c144953ea04f0aec1679026aae331c43458cd4aab709fc1458a9aaaaf09fc1458a88aaab5554145828518b9555654b827f14fd485e37e9216a69b4d3420553c5a78a0c82aa1c11109095496288850b02724b327f8c8a911613ea67e68fa89f4b3fc47d2411b8b02046aa4bd56b031951a63aa875105f60ccc0c654598a461c829f5c0db03194ea684e8651214a0994868510fa21e3d8a9cfc5b7073d4e0e13288b4a40f00dc7bf51eda8d2069a869c7b70faa0a3a7ded4691ec13edea2c87b29f67137434486e28237540408d46238c0a188c44488930f8a1ef48f681a8878304141e04f618b6e525a7a8d20727952b0606d957a8f47049c9c48db282e30c340ed4151ab0214420a7c14f02e2054239dc68b0eb61e8c3d388b3118e4b0c390873b2b49204e01c81a885bf10a48ff411b90263ecc08d81e105be090c7ac82412a4a3d4216fc74706ee3edc5408c5f0c8a32cc08d81e103da07ac2be874715822cf4ad18375068233449fd830d19ae32049c186b905be1b6c3ac8d9719b21cbc1ab8c8b0542329c14a80931ec10b7e058862b0ea222e445790d3105e1f9c06182df2796102c0808fbd19894e0e34295569583317c3228cb30aae07843a3862b23b24a5c6458cd92b460d9c37f93fb061a335c640875915813ede08d87471f6e0ddc9a28289051a07840f681eb0e8e29b49c1868527f60c34aae8a6f06ea1d7435c83410db605cc53f5383851a0a240f681e114da4d140f5874727f60c34aae8a6f06ea1d7435c834114fe05cc9c186da82e722e445787a70fce0b6c16f82b702e605dc0a585151b2d4e0e345868f2a6e554c53c4fb782360a2462f8645051a29dc2ab81e10e8e18ac8ec929714e254dc1bb8a6d0dfe1d6c7db528f94da29c43a687550e8e29bc150829511a641ea7dbc36727f60c34aae8a6f15831ae49cf93ea8237317c3a3811b17823d647db95252ad60ddc13687552b0d046e08d824304823dfa08dc11b1582317c3228bb7268a549c1a08bbf251e4feca9b95550d5d127e22c849e82372b0462f857d0af61d543a3837523b20ddc88593831782090c7ac82412a4a09b4113956b004e06341528f5f056e046c79953838e8e0ddc1ba86450eaa4e0c7ac95252b114e0e3a3837705fa0dd41a0929723b21d343158bb7176254dc2ab83670dfe1d6c9fd830d0d5e4e0c5e14ac18e8e2b041bb4ff981262ed2560d52722163fe45608bc09ff3090c7ac82412a860c9c7cb82b91ebd2b0656093452a4e442c1a08c5f0c8a15f43a6874714a22edcad0818f061a2ebc7fc953706ae1cc45d882a10a2a0494aad814b0f3e1fdc9d48bbd0a662efaaadc0e301d64424ac78bb89ff34fec5e1910b0d16556c08f8ff8aab703ac5dc8bbf2aab365c5da85312a973d5c5de4ac1aa4e0d5488595431782317c322952706aa442caa18bb70aae0d841a082fd0afa18aca9b93fb061a569c56055438afa15ec1218f590482089c7cb80270572)) (q (ReplayFast.packedGroup 6 0x255494c834105fa1d1c52282d30dbe1b74ad183570942102c14085d314e50b4e0b98bab25725694075830d189a4a641a082fd0e9a1d4445c88b110961f84a7982d3189e0a4c1ab86af2b461a0c293849e989b31345d7828114dd2eae5d5932902e6574a5d5cb3319a1258e2ab933b0e022eaa4aac11b0c6a18dc4b1817312aa3152627ca712b9a313a5ddca7b17760a0462c4c7f829631e66a092c298ab18dc31a81730236258c62a92f686a351841a84c5b86ae31da238c47109a125564aa828112693156a8f89529897149cae24c31ab96315a5e8c75d0d161864a9a86da976f066c0cf82f49757217c43d4b3da7a60d1c092937a967316e42fb4b338c922c7e0b987471afe317a58ec3a110492a5632094f08dbb1d6434486dc9523193c8bf44c19166130434293b8948f13442668115076125a61c28381099925960cf83850d02165a0b9d50102e5213e4b289690b2d1f963a895ce89831aec082874d0ea2213c3f584c084cf48ec89741738c76190c322811b0e8e1d440b983b70bf64fec1bb8375193e0c341a081b7148e1f949b488c11b2e495c2988a9504ce32cc66b8cc507122a42133c5d1116e2c7426d8cb52766099a58eccad19462ce46648f5719812a561db8bc31776559c548c93309b646423f2c63b0fc9297e66984db1985291e08d874706ee06dc186864306ea05cc1db8c9f27f618ec2fd86450ea24da452388b714be136c26b8cbc94bf32dc26e8cc6948f0edc5dc8bc32ace24cc26e9190926717342e98bc0916f1d343aa874711a6214680181ed10a11306260938f08b2226e149868290a3078485143cd8cea1ac20b9c63b0c8a1d1c31587511266291c9fd87a106ee0dd418683410fca15940b988c124ae2a4c2988a5f15222a046598c8119b22cf46628ccd0aae02c41b486b90eb21bf40c78127020a4a020b9c74706ea18ec3f28565250610a408d8377036e0c3417e93fb0f42190c2fc862b0ea21e2c1e6817318e61a3c529889b09b22144662489bab6a46ca0b9c34127f61e8414695450eba567c5378a750d1e1ae436d88b71136195430c9537252e1cbc9a2907303c205ca1e6c7470aca10a417e863b0c8a1d445e0958914a2442c5d78bb50d1e0f3426c94ab10a30f149b443cd8d7202c43ae874d0c561d4436e88b910a220bca768409070e0f341e79369177a2eec2999581020a550c2604a9388e24aca3c9c3cf113a1e4c0624a91851a54dc9a28a7714ea3d5c53e4a5f978256245da8bc52a962c72529c72f0d5d291e2618c9a926718ec31f8643023624cc4b1828d12d625b495e496391c623842cb4933926624d495e482588e213323f2d57519a11e86aae8cd68f1755bc65d473789b60e240498f868e435704ac1442b81c64dc216ac0931ef109ee26d934c84cf0e248c9420b8d121c720a8c0bf0319046e08d863b26524fec133820b02a21bea105d3292b5505463a383770afa0c341ba815106ae0a8408d863b0af6088c133820b050e09ec16a4403852a1ae416884030fbe05dc3d0440385a21f7c3f087f711620c8c39b86da85ab4a5c16a420b86ee15f4186837506ae0a842bd8223252e4ca41a082fd04164ca45eb8bcb17922c7c4608bd3179e1a3c07580970a4a53ccabb814e841709ec13e8a5714b2082c14a90af0486092480492a71ea50b565448a8b052a291c54780a7012e1e2a0a8c267023618ec99493fb0df6099c08d93290c7656ac08d863b04ce100c143827b08561d1c1bb830d0c7215f42bd81a30e8e0dd41a0837705fa1d343159563152e2a3454e8a891522174c3ac868b06d21ae42ab86db115e22c49f788750fc22a2c37e82d523b22a54523958101d60cfc5498225010e14c40a8442b8ad22a5a201c267023618ec99495ab023618ec133874706ee0c341ba93290c7218ac4b1840323b256a413e83410eb20dac52f8a5714b2155c35c820b0dfe0a549e244038236099c31d93292b52099c08d896304fa18ec3f293290e8e0dd41a086390d1656bc3ac827d2652297c5218a5d0c3e10ac29480970e42231c412840292c718ec3f2874706ea0d041bb830d265218e43158bd117922f742ab86b90eb21a2c4b18b1f23b22f2c5e786ff27de187c9d04963a6522f345e88a5326522f7434587590162063c04884331ebe2f3a3f2d3290ad256b23d0c7e705b91bee37d828704f62a6a37dcbdb04fa299a1e1c68f0d1630c2133c11b0c764ca49fd8c61023618ec31c8267252e1d1c1ba835707861e8499486fb2b491e863a687472aa61aa462e8b3b194a56ec398949d0a6e4d9a37dc74702360ddc17e830d06ea0d04133929706ae18ec1e184a10afa0a842bc932903ae1bec205828114e6174cae5868f18f2169c94781c114dd102e6298c57189a3144599840b189d1bee62e8c9918fe322465c85d303820a54347907f0b4e41ea250d329177e2eb45d78bb3163a2ec44608bb9176a102e34784dd01d61494a7984a110961f921e1d3292ba9099e08d863b26524fec630811b2652099c2058bac84cf18ac08d863b0c724ca43a3837705fa0c342bc81d72baa0f0c401857b0b320a041338d97250614c432b8a7314ea29bc53b8a7d07ce174c0e083cf2135099e1b58cd5193232c44b18c7f2ae256ec3ac85d30aae02cc35c81c10db622e4457882f0f424fbc43a93612662099c37d838b2885102e315811b0c76) (ReplayFast.packedGroup 6 0x36263b78d892631504e05a8274a1a7090400481ed21a53ef605a82269b1336248c64171817205c26c4d299257218ec3b79249089236247de8243040a0c346cb95491f024c2413990990cca07848b183f917693ef695c920320a936263b7924908964a6495c863b2a7a41543b793cf25324b741af822b2492112c22495370b960d0495c82fd04c615642d18205023a047c8aa8319061a3fb46cb9181282615347de88cf099e45e425b8d6117162bdc71c8def1c76362461480930eb21ae40f0950a9f7b00e4a0784fb09fa43f4a7c82b7213206b40f08fbca8273fb401c8489095e503c87e80c9056e504aa9ec2510b520c3aa9bd4910b7a015c02e9208a407080490154f18b7e076a187c27304ea01540fd85bf29e20c3c0ed51d78eb21bfc9a991d70e3954d60b29244aa3f19cc3388756a9e307ec97c46bf8b561aca35ec6bf0d7a165aa76c341253152ae6d0828d1589527617c92f50d8e5322a4bc313259551c636086eea8d71b0482dc3a124d2061c2125009878a4c9279ccf2d05763ce2630d05b201130b636084d2948f15e42be8a471bc2121401083b0981f30b460743ad875a3184a30c5c50ead512ea8785f6a8531dc49e743c387864ecaa0fd2a32a1d4fae07c80f5262206340989350a78b173c7d453b9a7da00c4988805104ed4ece3c68c2f0d2231229d0c5cd17e1483e00d802300d9466e8cd91b709da46aa8d4c51908b646a2076d20f01d94e7e26b8a10a71f161402b537194da31cc1468bac985b30bc2e68c2ca6df18341f3536786be4a520dcc5e30bd606e29b0c74d0e8619829a6c5e90bc206e21e8c3d11e1d227e3b491fe905f1d9c33144f586321ac2204c3cf0c5a1d6c30c851d0dfa195444f8815105e13d40bc8408a68b032c06490f2a68307c40f49080a3230e048c848ab8b4a22aa915c5a1245511c63628470904b1b1441253318c664cc295ec5a328954ade383934095271b1454952b18b92562a947c55326dd39062ab8e409a6b34d46ec4c3398663042209c4132a05499684881e3209d46462e08596a0c349941f9c3f307fe0fc47b95011a23e44541ff8f629f170fc48894d35a322371211bcd3520223e2c11b9060944f286c513845b141d4a0630483e687e73dfc1f99160a4ff452c1de916aa4bb020c19980db0281451e2e084172a51421e28f8e3c9117451c84381e52089189641a888b0c49404669a90ca8b87170c0eb4f438c0e4ac445a45b98b7216a42fd4d359e8608e469a4f439e8608f4808523b8ba6174472452338eaa4ed496647ab80921eaa918c59f0b464622917c1e52851485e3358698a39b0064a35519f8cd21a628c9c4db09ba28128c8c4d91b9d45764f58437145930ce62084db1865409e8bf918d091a45da662c19f19891a063409026a25f56441218f8b04825642054c01b005202a2895c0df095d39966279353064a1c04732468381aa1a0a64fc139193d3cee3a387511e75449e23a854e8fc71f8ca7940898302061c0448108a247182420783e6996b1d543058229196a01fc0c647ff86ce1ae4180829511421fc43ff910b85ba05dc19148bba56e457445d840122c109660ce819904b142be02481caa14f10bc71550a385923fca84dd1270da644aa83dd1232b7a4682662ccc500611e3e3c780c4a04f037c242500d8a661cc2801c049273d3f3e345868f15fd3e1e00e802b01453da63a6874724b93d7e1328ef29ea711148ff4f3ba6d2104c8ff4b1d8ea22c7454a4f33a49e532c2564daf803600a40514d41802a507a664d44d0549331e3a687512b9133163aa80d727d5330610d8088996f52dcad94cb5810631fa658c0391fc9327e64f8512995b3eac15d902899470ae47e74c9f8a2211dc2a74c89a33e194c32891b098ff182c1144c618b820eb2323c5790c8d31664b4927e916f19dc45b4c55833a066412e46478af6191a627c127024a36ba626c5290a42380a618c6b71a412cce30c918c963f18241f549658cee4aa2415c7471056190c1ba8377061a0474a17896504e202d45f9874702e62c7c1bb482baa0205cc3aa87472afe18e41ba8377023a20ac01d8b33177602fc9184bbb8eaa2eae03c807703192cce01d8755003e48bc027482baa0205ccabf86350e8e0dd41bb811d10562c7eaa68f3692cb1d54135826d292d130e261957890571d544158dcb2465255600a8017017d015e02b83b092971d449b488df8b8254a213dc433016209ea18fd385063d22de4b284ae91631a2c3448b4e90a322a43d6484b8dfa14840938c7e9057182c1114149824a1a3c07594f32aee0522401c24304823cca3f2c04324011f86119900c8dc73cec7b446df91be0a2c4a546dda2160a24a9f44c1a68a564a250d0272af5127ead08289051629a2205d1cd2b090b4ea3883ca82e74fec0b941b78b7217ea0b9c49f05a605cc08d87470c560ddc6bf82fd061a06dc5d588c10aca47fc2988429094218e42b4840b0cae200c5dd8955189a568c3ac84c109b629cc1408bb2898322dc260882b2ba112860b98c5e85a70b4c24fcb3319ae05cc9948c6085a72eac58f82d30ad205cc9948c3109ba136464a840b8ad218dc31c87e485a705cc5d58b1f26524ae42b48637023617f418681d7036e30c494c834105fa18e4ad2868f05a64a5c42886e285a705cc58f932917564ae41868c4d0d7215a461895a50d1e)))) (q (q (q (ReplayFast.packedGroup 6 0x3460688c5b9e1a0efc7824c4f80765022068c57b1e2203441ff83fb07e239f47848ef900fa498c7808b9b107e228c9228b9d82c2059474a922b1dd11bde01980411d2a125437b4b9b8cd2154c2aa8b9c81a303442bacef507723c12068c5a91d5a15d478080d11d2a125416780cb16b200e4a2e40d18aea0344780486b9da649cc75f40d18cd23c442d48ead0b0215fc2a985510aaa54ec029803d173639f44358031018e0344236884310360f5c77c8419243521aea9d8551016e21aa5d4c07d00612e6e33485530aaa2e6c3d9883f173b11943c3c48d1e0915d678885a91d5a16042bf85990aa254ec02985751d2a00f406a803100de02dc4358e7d049a00dc5cd941d0f761edc77c8787111a021c04c8ec7087a515a5cdd239058a2e4608f8ee290d701e490d45758b523ab47888575048621c22bacf111e0a126c2a987bb0aea21ac2958f088c4f01ec01845758b523ab416783b71e223c1424d8579282e54ec2be857b0b321ecc3dc8807112a0f5c77c841924c639f42ba87171dd21de40648ed315821fd22bac6990aea189a295c7150a552e3e2aa848f09c22d645c3c83f10a52dee273885910190f5e2ab85530c060f5a5bcc5570aaa50625b0c1ef29bd2d7e03983d896b3154c2aa80cb08cd2d4640388649697194c21f4b4981aa00c25a0c6c125650a663368298967f13f424284810d8a4da259ac7170b421882587d241161b15e45ab4acf832a3d0a566c03f00a24a42460d4251b7522c634e86a3152922763618756864b021ca41405d80ba0c92106c01904191e4e00d802901491cde8df81dc885710ac16782b91f8902b63b780ad26310c962e483b084130c6495c41718d92134a056c63b2572156494c82090ad254f46cb9549015a3cdc192831f0dce1dbc6bf8170863f0cbc66741718ab24ae431d92990ad254f46cb82092a9202b479b83250ede0c7c2e588c11b124fb416a822706360d5c196832f251a543c05c85fd0afe05c424492610e6e00cc41347378e6e200c94482411eb51cde7d19289203910ae7d182bb203905c67a28d4302e210ac0d191dd0492414a215c78d09ba0a1c5544171a7660f0c26e8be8815b1dbc2ac863b25724a641048d970ad202b40b887270eae1b9c21585e903f60ba446945e98c7648247de827288571dbc6bf82d4864b02d4041928c85ab160c2bd85fc82e302b46cb9299041218ec95c85690ab21dbc1b2815d0a6a4a3405a82d504e605c411342d583f609a416a41718ede160c2bd860f0dce35fc2fe40ad8ab218ec95c92990412365c94195490ad254f49f88515085223046c4834106aa0d5c0b8920904e602b4332832f0dce0c942158c5b18d229b459a8c6b2b6e14c463786fd079e049c458889c885714543458cab168210ac54243258a2a10a43c68ca9150610ac59f4171a532156495c862902e20cb4134818c82e316fc0fd863b02e209d218fc31f064e0cac13982752a1e07ec05c9478863f4d7ca7b8e870542009c13982e5044e183c3ab42098ede35fc104430fa6be0a82104c63b257215a4104857b04320c3a104c76f279e4a641af863b257215a49f895371b2e23042ac82090c5216fc18f854d064a05c40c643258b7e18a427e8503099e1d5c37382e925f215f4367431fa57218a49e792dd25320d7c6cb85590a620b5410b8269031a050406893b5095d0b562df8275061e02e495081db05d21d5a104c63b25064fc46fb876f279e4a6496e835f257215a4a9e8d970a2a10a44608d890682482413980ad04122de439b857d0bd20b5429883250f260c7c6b98d37156a357c5ac8127267622c66ae93e48f272b344588793155a2a9c550933b26fe4d4a458cb5116922d3437e8b7a8f27063c04988b11a5e34a437e8792959b2d2c5528d491a4e4d4c9bd86fd024e2b3a192c3250d164e2c5668b4b15ce368c7039353189e4dec567c7fd01c62054257845909e52b36566842b170e2e6c5bd8b5e959b2c345798acd149e4cec9bf8e64864b0c7c5b0842b161e2b3c57a8701024e0c925b0cb61173a2e243808b7b825a0c9699d937f064910ae0c7809308560b3c3c7814e885754cc7a4431f96f638245748da5031e049438083250ffa1e9c40a814b085613ca16acd970a2a0c7ca858d512a162e3c6a18b910f1a2d6426e82d49723542c5c7868f175203ac049811f1e5d2e3e55a8fcf16350c7e6a3831f15523f3c57e431f863e359c6958b4f116304949a9938527c90c7e18682a1063e1a2c6c68da9171e0a54049947726f50c7e5c88dab1b1e049414a831f27c91cde95c941f0632365c94c835f0ede4f3c2a6863b04e62de41049209030e4b7495c85692a7a4fc4a9b8515118236241a085590bfa543c2dd84fb09a6350c4588737023e4c1a39bcb911bf238ec57f8e4d0e6e387a458d50b1a8e22c43c68afd1b52387471c8b8f26f60e24167904691631a2c4588d6115521cdc6a94d439a86542c69d868b1b91507e94c876f25ba0d7c95c85691b2e15642988319283e17f29fcc5a527f14dee0c7812526f64d4aa9ed53d2405550eaa18a1314821a3c4d45543aa1628443458998a51b4a34904553f84ea02e40ed550b8d12570a6fbc66528260faa5bcc255014d2d2e5a5868b16f119f633e86790ead351e6fc8d470d1637da460d2b90c7615643b7951f2a161bac2d3940511821ab2a85c76f2631) (ReplayFast.packedGroup 6 0x134420b8c6e835710a48ff86390ea24e0441c40d1835610a48ff8429088206ac23a80d10eda155c21f8e1b1bc610ec575443f8aae3c540d587690ec6034421f876d113610ec2f8489b9c621a2471746c587e23be22f8caf50d122bca1d1d53b0ae9034621483a301a211ee3a3874520b5034621480d108820e8c3a28969074a06ac3b687690bee35ba1d2c5850b120ea40b843a3835615541d183a50ed21db472d8dff08762c121d2c42923fe06aa1d1c1ab085247fc78a83a50d1206ac2aa876d0ec60e8c70043a58356110421483a508eb14c42b143a5835610a42aa8def23fe1db45ce43a38da21a24583843b1cb906ae2f881ab08521b1478a84410746276c2f8841f08421d4431c818724d235421d1c6c50be211040688555085211d423d838107420e941d18a171c6a1c2c25584af0be6145429b853901c639645ca889b07c6155450b92609137155450b81751a5e108c6d68751152a226c59e447b88ea1b1422085550852369471a847b07c6544223dc4290be21b142aa8da5095e37f423d949b170d209621d8b0288f7155450b8a190176498223ac6c5088203442a8855508520e14412847b142e38d423b8475152a107c1f1850709f24dd425948258be206ae0d5882488f711ec2378a0b02e12d463a3841e827304e40184b398aaa155c9738e2293b73c1424b848d1e1213e47804705887638aa362c55713fa27ec2aa8e230be211040d580d10e0a11bc257803d0d8a20961e38f0c8e0b06ac786953b0aae38642aa8e23021a3c542aa85571c4630b4716868f1ab11b1623788252762133c3a586c90302044c2cb83e50a2517c62ab85f11b8615d46c995290be311040688f150aa210a4362838516a211bc23d85f113b6371454a8171098a0ea438585970eae2b5c3828dd7087636ea382c5510e0a1d9c6ed86891bb105c654a841f084a0f840c381710b2d17c62f8857490a7214c78245f19ade2d441d486c5098a11041c280d10aa22ce46d585f10bfa0814a9045f18ece17c43ab920f0e1536ae2fb93c90bf52ce63a38639036e2ce410286f09b5316f4a0b46c58d8a2d426c9c5bd1add31be0c0818729de144a362c4410852369436287510e9a105c9f084d08d8b04342148da507520e0422080d109a21d2c36285f308460f842cb89db1ade10a46d280d109a211041f0838118de137a2f9c1830832144a220c5570aa6155421485f31b26393c7128da5088236366c68dd29b4b133c26681870ea210926d1c5530aaa393c3a892b29b27369421ccda30aa615546c98b011b9a10e46fd4da58be64acc214874523fd368e2aa85530eda39446fd843b1601364e2aa85530aae3d4c7104d8f8ec647fa6b7c1ab1e1917ce9a185f29a274d343ab4ae195c235bc6ea4ae19a262c2c21b8ae09a2710e421e8e0498771db42a98c3b1a2635be6dc843b15a9344e2a98437087a2b8261dc5531baa381421c8b0a8be7154c2f98dd3163b154c6c645f38aa6288c2ab8e250aaa393c1c280d1085211049d293971b26344c6b78e3d163a10940c380bb02e249a458481dd0e8a380c21d8e5f0cb617cc61d81c11d7d35be2a984291e2a380c6b78e5f08762c226b7c5570aa638942aa8e4f0c7251ac730868f1add36365848d898872380a6b9c18709a935760c185129aa315546a4ce551a8f1554581843b1bf9350e20f84210e9a4df269bc50b0a1a1d349c64d2f827e4b92663c9db18df23fc21c89ea973b2bdc21d8e369737331c20f470b8e161c342cb4b87960610ec72a4b518aaa37f46e7843916052c1e583868916092d2e70184371cbd21ae04283ec907b1d4420b84d4907345744ed44e78c323c4226fc5bb0d8a165a21fcded0d1237aa0d5cf15035615547828f01077e1b4c246883d09bd06ae78a8f110c9a3c141df8557035610fc41c885909cd06ae788864d1e0a0efc3ce8f150da6167406883fb07fe3be47848e7d09f2498c2c58b4b1a4e216474a88830356177c75681df10b7010c8f94853892e3c2241ecb8718d520d642a88a48c0f155c2a980750c0e0f7a220c5570aa6155472783a11c4906ae2ce849b00720b3c220885310b621543ba87bd114a2de45b081ab284e3bd477181df03ca21aa419c2c728a120be1eb8b510a551e762ab83f107ae10fc41a88188def155c2aa8e2329ea18e441746258ed251c2273c6d30aaa139a220c555291903462bd8f150c4a034478883ff07e239f477c92631e022e6c424883f0f3a228c2208f0d0b521bdc75644419e2a18940688f1107fe39f42bd83f11df2498c780807d173620fc4518b9d0b9616b402180a281a3189478a80d10aae3c44220883d106631ba37bc57b00fa498c7808b9d0dee028a41ec57b100e20fc1eb8ef924c62e6c78044419cfa3c4478a80d10afa155c0618441107a1e243de8d2f0b523ab412680372472524ca1c924705723a547638ee91da6034ca3d4d2f9e223c54068855701861104419880707ae3be441c88590c4a15f47868f051697155436984df0912126c2468e9528ce3c0241bd1e70d2248e2312cf1501a220dc7868f110b523ab478483fb0e2a155c32882430c4a10fa41bcf091e2a20dc42bc3fb1e2120de78480d10aae155478286d3092e137c42b8837169534a60b08c4e96bf155c2a98b5e9a4f129496d4ccf894a519a637c651087d14ae2a9852a98d7154c2aa866908c9)) (q (ReplayFast.packedGroup 6 0xe942ab817105be27f44fd85551c4603442cb86750ce24aca220c35d26a90e960b885570aa638941d2853b0a720b7c068858b0d6510fe2ab817101a2154c71283a50a760b7c29c86b2874705c41d18c5a88470ffc73e441d826a05a21d2c55702e2226c6f442df85be15ec0b8855724da39f420e8de885bf05c42ab84411bd106ae9c4871c82e306ac2f881710e8a108c214847b074a0b7c21f8dbb113613e4959443f835617c41d2842902e2108c23d84411b7506ae0b88423085211ec1d281ab087353f42f941ab82e21d1421182df035603449a387670ec21aaa211c555074a05c46a38e550ec205c41d28555084606ac6a38e550ece1ab40684423874a0b7c0b880d10e7a05ec2aa8dfd1136215c3948e5908461a9c29c8e571ad22e541a684f52585108e1d2855502e2034421482df0be2373c2d38dfd11361ca472c83cb088210641f18a1714321d1c2a78f110c3e0ffc6618e7d013e042497943a58ee205c216fc1710aa6155421482df1c9e0e9423d8dd2874b0b7c0b885530ede2d2a16fc439085205c423d8c3a835705c43b882df0aa610a40b887450e8e034433a85551c9e134c0d542df81a219d40b887430e8a155416f93dd0a1e54240c083a5084610fc2688e35172a1494784443f884605c43a180d10cea0b7c28781810e8a15542688dfc884710a416f8562874b10a42b180d10d4219dc3a2855508e239646fe8b951ad236b4294834d1db63bc414a8d9106da0bda16fc17101a2145439482df0a6214e434f8a930e7a05ec0ba85551cb237f45ca8d691cae0d3496188c70f4e10740a642df82e2034439482df074a108c3b386ae8847155420dce551cb2139c6fe43a582e2034439487690d5d0b7e0b880d10cea1d1495941ab9ae610920b8c0d108520b7c21f81710cea19c40d583a518de13421d2c0d10cea15446d1951e835703440b88675087e1544214951f082e36920b8c43f05be034421481710b4e17c40d584411af636ea0d5c42901a205c42d3925f0be219cc20d843f05be13e46d283a10be505c6214843f0ce60e9416f81ab0aa205c4505846f1b4a0e8466343a5870a0e0c1c08b9a82e32a541d281710e16165c1f0842309aa1d5a339c41b087e0b7c0d580d10aa610a471e84a309a636922f8c5f101a1106e2a982df0836226c70144d38742363220dc43f05be06ac0688429083634dc6a1867508de13141d08a0b1b8a19cc26984228ce7034431e91910be3169c62d441b887e0b7c0d585f10306106c269874b104a143a2f8c3e1087e0b7c06884290be21bdc3a5874d0ce610941d08cc7070603442cb85a70f3a1c3a412c46f10491bde16f81ab0dee209644d8df28def10fc16f80d10aa210a4237850f030220f4a8f842507421bdc2d3889b0e1f316c6dd46f7887e10a421283a10be20f841c182df198e165a21fc2df0aaa10fc2148639115913d646387a727ca2c0a21fcb871bf906ae21491ff035510761ff8f10835706ac20e86d109121abc06841ab835610fc2aa84411bf910fe2aa81ab085203446fe843f0b4e497c5c3443f8aa615540d58e4f01a210743688489087e13d4280853b172a1c1c300833b1b5a35a41a18ee889eb154c2aa8e4f0e0e1cd221fc55501a21cbc44d8dfc883b06ac24480d10d0a1cf42a9855102f605d439c855505be393c50c8a1729ea10745ca8d6901d613d41a08c4b1cb21c1c458869d0d461cbc21f952489eb0b7c2aa81ab083a2e546b480eb29ea154c727848901a2154427a8e91287e1bdc2a985551c9e36448e58ed1052a36b409fc13f0e1e0cea37bc6c325c2042c33b94c9027e34bc92a841b031913d61a68e590d3a1a8c27a83708d8b0c641b9441d8aaa0b7c0d594f501a212242a885531c9e286450b86c5083a1acc6fe86f71caa18e4a8f46f78aaa2092362c70711621a8c95b843f87c249443ab441d81a2155421485a70dee35220d5c4290356061c20e843f23fe154c5848e610d8a36246e946c58d8249a221fc41d0356061c24480d10aa610a436882df087e374c1d08ae126ae49a221fc41d05be2c7220ec42923fe06ac2a880d1083a547c21484d309aa107c1c186c5198e10fc0b846c5835610742698a230852135420f84f907c21b24068889b0d8a2b862d383ca9447107421481ab09a613546d245f39b762b5c21d8dd689ab1d2c26285f289a7061c2a884290eae134c1c083a908320e840688429198e1c2c2d384410cb653f46dd44d389aa141420f441d8356061c3a8841d09a527ae2c085930d55226e42b8f089073298c21d8c3e8f3b154442b875709fe3c22320c5a70d5517c632083a9084911d62a985551df23c0473e80cd08da47a45af41ab81a206ac3ce875108ea19d495944758ea225a42448de1074218e4068855308ea2a542d38f1118b617c46ea479d835610a421283a10aa610a49058ae088eb154c21491ff144506ae0d58429084a0e8421f847501a11b161c1867509f2165c2b389ea88eb108c21285511e0a11d478084c50a0a1d5a23ac5512a3e12242458f0909fe1d5c36086b0887f034421485a70cb63c447828f0d077e19348ff8dd6835703442148639087e06ac2d3847509f2105c2b385750796375c78885f18c9a3c320d5c0d1085210fc33a875112d218f432081ab0b2d11d606885a71e223be47828f0d077e19343ce44418d8a3c4221fc7511b4a) (ReplayFast.packedGroup 6 0x435a226c3f921de1994856807100920dec0c981151f8a00d487c83ff21e23b5420090f70cae1d8413287cd0f8e1dec3e093451ec213e40ef81e707ce4dbc86b86e705a90eb687c83ff21e23b5420090f707f243bc2069491003e016c1f485010319045687c83ff21e20fe48778825089a04541d690ed081a524400f83e888cb020420883e8875b113483c840121ee0ffc8788ed521ea0fe487784650ac2045489188c721e612dc19290ad075a0f9c2c186e4875b01242db8405073e1854408411587fe43c420090f70ac20fe487784f909fe140408a84110759045676a950f21e643d41fc90ef022a43b425b83ad01020fac372c57b0ff50eb676a921a822b543c1d6949100ae04540c6444da0f20ffc8788ed5080243dc1fc90ef0dca13ac27c84ff21e6113439986e921fa19a487a848d089e101420690ed0b6e012425b948f073d1cce20090f707f243bc83c86e509f243cc27f846510c20ffc8788ed50e661eac202840d08220f841f190ed0b6e0124458839f10221f3c3de89290bfe512c0ef85a9257a4072494d079080243dc1fc90ef24121d848569437044a0cec1ac835b0a9d1eae1ff844f21e1113632b840f08991cce76a8659089a104490d46e5832611941ff90f1080243dc1fc90ef064a151485686050dca1ccc32c8729089a43f4202840d0b4243b42db80490f5643cca3388738b0a15f42fb47aba1da0dec33487aa8e671b941fc90ef064a42b4302840121ee11942a381630a8a0ffc878912303263b5446390f306fe1ccc3ab872326de43f4202840d0b4219a487685b700921eae87a8873096e20241cf473388ca1d2c39985a726ad1b9620090f708ca151c0b185450ebe1eac3a586e50e651eae1fc90ef080243dc76a846507fe43c489185450ebe0e0c3ab860d07da00a43d58456918f19f4a334825904a43e2458c4b721e9226e27f936e90c314040ab854690af05ccaa0825c907b076c964805504e911961ff90f1080243dc1fc90ef091212a425290fd21e643d42d086690fee43b425b846520f220960fe8051007a01b2232c5b706fe0fe48778465080a199483890ac8fff047c0fe9309261a17f2232c3f921de16dc024839f102220343e788450ec2119485684eb06491fee1fc90ef07fe43c43fb90ed1daa199443090ad047a04a42fe85fb0cb2195c3ab889d0dce1b0498490d720f209cc0f3826517a904a603881df03fa080c83c901d0092099401b81288fef1034a9c46158f9e1d82008c4b70b660dec369848d0cd21fdc008800d073a20343ba8809112a21f443986150d251fde33485b30b4212dc3698469108220fc3bb88a3290d026e04d88868fe30b3c3bc47ed8cea13e424247eb8b4e43f23f3c2b905960b3c7e147e38fc60adc16490ea8fc73f6c1588fd08fbf1b0ca4b414d824a0d1c0a647a38a421e8a362c76b0d891eae3af86571a251e9e00b803b007e31d23cec3f522fd1e5e95586ac8c4708e42d181e104ca1944311476184ca546a38dc26504211c3e2c584848e0b16142be85fc8def15749b246a786be4d52350c4b32a3212ba34fc03d169119ce1a992988ce31dbc1b8466f86be4b3a32dc5790b0a1aca325c3450095190eadf8bf48be317c47c043fd87fa0fec7bf4299819a0a622f9c59f034d17c68c683ff22dd16c68c483ff22d516262bf8591128227c44f289ef13e627a42e786890d56466a2bac187024115b60d0842b0ac743f415b8fec89eb167c88e44d5a2ce0ffc7bc44d38b0615ec2fc443f8b0e15fc2fc44238b1216042fc43e58b0615ec2fb43a7849a0b6a1d1d36b02cd0c8e2d1924325790c862da85d885bb00f4a89815724350b6e8bf8feb091e45da168c6332b8d07269fd83770ede17fa0bec1930f5505e606584950cd211aa0bbc44f015a1142094c1290ada15ac095c1c9042104a60d480ef0f6615c43e2821081df3edc0d4404b86020a5435c86ff0eb21a2c1d187df115e22fca7982d11e821b6c38e871b01c600e40c884990b3614540be87fb27a60c8c190817902ee05ec09181290256181411c82dd0ffe1fb43f885b105b6174c0f280ef0f2a1e5c42a84e1074e1ec43b9866f096e012a1d3cd971252259c1ae816a85b700e40d487bb0f3603ba0bec68b0dfe1d6414a8301074622fc38d871d0a2a1ae445786db0b961f7ca7982d101c61fac16d82dd03ca04040be87ff0c56192c1d383cd862a04821d3cd97187e0e963b7865c87471f9c3fb910a82e30a549e980eb0fc61fea09ec6430ead0346214928302e210fca9d81710aae154c71285551c46034436093470aae05c42aa8e2301a21b042a98e25074a4acc23e813d05bf00f407f413d8aae05c470c83a5170635640758e9481a315542ab81711c460b7c068813d0746060435886750ce213421d1c2df02e2155c2a98e2513fa27ec2aa8e23087e0e8c1d3870b079a144c1f28017027a03449b683ea879b034409e82df07990f9609e82df01a20f341d1843f0aaa155c0b88e2305be154c71289fd13f60e9c38583a501a2144c95986710b2e0f947888de90146108a09ec1710aae154c71285551c4610a423792b30e8a1d445778de90cb61c1209cc13d027111c601d8ba88747155c0b883a31b8510fe2ab8171087e15d46e1443f82e2155c16f85551c4610a41e58b39021a4da40358c2d0e8a1d4433085f8874b0e942c2843e874b))) (q (q (ReplayFast.packedGroup 6 0x194408f8fe909ee009c380913f059a35946a686a10f0b0fc48af4701a31245ac11587a504a23df486185b1018600d43c2876089ef077c1e283c7025a07a40f3911d231245ac328811f24821fc42be859924b208ac01f819900a60e04018806f09ee0a9418d821b2186181410987c51112515c59a83ff227e1e947be44f79fd246248b5865124b2197c87c82bb09ee3df412995612186099467644f78cbe16c46a6412d83be49043f885ab0afa166492c822b078e1fec01f8199078a197c1db8053070242348489095212e19443699341023e3ec409680310e020a9483c9427114a229c3bb888d0baa50d42b884f68e0301bc115831b043641dc30282130f8a2224a1a84f7a77a422c03e8f4e825b3ec40f890910ca208ac0ef812d095e359416690830f4a3d3c1ff8df4825b031c22c80df20f2509c8f7866b0576228c4538d650fb222342398477053650d46b58d71279604b438084f710be1fa23fdc1df24821fc43fd9095260a047c9a047fb83ce07a488e917d0936047c7f447f18b5647d40f490988fdb3fa424d918a8fd71b4c84c47d38a9e152c27c84ae8f8f327c2a5409980e602623e0c7c1200207a482847c183da078484a47ab885e309a3bdd0370da640ea399c26100f6096a2b6c31d28c6084a204d2b123b64cb49109312873707c40f59066872f10b420442fb8216213216ec6cd05f507ce2b6905483b313e4340411586820d4c1af8b2500962cc2006c00d03be04541db83ff21e20f141e490ed21f216cc0ec88870f7a4af480e81f50e6507662cd81df2451003608a83b707fe43c476a840121ee0fe4877839b21f20f1487a90ed0b661dec87984b70f561f0404081d9073a0e5c006840507ce13ac0f9884908ce122424782dd1f8907ce08a83b707fe43c41e290ed073643e487a877b21e607cc83c859b002243f43de800929a640720ecc1f303b241e23e0c7c1022a0edc1ff90f1078a43b41cd90f90b6643d43bd90f3096e0fe487787ab07d610141cb81d98eea21f440887bd022a0edc1ff90f121ea0e6c87c859b078a43b43bd90f3002243f43278009288e40740f8803f03b11eae08a83b707fe43c487a839b21f2166c1e290ed0ef643cc00890fd096e16cc1fc90ef0b06184485687ab09d607cc83c8b5704c6546c3e687c5101e211c3d9839d001a119c2478fc52656002480e47ab87f243bc30886090b060ffc87884650f561f060f990788f5709d45ab41f3873607cc87c477b873643e408a83ff21e20f1487685b321ea0edc76a840121ee0fe487784f908ca4ed409490fd0da61dec04294eb07d2162c2028485090e122425a839709cb203442c84e48ef70fe4877840121ee3b541ff90f109f211949da812921fa0c94856839b21f204541e290ed0b660dec0c6810d2436047424384811f8a435c33384891ce6228c419473383e641e21cdc11507fe0f2487841f3a1ea193c2cd8115076e0ffc878840121ee0fe487781e90b6a176443e87c50eea1d848568087283643b4926839b096e1014a2f90f283b307cc86b412989461fb208ac3f921de04a404280811daa063487a8087003e04542cd83ff21e2042c399907903b2235a399c11507f243bc09480870b7242b20ecc1df03b218540fc81f521da435c80e83bd0db20eb69ad800883b316d42d990790c2a43b2094c1d920f20fe4877840121ee1b9408a83ff21e204a4004901d0b7242b4308866529d610441d645b983d2193c12487610f8e1f4ca294129822a07a432785b50b360ffc87883f921de1ecc3da87c50eee1d842ec90ad283604a487643ada3f250dc112825106750bc61328bd883b304542cd83f921de0ffc878864f03b22b3480e41d9801207b430a90ed0b661ed43bb85d902530ef487a411587f243bc1ff90f1025241e420090f721f204541d685bf011609240fe82f1003e021c0ec82750cae16e442b42f1825241e402882f08dcb183427f83ec85e343e4094907907f243bc0fe85bf03b2076c178844c8c2b103402e444d864a4cb41f442f187f243bc20090f707fe43c487c8115025241e41d685bf1f8a3b5427c84ff0a024d14879844d081e0bc422b8659113a17f42d487eb203a12543f842f18b7e3b542b08757031a0bc40fe884c889b140427f85bf0cca2c7c22882750cb21cdc3ab82f103190eb67e2818700aa1044232949109f243b4879844f0a6214d487a84cf096e123c5c5809315ed04a608a8fc5006a0ffc878840121ee0fe4877819302520204208846507d6199427c8583215a4d14879805700e20dfc876839f80921dec3e68760825306fc1d690ed009204a422690ad07f243bc20090f70c22021ca8c90f3064a13fca7584050b6e47e4a1b82250676094480e81e1257a1ecc3ba88b1073d11361ff90f107f243bc094840f080a0eb487680490b6e0dec0c981151f8a00d487c8ed5080243dc03886150cb21d843e6880f0ef60e7c0639345096a13e4226461580e20ffc87883f921de04a42078405075a43b402485b706f6064c08a8fc5006a43e476a840121ee1d8413287cd0f8e203c3bd87c1073e031c9a28f61096a13e40ef81e7090e17fc86b86ed0cf9113633e848682530ffc87883ad21da11341fc90ef0cca42b4038823d00920dec0c981151f8a00d487c8ed5080243dc3b0826502521f343e385ff0ef61f049a28f6109f2079c891936f0dce) (ReplayFast.packedGroup 6 0x4a0c61f46b583f24ac2351c66504e500260cd802d00111a8637a875f0d651a7691890530b364142329c69d0d46165a17dc06b05f5191e1ae836e8c4f1fec32995728b63419c36a906a888746d48d84417aa1a43a217dc3c525060f1c32f838105f604b40048019004e00b41b793fb02120ddc09087450eca03dc96586af08860d4c61f84172746299a221c65f0bb2105c62042fb85f610263a2837685f70ddc02985c9250a4ac41c087470eca102400b8027016a1ad41b782fb186a0632204c06700a6172494291db2562066c1c08031021e4c7c09040c380d6030c01f83c5078e197c029924124b215e42d586f306de19bc128835306ee1d143a38409025a09cc221841708f910261c092b105f6102435a80d30241110e09692cb0bb1105e64491290db23e3c36b865123490a469f58120818707fc92c81ff01860c348ed40c38186095c12982910463549c13940c38462030a178cdb10cc908c60ff830d23b608c2061c05303fe047408f8291078a4cb492085790af615f41da9283061a4b748ed82a1025a002413880270306030c070429183fe49040ff92b1001204b42c783c5078e197c02985790afa317c08f93fb061a08c420b85b106ea1e941a9835f0522176417884c5095e233c22145b18cbe1d0c3b2836d067216c42eccbf1188e301c622864b17f916c6941847d180a2fbc621864b17f511f65ed828514cd110e5e9828514c1105e06d82a106a60dd43a1833c85e34fec18686ce852315e4942802d004e006432f83810212110c178939125421d5c20b8290888715e4942857d0af60ed432384d10eae11f4388423183fe49042bd857924b2094c12883c52506014c9428009005a009c00c83c70cbe04b41c0810906ea1d143a38231045204dc0c680bf05e31064148d0610fd108c6013827724ea02f426880c388fa0fbc8308c1e81371cbc35f403384a25532005c2330015002617883c5078e197c1db80530702002484b916d0b6a194c01990c5033a0a447bf80c30136414c01f8031010e4184572409b813639ea019c2f10012425c2da83c522da04b41e383b704ca00cc82992311cf608b443e888723c61ef48f881a88067002484b826505e20f148b68653078e197c09680530702066401f803100663dfc06182310b622a62019c38100a6066401f8031078a0f1c32f956100d62f62004c2f1078a0f1c32f80530702193c00480330456092411982470886404c7aa90b9033200fca5e954d00621bcc86395612b2d110e1e283c700a60e040ce82911e7e3de401f954d00623d8c04386d920c238440de86f28523067402983810076189a019c00905e2193c2cd83c5025a0edc35085b50bb22214440883b111a110c0ce803320960a44a1a9048888704b4178864f00121a842cd83b70b6a176443e87c523c6002c019900e8017099430294fb00160842148c3c520960edc029838108e254c479f94570186403c22184050cc900ce178812d0c9e166c1db80090d4216d42ec8881111a21f43e283c5078e197c0298381033200fc018806f052211c403d887f0f0a50d438d80328f0b455c9c190be8523193c2cd83b70b6a1764440888d10fa1f141488f750ec242fc0439061246e455a148c06f0c9e166c1db85b50bb2220444694350522021c83094311ee50a46327859b0b6a1764440888d110e1f5c43e87c505224ef438d8f54852318147aa80c305211a862cd83c5076e014c1c0908d212240040cc803f00621a842ef8881111a50d48458471010e3d3c83b860527791a8636c86d3210242642c7c1ff27e90026178864f0b3604b41e283b700a60e0412180090d4206a43d987b70f6a20fc44687770bbe176436885710b6a5034310908d21220fc41fd87130da6422c849909908e201f4094858f033e27ac1f6908f20f2122427594648d430e0402983b7078a04b417880090076193c2cd83c70cbe1e1484685b50d421764018887d00f61f1485f826523f51e1601c838100a60edc1e2812d05e2002401d864f078e197c3c28ec11f621a8490e80308f0b090c32783c5078e197c1db85b51cf621f444091e3111a47c4a1a826500661a860358948806700ec029838108e200c403d90bc8013090c2cd8785001206a47a78f75006616d473d887d1102478c44691f1286a09947b986a11ea91e16327859b0f6e1ed444687770bb215c42da940d211a188e1ff8f4e85e304b41e283c705e206843118f4722d646247be80c30ca24af43db87d50521188e1e382f1078a014c1c0803b0c4600c40ce865f0f0a09cc3a391ff22d646243288a2c8f0b067432f916b212a4624861865104ca260a311c07b00fa45ac84a918921861e1431147fba2d619448c447e98ff63082380c11b23c10bc602983810e02066401f803105e24c4413b8271042e20aa178c3c505e20e040298199007e00c409687e9010e01ec830806b0ff72f3c1428a5c8fd30f1c1e282f1025a4ea43f447f180d6317a3f4c06b25062f5a2d8d31104ee09c410b817285e30e040298199007e00c41e283c70cbe04b4178806b0fd216c461047e980f6558403e8c2117b21e1484e42f18cbe468c03590a514ca030c7c9807b2ac20bc486845b18b623df2380c3c720a104b61e3812d0f811a860ce8087006113de0b29200825b077c92085ab0af649641e387fb078a197c3f8812d03ce07a488e916b2312)) (q (ReplayFast.packedGroup 6 0x5c436f828b269228ba36fcaf302e102860a182e7005600749b380a10dbe15fc015858d003a478451182271e6d1b7e0b881430dbe1d946bf896d051a24d236fd5210eca163436f8a230d111b7e3b2802b0b1a0e0c1c2837506ae1c9c1138ae11aba4cba2c4c35f253105c64808771015a25f447b857f0056163400e929902e2238c2c488db23b2059436f458991c64a642bf802b0b1a00740a180a10b1224341ab86df844e478479b4589803a050c4719299068224142c8802f0afe1c4c30d858911f223a407f86b301d63fea0b8c90125320d0495c82fd015a24143b8897d11ee4f3c96e835f11b623c4474890d0b1223e43488171061a23b22c4c53111ea3d5c47e442f888247642f442e785ce365c48042e7951a4a5c17393c911be10ba173c58912521644012802b0b1a161c36f863b0ede11048ec82e68dbf1b7c1ae9299128e0a34517461d8c3a27ca36fc6df160a0a1c4b64b05851a1b7a54cc6190c36257236fc6df1269237e2c8857f070a1ab42554589885e0dbc2c8857f0056163400e8383070a0d541ae822723c24f0435684b102be22ec79b895c885f237c21789290b220094015858d0b0e4a5c2c4863b0ede47641bb82e7844e1c442f482e704ea076c0c1818b1531162694b842f11be24a40128587160a076c9358588960b10bc01593c70b1a237c5838355044e2c141394b0780560074052902c960b2bcc0b948df885e24a494b93c90b111a2698c81fb0bd116262c8857f0d5600ac00e8383014a231c45d89e913e627c44ae85190d1246e41248f80885f0d7496c93cf0ed64a5c1ae885725321104494897d07060e1421f858908a610bc46f9168951b00ac00e80a315192bde8379025055e40d2579c2870dbd2b860178025005616342c385e9044e05040ed932f0316061c1bb8a9985d24c524fec383070a522a217c42f13f92a361c188bb1b2e27b2530c28712b9288e3b2835706e9285e49585271419282e049814c93f703ac3488c4a93d714d4494471f868e1c7a4bec64507020e0c05e842692d31b044b4496787020e14a39495584064caa4a0c639083d24a609a939a91bf148c28b8a2a918f0e0c45d89e4916325f41428a0e90af4a645064847817a47da3fbd1c906e91e861899334822f54cc8294009822e00248ed85d98ede045618683768013045c00481151b6254ec98c876d2421141699e8db1293d045e004811705bb4fec2ff41178012045443087f71d3e014c08b8db110ae527c1d895030306061c2c285c504e6209c00c803b007a211c10a82a505ba08542c2857927f64d9c2ec86ad0a0a1dc422a8fcd17dd14162c2857927f64d9c35682150b0604f49e7871109a2323427d850511761e82423c0091d3e014c08a88570306209c01e803b003236c4a818273076217142c280b510c24fec42382a3116204f418f8374916316142bc87710eca11548e186ad225e44245d6411780a60024036803d267a476c08b8dd0914f227416587e2913b22747d682b51f39227615982cd2055218601f932490af36c4a8182768ff71d5c28288848fef00243e0933d23b6045c029806d007a37420e4d04103d23ffa08ac00900a64ac403681150392317c9fd88570df510ae1418a8c8393002421581c907491bee01f87c0839300240e480092a764fc4215811500a601b401f803b002e1bec9fd82d5044a3cdcad346fb807e00ec00b8e9f04c209743fd86e710ad04569fd8053001201b408a847d0df631145e1842b10ae0e9208ac009022a317c3b78375113a0d5c1aa805300da20ac330803f0076005c1d285bd2a760b543fb941710c2105411287f51e6e56045da854b11752276004811518be20ac029806d007e00ec00b8221074a3cdc2de8861177d221633e84848663560419892a290c34fc4a94478586b24c5a08ac053001201b401f803b022a140e1ae8260822b0024958884726ce014c0368019002e3a7c442886106a604543c2818f18862f746058bff17ea1dc41b58285015e049414a8301188e4e1c6cb842b27e2140c61c4861a6aa4a6435ac6b5187d1e16004888500a601b400c80171d3e21846028bcb0ee24ae414287851b2e10ac9f8949f0a070ec44aa87f50b8a0504281875690c3002444292b1108e014c036803b007e09841a08857113a012c5e3828510c22fc2423c10b061a0be642382f8913b014c004806d110a215c5fd8bc925720a144308784910b4d9c5348a6314aa4a6495c8353061a29643258a5690c310ac1d2485780760b5442b4115964204545914857807e09841a987a6908f1714366941690770c3497a483382763302412cc010c96305a3fdc60f065e08a23d0cc1b184a2f947fb8b288e371414258442b8c72237a0f9c42b03e51ad6531828517ad05465d581508d4719d435945c997d20a3455444a189421e8217dc6c327b504b63af86f4818736c458f86a2801301ac1e283c70b92189c9fd80090e361ad417d80c3078a0f1c32f812d1782097410a8785861a1e123f4c57b288117262e487fb05f5002635a82fb0012014c1c0803b023a1fa40188bbb2a191fa617d820d0fd217243fdc30d285d1fa617d86b5078a0f1c096862725ba0c341e283c70cbe4fec3c2d3670bb11c6e03582fb078a4a0c18691db025a1c6c1458a628e370f141e3865f025a30fa35ac3c5078e189c17d86b5025a0f1c1e2865f00d6) (ReplayFast.packedGroup 6 0x118c16183132231118e1c283831a5e45c48ad8381229e0de44ce899b08c60e3c8bf850b8322168c30193c303590f668278191070a45c41c1915b0702453c001836306f21cbc89e917f0592168c301899d133606b4231838f2785009601783830952500c3fb89e480070d8c2c8838107060e148bd914f22b645c482784ed00061fbc25584ad01f6046408f84cf2232009415e82ab227a43d456094cb27360c6c193892712c2285486092c707121df42948a2a804b0e041c18385133a266c9cd850b0712060c3a68427132d000e1c291710702453c00e83b7004a01b40ef84890922124c8c08fe5023e473c46490f50556000c2cf917d03fa42443fe82d90f861f7414c4003870a45c41db8025003a01b424484912302124c7f288c921ea033408f91cf03be2284001838522e20e0c8ad84ed0702453c155866d034e1ecc403883f08da0e243ce83d891430edc012801d09120e048a7806d03be06a43d991e30ffa42440fe917d0b66232445090f4919315fc9e48600914306441c291710706456c1bc866d10a31ec4301917e8ffb01242db81cb05ae0b648e590f48fdf0e0c1c28a0713fa24a42858a130e86159450b43638fde21443fe88a122f624a41b18d97146614745124363803a00ac0528929070a4cdc1b18a250a2e215c462c0fb095922863fe885102c222844cf93370a7e22744cc46f981621be44cb897d12e922863fe885102c2413c45082c91fc922863fe885102ca44f244ec5910afe122435982e68ffb1ff43f748518fde00ac00e80a30ffb0e0c3fbd17f22b60fe47bc47efa09e1fbc4f687f70ffa247c4ca8341005e007442889e501fe03ac7f248518d0a247c4e885910afe0e1444e84ad0a2a14f429889f30d5a27a42a986fd024e23d40c788f512d2279c3b485691ea61e844f789e3135a4ad40588369020a214244ec5910afe12a496f93d50d591fde3fe8995070a1fdc44e811f095d2276017801d13ca03fc173484f8b2215fc35693d70d651ff61ae895c8fef446416291808fdf44f48278995057a0b2436f46f9815e23a236fd119023e3f92344c313054519c608f836e8c6300bc00e95148c3b07f498745e985fa19c22cac34106e31dac1b8458da9c606a22a0c4af0e5e12b2281c57f003a47ca25fc04b12f512e6317862d085f25ec4be89e2883f0d74362434b8b6e42ba173c385260e46020e4c4b909e505c643c84b9097e4834279414d87020e0c31c8449083d04561868123064e0dba080c943141e173c50840a18a6627f2025c2e700960284080811502e205344d381c90516255a0e4d429133d05360a681c906964b741ae9297279e1dac21792d912a110be518864b25b224fa1a5c14d0b220b5c01782a3069624d494b93c912e225bc325895b08130d543fb434b839205c44be802b003a0e0c22980a520c20a2c4f741c982e216442bf802b003a14fc2a094290d6602940e4834b14262794507861b012a3dfa1a5c1c9069628f44f786910c3e46321a5c34b153218721a5c385204d07261c2897112da257c54c9026829b0b5c2bf8591005e0a8c0b8814d034607241ae8647279e1dac08f92970d5a0a1e3f387e283930a344b6414d804a0b5c2c381df03b6164401782a3029a05840b2857f003a077c8f98591005602949e792970ed610fc356889d039105360ef857f003a47cc0b883830a06045c530411582e204044968115051a244208ac315257224aa080c2d7020204549948910822b1dbc2c6844123b254842f486890b2904063b780250b1a161c0ef81db085e02b449540a180960b9c2bf802b0b1a00740508101022a0a1c0b2835506ba089c8f08f3702990a5e17481da850f15fc00e828723c2053418685910afe26e44c7834b0d8a0c5435689b712761a2c0d19044850f50a418689b0829b0c344ac41158c8e15fc00e91e10b2200bc015858d06de05941aa8227054a3cdc091895882031644017857f003a0e041c2891b12324eec9bc830d2a4224948f9891102024b741528122820324b44988381070a244c0d1861b20b2419425b906881431d9494b81151235012e17380a1050e4b740b8897d009602c450189bf27f604044cb864b1401012e14392dd02e214540258101831e14542c8802f27f60a940808123136e26e44c789ab0eb21a2c37f83470356024c4d64123861a042c20482f6820300bc1c183850246049c09289c51356144c186810b2431012e4be810125ba0e0c1c283690096048c0938125138a273c4df851327f61be43a18991139a0d343ac86b925860c0434588c5117e22cc43a86db0c5a172c98c89ca82030e041c285550aae51cc4fb404ba5ba063c36f93fb029a0404082829711c64fec42783471462012c4cf429787020e1426789c2829b16442bf86ad06d21dfc0bf879f0fde1ff40a689cf13220d3494f814b1382038c976414d829a26a452083012ac90536464836912fa098c1bc86ff068e05349a993d3052a0a5c4cb878d0eb21ae438f9235114218c491646df86d24b740c787830202041447193fb0dbe266c4e1864b1439238e4b38a1e909f4fec082810125320d0436f899b1386012c50e46df87020e1426742878b2215fc2c68587050e1b7c9a4884e8dbf05c414389350b2215fc2c68587051a25b4056884e850f05c436f80ad11c60a1c4a348e3a6521b7a46fc383070a26ec69789d88dbf))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24c47440b382860d34025929d250610a422284690a7a02cc4f944698b2200bc2bf801d01fe1ac418682a3114d02ce28a853d0a6226344868a031456063c09380b286f30f7c22f84d902860404506837909d64a542a544638d5a4bb222fc3df12ce040450c838308be287c3b180a10a7a279c50a919313ae3d4c47d89f701260f3c7b9445f88be23ea230c285009625fa22fc45f13ce024c7b6445f869a266a22ec38522f110fe1c0848d096e45521fbc3851eee12347c043df8202012c362898926aa28e4142890887b31b145084391870a0e4425b8f7687230e047b8438fa2b212dc8a4438d87020e0c1c29057096e41720e4c381070a07221bcc38107060e145128d2f0a6e271c5198347039344ec25b913682ff154c0bf87ad10f2217c0e442fb8d8a28c2059c3cf06d64d8c31980b31052390442f84bb09e1052e1e792668203259c0a5838d0b2200bc2bf82fb0c6228140808a1107b21acc1c88379071e0b3c22e43d98e5a1cbc1c682fb020228445028591005e0f6422e82a306261b0c37843d9871a0bec0808a11140a052c31889e50b2200bc1c18117059e0b141bc8689221d04061c682fb140a052c31883830da2464c4ea8a0d0202550c396933701423d4c4918a0713ca23e44fa811701260f3c1678f30820315a42bf85910d620e14035843f0202118425b91aa85f716442bf82fb0da20f64976872f0d590f6617d814b0952058c1ec892509b624ac48e853d0ad2247c498892d0d162cca1ecc14b09520bec1ec811f0b2200bc15183df0dae435a1efc591005e0a8c870845d060226ba1ecc02f01c60d042c88383070a0c3409182a52abe0f6450f8d2f142a212c0c788fa85f70bec08f82fb25da1cbc2c8857f07ab0c6435642fb829616440178383070a0f7c1ea82a3054a34bc1ec8a1d05f61b0c3d084a927b2152a1ecc3f705ea0f6422f838122220b0c7ee43d9870a12dc1ec904d070a0b0c7f143f7870a0fdc23084b722f111861c0915487ef0e041fb845f058a444222fc381208d0fde1c284b707b20b1482643d9870a445a1eac14b07020e141fb83d9071e12a422e82c507a911761c08385220612dc87f43f7a7f628721efc14b0b2215fc0b1853f0a864bb435683df07b228621efc591005e0e421ecc381070a0de41c782c307ab436425b90dc871f0e041c29023096e407a1bcc381070a3f2c25b8fc6829714541bc81630296259c4cd414b868216440178383070a0e3c48c82a51a5e26741ec81270aaa038c1c0838511d2063c37c814b0f3e0f543bf84bb22990f661b5804b12e90f5642e8555096e12f439f438f87020e1487984b721d90de61c7838d06f10e3e2c8802f0afe1cbc17a86ad071e0e463d082a2871f16442bf83850d5a25a44cd838f096e43ca1c7c38121d90e36244802f003a0e141c69515119d0e3624485910afe0fda1c5c1850ead0de6976899885eb12a431842e78d860bd2160c6f30f190096001822b0afe00748f0400380060094173820303fe07d48be911921220de48c086f30daa25bc3c682c1071644f21bcc00305ce07d4848820322fa00942bf801d06f247841c5d17f04a216e4860437980060b9c0ff859107b24b3c9544363819a0a6e18e829b0f924aba173c50300050b6e0998336804b000c2bf801d23e6000c015801d040607fc0fa8f7922fa446484880a504ae094c2f4917f2182193c132804b1309004e2aa855308d900160a7818f0f1d000e012838522e2001422f82db0006413c1ea81910706456c1b18379070245fc08c811f0b46180c2679119071e1ec43d98462800b0b6c001904f004a1224017838d06c6413c8bf82db000600941ea83790702453c1c1915b070a45c40028603091200bc009807305cd001630185a3001e001423081ad0a161ecc1c5880707bd0e3601b82e7a8063de2009c19105ce0e341c480130ee621243d9845c85cf06441ef82e7104220741c887bd108a1176a36846c85cf004c41083de85b70d8c0018381229e0e0c8ad838522e2413c01283d519620b6c17343d98b2a44f21c7c381229e0e2c1c785b70b6627dc848917d12fa187216dc4890b2215fc1bc83850d6225a416d899b071e117428543d589120f547f282e7113a0b24397913c87ab18c408f913d057a4462012d04f004a0f5415582b70dbd0f5682783d50b4645fa1eac38522e20094066866d209e06441c1915b0702453c1b1837907b232c40d687b3107e5194234838f07220f543d843d987b246041c29171004a19b4149904f03220e0c8ad8381229e0d8c1db857f06f2161c08f911908d61ffc8be85b303de069c42887b288d7413c848926523da1ff21ecc38522e20094149904f0706456c1c0914f06c60edc2bf83790b0e169415c83d91fca047c88c846b034e07bc93287ff22f911ae1c291710cda0a4c2bf85870f661ee43ec88950532514416c917d0ffe4242012d04f070a45c41c1915b0702453c1b1837921ea00948c083d908d60b1436f446b86f20d8c1c0914f0706456c1c29171209e43d4012918107b219a42d281910b2200bc15182a527760c6c4cd838f288643042c890f5005e0a9419386711fc9118e0f581a687b319a42d28191007221c406587b30f7a20fc234846b071e0e443d783d587aa1dca012c003004a3f948278cb106c61644017857f07020e0c1c282a3054a4eec69783d929d2) (ReplayFast.packedGroup 6 0x464c50c89d725be15a450f86ab07bd05362458fe2814305fc050896702e24fec51884d9141a00ac00e814d014505fe0bf80a100560074051816526a905fe01580a1003a028c0bf818112ce05c405085910afe0e140b0853f266e1aac0e288cf13a905fe0e4818102fe259c0b880a10b2215fc015801d07020e0c1c280a30286058429f93370d56233c5078a130c320e441e783d90b0d07260c0896702e20284015801d014614fc4f58a2909b2281a0e2c4db273d0606050802b003a028c0b286c482ff02842c8857f070a05fc0b0853f266e17a44f2417182e205fe7c380a082e328640508165253105362c8857f02c2150c23141058cda0d8a080c1810241028608080a10afe00749a491f2820304044b38a18820304144f640a18202041405040b3877e4542057c26104ba0d4c11440a193da040408284f1014204040a68569020a27cc059829311ea27bc25c875b02fe27a437e80af0aaa14540e289e50a7e247c0c78127251e05c20e2c0a1020205342b4810513e602cc14988f513de12e43ad817f13d21bf42aa851509b211a422e92e10d8a26b41a086bb25de4ad20bfc0af0aaa0e0c1c28d2f0a6227ac4de89e5123e0d9c09286ff09b2063c4f892e1272626b2057c0b1015e10ba082c381070a0dac1c783f90a063dda050c101029a02cc1498515266e1d8c050853d1ea604140bf81c511fa23dc1e7838e82ff04041c2817f13f212ec4fa41c58a7a4cdc25a838501260de4491872f08c105fe08080b3070611ac1e78a0707ee1cbc0e4811705622672082c55511ea27a448f89e513c6063c09384d9016227c497089ad06d204143c18863117a26f41ab86c4829b040405981c513a2135c0a6853d13c9053614989d109b6145417a853f0a62247c4f889e913e64b8444f89ad085223d408283690dfa049c0c782fb13c625f40a6897b13de18bc057875b02fd0bee0c7810506d2049c2aa80b107121e0c4189331097d0bd64e884d713c907160e2810105ea23e426b88f2838b040417a838d05f602cc28a83830a7a14c40e28116871f0e041c18385071d0dae1c0838522ee12dc8a941c587060fcc8308555052623cc4828451121a23f426d897d0c321d6c09386fd1212239490392e106d618bc47686bb10ea21e444b88bf102a195413f8db30e3e13cc2cf81c4871b0e041c1814d11e623dc26b838911f214c447e83cf22910bee46d88f30a7e135c47c42f5820212d41c0838d05ea13ac17d84db09ae10fc44f858712fa0534236845f096e12f429f8a27142618648a9446da66e14f4236458793ea14fc490445f88a225f422f853f097b24b4142891688bf0e14509845f141d0bee17d891d13a64cdc0a684bd13c113ae0808381012613ac281c4b71ee113ae1c28f768977116c7bb42f589d614c405089eb08da0bd426b89f512fa053445842f581260bd21c6c1010a2a0e0c1c2838d09d634bc29880a113d611b404984bb05eb237c4ea89e1068e0bd225dc093031e02c42aa8381070a135c1c489c114263e147408125141612ec381446d923a135c491438d820212d405985910afe0e14281837908da0f3c1c685870b2a275448e933702c617a635988ce8b2b0e041c184d70712248c0b18fef056e26622c3c3810706122417d8389229111b6493853f08d9140e1c0809308d60f3c4ec83891ee113c61b584be88d70e041c183851f0612dc7c4446993e229041c18a3920c218642228391079e2802080c967020110fe508853f125d0bee4ea853f123904061c183850202281450c82fb124a27ac99b8a1513ce10fc0a689f7079e4564246884f22c510fe99b8a1f13ce0e142358a1a85f728640808a05087e275c26e8a1d05f623ec4f3809305e9118631888ce85eb0e141fb8f6d1eee0bd42478f2e887f15a450d846111f50f667a9844516a10bee1a086c48203040417d93fb143a286450f87590682145429f8531124a279c50a86fd024e23ec0c7809303561a2c4cd410182020bec50f41018d8a04044928713143a16442bf899b0d5a0d34345914285f714f450c410187b21b142c8857f087d02ce2c8857f0202259c05982fb124a0f6423486c5087d11a61ec86c5140a287c2c8857f070a2874355919313ae28642b483df9436279c30c902687b34cdc50c42fb8202259c059837907b2136417d43d987be0404059896706f224ac23483d90202259c059837912560f7c2c8857f087e040436244698b2215fc3688a0d087f03ec23143df820202cc4b383791256150c1ef84d914190f7e08080b312ce0bec1bcc37907be4cdc49184d90d8a24ba1efc37907060e141ef8931142627ac26b84d9145627cc4f08a4108b61da47a98a03079e45621efc379070610fc26c84db124627544f58569140e279483083df088a11a222ec691132910fe1bc85910afe1b1450886ab087e542c22e44bd870a135c23589de88db281c26b89d888d71864427902688d30e141e789f513fe116c22fc61922ed0f7e1c1838507221864513915887230e041c1838507210de629f853d0a620de44934391a32e12dc8c7437992621bf448f855507061b1449784db0d6e1d6448e8569125a186483083f3088a236c49080b10c5a0f3c99f8f1d269d02ce1ef845f09b2136c1bc80b313aa14f41c889e1069a264a059c0b30723117c08081c881670de41ef845f0da204040598391132a)) (q (ReplayFast.packedGroup 6 0x145c78983f51df5145e2ad855f24de3c4c2008e7e871f15642ad838f171a2dd428b8b96871f15642ad94d1071e37ca317c3130d861f7c37a85bf16ad187627f871a8bd332b41678ca28bbf020cac345938b52164a2b6c66b0b421c5c302869911461f143ec856c8bbb02dc05d84ba871b169c37594e885cf494c69741c3859e3f02054c18f0a52282a00dc01b03860e3447785dd0152242c01688e705ce23ac325890727920a0c46e40a9815223822eec27f00590e3601682850035070e00d802d03860a14016827f11c1070e1a980228037006c2ee81c280370e3400d45dd8036008c1ae838d8ede35fc1c6401b945a00b400d89030bbe28ec14092b90bba252418b830b139228dc4d9864b13451776011802d06a617722efc01b120600b405485dd84fa25aa00dd3290035170602d94fe844b021c308822485d30ba43674597a08a0aec80d4595817600c2017c6ff005d164e100927c8b231d243a3818d2382042c084950d03b9161e29885648ad7177c2b585dc85231704a30400380060a422c0c0030ca515fe001939c8a4b000c34f4471800611c228dc0030e15137e00184de8273000c09c43a380060e8a286c0032771140e001936a89e7000c35e44f180064faa0dcc003037113ae0018cc48113000c044429d80060a72261c003152912fe0019506897b000c9a844bb8006498225cc00326e912ae00192f688f7000c95f446d80064a1a087c003021d042600181088227000c0894031800600c2235c0030b2d11a6222847b1ea5118eaad959688bb11748e844618cca1134940941288bf3ce47a5445d8482090c7cb443f87f2422a1efc57d07bd052e28e814a885f0d044534423a38a2302201c59f16c10fde0fa8b0e803b01ec00e40d181a23bf21f9c00304c600b49884149860205221efc585116d0f6679d894a87ab08ac26143d384561b721e7c7591f650e4612a8f34846b08d43e5438f8a4a421a1c2d0fb001a3d6a011d29500450aa63b6925680474b6401141818e8a0dca017c12513f5008e1c6802f0b26067c0cc85810d8a0b9c21186ad0046253c4a689390d160604154811f0709008e2c085930d5a067c0cc838f0552008c08f8a3f278a28ea011c02d033e06640cd82a9023e229c445868b0fce008c4da438f805a0a0c4d1438daa3a00b2173c19f033620ea011c1c11ffd006e011801b05cd06060cf819d068a0d3449e8181121d00be3b793cf005d05ce0868c2c805b05cc016838d128a54049f6438d805a066c0ce932302e628b414688fe8707408481882ad1f4d05ce016819d27da0e0c6d7819902e50e0e3a38565033206741c181739e6e31540b9438383320674a1d879286731f8482142e78ad201b20e1cdaf18a902a61af8199033a096a016c19f033600b441d8976805b4fec0e180a912f2067c0cc819d130e00b44b982950c960c0486a90ab2032262c1af90df0472254a016c987038600b40548979033e06640cd82fd062a25cc49b82950c96262c17389830d4e254c0d1840303d23ff2173c0a912f2261c325898b052a24dc0e1802d033e19242e784230806439c0d1835f12a500b601681c3815225e44b98343068a070c4c5402d92e60ce44c5868b130e0c644b9833913161a2c4c3802d122a1a140548979033e06640cd82e7055225dc1ae829512a654844c1861b21be0b148144339805a070e94b8914805b0ce44c5876506ee00b419c898b12e602a44bc819f061a0c544bb8937052a070c0d1895306be047c3f341c3833e066408f8f9c805b00b44c38339131625cc3468687015225e446c819f0332066c0ce80e301ca0b3c07482bb058e406c6308ffd20320d7c186831512a625dc0e18936805b067c0cc8973005a0b3c15d82c706324062016c973028602a44bc819f005a06640cd801b070603fc18c87df12ee0a547ce82c51f810e0e19c898b2192260219cd3fb130e1a2c4b940a9833e06740c089150b2616044b980a925fa0ce44c58743069a0dcc1c1811f07aa0e160cf81990fc641121c1c9730d160c644c340a9833e06740c0835312a606640ce80a91e6d0e0631f827886f30c64357436ba22e123c7e943698a7e05a21b0c36125350d8e2df81fd25ad0bee97d8c2a82fb16dc0be42598a36149c731402f9b5e0962015c5130a1a1c1c2a740258ece508200ec255063d000e017802b003a000c11580a500490bd68c6916307f23e0216dc3670eba0b6a012c0251e890b6e316896285270bf41bb41c9907e228c8cf41c59f363ee415c8fbe83030d5416d40a1868e4c0a001c02f0005012e1e98772805f259c9fd802f01420e1402584ab095a16442bf86ad02e31d94990404b82e213640508292805f05c4025802f003a28c40c08a1101fe07220c0c385014212ac2c8857f27aa432435641718142365c50c404b814205c49ea804b143105fe7f3848f22e5012e05093d502fe24a40e2818109ae28944cf89dd08b601ac17a87df00964c3a17ac94701420e144d882ff05ea047c89642f5870a047c8e741c581424f544948385038a289422d8fe3093245ca0e2c0a127aa05fc506417182fe02840b881c503920a4e6cb8a0c839302842c8857f070a13644678a3125be1aaa0e2c17f014224a42c8857f070a1ac40c084d9146228a496f8a412a8646a20c0c85702be231a0bfc0a1070a23120b8ca1d014216442bf8385140a) (ReplayFast.packedGroup 6 0x1e64757883f0f7206443b9819703cb3c3c1e881e510dd065e0238f070912057c7858a351e06157ca9d8ef71d1601240fd4007832e001c783815f1e1628d4781855f2a763bdc25b818b0ab215746b4419783163c1c96a855d02be3c2c51a8f030abe065ca9d8ef7096e35820cbc0e31e0e06242ac855d1e1e0f4427681971a6a0484035858f0d1a079475741979e1e13b46ca83d103161d243a986d10dea065c2c78eae80e701cc0388288871b1ed43bb944685c313646b442938afa17e211ccf1725aa057c785848d1d2e3a7478141c7831634ea0dfc6691ce5068e0c585590aba157c6ac83891ad1062e0d182390526489c3aa818b03fe00cca628ec104ea2c320d1c2e1037e062c3aa827704720a4c913855903fe4ccc0198f0f034607a41328bd68347489c11c8517071a071c3a4855d0ea6156c7668ec5294207fc99984af1e1e1bbc0f481a2871f0dec77b42e1871a3c5c91382390a2e3a5c0e384950c6107ee76a81fb1d8108e611c8ec31d2d08e61c7838d0abe038c34f83ad047254ec25782e1096e3c641678eb085c30e341c7869f091e15642ae8e34847308e43aa874905c210a4331806b0ab2157c8e142e1871a15642af806b295e1154170423984720eb61c68f29059e3ae211cc2390e920e343a986ef01c60e3c257868c85c33c8c1678eb484730e343448293244e062c0ef82391d820144170438d871a3abc2c79226871b0e341e88f0f03ca164c0af8f0b146a13b473f8f031e0e0eb42bc94bb1e263bdc95e94e509610eb60e38ed50b2639fc149815f1e160e3478784ed07a207942cf8d950e5e53a436883ac89db0edc276438d8526057c785872f0a92489c1c685cc8b271a94149d22705263bac164939485270a4c75741fb83f652521c7c15f1e16116451a8e9d071d0a4e14986ab244d0a4e9998e77059a3baa0e3c2930d220ad415982b1038e1adc75493331ced071e7518ebd0b26071a35bc58f023e3a32348c69128661a4415b8eaf0d220aec355c58f1e2d1a960af8f0b0e5e15642ad81650a951a463488e9705261a94355811f26663aa22c9cee70b263af2355c2b902be3c2c2a48293299d1a960af8f0b0a920a4c0e3811f0d563b9a348ce930526047c770468d8ab2157417dc2fb18810a6616c82ab05310ed62ae855f0b7a0ed2343c4b7096250ac9fe45cd9daa0adc74b45518b7e17ea28bc593038d13be6ca948489db39e42ae855f293e3bda258c4b724990e3e2ad855d0d1a528434f8e9a86c3169415c921685133beca5c8ec8847b17342e88b2e847307a478741a38ab2157417d8c2e832f00e4917418589b638d20afc15f0e920dd49e7835f0d21057e28b85591a9615642ad85171c06329428a855d0abe057ca508185032e52c4a5a81bd0d4a005c5ba83e90aa21ada0cbc55b0aba057ca5085590a2e380c652855f032e49bc76782430d0d06162ad855d02be52842ac85171c06329428a874f0e92157c39883611c1e068c0cb926f1d9e1c5479084ed1e4d057e28a874f0e92057c398869106c2061427781a3a43e12c20c2c7490e9e14540af873106c21a44144818509de068c0b4935d0afa52a20d1c7550e924a942d4865c82bf157428a81850346057ca1f8c37041a05a20afc51503461a942ac855b0a2e380c652815f032f08e41c794b9032e3aec11e8ea4871f3b3c126868682bf14540d186a50ab2156c28b8e03194a157c9378ecf0d0e092c1c784ed1dde3b640af82b71d350e3e7768ed702be0adc74c42399d1239c4742823909da39d20d1c5590ab6145c7018ca50abe0e3c3488b750d52068ca5894b523c2154400b801907d230dc35bce8309da3a120d1c5590a2e32942ad855f0d6e068ca5c926f1e6d1ade28b855916ea0e3c65284a7186e47342a886b71ce115460a385508d6f529473741a38ab2156c28b8e03194a0a2434381a32652307a352c185296252d40b446879d6613b475b44ef81f61a321a4c01f00d90a2628b84ef0512050c343838f0d221aec3a485590ea6382c3528e0d06923c3c2e78d7f183d0d262ac8e0b0ea632941a4862d0d4a38343ae855d1bfa1adc2ad8e03244e0c541868593183e36140d194ad1d560d5c6cf46ab85723aa21b0c5170ab2156c7018e0f0a3237ca144c28909de145c28a874f0ab2156c70180fb1be614641b08e0e8513145c3a48b3716ee0a246bf8b288d4b0c649ed42938e920a4a277ce970a2a061427781690a2e15645ba81471c163a24352864f1e1d1a9628b86bb0ab232940c480ab0242081473881a3183d1a4628b85590ab6383c701852116e915461248ea089df3a5c28b85150ab213bca5985512376352c76e8691056e52d475d46919dba0aec79545518e9e1d24398820d186d13be2ad855f24de145c28a874f0e9215642ae85510d221af436e8e6d1e3e1aac3988735297a1a941a08eb31bfa32946f48e031c1638346a5823909de1d7431686b7056e3b2c43d8ed70ff20c9c92d8d9e8dbb1af428b85590ab6533235ecf250d561d3c3a485150e6a1cc4a5e8eb706c2473435d8357296e0adc76c46bb8a2e15646a546ab8ab246ea348c6ab0ab6145c3488f028d57156c2af926f0a2e156478d84931be51a7e79382cf1d6d1a4627684931be11a363448ea31d1a0ae474746899d4e3b7c15b8ebc8d0f145c2ac855f1bd1194e334866b0c633c0ca598ed48a2f))) (q (q (ReplayFast.packedGroup 6 0xb403683d5007600fc120402d84564fec4158015074a046c0048263005a08bc03384a124b2068c1aa92970a060f4c962849f0d16156c381845d01f60da43f48227079602d438f41a384564fec415841702360e9426084a100ce098c016822f1e8e0f4c10f83650eca0ddc1878f45023a047c369824908ba03ac392840b034655ac13b857f016a038411384730b060c7a10fc3d327f608ac250806710560054131802d045e0d5c193821f065a127c381850d02121a2c25d80e108ba0484251836d0f2e15e41224015803e0052398d03b20320aec7cf472da4ae114a390c15d11751bde00483ca8dd3071c0ed411ba652046a00ac0150dd11b2637b86c908d51c6e87d82b71fd509067a284cb04821c067b883bd1ef91a4682583bf20a1132e82383bd20a111e63258dd887bb2bfc5548afd1576192c563424584c600b410f832f00620624070847308f21b3a08dc22b048a046c1ee4233a16e08cc89a43dd807e07d4380827282370914131802d045e08ac34892b90e3636c401f84cb23c2046c0c380b5017215e42d5835727920ddc3a2806b076211548e183cd0a4a12ec26883131a6a0f748d0471fa3ee114a221cf8f08851c6e0fa82448d231a44122470d808654ba348c033045d046e131802d23c215ec08d8691044d132e01f81f50996478237ec20b25991b2e39681888d8f3d943698f66863f009c083831f01c2062420386ce8b2f0a441d845058d961b1c235424584c600b4117822b062a081c95c81d1039e01ac37e870d25721c2c79b8263005a08bc1158d7f00ca1d941228365258a165c28291f6848b098c016821f065a0912386c03b20be16446bf470b88aa470c89747038d5e0f7422e45118272144237ec0bd04d211548e187208c1b18340c446f98db23d12124c8031e5a09247d546f5a4a651ca1eec6f507ba2bf41458e4887bb1be414583dd1ac91be67e78aa88deb542c37a8b1b051639aa37ac68f2a1635f41458ab48997046c13b422fa5b208bc115925880b7016c26546f180fe02fa375d13f077a44da332c06b24b1151e3329060852f171c14b402b8056151a122c10902bd08be122855b045d1ba6010850c8673060c0b5423f82b6057a117c23f045e0ce2344c69f1f4d0916122823f847e090c11690bb0482156c7b742478d124512117c22f048e4052373c1f916ad1b7e08e84668dbb04740af44ef80fe13ba361c46701491af6281815e8d77034c01841ab824e1bf40d546b780361aae08481208d4b1d143a886608d3f0b0c16390628d2f044c2674099806e0262329c6530f191a46013857e8d1b0214040839283831ae40e04689859e3f6233ec2890545050638381408cc756acad246539a7a136c6b4463f8ede0e22318c63105860aac7e446319faa0adc86d462f94be3262300c13b026f04dc01844cb89964dca2e0c0410232119c2e080a30b03054c0274313a4fe459a0e0c1c106063d420c8c10b02bd04b618986c30ebe04b437885e50bda17d42c081910c7e18ba2cbc7f500ca140a143c2870b2e3e822fcc4df18b1177e1f0870d1aba109a2e6c327249d170600d8467008212f405140f18a4e03c22c9c10d0241157e02c805502bd15762ce91de8ab700ec115952e8ab312a4a0144919fce3f8c2488fec8a93020c0af451782660d540b344f189e2323c64d44f19b7e36f2135c26b18fd001e00385c08523001c14844ef800e177a187c007061d0546003815089db001c3fd44e9800e2212001c007000504f6003813c89b3001ca7b44b9800e512a246c00709e111b6003928c88cf001c5d54407800e19f21e8c0072a3d0ed60038736875b001c4134395800e544a1c9c00724350e3e00394f88713001ca874289800e4d7a11cc0072759082e00393b483f7001c25c404f800e013a0f2c007263d071e00392d28347001c4694197800e1b9a0c8c00708d9063600386e88317001c90e40cf800e033a0c4c0070ead057e003818c81e31d6410540cb824a1bfc0d54073800e19f4aa3404b80a207f441140079e0e15742af8007076e527c0d18ef6800f001c0c585591a79001e00382391e2e194c0c5806100963bdc1da8f0f0b3a1b4c34b883509d1012e039806b000e08e478b86530316012c2748855114a1a5c2cc85a529ad012e025800704723c5c0c586d70da63b94787811f079212bc74b8eff08b2101c3188efb019253047898e7f0ef24ccc7574073831615642af8d588097001c11c8f170ca6062c3a485590aba1d4c0258f0f0dde167436984ed0d2e34d4452806b0eee2be4346828d09dd012e0038239031615742af953b1dee012c77f83c9038e35842ac855f07123862025c55f2a76012c00382391e2e1d243a98ee50de21b5ca6d404b800e3c5c77b82390096101c77d8f130b42530473f94b91d9201c430281950ab2157408f8e97006a38d477b838f000e3c5c32984b707260e54ac686308097062c2af8d52800f057c78581890ab2156c0038e7f0096048425494488097057c7858a351e06062c2c7811f1d5e3c1c74b80cb25aa00e4a5187990f720794783811f1d2e4b542c78eaf0316057c7858a351e06032ca518795107e00e40c880071cfe530477d837f0aba157ca9d85a70dd63bdc25b8e8b08ce3b543008d55032e012a003c15f1e1628d4781800709523a5c0658035091201cc1bf818b03120484078858f0f2a) (ReplayFast.packedGroup 6 0x86428247e5827211e2217c57925ad0a1e21782868fc7565482547e182ba057a243c4b3090e12ba279c15902bd09063a88240893b15e498d40a58146191c052449397ee209460a449189e6124424e84928997132c827443f887e441a3edcc61202d1f6615b82cf20fd1f465d98c9d0b9e326a3e5cf2f1fd60fe47ef47c9805a4dc23d7c59f26b606a23d0c35f04c1182630483e68f3f1864723460d8b160f9a2e9c0db01ae057a27ec78d09fa2f8c2e78d3e89fb174c9d0448789fa121a119c03f251608cc9204225844a0d4ca1b46098c121832240c4f9090117262e48d648f3b034c89547998f322fc452a8285178d1e663cc8281051a33b23cccab10f2b0a0c54344b9897212ba3a9c02d0ea51e4e35b94b68f070b3ca00477fa23244741de9110801b3d34006907c8efb1034a1695288ddf1da43774779a72e151a09fc13f06491dce96688ce8edb2c7c37281888ebf4cb496288468bf7160c2bd85fa8eaf00dc01c8f2e886b2b8c6f484351c1504ce099850a8eab0d8c8ed83ca8ea729d45da828d194d0a4e2c2829288fb00b46289523176508f611e8ba50ba62cb21cdc74908f9099e1cd82668e9f0a145e4474b8e960a0c1468a9c8e972c641408d1c8e931d24141828d15351d2668d8281162d11f623e8c448e7f130c212473785020a34683456da12207a48be4345856a15b2017c345005d00461de80108747008c1d14735805a514a27bc25509ed0f7e2c583de8e4300b4a06447b803611ea147c02d051d1b2602286c8865719fc195470d84a61f9231ec2530e19177e31e85de80d30f1c6d4406380d2018c38fc01b00610d0e1a689fa80231674008414986860522116c22d1ebd0c8e126832286fb0df4567470b81ba2cfa381c34723ad0a760cf829c89ab13548bf43fb87f6446a37ccfb1056e41e226fc01b09bd020e03f808307251ba6673828115511b8e25784b30a72121a365c21f27d10d2600b8348821f0bdc5db810e8453097435b82288d9353242be91f2887f10fc1fc81e90fb5124e249917887f744541fd911e8d6f097419382608d5b153c2a584fd095d1a7e1ad924f0a811a261ad8228830b0614722417d8cd605f209dc0270276531a32ecbfb18862fbc620864b1809184e68c8cf51a2e33ac3258cfc8c1f1d6434586da84ff09fc6ed45f58b16183c110818889bf12ac26f450b810608a2279d18726021242275c54f09f612ba274ccb504b9136610584e8897f1b240c4432b86560a8223cc08507d111b619584d888bb32e464c84dd19a50f4e3a583d287cb064456092f48777071c0eb43b986fa142a196c7d10e410c4e09c886a81670c4c059914f077645f2059c3b901650c7e2758031041612fa067c0cf041612ba117c1090062033c090417d86f605f2110c5bb0d9d087e344869f058a3fca09ec505261500762dd85bf027a0074991402d845608bc016831f04424fec269832d08da3cdc2ad882b2afe006c10f83e50816057c03f80b9044e12ec1ab870287cb11b41968f45063e088411593fb094200b437183770dae1d9498e845c843f08ac117802d063e08849fd84d3065a11b479b855b0bfe20acabf801b07ca0c34205815f043e01fc11343e586ee04849e68067020e042c1f2446d805a0c7c11093fb09a608ac415957f045e543490a8479061a00ec1b1839104e5102e0c3862904ed0c7e115882b0ede198401683c9063e0884016822b045e0cb42fa8f370ede0ddc9fd80ad05aa156c23680bd09e50c7e2fa832d04564fec415876f0cc200b411782210bb23cdc18f863f03120f2416a87051b96156c20545f5805a08ac415876f0cc20f24110822f045600ec82f83ac8aff00ec036455b810655a223cc03b0d6d0f96a78857e844300b411083e503fa36c21f2c479065a0f9401685f526524f4438543e5a6920f9223cc22b1056088400d802d045e543490a820f00ca04221f2c221265200b41968479045620ac1109329005a08bc0fe803b00d609cc1f2839088f307f40358db10e150cb611580ab005908869a493fb005a08ac0559329045e20ac1108f37044a01ac1f284790e16372c19684270fea36a2110d329044113ce2278423225d137e309846a8973449c2a5449f8b5249c223cc02d04560f947ac44738b4e1c9425c44638b4e0f44356441787a2101c257440b8fea1b3a1e9c61309bd09063a583d2805b0904016822b0492317a1eac82b0cb909f627986ee84830904115824990560e92120d3fb005a08ac1ea8463062a35fc3a2876504fa102c0fa949904820924a6183010d1616aca95440b862a1b8c37c8f46863f183c18f43d5805a0886117822b0076006c23183151afe1d9413e82490d16088418082410216119c90a86aa87a7184c282424381ae19f2119c5ab0de50886117822b044208cca5e8243216a08b481c42438486402a110d20100f60d5411043699a1e33ec688864b19e50c7e19782228517101c966427f9b36360423c8d3c8483555c120427da00a0a2c13f8a9c84935664abe42459f1a1b547c84241957e09f467b41a38abe075208dc7270d9500b6115882b045600b408d925904ea02d41158bf31e6d0456139827500aa1ba207dc05503b500b608d822b001220ac1d2802d022a0c3409192c525720ddc3a292cb04d206448fb808301b61434033803b007e1c2a016c22b105600541d2811b0012)) (q (ReplayFast.packedGroup 6 0xb941874185830a209c69a470b806e06a2371c2bb1e791ab600c802100d91a8602680be81c3060c070451398f631a46548cab0c96321221bc437193112ce289903c886f329421b8cd0819f12cc11f8113019d04ae13280490255072e2da81ca8d270a4ca02402585ea00943e5436b86d6446233dc6a10de50b463fb82d08c634f8c38594728a130c942e1438b884e0214284838a847b08f45938b6f0b9e2db2309cc0f24762172168cbcf181a30645fc82d11839142628483ec86e70c3497a92cb0e8a19ec1f283728b3b16748c585a1231116762cd859d231917be548917c898b13147f543338666147a262c2cd23190bde3ed903c85e70bcc17b85c716ad0e0e3188382882f105c3e889330989178e1de90ec8b5b361c3258da089f7207c7be83f922bd11e67d481f103da1cc219bc59d066d11ae83691b70572441221fc6b7289e08a220bcbc312662eca0bec0c902f90cde369869284931fbc81087e7207d03860c380e1016d08766038bcb050a296210cc46508f21fd20dcc21d04b5003608f800d043206e41244219801a006c10c82498ede003440e4219a50612cc22088ad0cbe18d431b85eb066e11aa0dccf691159003600683c90491009615d8384801b006c0068f6906be06e41d2400d804a1dbc22084b30036003410c830d082d0866225801b116216b40d887a526a900962f78024801b12cc25784410896152c27d86ad0fa61dbc00d82191afe4d54186838f06a6494c20b88b1001a1b8c6a5400d8b5a1f2c17a84df10760aec0068b2b01263d6a006c00d03d210fc7ae44df8c262fbc1408aae843312cc25784410896152c27d87d30ede18ec98c81890bd6105c10c84de804b4f7c01244178cae17ac2f1844b096612bc20b87d30a9611ac26f846f06590fa628383e8916f0474401c03b1005137e2f185eb066e152c27584de916311041d2833709551bd69d286f490f72a0c016955119ad010602086c285cf0b9c2a240fba65e03ec139481598fa32f465f8c6d0c96321a3bed1210572435a28ec5550aae388a25cd03b03da44ca09ecb57027a4fca21ec43d16ea2e8c28e8b96866f12e42a74137866e51bc09b474d850233aa041c0830975002e0f4800a8d770f143be446d8e8611b21a2c23b0689182e02a887a8beb14e440a45918952294a290c19f0d7513ae38384ea8337066c2c843d38ea20f4a196c60b0be905660ac832c88e71cac23941ab8a4206aa236c74d08d9110e17e84428a3314645c648a7805a318c542828519b1036e15180db054122960168cdb18e522860498a788adf529c2b747fba8d21fea44ed3b7112f019c445c0610061221683d909b0dae1b648d245d388a610b43654395808a0e5228fc5d3053d10f6626851e884310f469e431383060c4c21045c3a3b6211c2e1487b84d20752375c6eb227921e62d290550b3a414243ac01b006213bc425486f816e1092289cfd7059e450a21ecd75087a2aba09cc1390a2521ae10b884a8827014c1e2841290bf3fa415b90f890bb371c2e78dc890af02dc238842090a31ae4618484f8e962f74623828514d10ad699682b500ba15e4acd451f9c1e147c73142e785ce0a82178c2f1286d1fbe3f782c905623f22426c0930291212e1f9827085670acc7ec91450576439241cc28d107120f65528d4d050a338a3a7c74f17f920ee5898b15157a192c56446e39b0a38346cf864b1c1d033e06786e290732d1c1408b2c906b0a341408d1490632cbc0498a6688f74cb41928846886b027404f8030856b4cb402e847b271e09c2159c2b31f920b3488042b385660ad47f9442d885a10d2414c18302cd1a0e139847b04e21d443a683f301a61a0a19ac3f304e90b8e17182e5066a0e2c0af42e9867a0ba23f3c2b31f4d170e95881d50b8601542134595a396494c256442d8fce2bbc2168b1088772c5421d8e68816f02dc2ca482789ba135c72b4645a9d619120abc15702bd209616482cb1fd91fae3f590948cff19fc9cc433582be0cd43fd45a58b4a167c8c547f9804251e228ccba30a322e5a0c2c1851a691fa62579253050d146e2e982a2848f146c6a541c7838e091a384cb551afa0d1c699451b8ff235d20e3c7e920c60b347d3415182b605420a0c1d7038e1c240a0413d8af2160c2c294c9027905060eb81d50346071c00f80210281144e28d85128c870f0c321878c8d8f1b5c36c8f94835f005c0d782d507d91a6630f86988a0b141496541b983724ba22a4c07f0a910bfe36382ff0f1a0c0c632481d90561982322c41102bd02463228b290122297240ac4772a111eae3d58c1e9007119c0514641a23e446c2008f6288ff101c23f43d187a219023ffc04325150b863c682e11ac51eae3d58a628ba3447c7c59114898b174466b409788de131430440958ffe025c04a8a4a8fff2dcc0488ade8ffb132437e405b80b6109a3dfc839183d1b1e5e18baf06022eb234dcbfb0602310217fc30505fe320a322c097012a290a2aec7bf0ab909e632280bd04f11a562df883c8adf1a6c2b78694899b1b1c7b5433da426476c26684cf0b8e213206dc0db06791fee2e982a48ff310ec557417f82fe3f923edc2b721c507160e287db056e0b3c858417fa09e0adc87a414d82fe12640a647efa1ca0adc7ec47e98596428a123c247207d0ff61fe88c28fcf10ec85343fd87fa46141ff8f7a8433) (ReplayFast.packedGroup 6 0x30a461784db05a1039635782fb17de0f0c8c0400d874a18e43b79319001a02fe233803b0d4213cc051400d874a1dbc98c83d50c6a0d4c05787a727ea5314006857d0d5a121c1d640af86a613a2056cbb30d4e0d4c226408d803a4f7c9b4801d0826197a00ec0bf088254842ec93fb011a03949aa835301d202bc00e80a9821a200a00ec5d926aa1dbc994952127f6023407280bf06a6110407480af04aa00742e582fd09be15a441d870505aa04ec11080fb0aaa02b43158661031210a4a268711247e46f414588cf1ace02a469540fb97d62aac1408ce8803b18ec00e80fa815b176404693fb0f1a214405f844126aa0d4c07285cb2a420bf4994876f0ad202b441d813b022a06bc5f58d2d1a422aac6aa843302a106be3ac84db0dc222bc9f78be11a3e070466f41159a4a2ad46b6827b1abd03a63c685cb05fa4ca43b78685264e0de42318705152618ac31d86390ad214744288d790eb21b6c45793ef035d02be08a80e9015e10a405f844126aa0d4c07293fb011a172ca9082fd26521dbc2ec80ad089204ec0d780a917ea2ad41408cee835f337c5f08281154102a63c6875906ce1bfc0d78be717ca29545ef8b21178e155c05486b90c6622420d7c1af02a22a7c1408cdc835f2a9c1408ce482a305445438b4319c602c40c780930f1e02a20a8c5570f1a1ae437f83670eb218cc3a08877050220b44598aa526c60f3c556858707b9045607480af011a4ca42ec844f022a170c6d88aaf26aa02fc1a980e527f6023499485d90e9a197209dcbe319c20a04551411581d202bc32b80bf27f60234994876f027616a48f9927d0bfa06bc31f84ff0c3a045209dc0e9015e1dbc9aa80bf06a6176432b80e526524feca90825d05e20ba413f41158b5247cc93e85fd003216ec27684911ac503a61e480af815e17ac3b786610c6a49249aa80bf06a65484999811d0f4e018418f40afa6521dbc33086350c6e492405f93fb2a4217f42d4825d09de02ba05fc02d011a4ca405f40e5811a4ca49b3802d017f31c40568662811b548408f9355017e4d9c99493fb0ede023439285a7071217f41e4881c811b54849aa80bf26ce0d5c99493fb0ede176440e8657011a03a42a4840b021a0cb4111408d817e4a5c9b3952126aa480c3b783570bb2207432b830f005a130408a87132652192434a81c5014e04ec7f680e5011a00247d240e9844e0f2416a408d86f6065409d90fd1fda03a415b845f200e41d4046839e827700b42f485a10c0a188444488930f8a1f5c0a8813b05760ae47cc41518ec21cd40f0845e82773ff43ec8fae822b4d5405f936706ae4fec3b785d90cae0c3c0168a71150629bc14a90fd0d1e29e48648a7e817f4ccca90811f0ede054432b932926aa1764a908423061e0cac33e81b705120c9c09d8021022a02fc22386ac88474fec3b781510cae118c0f94151a6524fec3b785d92a42482c999811f1566054438286ad264e0a8c211910882a31dbc9058ab32a42047408f93330cc249249fd801b0bd6019c03084ab063e19d433b879709261b7c0a8924489271dbc9b0920b0d4a006c24980310eda23043e3431fa4164924330831f0dbe124e2a4825d10390c7e00d86a1063d11362498be2871702442608ff914a10ba61db82d50e0a113c31485bf2592157c30585c323b61524226850705d20e2a1d8c4d1099e17141d8459fa096167c8b5468989121dca326c2cf23151786130868904b9154618a82068a472b646818281182513663fc92408417498c27c858b08ca082c24244d78b52154222dc8891126201c3de91eb24ed0c8e2cf864d07fe47f4191423f883208fc6274059855643f202acd4100aa016411f4181802e01f409c410f8616060408744598e9e295a1acc0d52b390b8e00d889c82d7006c0b5816f00f204bc01d888a84fb006c1ac878525d6027c084405780ae2f8a0fdc01b03f506de14482e280af015c1db8bef1b322f9499b8bf517d2148c26b853517da06dc357827d22e219d426c427d88b21f6a0dbd18117da2fa449c950b113e1da40db8b4117d6116c8b841b789b2162c2be840704fa195c0db44d98d5a121226bd33727aa1abca8591ae82e7056c456405780ae237c3c6405791c223944718767076e2fa45f784d727e24d2c5f586a3168205cc1ec85e100ae1362472c3b711c62fa45f784d70ed2227c9a58beb168205cc1ec8451082a1362471d3d717dd238699b8bee91bf13745f48d9917dd23763a282e50cf9236e33494d491b3061c01d86c291a754a405948c9a19218ba2a8c1f70aa1231e0fe88c580a215fa1c6c59f071a204a461c11f26150806100928a8baf13e41924571a57a0c8c3da85710bad157e2af94f090031f1440040638e66018a460c0f52901209641284b2917f1ab415248bd98a6329c1428a74916315542a98dfa915b00ec1d6405b830e016a450c8a11941211e01e81208ffb317c00488468ef71ff40af451b8ef61b6436b9072891b046424642e385c6146a3fcc57d0af21fe4a3a485d807e080c99241bf86fe06fa41dc44924150aa622782a908a11a8e31286c11682291c35144c189824d2459d44c1967613040568a448c4742343119096904f181410943d1831a0f423f3c7e722f504ae2db812a8fdf45b48ab83f522d11f9e70a917e8fb7116c5a08bea8827104c1d246ed8dda19642ff47d18312)))) (q (q (q (ReplayFast.packedGroup 6 0x474c32387650e8e1d0c9a49379003609dc1398db105e202e421684531b0a019428687c70a220c0421e912483a3064c0ca823d1afe474c3a3874526924de40e8806b00ca07f4286843908ae36ec13d81e5016509ee365940b070508f66bf874725b209440fa8272832b064c0ca86d1001a08f414a875325ba19bc1bb8745183e52ac1458289060a192c345827b2616042c965829b29a6448214dc29b0afa5324090429ba5e253a425c4295a57208f611e800d032a064c186875325ba4d9c13d82890516192ca55428b95d20a3470942899a9a0a34552427b9b0e0a3455c423d832a064c0168bb526ce0c3496e81bf984a2fe4601864b17c906569fd8c2315ce0a340068e10832700340c9819515ca1cdc61081bf1c2620f470593c925724a64708830b06a616b20dfd367032506560c98195037e4d9c68541bf832a2a3c1468bcf032620f40df8cf906a64b620dfcd0527924ae4684830b0c9633c20cac193050a0a0c52e819506a60d7c562883d15d206fc18b830b15ce192c55c41bfa5722b8a0cac28505064b6452e4193805a22f2098c26d0ff5005601f8014811b00340ef81310ada023408f8fe9032a462c3e09259007e06fc9fd9367047a064c00ac6ad002a212c3a3803306e908f60ef87990e921a2c3a5419380c20edc18694c5103e15f42bd849b0012454484a85b703260dec92c803f005a098c6d892dd054243e415d866b0d0e17248ba8875004e11dc1f7915f020a180c1be923d21861c5c019913e83d30b5c92941dd801a1e62099c1df026506fe2cc94c510f10656098858f0f8104ce291828d085504c6046813103ce4472098d095011b07c40f490810f8207a40468f4f03be163c2ce811f001207a42b681310f4a04cc84b90890fd63ec484c90830b66126c38b82cd0ade1752099c1e90c9e173c85490851f6a0b349fd878c811b07a40ef8009011a04c40f4909082630ef4844408d832a07a4098808d210605147d84131832a19c2046c19506de077c04581950df604c492c825f09de04cc171800d03ba023410a81be83bb29342e793fb149d06fe1468b5516ba4d9c18693fb174e2d6c3258ba4826753142bd806d075a00341ba8319009a1d1c11e8277026504c60168261105613040b393b7074604c42868061001a11f20cac7c103d207c484081df27ea07a40048033298a166483b819503ba426484890890c9e18143f5837b0b660ef42ea887d0f8a1ec40df92bb0cd6423c18d924f20f1092e1279292848321f4005c7c523c6002a04ac0951142130211dcaff15f6186456f42358a3616c4819422d8e6649141304227aa020e920eec03303ba3dfc9999189218a07fc2c7918d023e3fac004803522a645fc1de86d3044e425c0f482650aba3d82113d4c50af2163c8c681ff09b24b5c87d82d711a1088e38b823b063a088a067c07d09f2498c10584650b16033a111c3510dc504be09785070e1e471a064c34501924582110c3b7264a1baa09fc2530c2204fca734015802a01b20e0c5b303821ebc43e80012ad9077612b954c838316cc1de85da836f168c424883f0f7a228c0e081ac835f020405b83ea820b457c1fc8f7d007601d68af81af020a168c0db918b005a01d409d8fe900720b2415b82c3227e43e488e84f7218619dc0b281a1289a52dca3a831b0f82163209dc161044101d68af8105036e462c0d785a3005a088c86180750c06089c09d81a10b4600b411180a704b6430c01c81ad0f661f14108826304ca4254397924500ee01e46a0819127e607749e4849c844f430c03a85a30342180c0b081651fd244fc12d8039046a1b0c10681ad21f21ecc33b87c5104e4ab418d909505d60a9a111c01b00f65364912814302b63fa40278039006206b406380ec844351342ac41b7a2be06bc08285c11fd206dc24d917c836f3fa411086690cd645d487c81b729b2491405390c300de08ac43887b30f8a05460a88826836f037c00d8fe9059e056c0b281b7009e44fc018824b0e2e4bac63b4221807208840b293f7227d0886167803929b2029c861822b1de64fe41dc82630b5e08b484a86e7223a071636b917c8383187c8cf4105820a06be8af83f5230504168af83f920a23df4082813b8b823fa2082d15f07f23df41f8916b01d244fc31e90c3047604ec88e82bf035e16ac0e08713038a43e408291750cea128c35941c586e225920e0c5ab0c7a430c021819903820c6c18e90f923e6502ca5b824101ae52fa0e0d2af10020d3a0dbc5430a761a020d7d15f07f23df41f8916b01d244fc09d911d057e462c88e917d0de64ffa0a8c31b249d04ee89f863d218608ec02181990b1e07fc8c586df0192491487c815b09b2013c456909500620edc1e292ad01be45f48a887cd22ea203c25840c9859a0324335829a822b095c1b740fb859e1684334849502f2212441f87bd11461a6443840e984ae552200ec763003902fe3a888dc80b71d4402d4085810a0fa2057c3c710b902b601d8856811b077c41c401d8e0e4032006c01d0ede0f542ec935527f64ca400e876f26320e9431c808d2a42047c08e800d017e1a9c1a980af0d5e53142be80ad01ca233c34495b1246503961ee86e905020da2056c5d926aa548400e83a50ede4c6408e93fb2652197c31c808d023e003405f80af298a15f435386af045610a407285690d5a0d240568689163e) (ReplayFast.packedGroup 6 0x76786800f29a60c5a009c66d019a004a007c01b001e034400e8f150aa639f47888f090e2a015404b8ef900fa2e8435d8c4f04563bd40a1808b0a5e3a54432886d0eea1ef41cf88711d7e3ab4566825702d5025e1fa882e8117154c0a181530a5e013c4328807107e033c63585251e01015600788531e29003e78a8f05012e3a5424d8055001e3c4404580a7045603a475680430e1a095c0518ec71dd201bc03e80cf0192208476987cf02a103a6007808b014e08ac78a80971d2a21c43d98807248a033e03e807b0689025e02a8359011501560458055012b170474a40559e2a0cac7808c6b107e228c3348f051e22168404580d124563ba402a88db28221b5c7868ee3079208141a4953480ab022c78a82cf01d23ab2007cf051e2a3c442d0808b0aa605840b28e951dd2126c38b82cd001e3c040e48178801f3c5404581651dd2058474a8f11059a050c782849b012a003c76382231da6027c04e802302b6034406780df1df200c43038055000e206475f8ef510120e7a007c2cd0e2e155c2a982531d5a00e492388ab0f661eec3dc8f01100e1e6c44a85d701e6233477c800f28fd025678a8f110116059477487171e0a058474a849b005a025429f9337197d02562a98ccb0a763352045ce7d003b0074068407381aa545a00ec30b04963c5478885a106a2154c2aa8ef9011601cc780837f0cd231ac4248841108a1f3c404801d089e103477a839f1d7e02541928a211c9e3b1c9dd86052a3615dc13185af0b66075c0fb8f0c812b0c2c77c801d06a23c5478880731e02113c206840f0822092c635884310ce0da4784808b0aaa14041f180950a6e025c71a40959e0231ac421886706d23c242aa80950a72025c07dcdfd172a024c58140978332057c01f8112812b3c04635884110123bd41cf8ebf108a19a41bf85a10aaa37cc5048e351c8e4eec38b86170c3e3ba42bb8cb904a216bc13a83b4803b3c54788824b00e63c04635884310ce0da4784830b1df2022c04b801d0129025e125830b1df2155c2a98555012e38cc14a8e16812f3c441258f1500e63c04635830b1df2210c43383691e12025c2ab85530aaa14fc29e80fb1ca638845c986190892076207dd473081a086204bc5570aa6025c2988de7116202fe2069472812b155c2aa85310a6a025c05f8449012a08ec0498b8a817f2df40498aea812b14d427f85310ac20664207840d0bbe0f8c25f809503661a5a04bc5570aaa37bc14a8de280e70c2c77c824b1e223c542aa80731e121c54200852b10d2223c4658ec7010a0c9400e8df908de3802042c34f1be501ce045830b1df2092c1a88f1500e6113c2068f051dea0dc49998f0c80e70c2c77c85d71d8e01c4788860509f2448c232808b04963c542d083510ac2101c78280731a4e3a5401a8085081a112477a83711e1a1bd426b8ed302fa3afa042c0850c1213240af408b86163be41258f1106a23c54756806508023c2405f8f010bae13e476380fb0f661f1495d831b01163b4c340940f29424e94206844f0ac2025a045cf151d5a0d44788824b06163be403280bf1e02100478480fb0f72225427c824d0116154c1b08619036e397c71f856124ae2e640ecc093161506de27c85d704ba0cb207dd49324723a5415c84a503b23b4a05fc0370aa631ac07d8849108206dc74a87bd10aa0ae416582c5257a3b4c7748ee303be034c23680bf1e0a0dec36886d31e1a1bb42ff865703110dee2aa84e286170c2c788434f8aa615546fe846f1c05092e1bd8f0909123c4478a832b074603541258ef9199e0d3c240867926d1092e24485570c060fe41ed880711120ecc756951704963ba21d9c3db10421ef42d0824d106d0e8e782849b1d290e7e2ab855520050e0e1fc8ef886f73c5424b8f0486e315541de86d309ca2de21b4c4010a550d461e48f0d1e2a0edc2aa83c51dea3c145bc86d316f50d3e20689db0c1a333a1a2cec70c0e3be2196c5570aa632bc2248cca86571e1c780431f83d61c2a18ec44f113615842cb43178b360234914430b87f20192168c08d2666079c0f5900082e70f2422b415d80ce018425e86aa81db0ecc20c87f4804b00e407681ac802b50a46cb802501f203d40ae815707e600542b487f082bb0464012d3fb1b2e14d429f817302ba00542b493370ee20ddc1ba91d9061a3d4c0b2802d102a233c34080650f92317c230802482e74fec1688d9682bb01ac00ac00d2572005408e811f1b2e14d494c87e125060f3422884650ff900561ae8015007e365c9a4830a802b4ae408f8d97269205cc3c2806d075a01440ae8317298a15ec00a850b04bd0c5e6cb9349075a0574185c17304c10c06a1d825c85d7418403242e99fba0ef47f442d58036105402986bc85a314fc99b86ae8577063c0d540e5a7f60392153c10d108e1af214dc2fd0c8d0396686802d25724a649a48c57061a0d4c5e9835f01c90a56086840d082218c40af428b8b960232144c8bb00c909ee3ad8d4e83871cc42b182b90385096628c93bf04b238f20a4c18f029108f615582c31f8907961628fec832b324c64a8ff5192d064e01e94e0802f005c0c94065832a0c5403241d18a9208ba032c195265201920c9c02710d501960ca9349032600b403292dd194901960ca8d7f0eca4fec0c99379005a144c0ca934927f638340ca93491a9607440ca81931afe)) (q (ReplayFast.packedGroup 6 0x1e0238ef5000e007400780d1002600ec80481df005a021441087810f7a025475694bd015e163c7748f0d1dc60afc36c8308812b077c01c9277034a3c3416182051dc50216068801d003600ec06780558212491400a82d5089d004e1e280d0800f3a5402a801d0036004c0428153000e12f2042c01d2446004e00e800f00ee01e40c887f5239650fc0678f0100263b4a02acef5008f0154023801d001e3c040688f0d1e0a0ef45bc881110161ef440d80cf010a128c912820b1d2a3be43038ec717e654d431e822b1dd23ab434e94dc810b3c2478280551e1a0ef45bc880b1036007406780471e02006c92280851d2a160429240859e0a015478683bd16f2203442c85550932138202acf11008e3c04068800f0cea006c2d38387003a0154042944d189e536496683d326d1021600e8387001e19d41e48085012a511406c820f0d59025600e809500ee01e43fa40958036007401d800f0b4e0e1c62c85f9252e1b04a2d4085803600ec968818b0a4a488c0a98c59009a1dea02ac01d0792231c00784a30912006c00e803b0aa63afc784839f101a202c434881b019e49140a182a90a5a14bc1fa87191df23ba4208810909e5011e782801d001e011c245848f1d2a04ec78440478aaa011c420880910aa0e7c75f84e1003a0edc1de88c71e19011e00e8b59012900de0498064802747a4009401d9cfa015478880d1003a0edc73e8037008e02141a48097081e2c7a04bc0d1076e0d24372800f012e026478640978b4e19640c683890bf9021673e80851d5a007402381df257a1ecc3ba80d1076e022c77a839f1d7e07f404b8f0c81330edc068808b1dea025e1de8f0481171034029831c810b034473e801d006e011c1db800f159a3afc0428f0d0b723b1caa083a4810b080c9fa4047876e155c77c8383010a0f6c3018046806f007401b80d1076e1142042cef907060262023c819100e3ab44048889159a3afc1cf8ef5015e1c84786403781a200741db8e7d001e155c22b8047006e1224254853109463a540428f0116b2210c40d83db017e3be201bc01d1cfa003c04b853301163be41c180991d5a00dc33386750cee11d47694037801e00dc04d8ee88133155c1ed8807111220843de87890b46093495e8099051a48da045c53301a23c142b0800f081a103c27f8ef507a20ef478640378aae3be41ed88210f7a0e0c007824f0d7e3ab401b85a3035a022c1a691e6812f03447828561003a39f400785530a9a1c8c04282951e760e0c0c48df10d82137470340858aa615545c988b101262c02023c0d1076e005422b401d9e2239f400e8e950146034404b8047019203a422380851e0a03cc2a980cd0a72150c73186191cbd033673e801d1d2a028c0688097008e03240748447010a03cc1c18553019a38f4721853b0f3d033673e801d1d2a028c0688097008e03240748447010a03cc00780cd091e1514780872f025e059a079c143006a154c7018e0b0a7614e47078df31e22123c30d8f01011613e477c4085812e028c07483a101a2032473e801d008e3a5478495051e0a133c24c8f1108020212074c0c91cfa007406880a3012e011c74a85571bd2155c2a98e251e2210041c18f0909f214e47808e19091e3c12064ce7d003a03440518097008e155c2a9846908964cdc78880c91c4e379c30c8e28808f3a542ab855301d211a422580f316e2379c0a38f090a62378c075804681e7155c2a980f317022e1478884010c323c242998b8881e7003c2ab8147028a024c7848ee915e21cbc2738af481d3003c2ab855301d238945c18147028a3c24774872f0a9e3c142378b8f1e0103a6032801b088e003c2a980e9172e2e7c788840107061864784840f07c213fc5d187290e5e12fc77485ab1d5a0b245a940e9888e003c0a3814501263c247748b110e5e139c58a40978146034473e8555012e03ec2ab8555088a2dfc6f2809315d9025e05180d10aae154c2aa809701d2111429a8e2081d3154c2aa8e4f0a3a14ec223841a812f028c068801d1e12025c0b785570aaa11146f2815902d1032629a841c8147007474a8e7d019203a4784814701462d8a074c0c9003a3a5473e80e91e0a03cc07f8db71d2a2d8c0758d3881ff154c07f809316d203345b340ff8aa62b540668ad281e7154c2988b691b72024c56a40e9819239f45b58dbb01262b5a064c01d1d2a39f42a980c9002a374c6dd85391b8a3c14066c48f1e0213e41c18f1081933c2400e8e7d0aa605a409a8db90147100478840978a2a154c2aa841d1c9d022e5af8817282900760688e7d003a003c2a985550116025c25480c9081a10540518ead033201142d580cd1ba6373c1d583a902720354263815701fd03362548015072903262ab85531b82370c29a8db516ca024c56840a3814608ac00784a9003a103477c8f11006e1cf42ab817b02ea1ce42d1838307ae479c6db88210f121ef4a0a83430359028e00785570aa652c47568f11049a325c64c8c910a66112427840979cfa015602a8f08811739f41e2801c80ab3c442008064808f155c2a98d591aae2a9c6a28093169a14d478884011e11007677a80d1003a011c40887bd00aa3c42023c5570aaa0e7c1cc8ebf008e07f401e924a80ab003c08f8ee312aa3ab42d1802d063d00767888f0d16f21dd443e88110f7a16cc2cd801d1d5a093438581ef1721) (ReplayFast.packedGroup 6 0x425c109821111ae0c6c13182d702160bcc4118307296e110a051c8b7248a028c1a4807700f20e4c0ba40a3814e491403b8079072601ec037822b116e313c6a080cd0b4600ec2e0857f076e019400481eb034e1ecc3da87c50eee028c0bc8075100a05ec94180ea82f721fc85f914b042204ac131804b211905e60f5864f0ad60e3436c914e8147002405180f311ad05d61db80a70456313c922803b1fa601940048113079201d40f6864f071a44420b7d11f05863faa0b6c7011ef105a6846834b22950586a64805881f303e40ee415991ae09c20abc02d10f5054e006845682a3097400240358eae3cfc01a8fa281fb0ff40324049803603f425d80f70091053e3ac8ff10e39028637f8c7901410526439932681f7108407d4147896e07020a2c5a30ae105062ee857482771a3425d4139821654b2098c06100ce1802097c315000904b688c9115077e4472089c07d0169028e7ef8feb0c06028a058c5830af602c207dc4fd0bfe4672077c29f0cfe0a8a075c7ab12821efa067cdf30876186472140c5a57a4d641914059858a016205ac5d100c902c62fe93290bed01262a48334808f01242db81e101dd00de01d803f04c100760358005a7f600b400e8bbf003a00b4002828d14fd007601b8005003a0a3495c82fd25321dc4324802d0942173c18691ff1ea615945368a6f085229dc28a80650d7218b45e88a8506ae14cc53882db14f900de002801d051a4a6495c87710c9200b42ff8417011a1284539830d14de011c53b8431006e235453d40378d72136c1e0401d805a00dc5e2800517861d7494c8341002a29445d684c10d1602c491f8bbd00ca007415d40b1805a00dc5e28bc325722eb400a84c125320d0417e8005177203ac293873b0716053a01bc02d17864a6495c929706ae13040328bb1175a0c348648a51003a2ebc0a480fa800b00b4002800d17810016089830d019e044c1b693fb005a02d40068cd718e60c141aa84c106ae336464086b91502063c00285ff082e326c046860f008e22e46598791016210cc01b80c4800b00b405a800d02264fec067958f06aa1304540818f06da335c1ab8cd90eb231cc345834123fe3d4c2b284291966145403280b1012606ac6668587197603ac0024113805a003407fd2b919a1033e016800d2532334205ac00d005a02d4260929727f6335c6458cd9019e31cc325830d1901033e0168c8b016a130494b8cd927f6335c639864b1902006c4158c5f03a6123499a40b5801a4fec01684a119a200b4540818f1916050c95c9299061a1f241b28c812192019442680fa808f02d48ed80470ebd02d605a92970281011e2e18357008e4cb405ac1d703460cc41dd40478c22156c197838e8007000c07988d525ae16142e3857906c6490433d80cd019e0b841334003823e000c02383770eca153a023c11f02c60dba001c051007a01b408f8119003602d4023800302ba140c09e807706aa05b205ac11f023201440c980b505e6075205ac19300a200f408f801b04c602d4292822f067a060c134826f017a048c9fd837706de1a5496b87430eca15e42c185af0cb60cfc287924106ca09641f7822b01fe46bc8d39199219e46b433485a106f903fe17d82e115ee07b423540b5832604640288549016a048c46b40fb801a00b43b293671afe1e2a079c10b1ba103a60f582c327cd033e95c8bee819b0ddc3b2874727f60dbc0069335019a4c7424e92d7011a033c06ccc5f06a603e2067c57504ed033699a93fb06de003495c80cf01b20d4c0668327265a03a206cc3770e8e033c99a93fb06de036407980cda4b2033206cd33501b1033e99a836f001a317c1a983770eca4fec06c80cf01f311641cd884f0c960872079c121030e09d412881f281d349642e940d98aea147a067c3770e8e4fec95c836f001a15d406740d1a6664904217808c819f034499980cf00a20232068c1c308f24ebc0048305043e109473340cfa666094446b808c819b070c01682fe8193122437e88ce817f3cfc79782b71eb502be04a94e8814700b47dd8fdd02563ec204dd297014d026616181e4812b025439783571e65025604c882b012a4a5c0c980a305ca0bbc09040998cee0d6c15280d729961cac39280990fa2048204cc67706b60a9406b80270542026c2bd85ab013209742f0826b0261026e33b835b0542026c0cf812d0d61026e9fd809a81470d5ca05409b8e5e026c04c80c88137026c33b872f0146165435840a38136502c1ad8677054600640de83270e5e1cac35480990aca3cdc22e409b8cee2b04397872b015e026c04a82e505de0bb405f85a70d5216ac241920501464a5c04c82f9032603342b28184819b120c88c80cd1e8a13046498c6701d60652066c4cb1ef245ec7f282c3028e2d3c1d384c08147026c04a82ef05ca0d6c05140bf8e5e19dc35880bf015e026401688c901931f9c032409baa02026c33b88be817f0d6ca65869e815f1b3404a93a52426493c397867701be02bc2429147267102be33b872b0e4a4e9414886cd012a067c35484c32a51028ea65812081370d6c4154099a52e02641ad80a6813319dc94b8cc8812f0fb43fb404182320102003c0070f5902563958725031102463468288810b40b42e0833880ab4cb4230404781f21af200ec09101261302003c0071e09004e00d83c500760152007c00d0bfd))) (q (q (ReplayFast.packedGroup 6 0x1940b98019040a404410187e320c2015c0fe80270d1a02040438fe104e2097416188a4804f05cc00c806520c2540403580b107fa54641f594eb00be081400d84d5004e16f407640279b4a10940a08184803301940b9801b20c20ff405b80ad0032009c9fd84d329d60faca8c9397000a02ac10086dd023e08a407040ab82e6019483083fd016e02b401393fb09a60fac14986ad0042006c0ae80cf0a9e03242d380aa819f19bc00240c98a9e04ec3e940b7878e01a42fd85ff069254645a040ad85ba02b49fd8292815b05cc999806520c202b41b18623016e17b42f292e302a102de03281732666135402b84d307fa4184a7587e3076e006c0338061016e06bc01890110726021c0f18fe1046e00bc16193e70dae45bc8a587b302521dd42589164815b05cc99980650fc602b4025877902a102b63ef806502e60ff4830801b09a653ac05680b780ce06bc36e40ad89a601940b9862309aa006c80881e3005e1b5c28285a70be1015e0b9842d08720f1c9cb804b00ca01ac03387bf015a080402b862303c21f8a02bc01b085a10e403380ad00c20f1c0b9806b27f6134c18986dd016e22dc02b820c815b10e403083c7085a05cc00d80ad019205cc0329011087201ac3df8173085a0f1c9cb804b00ca079c31140ad887201ac3df806100ce05cc21683c7272e012c032801b01221aac01380ad05a24042064d44d015902ae0a0873e8143024416f4085987e0054596800525321dc4532818f06820d7c1a98c4717e2301c9fd802f0c962ff4186810b0aca048428a80e30141013e2a3825c80570244a7040238fde0192005c0ab004600ac0ff836f00462b3405582510056095c0ff92b92666463409585f10872002a015d333159a023401f93fb00da4d9c010804d06e600ac1b78251010900ae566803f00da01341b9804f00a60084920857d26ce4fec999808d023e00ac019808586a6212c07c402ba5320dd43a29369019230cc24386132365008e055803f0056095c129806b24824fec9b3806106de0dd42bc857d061a1d0c3a380db01a2076c139802301f1002e8d290a100164332015c0ab2666033c03593fb01a20184920857903b603d49b38085007e066400483cb01f64a641ba825f0e8613bc018865d02624b7419d86dd24a61e74378841100560a2207dc06b0156033c9fd80d100c249042bc81db26ce0d4c07c801701860bd403240f5a6ce0dbc1bb825106a61d1c13980f8819f02ac0359241061a048c079857d06de034c97f40ab815655348c6801d159a033a077c64f01d700b406340cfa57200b406384370c9e469422a8db12aa902261288088818f04bc07f40bb838605e4162817c813f063c04980ea80171814390800b111100963238315004a4fd4042c647062a0094186835d26aa024400a801b00ae114c04f80c7010a20a405d841110b610d43ce857d252e0b9a063c647061a024407a827d0a3d027e02b835d26aa005422980250c8e0c3418a8091013e06ec06385c2813f027c02b835d26aa00542298647062a0c3420f9297081202346d880f8818f0d749968175027e04d40b3409f80ae0d749aa801502e5015e3238315004a015c048835d25d60b8c3ff86f6804b191c18a805701220d749759355083e08ac00a8143003605ac171809f02b60474030815f0062031c06780bd252e0dd421684530e8a00249b48025263a127416940cf81220d7402b864702d60c549aa841f02aa033c0b18543263a1bda067c15501220d7402b92eb05c6191c186809f0036018401880c70456005406780ef0fd203ea077c091028600960e3927b0049033e0c0815501220d74323831526aa005494b80ef01f6033c26284b283030554048835d00ae4bac1718647062a0c3404f801b00c200c40639355083e08ac244818102c6024400a8143119e494c1438247004b3f84012904a830349ec349869c82c74a5c1bc415580ae0d741e48647062a0c349f99355002a023435a40fb86ba4d5412340f58472147a077c1c703b9015e323835d26aa107c0488015062a0c348f28457087203bc07a80fb00ae194c46a808c81df1ab41ae80ef053e060428b809f075903d615993f50491024608f80f506de058c0aa81fb0b820242014c82b074a4ca424f401f8052007a074c02d01d101ce25280728303060c199413d823e04f202cc0590ef9007e00f8180831308fc9364137876e234a011c023026d020e0ce808282fb0abc1638f9c82f33fb487e82ad038505d699685091b6100be00281751892310400a800d14ce2cbc622818f0eb61e341a68179185e00bc3398c0882f31d6c6208015165e299c0c787710b0e308c61e861910621e8a0bac589188104ae95c815281d7186413d407781464ca49fd807700ea04ac05480ea82570bf495c40eb88ae10e40c2916680ef068405380a300ea170411682fd00ee081c99484af0a824fec0a440778342029c05192450076170411684af095a01e403b872f27f635fc24e819a80eb313c051807500ca49141029329025603ac2e8412b8792044a03ac12b248a01e403b803b0dba44c403a80648257491403c80770dba04aa0b7d09f21964e0c8ca412b80ca172c05185d100d6089c075d34908ad028e053944d189e22dc922807900ee0e4c051816f00f601bc1158d41223e43147f592c1001207ac07491530f661ee409587c50fe6) (ReplayFast.packedGroup 6 0x7f413b40b980d6009a05bc4cd0d8e0912059c027040d02b696e82311d0e0dba053c00d014e4a6435a80ad061a01e49f9808c815b0dbc053c1dd001a029c002835f06a6213c05693fb073602cc1418acb0c962afc18692b9162102ce545864b15120c3495c8a96815b4fec1cd828d050233fc3258cf7061a4ae441a40a7801a4fec002835f01b20c3495c86b480430a7c15080212911029628f826d061d028e053809b045902861588fc4813722dc1ae812e811300348f2401b8036225a03ec01b016d01ce00d813a80db006c09e404d80361f92021c01b08e100de00d84ba806702145f28bf514aa2c8404f8be080630ba47f24027804e0dbc5669333011a009c018803f03fe163ca6293fb10c21ab42be83ad001a0dd494a800b0e8a190c9b48486804f4fec018803f159a009caa681ff266600cc356808d10960034079835306be03e2013c043266600c42ba8101007e006c00692b902420eb43fa8377020e1d1c01391e1011200fc01885752666003495c8101075a1fd4090810706ee1d1c01391e106ba1d940218457006e1274a0b807c806f1f4c07e4027803615e42d581b1282e115c4378026806300fc566811f0ce24ccc046800d006201b40da91f3046605c402682510afa09c41f280a28063017c338811f0b8200fc00d809b014203f417580730d1a00c41178419006e0eba050c11f0255026e023811f266602cc02f800d0122170400d9501257235fc22a8765015a0a2421385dd0a9d01a6034933d040d021e25380d501410116022802a8087095c04d8257254e07d4952857b0052010ca5e80a500160e4404388a7114a1a2c0ab40a584ae4f24953407780ee447a03fc6ff01e101f6059804680f7006c05388d9054d01c6096804680df19dc09c8120809710fc12e821b28a9011e0068047009601bc9d58c1080df4fec0238005009601bc52d8285179a4b749b3844c8097011c002806f27f604cc146807125ba4d9c0254071861a01bc14692b915ad01be01680c7008e304c9fd813325ba36749b38ddf00de4ae46eb406f9bba34fc325830d1b05011e994804680972adc56d8aa31586192c56e40479afe4d2496c93fb008e012c6eb8ad7050a3402025c76506a64de413f4047a69200b464c40398fda45f201bc02102220ec2011c1052311007e03893772a35006600c8023003e0022011c65f0c4e00dc8b580391eea012c03f804720964b64128916d217e16e4011404784c6434a01cc039062a012a01cc07f022a45ac88a81f1006e189c131904b00723f8420187b70faa0a3a01cd04b22d644540f8803700720b14155916f21e219dc8ea8627039a021201cc03d209645ac88a81f1006e00b42f987b30f8a00e40524037808e412c313804b003201fc03d81f9284644543378647257200dc12d83531aea0b1416182ab22de3f84a6590f0806f0064029904b00fe01bc89c80370e660af4087829d0e1101ee0238551009501be112825505d5011e025804725b1012e00480198032012c037916b0cbe189c04281ed05160fdc825406f8032012c006807f27f64d9c1cd931d109e1e64345916e80974ca402583152229012e17e92b900fe077c00c802d00d60dbc6bf93fb06a61d14023904b00fa012c03d8873019e4234965806f0542069c87887b305b2478c0b4407da2d602cc05c8dd8808f01fc1fb820304ae0944846916d22d63dd42dc90be803300640239397298a163c999857922de459c1e5813722d6197c31386d327f63772023c047003200fc05e928b0cbe01f205ec03f222a07c4945916a80fb189c04240478032080c8a58263003202cc8b585b303be07d48468f6123c621f418b916c804707d48464019a296006c016904b004600640ef805f008e45ac2cf80b300fa445405e8fe1031614948b391650db2051a05ed16b005a189c1c6407d805a45ac08f8627071a3f82023c019008e081488a40478032017c01182fd008d00e6131807f005a085c03e8038808f006c03f803b03fa005c08480bc807342fc45a9156803300348258039222a07ac04280190c4d00e6825916d0b46098c8a5802d023e3f8401c80e1008e4232070c023118a0c343aa4023a72e008c03f40cf8b4645b205cc6d922cd01fe067800503fa001441580cf040603841398277030e02e403f8205017b36c4131801b209642340ef91152a76452c7b087c323c61f743d980e91fc200f405e852521e20a648b240e1800a00b499480c7025e036e95c9554819f45b48b5865f01dd03267be864f1efd02de05b8030817b034c29080b78a92212a058c01b017a074413c40ad807a047c00d868d082208ba055c6110701028e06c81dc810f5564139407b8ed61d940a44079801a006203bc02d0ca2031a037c1610131015e9fd8057000a39246b293671c9601bc96e8da70c96390c9d58d8a80df015c0428afb0502039202bd3491c85013e2a4825c804f470c09b802d110a327200fd3290033007c00c83c92505008e0278064803f479495c80198032015c0b9801f000a0094013401f80760814052807d0046007c0b2836e803f080c01d8205014a01f48258023014e19bc2a5854f0b8201bc2d384a3003e179c03b406fa4f2080c03e904b00f601bc10281fd03be00b436581a70f661f140b78079078e05ea03cc54b00fa01e48b384eb27f635dc329402781464ccc8254019a7f6)) (q (ReplayFast.packedGroup 6 0x1d40198b448027004c05383150cde3172019c09f1a09008e67e9349014d007e0168c5c802f0ca4a4e93a6801b0b0c7eb4007801a008c0198017002a02e4003809d088a011c3b8805f01261594104800b00f24ae418a80a301a23e4c082808b02d9001e006805f000e015c00f80230ee2005c20280d91b2e02e428a853100ba052c09388630f5253b49f2401f8046004c0218bf500ee0a3400b40078046082400984890d5e1e3400b929925720d046cb8515001a01a4038807701c21d64a85835d06a602e4056818f26920c341b386ff024a01fc0588703014e02d462588a90182023c13180e7000e4634081801e801b008c00a8023002e0a3494c8013003a4d241a9800c80674a0c0114017802e082401140178046004c55a8017002a29242948aa4802f005c186803e802f010c52a80810f2a008c94c802325721e340218a55153e0c0c35c80810b9e00e4011877100262ad4019801706a62a8c0448aa1011a1bfc8ed80451552542c26e814e808b1dc42c3928308f605da021c315007f4ae40114039a9da008a00bc0810046004c55a875b002e3d4c5528aa70c320e5c3168aad0caa161c44c9459155100ce0168a6c804f0d4c96c80a68047008c01382fd006619bc6bc403380662d4c6a5807b155e0a1404f8ceb25ba34c2019c29b004f009c5f7807b051a2aba013c3150021008e0168c70802f4d0c06a401381964fec6c792df0a66008c222807925321cbc00b8061004e046c03582970026026c0058032802711941f380ab0025008e96f80790016363c86492990e5e1c9c03380230b2602f405482950065008e6c792df00ce01e400590c92532009c08d872f0a661d8c99b847f119e0194011812127f6042c02d8243287a02ec3c68b4f1552024c05b40239b1e4b7c94c802727f6047404d806500ce01e4005811b0e5e008c32285830b1603cc36740278072002e005802680734a641af8d8f25be01543a892990e5e552403c86ef00670194011c7cb0fee0bd408b87830045006e026825e802f002c00b82350de601ac066878c802f006c0088099005a1bcc3c685a5002207ac04c81a70f6a1ddc01c86d5002d006e2d2802d002207ac04c81a70f6a1ddc3dc8895003600cc8c5801103d6169401681a70f7222543da877700360712019c01101320b0200dc3b7002e1b542b99450802f0edc8c6864f0ad61b648c0400b819e1994021803f04be00cc00b800b06be01ac9fd801a807f00cc00b8251001601ac9b386c5003703cc00d4033823e01ac00b8045046619bc091800b003702943214017802e006c03080828037005c128803f00c20dbc00d84ef0e3d006e00b825100360dbc25780dd0dba09440359333014e4fec10a8269011a4a649b381230cb9006e1ef879d002e006c10d82a4802f03a400b879d00660d4c65b4033802e1e74021803f00d6018401b80730d9220cc1f980a6802f00cc00b807c806700cc03580a6806700fc01981f503621a0a019c06101ee00dc1f9833500661d44461407d80d615d4053806104ea05643a8930a802f00fc0ff80a701d6047c08e8061095e53142bc80430246002c96b807d002e11dc06180650af6025c36980b281d707fc9fd8123014a00ba074c04304bd03963268fe881b314fc06c85668067029c00b821711ad0036006803280af003402b4085801a0212071c00d01dd038600680ea8017003400540c7801a031a06dc00d02910366006872c81ab003412340d1801a13f2062c00d08e502e60068b54816b003469140ad801a34ca04ec00d1ab502060068ab080f700346ba4077801a35f203ac00d1a2901c600689a080d300344d24067801a114202fc00d1a9901760068d7080ab003420791230a66114a029c2610039013612d80438172029c129825710b615e42be8231015a0dd409187472a7d00a601884cb056e05fc2f190f88027019c030804d0dba56c4040801a802301e40088013016a447481781ed223e193c009865f010a081c028801900520edc0628f630086006403b911f205e07b41db80c51ec6044c327806500ea0fec1808d290dca0c942eb85f506d6015a014c071002740bc016911d03da447c3278029008e1dfc0298009040e01a430a805d2226101402a910f00ea004c04e807a80ab180c0f6802d08b61c82014c4f5223a0edc1e29111223216cca23838d10fa221c44188811fa61dd43de8895111a4af493b8f6300020e7425a84b7222e0d64a1f911b2242125c38a947d066d0046008911f005242cc01383b700aa07d41019081223a16d402f4055804e002499983ca80530064014901100c900a6129802900ed0046008863d0b82009c88f83c9223a0f1488885b3076e42cc02a908100bf090402f405580a207d42ba933511ad0046013911f22320f1488883c9223a01ac0538065221e190406891210022445c2eb84f900a9034601380cf80d64fd2065c11f2571020604086dc817b18941ec819680ff0d1c03f40b38b5213ea054c015015102c61a380ca814b077c068405f8b960c5a025c25d014a012a00ec12f000a4f2400680b100be20ac002802d257202f400e80b30c5e11740e7810d00920f3205ec02d018e017c644801d08ad02c6016800d01b6031a02fc005005a4ca406392b92aaa017c002882b030e02f202fc00525724ca401683cd007a01ac0fe805f016210dc22a8018817b) (q (ReplayFast.packedGroup 5 0x1c03580cc801b002c0068025116d003612e826106da0d4c3d08007061a0c5418c8061009607cc24e81db011a00bc178800d037d004e0248012802f098c036400180021a4200ac001099500360008116800b413c000c023002a001c00f80170002021c01e802b0952532c9ee80d3002a0084020818b0122006c92e81fa8003001c00a8079000244fc1648fe88003009c00b83b7000e0054006801100523fac07181a1000a193c042806301be035c0fc802100f21a740168fe51f623f8c190887d110e22043ba91e30f7a223425881a91fba00041e281cb00320b5ca1a940b1fbe06e40c48595029a015a014c1a100f21a7400a802d000e001416488130f6a1ddc8a0864f010a0c840fc9082804f00840138029008e01e40188315001100a602380790076005400382c9062a0882013c007002a00347e982c92219005e00b80238b82008600a81a100a5005e00a8021000d005600b811f002e170400a800700220aac1c28079007d005e00b809b0046068400b83b7002a01e434e802d000a00d40d487b50eee068434e8007000a1c6c42f864f010a0c840fc86f8802b009c08f8014804f009c04d8016804f008c0168005034200d4013802900f21a740d487b30f6a1f143ba91e30eee4fec057806b010a1fe401983b70bde189c064864f078a42548a887610962430c2e6917480670edc8c4917f212e0c8431383c522a612c41a581e922ed00a603c8033006e0382013c023076e00b4003800500220b0c04c8feb1e5e025433b85a30e161ed43bb8029264e3fa4013940680530edc3688079280e3fa2011c0230112011c00e8043023e001c0d08029001207e437c803904aa0ad400982651f760adc85640398046068408f80470112001c021801d04ba00e403240438046068400e80890086026c35b879328160c4435640438046007408f809b006f068435b924f095e233c02b8033800e03943278feb059e4632011c015002e4fec01b80330b221704011803f800e001400882ab21f643d47ad90f90db2193c0a2403780b2001a00bc015000e08f40084015834200fc08c8017002a007200bc0d3007a00ac01b81fb00a2005a01fc06f000e02640084039834200a405f83850e360fe41ff82b71fbe506c00c4033818a036a00fc1a1003d009e7f486d91fc9008e065815307f900860d08824801b0af400640158316013a002c1ed00f202349fd81df0342001405381eb002a004200fc01f05920bda00fc0a11fad005608f830d26ce4b740038021285e12747d44013814e4d2400f8027004600b4009803318ba031c6318a6b002a130404f8c528067029c011802d269200940098d19152e) (ReplayFast.packedGroup 2 0x74001804727f6000c000800f0012001a000c00b00f2000c0028001008d001618a8003025500060008004800f002c00a400380f24fec00c8011000e0034035806125720dbc1bb83530e8a000c04692cb0d35000e1bb87472572046400b80130005006608f800d801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30604 : (runProg 6 (evenMask 217) (s30604,get4 s30604 0) p30604).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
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
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 53] [30] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h34 h48 h68 h72 h76 h88 h90 h96 h98 h102 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s30604 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3598,(R (R Z7178 u34 34) u98 98),(R u1 Z3 1)⟩,⟨Z1011,Z4644,Z1011,Z1011⟩,⟨Z1944,Z5248,Z1944,Z1944⟩,⟨Z2699,(R Z5806 u102 102),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z233 65),Z3795,(R (R Z7333 u34 34) u98 98),(R u65 Z233 65)⟩,⟨(R u24 Z1188 24),(R Z4796 u72 72),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2131,Z5349,Z2131,Z2131⟩,⟨(R u113 Z2958 113),Z6065,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z512,(R (R Z4036 u48 48) u72 72),Z7617,Z512⟩,⟨Z1398,(R Z4889 u72 72),Z1398,Z1398⟩,⟨Z2330,(R Z5469 u48 48),Z2330,Z2330⟩,⟨(R u63 Z3140 63),(R (R Z6547 u34 34) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4354 u48 48),(R (R (R Z7762 u34 34) u98 98) u108 108),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5167,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2529 113),(R Z5613 u48 48),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3328,(R (R Z7000 u34 34) u98 98),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3670,Z7220,(R u65 Z25 65)⟩,⟨Z1070,(R Z4693 u48 48),Z1070,Z1070⟩,⟨Z2025,(R Z5282 u102 102),Z2025,Z2025⟩,⟨Z2775,Z5823,Z2775,Z2775⟩⟩,⟨⟨(R Z294 u72 72),Z3841,Z7382,(R Z294 u72 72)⟩,⟨(R Z1283 u90 90),(R (R Z4814 u72 72) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2162 u34 34),(R Z5383 u102 102),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2997,(R Z6164 u118 118),Z2997,Z2997⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z4160,(R (R Z7651 u34 34) u98 98),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1469,(R Z5059 u90 90),Z1469,Z1469⟩,⟨Z2358,(R Z5515 u90 90),Z2358,Z2358⟩,⟨Z3203,Z6628,Z3203,Z3203⟩⟩,⟨⟨Z864,(R Z4409 u90 90),(R Z7826 u108 108),Z864⟩,⟨Z1796,(R Z5188 u48 48),Z1796,Z1796⟩,⟨(R u49 Z2546 49),(R Z5677 u102 102),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3452,Z7042,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3699,Z7245,(R u65 Z66 65)⟩,⟨(R u24 Z1088 24),Z4732,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R Z2052 u48 48),(R Z5308 u48 48),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u127 Z2849 127),Z5845,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u24 Z356 24),Z3874,(R (R (R Z7448 u34 34) u98 98) u108 108),(R u24 Z356 24)⟩,⟨Z1301,(R Z4836 u72 72),Z1301,Z1301⟩,⟨Z2212,Z5403,Z2212,Z2212⟩,⟨(R u127 Z3050 127),(R (R Z6256 u34 34) u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z669,(R Z4220 u102 102),(R (R (R Z7695 u34 34) u98 98) u118 118),Z669⟩,⟨Z1500,Z5087,Z1500,Z1500⟩,⟨Z2390,(R Z5549 u90 90),Z2390,Z2390⟩,⟨(R u63 Z3247 63),Z6909,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z922,Z4488,Z922,Z922⟩,⟨(R Z1843 u4 4),Z5205,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u113 Z2632 113),Z5763,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3500,Z7095,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3739,(R Z7276 u118 118),(R u76 (R u68 Z176 68) 76)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z4777 u72 72),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2093,Z5325,Z2093,Z2093⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z5864 u48 48),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z455,(R Z3986 u72 72),Z7577,Z455⟩,⟨Z1369,(R (R Z4871 u72 72) u102 102),Z1369,Z1369⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z5421 u90 90),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3096,Z6452,Z3096,Z3096⟩⟩,⟨⟨Z715,Z4296,(R (R (R Z7746 u34 34) u98 98) u118 118),Z715⟩,⟨(R u96 Z1542 96),Z5137,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2494,(R Z5566 u90 90),Z2494,Z2494⟩,⟨(R u127 Z3292 127),Z6970,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u24 Z971 24),Z4588,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1911,(R Z5223 u90 90),Z1911,Z1911⟩,⟨Z2678,Z5788,Z2678,Z2678⟩,⟨Z3564,(R (R Z7130 u34 34) u98 98),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3644,Z7189,(R u1 Z7 1)⟩,⟨Z1023,(R Z4657 u48 48),Z1023,Z1023⟩,⟨Z2001,Z5256,Z2001,Z2001⟩,⟨(R u113 Z2738 113),(R Z5810 u102 102),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z244,Z3810,(R (R Z7353 u34 34) u98 98),Z244⟩,⟨(R u24 Z1195 24),(R Z4800 u72 72),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2136,(R Z5359 u48 48),Z2136,Z2136⟩,⟨Z2977,(R Z6096 u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4044 u72 72),Z7631,(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1420 u12 12) u32 32),(R (R Z4894 u48 48) u72 72),(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨Z2341,(R Z5479 u102 102),Z2341,Z2341⟩,⟨(R u127 Z3154 127),(R (R Z6555 u34 34) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4364,(R (R (R Z7766 u34 34) u98 98) u118 118),(R u79 Z753 79)⟩,⟨Z1770,Z5171,Z1770,Z1770⟩,⟨(R u113 Z2533 113),Z5632,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3380,Z7010,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3682,(R Z7225 u118 118),(R u65 Z29 65)⟩,⟨Z1075,Z4704,Z1075,Z1075⟩,⟨Z2030,Z5292,Z2030,Z2030⟩,⟨Z2779,Z5831,Z2779,Z2779⟩⟩,⟨⟨(R Z298 u102 102),Z3847,(R Z7397 u118 118),(R Z298 u102 102)⟩,⟨Z1289,(R (R Z4819 u72 72) u90 90),Z1289,Z1289⟩,⟨Z2181,(R Z5388 u102 102),Z2181,Z2181⟩,⟨Z3008,Z6188,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z630 15),(R Z4175 u48 48),(R Z7671 u118 118),(R u15 Z630 15)⟩,⟨Z1479,(R Z5064 u102 102),Z1479,Z1479⟩,⟨Z2368,(R Z5524 u90 90),Z2368,Z2368⟩,⟨Z3215,(R Z6688 u108 108),Z3215,Z3215⟩⟩,⟨⟨Z887,(R Z4420 u90 90),Z7839,Z887⟩,⟨Z1808,Z5192,Z1808,Z1808⟩,⟨(R u113 Z2571 113),Z5691,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3458,Z7050,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3706,(R (R Z7249 u34 34) u98 98),(R u1 Z104 1)⟩,⟨(R u24 Z1092 24),(R (R Z4754 u72 72) u90 90),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2064,Z5312,Z2064,Z2064⟩,⟨Z2859,Z5850,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z414 1),Z3879,Z7471,(R u1 Z414 1)⟩,⟨Z1305,(R (R Z4845 u48 48) u72 72),Z1305,Z1305⟩,⟨Z2231,Z5407,Z2231,Z2231⟩,⟨(R u127 Z3061 127),(R (R Z6312 u34 34) u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z692,Z4242,(R (R Z7733 u34 34) u98 98),Z692⟩,⟨Z1517,(R Z5103 u90 90),Z1517,Z1517⟩,⟨Z2397,(R (R Z5554 u90 90) u102 102),Z2397,Z2397⟩,⟨(R u127 Z3251 127),(R Z6915 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z940,Z4502,Z940,Z940⟩,⟨(R u68 Z1863 68),Z5209,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u113 Z2636 113),Z5772,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3521,Z7100,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3746,(R (R Z7285 u108 108) u118 118),(R u68 Z183 68)⟩,⟨Z1167,(R Z4783 u72 72),Z1167,Z1167⟩,⟨Z2107,(R (R Z5331 u90 90) u102 102),Z2107,Z2107⟩,⟨(R u49 Z2920 49),(R Z5870 u48 48),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z476,(R (R Z3996 u72 72) u90 90),(R Z7586 u118 118),Z476⟩,⟨Z1376,(R (R Z4875 u72 72) u102 102),Z1376,Z1376⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z5425 u90 90),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3108,(R (R Z6495 u34 34) u98 98),Z3108,Z3108⟩⟩,⟨⟨(R Z719 u80 80),(R Z4300 u48 48),(R (R Z7750 u34 34) u98 98),(R Z719 u80 80)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5152,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2505 u80 80) u108 108),(R (R Z5573 u48 48) u90 90),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨(R u127 Z3296 127),(R Z6980 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u24 Z977 24),(R Z4604 u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z1919 u102 102),(R Z5228 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2684,(R (R Z5792 u48 48) u102 102),Z2684,Z2684⟩,⟨Z3574,(R (R Z7134 u34 34) u98 98),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,Z7195,(R u1 Z15 1)⟩,⟨Z1046,Z4668,Z1046,Z1046⟩,⟨Z2007,(R Z5273 u48 48),Z2007,Z2007⟩,⟨(R u113 Z2745 113),(R Z5814 u102 102),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z261,Z3816,(R (R (R Z7357 u34 34) u98 98) u108 108),Z261⟩,⟨(R (R u24 Z1208 24) u32 32),(R Z4805 u72 72),(R (R u24 Z1208 24) u32 32),(R (R u24 Z1208 24) u32 32)⟩,⟨Z2142,Z5374,Z2142,Z2142⟩,⟨Z2984,Z6127,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z551 79),Z4124,(R (R Z7643 u34 34) u98 98),(R u79 Z551 79)⟩,⟨(R u76 Z1428 76),(R (R Z4898 u48 48) u72 72),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2345,Z5493,Z2345,Z2345⟩,⟨Z3175,(R (R (R Z6563 u34 34) u98 98) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4376 u90 90),(R Z7788 u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1774,Z5177,Z1774,Z1774⟩,⟨(R u113 Z2537 113),(R Z5639 u48 48),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3397,(R Z7030 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3688,Z7231,(R u65 Z34 65)⟩,⟨(R u24 Z1079 24),(R Z4716 u48 48),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2036,Z5297,Z2036,Z2036⟩,⟨(R u63 Z2823 63),Z5836,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3859,Z7422,(R u15 Z309 15)⟩,⟨Z1293,(R (R Z4823 u72 72) u90 90),Z1293,Z1293⟩,⟨(R Z2187 u98 98),(R Z5393 u48 48),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z3015 u90 90),Z6200,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z646 79),Z4188,(R Z7685 u118 118),(R u79 Z646 79)⟩,⟨Z1483,Z5072,Z1483,Z1483⟩,⟨Z2375,(R (R Z5528 u48 48) u90 90),Z2375,Z2375⟩,⟨(R Z3224 u118 118),Z6893,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z903,(R Z4456 u48 48),(R (R Z7846 u108 108) u118 118),Z903⟩,⟨Z1814,Z5196,Z1814,Z1814⟩,⟨(R u49 Z2595 49),(R Z5703 u48 48),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3467,(R (R Z7058 u34 34) u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3722,(R (R Z7254 u34 34) u98 98),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1107,(R Z4768 u72 72),Z1107,Z1107⟩,⟨(R (R Z2079 u72 72) u102 102),Z5317,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u24 Z2875 24),Z5854,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z437 65),Z3883,(R Z7486 u118 118),(R u65 Z437 65)⟩,⟨Z1310,(R Z4860 u72 72),Z1310,Z1310⟩,⟨(R Z2238 u108 108),(R Z5412 u48 48),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3071,Z6407,Z3071,Z3071⟩⟩,⟨⟨Z697,Z4252,(R (R Z7738 u34 34) u98 98),Z697⟩,⟨Z1525,(R Z5110 u90 90),Z1525,Z1525⟩,⟨Z2401,(R (R Z5558 u90 90) u102 102),Z2401,Z2401⟩,⟨(R u127 Z3257 127),(R Z6930 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z950,(R Z4556 u102 102),Z950,Z950⟩,⟨Z1885,Z5214,Z1885,Z1885⟩,⟨Z2666,Z5777,Z2666,Z2666⟩,⟨Z3536,Z7106,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3763,(R Z7290 u118 118),(R u1 Z200 1)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4787 u72 72),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2112,(R (R Z5336 u48 48) u90 90),Z2112,Z2112⟩,⟨(R u113 Z2940 113),Z6036,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4004 u72 72),(R (R Z7590 u34 34) u98 98),(R Z483 u12 12)⟩,⟨Z1387,(R Z4880 u72 72),Z1387,Z1387⟩,⟨Z2317,(R Z5434 u102 102),Z2317,Z2317⟩,⟨(R Z3120 u108 108),Z6519,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z726 15),Z4312,(R (R (R Z7754 u34 34) u98 98) u108 108),(R u15 Z726 15)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R Z5157 u102 102),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u49 Z2514 49),(R Z5578 u90 90),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R Z6992 u34 34) u98 98),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u24 Z988 24),(R Z4616 u102 102),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1927,(R Z5232 u90 90),Z1927,Z1927⟩,⟨Z2691,(R Z5797 u102 102),Z2691,Z2691⟩,⟨Z3579,Z7144,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,Z7215,(R u65 Z21 65)⟩,⟨Z1053,(R Z4680 u48 48),Z1053,Z1053⟩,⟨Z2016,(R Z5277 u102 102),Z2016,Z2016⟩,⟨Z2767,(R Z5819 u48 48),Z2767,Z2767⟩⟩,⟨⟨Z270,Z3827,(R (R Z7361 u34 34) u98 98),Z270⟩,⟨Z1259,(R Z4810 u72 72),Z1259,Z1259⟩,⟨Z2149,(R Z5378 u48 48),Z2149,Z2149⟩,⟨Z2990,Z6140,Z2990,Z2990⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z4136 u90 90),(R (R (R Z7647 u34 34) u98 98) u108 108),(R u76 (R u68 Z593 68) 76)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z4902 u72 72),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2354,(R Z5505 u48 48),Z2354,Z2354⟩,⟨Z3197,Z6600,Z3197,Z3197⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4396 u90 90),(R Z7808 u108 108),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1787,Z5184,Z1787,Z1787⟩,⟨Z2541,Z5650,Z2541,Z2541⟩,⟨Z3417,Z7037,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3692,(R Z7236 u118 118),(R u1 Z43 1)⟩,⟨Z1083,Z4724,Z1083,Z1083⟩,⟨Z2043,Z5302,Z2043,Z2043⟩,⟨(R u127 Z2840 127),Z5841,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3863,(R (R Z7434 u34 34) u98 98),(R u79 Z343 79)⟩,⟨Z1297,(R (R Z4829 u72 72) u102 102),Z1297,Z1297⟩,⟨Z2192,(R Z5399 u48 48),Z2192,Z2192⟩,⟨(R u63 Z3025 63),(R Z6216 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4198 u90 90),(R (R Z7690 u34 34) u98 98),(R u79 Z657 79)⟩,⟨(R Z1495 u95 95),Z5082,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2381,(R (R Z5542 u90 90) u102 102),Z2381,Z2381⟩,⟨(R u63 Z3235 63),Z6904,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z913,Z4468,(R Z7851 u118 118),Z913⟩,⟨Z1823,Z5201,Z1823,Z1823⟩,⟨(R u113 Z2621 113),(R Z5756 u102 102),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3493,Z7069,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3729,(R Z7263 u118 118),(R u65 Z128 65)⟩,⟨(R Z1123 u88 88),(R Z4772 u72 72),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2083,Z5321,Z2083,Z2083⟩,⟨Z2902,(R Z5859 u48 48),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z447 65),Z3915,Z7569,(R u65 Z447 65)⟩,⟨Z1343,(R Z4865 u72 72),Z1343,Z1343⟩,⟨Z2245,Z5416,Z2245,Z2245⟩,⟨Z3091,Z6428,Z3091,Z3091⟩⟩,⟨⟨Z705,Z4264,(R (R Z7742 u34 34) u98 98),Z705⟩,⟨Z1534,(R Z5114 u90 90),Z1534,Z1534⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5562 u48 48) u90 90),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),(R Z6944 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z966,Z4572,Z966,Z966⟩,⟨Z1893,Z5219,Z1893,Z1893⟩,⟨Z2670,(R Z5784 u48 48),Z2670,Z2670⟩,⟨Z3553,Z7121,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3773,(R (R Z7322 u34 34) u98 98),(R u65 Z225 65)⟩,⟨(R Z1181 u95 95),(R Z4792 u72 72),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2119,Z5342,Z2119,Z2119⟩,⟨(R u113 Z2952 113),Z6056,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4024 u72 72),(R (R Z7594 u34 34) u98 98),(R u76 Z496 76)⟩,⟨(R Z1392 u95 95),(R (R Z4885 u48 48) u72 72),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2326,(R Z5445 u102 102),Z2326,Z2326⟩,⟨Z3124,(R (R Z6539 u34 34) u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z732 15),Z4322,(R (R Z7758 u34 34) u98 98),(R u15 Z732 15)⟩,⟨Z1659,(R Z5163 u102 102),Z1659,Z1659⟩,⟨(R u113 Z2525 113),(R (R Z5583 u48 48) u90 90),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,(R (R (R Z6996 u34 34) u98 98) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u68 Z1004 68),Z4632,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1934,(R Z5238 u102 102),Z1934,Z1934⟩,⟨Z2695,(R Z5801 u102 102),Z2695,Z2695⟩,⟨Z3591,Z7171,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R Z7183 u108 108),(R u1 Z4 1)⟩,⟨(R u68 Z1012 68),Z4648,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1950 u34 34),(R Z5249 u102 102),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u49 Z2706 49),(R (R Z5807 u48 48) u102 102),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3797,(R (R Z7343 u34 34) u98 98),(R u65 Z237 65)⟩,⟨(R u24 Z1189 24),(R Z4797 u72 72),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2133,Z5350,Z2133,Z2133⟩,⟨Z2961,Z6072,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z529 15),(R Z4038 u72 72),Z7622,(R u15 Z529 15)⟩,⟨Z1403,(R (R Z4890 u48 48) u72 72),Z1403,Z1403⟩,⟨Z2331,Z5470,Z2331,Z2331⟩,⟨(R u127 Z3151 127),(R (R Z6548 u34 34) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4358,(R (R Z7763 u34 34) u98 98),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5168 u48 48),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2530 113),Z5614,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3345,Z7001,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3672,Z7221,(R u65 Z26 65)⟩,⟨Z1071,(R Z4694 u48 48),Z1071,Z1071⟩,⟨Z2027,(R Z5283 u102 102),Z2027,Z2027⟩,⟨Z2776,(R Z5824 u48 48),Z2776,Z2776⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3842,(R Z7389 u108 108),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1285 u90 90),(R (R Z4816 u72 72) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2168,(R Z5384 u102 102),Z2168,Z2168⟩,⟨Z3002,Z6168,Z3002,Z3002⟩⟩,⟨⟨Z618,Z4164,(R Z7668 u108 108),Z618⟩,⟨Z1470,Z5060,Z1470,Z1470⟩,⟨Z2365,(R Z5518 u90 90),Z2365,Z2365⟩,⟨Z3209,Z6652,Z3209,Z3209⟩⟩,⟨⟨Z875,(R Z4410 u90 90),(R Z7830 u118 118),Z875⟩,⟨Z1797,(R Z5189 u48 48),Z1797,Z1797⟩,⟨(R u49 Z2548 49),(R Z5678 u102 102),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3454,(R (R Z7043 u34 34) u98 98),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3701,(R Z7246 u118 118),(R u65 Z67 65)⟩,⟨(R u24 Z1089 24),(R Z4751 u72 72),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2053,(R Z5309 u48 48),Z2053,Z2053⟩,⟨(R u127 Z2850 127),(R Z5847 u48 48),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u24 Z369 24),Z3875,(R (R Z7450 u34 34) u98 98),(R u24 Z369 24)⟩,⟨Z1302,(R Z4839 u72 72),Z1302,Z1302⟩,⟨Z2214,(R Z5404 u48 48),Z2214,Z2214⟩,⟨(R u127 Z3051 127),Z6292,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z671,Z4228,(R (R Z7696 u34 34) u98 98),Z671⟩,⟨Z1506,(R Z5088 u90 90),Z1506,Z1506⟩,⟨Z2393,(R Z5550 u90 90),Z2393,Z2393⟩,⟨(R u127 Z3248 127),Z6910,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z925,Z4492,Z925,Z925⟩,⟨(R (R Z1844 u4 4) u34 34),Z5206,(R (R Z1844 u4 4) u34 34),(R (R Z1844 u4 4) u34 34)⟩,⟨(R u113 Z2633 113),(R Z5764 u48 48),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3503,Z7096,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3741,Z7277,(R u68 Z177 68)⟩,⟨Z1129,(R (R Z4780 u48 48) u72 72),Z1129,Z1129⟩,⟨Z2095,Z5326,Z2095,Z2095⟩,⟨(R Z2910 u88 88),(R Z5865 u48 48),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z459,(R Z3988 u72 72),(R (R Z7578 u34 34) u98 98),Z459⟩,⟨Z1370,(R (R (R Z4872 u48 48) u72 72) u102 102),Z1370,Z1370⟩,⟨(R (R Z2265 u12 12) u48 48),(R (R Z5422 u90 90) u102 102),(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨Z3097,(R (R Z6455 u34 34) u98 98),Z3097,Z3097⟩⟩,⟨⟨Z716,(R Z4297 u48 48),(R (R Z7747 u34 34) u98 98),Z716⟩,⟨Z1546,(R Z5148 u102 102),Z1546,Z1546⟩,⟨(R (R Z2502 u80 80) u108 108),(R (R Z5568 u48 48) u90 90),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨(R u127 Z3293 127),(R (R Z6972 u34 34) u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z972,(R Z4592 u102 102),Z972,Z972⟩,⟨Z1912,(R Z5225 u90 90),Z1912,Z1912⟩,⟨Z2679,(R Z5789 u102 102),Z2679,Z2679⟩,⟨Z3566,(R (R Z7131 u34 34) u98 98),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3645,Z7190,(R u1 Z8 1)⟩,⟨Z1025,(R Z4658 u48 48),Z1025,Z1025⟩,⟨Z2002,Z5257,Z2002,Z2002⟩,⟨(R u113 Z2739 113),(R (R Z5811 u48 48) u102 102),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z247,Z3811,(R (R Z7354 u34 34) u98 98),Z247⟩,⟨(R u24 Z1198 24),(R Z4801 u72 72),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2137,Z5360,Z2137,Z2137⟩,⟨Z2978,Z6100,Z2978,Z2978⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4046 u72 72),(R Z7632 u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u96 Z1425 96),(R Z4895 u72 72),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2342,(R Z5480 u102 102),Z2342,Z2342⟩,⟨(R u127 Z3162 127),(R (R Z6556 u34 34) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4366,(R (R Z7767 u34 34) u98 98),(R u79 Z755 79)⟩,⟨Z1771,Z5172,Z1771,Z1771⟩,⟨(R u113 Z2534 113),Z5635,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3392,(R Z7020 u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3683,Z7226,(R u65 Z30 65)⟩,⟨Z1076,Z4708,Z1076,Z1076⟩,⟨Z2031,(R Z5294 u48 48),Z2031,Z2031⟩,⟨Z2806,(R Z5832 u48 48),Z2806,Z2806⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3848,Z7411,(R (R Z299 u72 72) u102 102)⟩,⟨Z1290,(R (R Z4820 u72 72) u90 90),Z1290,Z1290⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z5389 u102 102),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3012,Z6192,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z632 15),(R Z4176 u48 48),Z7672,(R u15 Z632 15)⟩,⟨Z1480,(R Z5069 u48 48),Z1480,Z1480⟩,⟨(R Z2369 u48 48),(R Z5525 u90 90),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3216,(R Z6712 u118 118),Z3216,Z3216⟩⟩,⟨⟨Z888,Z4424,Z7841,Z888⟩,⟨Z1809,Z5193,Z1809,Z1809⟩,⟨(R u113 Z2576 113),Z5692,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3460,(R Z7051 u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3713,(R (R Z7250 u34 34) u98 98),(R Z113 u4 4)⟩,⟨Z1094,(R Z4761 u72 72),Z1094,Z1094⟩,⟨Z2073,(R Z5313 u90 90),Z2073,Z2073⟩,⟨Z2860,Z5851,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z415 1),Z3880,(R Z7472 u118 118),(R u1 Z415 1)⟩,⟨Z1306,(R Z4846 u72 72),Z1306,Z1306⟩,⟨Z2235,(R Z5408 u48 48),Z2235,Z2235⟩,⟨(R u127 Z3062 127),Z6320,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z694,Z4244,(R (R Z7734 u34 34) u98 98),Z694⟩,⟨Z1518,(R (R Z5106 u90 90) u102 102),Z1518,Z1518⟩,⟨(R Z2398 u102 102),(R (R (R Z5555 u48 48) u90 90) u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3253 127),Z6916,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z941,Z4504,Z941,Z941⟩,⟨(R (R Z1865 u98 98) u108 108),Z5210,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2647,Z5773,Z2647,Z2647⟩,⟨Z3522,Z7101,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3747,(R Z7286 u108 108),(R u76 (R u68 Z187 68) 76)⟩,⟨Z1168,(R Z4784 u72 72),Z1168,Z1168⟩,⟨Z2108,(R Z5332 u90 90),Z2108,Z2108⟩,⟨(R u49 Z2921 49),Z5872,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z478,(R Z3998 u72 72),Z7587,Z478⟩,⟨Z1381,(R Z4876 u72 72),Z1381,Z1381⟩,⟨Z2295,(R (R Z5427 u48 48) u90 90),Z2295,Z2295⟩,⟨Z3112,(R (R Z6496 u34 34) u98 98),Z3112,Z3112⟩⟩,⟨⟨(R Z720 u80 80),Z4302,(R (R Z7751 u34 34) u98 98),(R Z720 u80 80)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5153 u48 48),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2509 49),(R Z5574 u90 90),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z6981,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u24 Z981 24),(R (R Z4606 u48 48) u102 102),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R Z1920 u102 102),(R Z5229 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2685,(R Z5794 u102 102),Z2685,Z2685⟩,⟨Z3575,(R (R (R Z7135 u34 34) u98 98) u118 118),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3652,(R Z7197 u108 108),(R u1 Z18 1)⟩,⟨Z1048,Z4672,Z1048,Z1048⟩,⟨Z2009,Z5274,Z2009,Z2009⟩,⟨(R Z2750 u118 118),(R Z5815 u102 102),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z262,Z3817,(R (R Z7358 u34 34) u98 98),Z262⟩,⟨Z1235,(R Z4806 u72 72),Z1235,Z1235⟩,⟨Z2143,Z5375,Z2143,Z2143⟩,⟨Z2986,Z6128,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z555 79),Z4128,(R (R Z7644 u34 34) u98 98),(R u79 Z555 79)⟩,⟨(R u76 Z1430 76),(R (R Z4899 u48 48) u72 72),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2347,(R Z5499 u48 48),Z2347,Z2347⟩,⟨Z3177,(R (R (R Z6564 u34 34) u98 98) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4384 u90 90),(R Z7794 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1782,Z5178,Z1782,Z1782⟩,⟨(R u113 Z2538 113),(R Z5643 u48 48),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3399,(R Z7034 u118 118),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z35,Z3689,(R Z7233 u108 108),Z35⟩,⟨(R u24 Z1080 24),(R Z4720 u48 48),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2037,(R Z5299 u48 48),Z2037,Z2037⟩,⟨(R u63 Z2826 63),Z5838,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3860,(R (R Z7424 u34 34) u98 98),(R u15 Z320 15)⟩,⟨Z1294,(R (R Z4824 u72 72) u90 90),Z1294,Z1294⟩,⟨(R (R Z2188 u98 98) u108 108),Z5394,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R Z3016 u90 90),Z6204,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z647 79),Z4190,Z7686,(R u79 Z647 79)⟩,⟨Z1490,Z5073,Z1490,Z1490⟩,⟨Z2377,(R Z5529 u90 90),Z2377,Z2377⟩,⟨(R Z3225 u118 118),(R Z6899 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z909,Z4458,(R Z7847 u108 108),Z909⟩,⟨Z1815,Z5198,Z1815,Z1815⟩,⟨(R u49 Z2597 49),Z5705,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3488,Z7065,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3725,(R (R (R Z7255 u34 34) u98 98) u118 118),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1108,(R Z4769 u72 72),Z1108,Z1108⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z5318 u102 102),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u24 Z2878 24),Z5856,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z440 65),Z3884,(R Z7488 u118 118),(R u65 Z440 65)⟩,⟨Z1311,(R Z4861 u72 72),Z1311,Z1311⟩,⟨(R Z2240 u108 108),(R Z5413 u48 48),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3085,(R (R Z6411 u34 34) u98 98),Z3085,Z3085⟩⟩,⟨⟨Z702,Z4254,(R (R (R Z7739 u34 34) u98 98) u118 118),Z702⟩,⟨(R u96 Z1528 96),(R (R Z5111 u48 48) u90 90),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5559 u90 90),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3258 127),Z6933,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z960,Z4560,Z960,Z960⟩,⟨Z1886,Z5215,Z1886,Z1886⟩,⟨Z2667,(R Z5779 u48 48),Z2667,Z2667⟩,⟨Z3546,(R (R Z7108 u34 34) u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3765,Z7291,(R u1 Z201 1)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4789 u72 72),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2113,(R Z5337 u90 90),Z2113,Z2113⟩,⟨(R u113 Z2943 113),Z6040,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z484,(R Z4012 u72 72),(R (R Z7591 u34 34) u98 98),Z484⟩,⟨(R Z1388 u95 95),(R Z4881 u72 72),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2318,Z5436,Z2318,Z2318⟩,⟨(R Z3121 u108 108),Z6532,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4314 u90 90),(R (R Z7755 u34 34) u98 98),(R u15 Z727 15)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),(R Z5158 u102 102),(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u49 Z2515 49),(R Z5580 u90 90),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,(R (R Z6993 u34 34) u98 98),Z3317,Z3317⟩⟩,⟨⟨Z998,(R Z4620 u102 102),Z998,Z998⟩,⟨Z1928,(R Z5233 u90 90),Z1928,Z1928⟩,⟨Z2692,(R (R Z5798 u48 48) u102 102),Z2692,Z2692⟩,⟨Z3585,Z7157,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,Z7216,(R u65 Z22 65)⟩,⟨Z1057,Z4684,Z1057,Z1057⟩,⟨Z2019,(R Z5278 u102 102),Z2019,Z2019⟩,⟨Z2768,Z5820,Z2768,Z2768⟩⟩,⟨⟨Z272,Z3829,Z7374,Z272⟩,⟨Z1260,(R Z4811 u72 72),Z1260,Z1260⟩,⟨Z2152,Z5379,Z2152,Z2152⟩,⟨Z2991,Z6148,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z594 76),Z4140,(R (R Z7648 u34 34) u98 98),(R u76 Z594 76)⟩,⟨Z1447,(R Z4903 u72 72),Z1447,Z1447⟩,⟨Z2355,Z5506,Z2355,Z2355⟩,⟨Z3199,Z6608,Z3199,Z3199⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4400 u90 90),Z7816,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1788,Z5185,Z1788,Z1788⟩,⟨(R u49 Z2542 49),(R Z5668 u48 48),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3418,Z7038,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3694,Z7237,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1085,Z4726,Z1085,Z1085⟩,⟨Z2046,(R Z5303 u48 48),Z2046,Z2046⟩,⟨(R u127 Z2841 127),Z5842,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3866,(R Z7442 u118 118),(R u79 Z344 79)⟩,⟨Z1298,(R Z4831 u72 72),Z1298,Z1298⟩,⟨Z2193,Z5400,Z2193,Z2193⟩,⟨(R u63 Z3037 63),(R Z6228 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4204,(R (R Z7691 u34 34) u98 98),(R u79 Z658 79)⟩,⟨(R Z1496 u95 95),(R Z5084 u48 48),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2384,(R Z5544 u90 90),Z2384,Z2384⟩,⟨(R u63 Z3237 63),Z6905,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z914 u90 90),Z4476,(R Z7852 u118 118),(R Z914 u90 90)⟩,⟨Z1824,Z5202,Z1824,Z1824⟩,⟨(R u113 Z2622 113),(R (R Z5757 u48 48) u102 102),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3495,(R (R Z7072 u34 34) u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3732,Z7264,(R u65 Z129 65)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z4774 u72 72),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2084,Z5322,Z2084,Z2084⟩,⟨(R Z2906 u118 118),Z5860,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u65 Z449 65),(R Z3980 u72 72),Z7571,(R u65 Z449 65)⟩,⟨Z1363,(R Z4866 u72 72),Z1363,Z1363⟩,⟨Z2250,Z5417,Z2250,Z2250⟩,⟨Z3093,Z6435,Z3093,Z3093⟩⟩,⟨⟨Z706,Z4268,(R (R (R Z7743 u34 34) u98 98) u108 108),Z706⟩,⟨Z1535,Z5124,Z1535,Z1535⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5563 u90 90),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),(R (R Z6961 u34 34) u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z967,(R Z4574 u48 48),Z967,Z967⟩,⟨Z1894,Z5220,Z1894,Z1894⟩,⟨Z2671,(R Z5785 u48 48),Z2671,Z2671⟩,⟨Z3557,Z7127,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3774,Z7329,(R u65 Z226 65)⟩,⟨(R u24 Z1183 24),(R Z4793 u72 72),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2121,(R Z5343 u102 102),Z2121,Z2121⟩,⟨(R u113 Z2953 113),Z6060,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4028 u72 72),(R (R (R Z7595 u34 34) u98 98) u118 118),(R u76 Z498 76)⟩,⟨(R Z1393 u95 95),(R Z4886 u72 72),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2327,Z5447,Z2327,Z2327⟩,⟨(R u63 Z3125 63),(R (R Z6540 u34 34) u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4336 u102 102),(R (R (R Z7759 u34 34) u98 98) u108 108),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5164 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2526 113),(R Z5584 u90 90),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,(R (R Z6997 u34 34) u98 98),Z3325,Z3325⟩⟩,⟨⟨Z1005,(R Z4634 u48 48),Z1005,Z1005⟩,⟨Z1938,(R Z5243 u48 48),Z1938,Z1938⟩,⟨Z2696,(R Z5802 u102 102),Z2696,Z2696⟩,⟨Z3593,(R Z7172 u118 118),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R Z7186 u118 118),(R u1 Z5 1)⟩,⟨(R u68 Z1016 68),Z4652,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1977,(R Z5254 u48 48),Z1977,Z1977⟩,⟨(R u49 Z2707 49),(R Z5808 u102 102),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3799,(R Z7351 u118 118),(R u65 Z238 65)⟩,⟨(R u24 Z1192 24),(R Z4798 u72 72),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2134,(R Z5354 u102 102),Z2134,Z2134⟩,⟨Z2965,Z6080,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z531 15),(R Z4040 u72 72),Z7627,(R u15 Z531 15)⟩,⟨Z1409,(R Z4892 u72 72),Z1409,Z1409⟩,⟨Z2338,(R (R Z5477 u48 48) u102 102),Z2338,Z2338⟩,⟨(R u127 Z3152 127),(R (R (R Z6551 u34 34) u98 98) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4360,(R (R (R Z7764 u34 34) u98 98) u118 118),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5169,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2531 113),(R (R Z5621 u48 48) u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3372,Z7003,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3677,Z7223,(R u65 Z27 65)⟩,⟨Z1072,(R Z4696 u48 48),Z1072,Z1072⟩,⟨Z2028,(R Z5284 u102 102),Z2028,Z2028⟩,⟨Z2777,(R Z5828 u48 48),Z2777,Z2777⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3843,(R Z7395 u118 118),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1286 u90 90),(R (R (R Z4817 u72 72) u90 90) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2169,(R (R Z5386 u48 48) u102 102),Z2169,Z2169⟩,⟨Z3003,Z6176,Z3003,Z3003⟩⟩,⟨⟨(R u15 Z621 15),Z4168,Z7669,(R u15 Z621 15)⟩,⟨Z1471,Z5061,Z1471,Z1471⟩,⟨Z2366,(R Z5520 u90 90),Z2366,Z2366⟩,⟨Z3210,(R Z6668 u118 118),Z3210,Z3210⟩⟩,⟨⟨Z885,(R Z4411 u90 90),Z7831,Z885⟩,⟨Z1798,Z5190,Z1798,Z1798⟩,⟨(R u49 Z2550 49),(R Z5679 u102 102),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3455,Z7044,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3703,Z7247,(R u65 Z69 65)⟩,⟨(R u24 Z1090 24),(R Z4752 u72 72),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2061,Z5310,Z2061,Z2061⟩,⟨(R u127 Z2852 127),(R Z5848 u48 48),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z375 u4 4),Z3876,(R (R (R Z7451 u34 34) u98 98) u118 118),(R Z375 u4 4)⟩,⟨Z1303,(R (R Z4840 u72 72) u102 102),Z1303,Z1303⟩,⟨Z2229,Z5405,Z2229,Z2229⟩,⟨(R u127 Z3056 127),Z6300,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z688,(R Z4238 u48 48),Z7717,Z688⟩,⟨Z1507,(R Z5098 u48 48),Z1507,Z1507⟩,⟨(R Z2395 u102 102),(R (R Z5551 u90 90) u102 102),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3249 127),(R Z6912 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z926,Z4496,Z926,Z926⟩,⟨(R u68 Z1851 68),Z5207,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2634 113),(R Z5770 u48 48),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,(R (R Z7097 u34 34) u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3742,(R Z7281 u118 118),(R u76 (R u68 Z181 68) 76)⟩,⟨(R u24 Z1130 24),(R Z4781 u72 72),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2104,(R Z5327 u90 90),Z2104,Z2104⟩,⟨(R (R Z2911 u88 88) u118 118),Z5868,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨Z465,(R Z3992 u72 72),Z7581,Z465⟩,⟨Z1371,(R (R Z4873 u72 72) u102 102),Z1371,Z1371⟩,⟨(R Z2266 u12 12),(R Z5423 u90 90),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3099,(R (R Z6456 u34 34) u98 98),Z3099,Z3099⟩⟩,⟨⟨Z717,(R Z4298 u48 48),(R (R Z7748 u34 34) u98 98),Z717⟩,⟨(R Z1551 u90 90),Z5149,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z5569 u90 90),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z6977 u108 108),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z974,(R Z4596 u102 102),Z974,Z974⟩,⟨Z1917,(R (R Z5226 u90 90) u102 102),Z1917,Z1917⟩,⟨Z2681,(R Z5790 u102 102),Z2681,Z2681⟩,⟨Z3569,(R (R (R Z7132 u34 34) u98 98) u108 108),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3647,Z7191,(R u1 Z9 1)⟩,⟨Z1031,(R Z4660 u48 48),Z1031,Z1031⟩,⟨Z2004,(R Z5268 u102 102),Z2004,Z2004⟩,⟨(R u113 Z2743 113),(R (R Z5812 u48 48) u102 102),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z249,Z3813,(R (R Z7355 u34 34) u98 98),Z249⟩,⟨(R u24 Z1201 24),(R Z4803 u72 72),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2139,Z5361,Z2139,Z2139⟩,⟨Z2980,Z6104,Z2980,Z2980⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4048 u72 72),(R (R Z7633 u34 34) u98 98),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z4896 u72 72),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2343,(R Z5490 u48 48),Z2343,Z2343⟩,⟨(R u127 Z3164 127),(R (R Z6559 u34 34) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z4368,(R (R (R Z7768 u34 34) u98 98) u118 118),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z1772,(R Z5174 u48 48),Z1772,Z1772⟩,⟨(R u113 Z2535 113),Z5636,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3393,(R Z7028 u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,Z7227,(R u65 Z31 65)⟩,⟨(R u24 Z1077 24),(R Z4710 u48 48),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2033,Z5295,Z2033,Z2033⟩,⟨(R u63 Z2814 63),(R Z5833 u48 48),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z300,Z3854,(R (R Z7413 u34 34) u98 98),Z300⟩,⟨Z1291,(R (R Z4821 u72 72) u90 90),Z1291,Z1291⟩,⟨(R (R Z2184 u98 98) u108 108),Z5391,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R Z3013 u90 90),(R (R Z6195 u34 34) u98 98),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z634 15),Z4180,Z7674,(R u15 Z634 15)⟩,⟨Z1481,Z5070,Z1481,Z1481⟩,⟨(R Z2370 u48 48),(R Z5526 u90 90),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3219,Z6884,Z3219,Z3219⟩⟩,⟨⟨Z889,(R Z4436 u102 102),(R (R Z7844 u108 108) u118 118),Z889⟩,⟨Z1812,(R Z5194 u90 90),Z1812,Z1812⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z5694 u48 48),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3462,Z7052,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3716,(R (R Z7251 u34 34) u98 98),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1095,(R Z4765 u72 72),Z1095,Z1095⟩,⟨(R Z2077 u102 102),Z5314,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2871,Z5852,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z426 1),Z3881,Z7473,(R u1 Z426 1)⟩,⟨Z1307,(R Z4847 u72 72),Z1307,Z1307⟩,⟨(R Z2236 u108 108),Z5409,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3063 127),(R Z6332 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z695,Z4246,(R (R Z7735 u34 34) u98 98),Z695⟩,⟨Z1519,(R Z5107 u90 90),Z1519,Z1519⟩,⟨(R Z2399 u102 102),(R (R Z5556 u90 90) u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3254 127),Z6919,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z948,Z4508,Z948,Z948⟩,⟨Z1871,Z5212,Z1871,Z1871⟩,⟨Z2664,Z5774,Z2664,Z2664⟩,⟨Z3524,Z7104,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3749,Z7287,(R (R u68 Z190 68) u72 72)⟩,⟨Z1171,(R (R Z4785 u72 72) u90 90),Z1171,Z1171⟩,⟨Z2109,(R Z5333 u90 90),Z2109,Z2109⟩,⟨(R u49 Z2932 49),Z5922,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4000 u72 72),(R (R Z7588 u34 34) u98 98),(R Z480 u12 12)⟩,⟨Z1382,(R Z4877 u72 72),Z1382,Z1382⟩,⟨Z2300,(R Z5428 u90 90),Z2300,Z2300⟩,⟨Z3115,Z6504,Z3115,Z3115⟩⟩,⟨⟨(R Z721 u80 80),Z4304,(R (R (R Z7752 u34 34) u98 98) u118 118),(R Z721 u80 80)⟩,⟨(R u96 Z1645 96),Z5154,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2510 49),(R Z5576 u90 90),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3298 127),(R (R Z6982 u34 34) u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u24 Z983 24),(R (R Z4608 u48 48) u102 102),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z1922 u102 102),(R Z5230 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2687,(R Z5795 u102 102),Z2687,Z2687⟩,⟨Z3577,(R (R Z7136 u34 34) u98 98),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3658,(R Z7200 u118 118),(R u65 Z19 65)⟩,⟨Z1051,Z4676,Z1051,Z1051⟩,⟨Z2010,Z5275,Z2010,Z2010⟩,⟨Z2755,(R Z5816 u102 102),Z2755,Z2755⟩⟩,⟨⟨Z263,Z3823,(R (R Z7359 u34 34) u98 98),Z263⟩,⟨Z1236,(R Z4808 u72 72),Z1236,Z1236⟩,⟨Z2146,Z5376,Z2146,Z2146⟩,⟨Z2988,(R (R Z6131 u34 34) u98 98),Z2988,Z2988⟩⟩,⟨⟨(R u79 Z556 79),Z4130,(R (R Z7645 u34 34) u98 98),(R u79 Z556 79)⟩,⟨(R u96 (R u76 Z1437 76) 96),(R (R Z4900 u48 48) u72 72),(R u96 (R u76 Z1437 76) 96),(R u96 (R u76 Z1437 76) 96)⟩,⟨Z2348,(R Z5503 u48 48),Z2348,Z2348⟩,⟨Z3194,(R (R Z6567 u34 34) u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4388 u90 90) u102 102),(R Z7801 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1783,(R Z5179 u48 48),Z1783,Z1783⟩,⟨(R u113 Z2539 113),Z5645,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3412,Z7035,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,Z7234,(R u1 Z40 1)⟩,⟨Z1081,Z4721,Z1081,Z1081⟩,⟨Z2040,Z5300,Z2040,Z2040⟩,⟨(R u127 Z2834 127),(R Z5839 u48 48),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3861,(R Z7432 u118 118),(R u79 Z340 79)⟩,⟨Z1295,(R (R Z4825 u72 72) u90 90),Z1295,Z1295⟩,⟨Z2189,Z5395,Z2189,Z2189⟩,⟨(R Z3017 u90 90),Z6208,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z648 79),Z4192,(R Z7687 u118 118),(R u79 Z648 79)⟩,⟨Z1492,(R Z5074 u90 90),Z1492,Z1492⟩,⟨Z2378,(R Z5530 u90 90),Z2378,Z2378⟩,⟨(R Z3227 u118 118),Z6901,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R Z911 u90 90),Z4462,(R (R Z7848 u108 108) u118 118),(R Z911 u90 90)⟩,⟨Z1817,(R Z5199 u102 102),Z1817,Z1817⟩,⟨(R u49 Z2598 49),(R Z5753 u102 102),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3489,(R Z7066 u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3726,(R (R Z7256 u34 34) u98 98),(R u65 Z126 65)⟩,⟨Z1110,(R (R Z4770 u72 72) u90 90),Z1110,Z1110⟩,⟨(R Z2081 u72 72),Z5319,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨Z2880,(R Z5857 u48 48),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z441 65),Z3885,Z7567,(R u65 Z441 65)⟩,⟨Z1314,(R Z4863 u72 72),Z1314,Z1314⟩,⟨Z2241,(R Z5414 u48 48),Z2241,Z2241⟩,⟨Z3086,(R (R Z6412 u34 34) u98 98),Z3086,Z3086⟩⟩,⟨⟨Z703,Z4256,(R (R Z7740 u34 34) u98 98),Z703⟩,⟨(R u96 Z1529 96),(R Z5112 u90 90),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5560 u90 90),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),(R (R Z6936 u34 34) u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z964,Z4564,Z964,Z964⟩,⟨Z1891,Z5216,Z1891,Z1891⟩,⟨Z2668,Z5780,Z2668,Z2668⟩,⟨Z3547,Z7111,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3767,(R Z7292 u118 118),(R u1 Z213 1)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z4790 u72 72) u102 102),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2115,(R Z5338 u90 90),Z2115,Z2115⟩,⟨(R u113 Z2946 113),Z6044,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4016 u72 72) u102 102),(R (R (R Z7592 u34 34) u98 98) u108 108),(R u76 Z486 76)⟩,⟨(R Z1389 u95 95),(R Z4882 u72 72),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2319,(R Z5439 u48 48),Z2319,Z2319⟩,⟨(R Z3122 u108 108),(R (R Z6535 u34 34) u98 98),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4316 u90 90),(R (R Z7756 u34 34) u98 98),(R u15 Z730 15)⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R (R Z5161 u48 48) u102 102),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,⟨(R u49 Z2518 49),(R (R Z5581 u48 48) u90 90),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3318,(R (R Z6994 u34 34) u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u68 Z999 68),Z4624,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1932,(R Z5234 u90 90),Z1932,Z1932⟩,⟨Z2693,(R Z5799 u102 102),Z2693,Z2693⟩,⟨Z3587,Z7159,Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R (R Z7217 u34 34) u98 98),(R u65 Z23 65)⟩,⟨Z1058,Z4688,Z1058,Z1058⟩,⟨Z2022,(R Z5279 u102 102),Z2022,Z2022⟩,⟨Z2769,Z5821,Z2769,Z2769⟩⟩,⟨⟨Z281,Z3830,Z7380,Z281⟩,⟨Z1273,(R Z4812 u72 72),Z1273,Z1273⟩,⟨Z2155,Z5380,Z2155,Z2155⟩,⟨Z2992,(R Z6152 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z4152,(R (R Z7649 u34 34) u98 98),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1452,Z5057,Z1452,Z1452⟩,⟨Z2356,Z5507,Z2356,Z2356⟩,⟨Z3200,(R Z6621 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4404 u90 90),(R Z7824 u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1789,Z5186,Z1789,Z1789⟩,⟨(R u49 Z2543 49),Z5669,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3420,Z7040,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3696,(R (R Z7238 u34 34) u98 98),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1086,Z4728,Z1086,Z1086⟩,⟨Z2049,Z5305,Z2049,Z2049⟩,⟨(R u127 Z2846 127),(R Z5843 u48 48),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3868,(R (R Z7445 u34 34) u98 98),(R u79 Z346 79)⟩,⟨Z1299,(R (R Z4834 u48 48) u72 72),Z1299,Z1299⟩,⟨Z2198,Z5401,Z2198,Z2198⟩,⟨(R u127 Z3045 127),Z6232,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4206,(R (R (R Z7692 u34 34) u98 98) u108 108),(R u79 Z659 79)⟩,⟨(R Z1497 u95 95),Z5085,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2386,(R (R Z5547 u48 48) u90 90),Z2386,Z2386⟩,⟨(R u63 Z3239 63),Z6906,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z915 u90 90),(R Z4480 u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1826,Z5203,Z1826,Z1826⟩,⟨(R u113 Z2623 113),(R Z5758 u102 102),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3496,(R Z7080 u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,Z7266,(R u65 Z130 65)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z4775 u72 72) u102 102),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2086,(R Z5323 u48 48),Z2086,Z2086⟩,⟨(R (R Z2907 u88 88) u118 118),Z5861,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3982 u72 72),Z7572,(R u65 Z450 65)⟩,⟨Z1364,(R Z4867 u72 72),Z1364,Z1364⟩,⟨Z2256,(R Z5418 u90 90),Z2256,Z2256⟩,⟨Z3094,(R Z6444 u118 118),Z3094,Z3094⟩⟩,⟨⟨Z707,(R Z4280 u102 102),(R (R Z7744 u34 34) u98 98),Z707⟩,⟨(R u96 Z1540 96),Z5135,(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5564 u90 90),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),Z6968,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z969,(R Z4576 u48 48),Z969,Z969⟩,⟨Z1896,Z5221,Z1896,Z1896⟩,⟨Z2672,Z5786,Z2672,Z2672⟩,⟨Z3559,(R (R Z7128 u34 34) u98 98),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3793,(R Z7330 u118 118),(R u65 Z227 65)⟩,⟨(R u24 Z1185 24),(R Z4794 u72 72),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2122,Z5345,Z2122,Z2122⟩,⟨(R u113 Z2955 113),(R (R Z6063 u34 34) u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4032 u72 72),(R (R Z7596 u34 34) u98 98),(R u76 Z500 76)⟩,⟨Z1394,(R Z4887 u72 72),Z1394,Z1394⟩,⟨Z2328,(R Z5450 u48 48),Z2328,Z2328⟩,⟨(R u63 Z3127 63),(R (R Z6543 u34 34) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4344,(R (R (R Z7760 u34 34) u98 98) u108 108),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5165,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2527 113),(R Z5585 u90 90),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,(R (R Z6998 u34 34) u98 98),Z3326,Z3326⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4636 u48 48),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1939,Z5244,Z1939,Z1939⟩,⟨Z2697,(R (R Z5803 u48 48) u102 102),Z2697,Z2697⟩,⟨Z3595,Z7175,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,Z7187,(R u1 Z6 1)⟩,⟨(R Z1018 u88 88),Z4656,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1978,Z5255,Z1978,Z1978⟩,⟨(R u49 Z2719 49),(R Z5809 u102 102),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3800,Z7352,(R u65 Z239 65)⟩,⟨(R u24 Z1194 24),(R (R Z4799 u72 72) u90 90),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2135,Z5356,Z2135,Z2135⟩,⟨Z2969,Z6088,Z2969,Z2969⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4042 u72 72),(R Z7630 u118 118),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1418 u12 12),(R Z4893 u72 72),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2339,(R Z5478 u102 102),Z2339,Z2339⟩,⟨(R u127 Z3153 127),(R (R (R Z6552 u34 34) u98 98) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4362,(R (R Z7765 u34 34) u98 98),(R u79 Z751 79)⟩,⟨Z1765,Z5170,Z1765,Z1765⟩,⟨(R u113 Z2532 113),(R Z5622 u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3378,(R Z7004 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3680,Z7224,(R u65 Z28 65)⟩,⟨Z1074,Z4700,Z1074,Z1074⟩,⟨Z2029,(R Z5288 u48 48),Z2029,Z2029⟩,⟨Z2778,Z5829,Z2778,Z2778⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3845,Z7396,(R (R Z297 u72 72) u102 102)⟩,⟨Z1287,(R (R Z4818 u72 72) u90 90),Z1287,Z1287⟩,⟨Z2172,(R Z5387 u102 102),Z2172,Z2172⟩,⟨Z3005,Z6184,Z3005,Z3005⟩⟩,⟨⟨(R u15 Z622 15),Z4172,Z7670,(R u15 Z622 15)⟩,⟨Z1478,Z5063,Z1478,Z1478⟩,⟨Z2367,(R (R Z5523 u90 90) u102 102),Z2367,Z2367⟩,⟨Z3213,Z6672,Z3213,Z3213⟩⟩,⟨⟨Z886,(R Z4412 u90 90),(R Z7833 u108 108),Z886⟩,⟨Z1799,Z5191,Z1799,Z1799⟩,⟨(R u113 Z2569 113),Z5690,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3456,Z7046,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3704,(R (R Z7248 u34 34) u98 98),Z88⟩,⟨(R u24 Z1091 24),(R Z4753 u72 72),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2062,Z5311,Z2062,Z2062⟩,⟨Z2855,(R Z5849 u48 48),Z2855,Z2855⟩⟩,⟨⟨Z406,Z3878,(R (R Z7452 u34 34) u98 98),Z406⟩,⟨Z1304,(R Z4842 u72 72),Z1304,Z1304⟩,⟨Z2230,Z5406,Z2230,Z2230⟩,⟨(R u127 Z3057 127),(R (R Z6311 u34 34) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z689,(R Z4240 u48 48),Z7731,Z689⟩,⟨Z1510,Z5099,Z1510,Z1510⟩,⟨(R Z2396 u102 102),(R (R Z5552 u90 90) u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3250 127),Z6914,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z939,(R Z4500 u48 48),Z939,Z939⟩,⟨(R u68 Z1854 68),(R Z5208 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2635 113),Z5771,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3519,Z7098,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3745,(R Z7284 u108 108),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1155,(R Z4782 u72 72),Z1155,Z1155⟩,⟨Z2105,(R Z5330 u90 90),Z2105,Z2105⟩,⟨Z2912,(R Z5869 u48 48),Z2912,Z2912⟩⟩,⟨⟨Z466,(R (R Z3994 u72 72) u90 90),Z7585,Z466⟩,⟨Z1375,(R (R Z4874 u72 72) u102 102),Z1375,Z1375⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z5424 u90 90),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3106,Z6492,Z3106,Z3106⟩⟩,⟨⟨(R Z718 u80 80),(R Z4299 u48 48),(R (R (R Z7749 u34 34) u98 98) u108 108),(R Z718 u80 80)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5150,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2504 u80 80),(R Z5571 u90 90),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨(R u127 Z3295 127),Z6979,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u24 Z975 24),(R Z4600 u102 102),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z1918 u102 102),(R Z5227 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2683,(R Z5791 u102 102),Z2683,Z2683⟩,⟨Z3572,(R (R Z7133 u34 34) u98 98),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R (R Z7192 u34 34) u98 98),(R u1 Z12 1)⟩,⟨Z1032,Z4664,Z1032,Z1032⟩,⟨Z2006,Z5270,Z2006,Z2006⟩,⟨(R u113 Z2744 113),(R (R Z5813 u48 48) u102 102),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z258,Z3814,(R (R Z7356 u34 34) u98 98),Z258⟩,⟨(R (R u24 Z1204 24) u32 32),(R (R Z4804 u72 72) u102 102),(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨Z2140,(R Z5373 u102 102),Z2140,Z2140⟩,⟨Z2981,Z6120,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z550 79),Z4122,Z7642,(R u79 Z550 79)⟩,⟨(R u96 Z1427 96),(R Z4897 u72 72),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2344,Z5492,Z2344,Z2344⟩,⟨(R u127 Z3166 127),(R (R Z6560 u34 34) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4372 u90 90),(R Z7774 u118 118),(R u15 Z760 15)⟩,⟨Z1773,Z5176,Z1773,Z1773⟩,⟨(R u113 Z2536 113),Z5637,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3395,(R (R Z7029 u108 108) u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3686,(R (R Z7228 u34 34) u98 98),(R u65 Z32 65)⟩,⟨(R u24 Z1078 24),(R Z4712 u48 48),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2034,Z5296,Z2034,Z2034⟩,⟨(R u63 Z2815 63),Z5835,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3858,(R Z7421 u118 118),(R u15 Z308 15)⟩,⟨Z1292,(R (R (R Z4822 u48 48) u72 72) u90 90),Z1292,Z1292⟩,⟨(R (R Z2186 u98 98) u108 108),Z5392,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R Z3014 u90 90),(R (R Z6196 u34 34) u98 98),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z645 79),Z4184,(R Z7679 u108 108),(R u79 Z645 79)⟩,⟨Z1482,Z5071,Z1482,Z1482⟩,⟨(R Z2371 u48 48),(R Z5527 u90 90),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3222,(R (R Z6891 u34 34) u98 98),Z3222,Z3222⟩⟩,⟨⟨Z902,Z4448,(R Z7845 u108 108),Z902⟩,⟨Z1813,Z5195,Z1813,Z1813⟩,⟨Z2594,Z5700,Z2594,Z2594⟩,⟨Z3465,Z7055,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3719,(R (R (R Z7252 u34 34) u98 98) u108 108),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1096,(R Z4766 u72 72),Z1096,Z1096⟩,⟨(R (R Z2078 u72 72) u102 102),Z5315,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u24 Z2872 24),(R Z5853 u48 48),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z434 65),Z3882,(R Z7479 u108 108),(R u65 Z434 65)⟩,⟨Z1308,(R Z4848 u72 72),Z1308,Z1308⟩,⟨(R Z2237 u108 108),Z5410,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3068,(R Z6344 u118 118),Z3068,Z3068⟩⟩,⟨⟨Z696,Z4250,(R (R (R Z7736 u34 34) u98 98) u108 108),Z696⟩,⟨(R Z1522 u32 32),(R Z5108 u90 90),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R Z2400 u102 102),(R (R Z5557 u90 90) u102 102),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3255 127),(R (R Z6922 u34 34) u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z949,Z4512,Z949,Z949⟩,⟨Z1873,(R Z5213 u102 102),Z1873,Z1873⟩,⟨Z2665,(R Z5775 u48 48),Z2665,Z2665⟩,⟨Z3525,(R Z7105 u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z194,Z3756,Z7289,Z194⟩,⟨Z1174,(R Z4786 u72 72),Z1174,Z1174⟩,⟨Z2110,(R Z5335 u90 90),Z2110,Z2110⟩,⟨Z2935,Z6032,Z2935,Z2935⟩⟩,⟨⟨(R Z481 u12 12),(R Z4002 u72 72),(R (R Z7589 u34 34) u98 98),(R Z481 u12 12)⟩,⟨Z1383,(R (R Z4879 u48 48) u72 72),Z1383,Z1383⟩,⟨Z2301,(R Z5430 u90 90),Z2301,Z2301⟩,⟨(R Z3118 u108 108),Z6512,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z723 u80 80),Z4308,(R (R Z7753 u34 34) u98 98),(R Z723 u80 80)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),Z5155,(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,⟨(R u49 Z2511 49),(R (R Z5577 u48 48) u90 90),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z6990 u118 118),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨Z985,(R Z4612 u102 102),Z985,Z985⟩,⟨Z1923,(R (R Z5231 u48 48) u90 90),Z1923,Z1923⟩,⟨Z2690,(R Z5796 u102 102),Z2690,Z2690⟩,⟨Z3578,Z7137,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,Z7201,(R u65 Z20 65)⟩,⟨Z1052,(R Z4678 u48 48),Z1052,Z1052⟩,⟨Z2015,Z5276,Z2015,Z2015⟩,⟨Z2761,Z5818,Z2761,Z2761⟩⟩,⟨⟨Z267,Z3826,(R (R (R Z7360 u34 34) u98 98) u118 118),Z267⟩,⟨Z1248,(R (R Z4809 u48 48) u72 72),Z1248,Z1248⟩,⟨Z2148,Z5377,Z2148,Z2148⟩,⟨Z2989,(R (R Z6132 u34 34) u98 98),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z557 79),Z4132,(R (R Z7646 u34 34) u98 98),(R u79 Z557 79)⟩,⟨(R u96 Z1438 96),(R Z4901 u72 72),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2353,(R Z5504 u48 48),Z2353,Z2353⟩,⟨Z3195,(R (R Z6568 u34 34) u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4392 u90 90),(R Z7806 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1786,(R Z5183 u48 48),Z1786,Z1786⟩,⟨(R u113 Z2540 113),(R Z5648 u48 48),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3413,(R Z7036 u118 118),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,Z7235,(R u1 Z41 1)⟩,⟨Z1082,Z4722,Z1082,Z1082⟩,⟨Z2042,Z5301,Z2042,Z2042⟩,⟨(R u127 Z2837 127),Z5840,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3862,Z7433,(R u79 Z341 79)⟩,⟨Z1296,(R Z4828 u72 72),Z1296,Z1296⟩,⟨Z2191,Z5397,Z2191,Z2191⟩,⟨(R u63 Z3024 63),Z6212,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4194,(R (R Z7688 u34 34) u98 98),(R u79 Z656 79)⟩,⟨(R Z1494 u95 95),(R Z5079 u102 102),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2380,(R Z5531 u90 90),Z2380,Z2380⟩,⟨(R u63 Z3232 63),Z6902,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z912 u90 90),Z4464,Z7850,(R Z912 u90 90)⟩,⟨Z1818,Z5200,Z1818,Z1818⟩,⟨(R u49 Z2610 49),(R Z5754 u102 102),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3491,Z7067,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3727,Z7257,(R u65 Z127 65)⟩,⟨Z1119,(R Z4771 u72 72),Z1119,Z1119⟩,⟨(R (R Z2082 u72 72) u102 102),Z5320,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨Z2891,(R Z5858 u48 48),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z446 65),Z3886,(R (R Z7568 u34 34) u98 98),(R u65 Z446 65)⟩,⟨Z1341,(R (R Z4864 u48 48) u72 72),Z1341,Z1341⟩,⟨Z2244,Z5415,Z2244,Z2244⟩,⟨Z3087,Z6420,Z3087,Z3087⟩⟩,⟨⟨Z704,(R Z4260 u90 90),(R (R Z7741 u34 34) u98 98),Z704⟩,⟨(R u96 Z1530 96),(R Z5113 u90 90),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5561 u90 90),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z6939,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z965,Z4568,Z965,Z965⟩,⟨Z1892,(R Z5218 u48 48),Z1892,Z1892⟩,⟨Z2669,(R Z5783 u48 48),Z2669,Z2669⟩,⟨Z3551,(R (R Z7118 u34 34) u98 98),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3771,(R (R Z7297 u34 34) u98 98),(R u65 Z221 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z4791 u72 72),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2116,(R Z5339 u90 90),Z2116,Z2116⟩,⟨(R u113 Z2947 113),Z6052,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4020 u72 72),(R (R Z7593 u34 34) u98 98),(R u76 Z489 76)⟩,⟨(R Z1390 u95 95),(R Z4883 u72 72),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2321,Z5440,Z2321,Z2321⟩,⟨(R Z3123 u108 108),(R (R Z6536 u34 34) u98 98),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z731 15),Z4318,(R (R (R Z7757 u34 34) u98 98) u118 118),(R u15 Z731 15)⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R Z5162 u102 102),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,⟨(R u49 Z2524 49),(R (R Z5582 u48 48) u90 90),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R (R Z6995 u34 34) u98 98),Z3320,Z3320⟩⟩,⟨⟨Z1000,Z4628,Z1000,Z1000⟩,⟨Z1933,Z5237,Z1933,Z1933⟩,⟨Z2694,(R Z5800 u102 102),Z2694,Z2694⟩,⟨Z3589,Z7169,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3668,Z7218,(R u65 Z24 65)⟩,⟨Z1063,Z4692,Z1063,Z1063⟩,⟨Z2024,(R (R Z5281 u48 48) u102 102),Z2024,Z2024⟩,⟨Z2773,Z5822,Z2773,Z2773⟩⟩,⟨⟨Z290,Z3831,(R Z7381 u118 118),Z290⟩,⟨(R Z1282 u90 90),(R (R Z4813 u72 72) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2159,Z5381,Z2159,Z2159⟩,⟨Z2994,Z6156,Z2994,Z2994⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R Z4156 u102 102),(R (R (R Z7650 u34 34) u98 98) u118 118),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1468,Z5058,Z1468,Z1468⟩,⟨Z2357,(R Z5509 u90 90),Z2357,Z2357⟩,⟨Z3201,(R Z6624 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4408 u48 48) u90 90),(R (R Z7825 u108 108) u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1791,(R Z5187 u48 48),Z1791,Z1791⟩,⟨(R u49 Z2545 49),(R (R Z5676 u48 48) u102 102),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3451,Z7041,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3697,Z7241,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u24 Z1087 24),Z4730,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R Z2051 u48 48),(R Z5307 u48 48),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u127 Z2847 127),Z5844,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z349 u72 72),Z3873,(R (R Z7446 u34 34) u98 98),(R Z349 u72 72)⟩,⟨Z1300,(R Z4835 u72 72),Z1300,Z1300⟩,⟨Z2199,Z5402,Z2199,Z2199⟩,⟨(R u127 Z3049 127),(R (R Z6255 u34 34) u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4208,(R (R Z7694 u34 34) u98 98),(R u79 Z660 79)⟩,⟨(R Z1499 u95 95),Z5086,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2387,(R Z5548 u90 90),Z2387,Z2387⟩,⟨(R u63 Z3240 63),(R (R Z6907 u34 34) u98 98),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z917,Z4484,Z917,Z917⟩,⟨Z1835,(R Z5204 u48 48),Z1835,Z1835⟩,⟨(R u113 Z2624 113),(R Z5760 u102 102),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3498,Z7081,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3735,Z7275,(R u76 (R u68 Z175 68) 76)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z4776 u72 72),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2089,Z5324,Z2089,Z2089⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z5863 u48 48),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3984 u72 72),(R Z7576 u118 118),(R u65 Z452 65)⟩,⟨Z1366,(R (R Z4869 u72 72) u102 102),Z1366,Z1366⟩,⟨(R Z2263 u48 48),(R Z5419 u90 90),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3095,Z6448,Z3095,Z3095⟩⟩,⟨⟨Z714,Z4288,(R (R Z7745 u34 34) u98 98),Z714⟩,⟨(R u96 Z1541 96),Z5136,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5565 u90 90),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3291 127),(R Z6969 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z970,Z4580,Z970,Z970⟩,⟨Z1897,(R Z5222 u90 90),Z1897,Z1897⟩,⟨Z2673,Z5787,Z2673,Z2673⟩,⟨Z3563,(R (R Z7129 u34 34) u98 98),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3794,Z7331,(R u65 Z232 65)⟩,⟨(R u24 Z1186 24),(R (R Z4795 u48 48) u72 72),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2130,(R Z5348 u48 48),Z2130,Z2130⟩,⟨(R u113 Z2956 113),(R (R Z6064 u34 34) u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4034 u48 48) u72 72),Z7604,(R Z510 u90 90)⟩,⟨Z1396,(R Z4888 u72 72),Z1396,Z1396⟩,⟨Z2329,Z5451,Z2329,Z2329⟩,⟨(R u63 Z3128 63),(R (R Z6544 u34 34) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4348,(R (R (R (R Z7761 u34 34) u98 98) u108 108) u118 118),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5166,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2528 113),(R Z5586 u90 90),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,(R (R (R Z6999 u34 34) u98 98) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u68 Z1010 68),Z4640,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1940,Z5246,Z1940,Z1940⟩,⟨Z2698,(R Z5805 u102 102),Z2698,Z2698⟩,⟨Z3596,Z7177,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30604 ok30604)
