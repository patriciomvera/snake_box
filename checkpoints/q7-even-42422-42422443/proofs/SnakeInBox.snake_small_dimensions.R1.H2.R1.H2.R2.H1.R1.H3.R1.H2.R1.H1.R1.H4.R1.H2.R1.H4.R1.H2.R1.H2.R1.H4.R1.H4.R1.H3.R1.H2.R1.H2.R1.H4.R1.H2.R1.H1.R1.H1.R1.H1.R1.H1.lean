import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s34117 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 945830694041976840) (lf 57349)) (node (lf 103914654638229) (lf 13826023502) (lf 118760812740682) (lf 103914654638229)) (node (lf 12027736550504854511682) (lf 9150449844055423057960) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449944167) (lf 860278799299035172) (lf 7449944167) (lf 7449944167))) (node (node (lf 9740061028098481635332) (lf 3522881) (lf 81369229721620) (lf 9740061028098481635332)) (node (lf 417827) (lf 1135023667417153620) (lf 417827) (lf 417827)) (node (lf 1513271052884099088) (lf 136355548954736) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16175194319) (lf 105014769516586) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187857) (lf 3309929) (lf 91264834273318) (lf 1187857)) (node (lf 1053944578863022218) (lf 8855391997673941401616) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9076798001593970114710) (lf 8043744303011894837332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 105015977869372) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268893319) (lf 10200834072) (lf 103359462277180) (lf 10268893319)) (node (lf 33539064487979) (lf 9150539907251877609496) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353237) (lf 1004384090159480844) (lf 16980353237) (lf 16980353237)) (node (lf 1056887) (lf 7785406544) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1204359) (lf 3522845) (lf 747674509326467084) (lf 1204359)) (node (lf 221207) (lf 16644595832) (lf 120960775422044) (lf 221207)) (node (lf 1769608) (lf 15033172014) (lf 1769608) (lf 1769608)) (node (lf 13282160193960349040680) (lf 909817291058266148) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 6198790635083801870468) (lf 3244363) (lf 972892978165727252) (lf 6198790635083801870468)) (node (lf 30239724216359) (lf 1117024657037197347) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410953375891) (lf 7822284278442500816950) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753663541484) (lf 122607492333618) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1204243) (lf 3342709) (lf 93463857627178) (lf 1204243)) (node (lf 7583834129) (lf 7600761203478323494936) (lf 7583834129) (lf 7583834129)) (node (lf 16711884953) (lf 9150666042126304673878) (lf 16711884953) (lf 16711884953)) (node (lf 140754200477912) (lf 122610311200836) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10330428900450345598996) (lf 1080971123154092056) (lf 118759873216572) (lf 10330428900450345598996)) (node (lf 9224227823600260169882) (lf 102265050841116) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944728738600452128) (lf 909804096918732812) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2023663) (lf 122609640308818) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630683653) (lf 3162411) (lf 118756651696140) (lf 4630683653)) (node (lf 1826971) (lf 954870335600754742) (lf 1826971) (lf 1826971)) (node (lf 8634058124478159274122) (lf 131953878499386) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943819) (lf 122606553202724) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624500363) (lf 3424597) (lf 846766893926121508) (lf 13624500363)) (node (lf 22542605918217) (lf 8264843985735028801552) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327135043605) (lf 8265123232001670463546) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315731) (lf 14965833784) (lf 16846315731) (lf 16846315731))) (node (node (lf 15944596496403) (lf 3383707) (lf 118759872757816) (lf 15944596496403)) (node (lf 12013838485) (lf 102264782405656) (lf 12013838485) (lf 12013838485)) (node (lf 8191345281055680184474) (lf 1004384089891045384) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 122610043633734) (lf 16846315739) (lf 16846315739))) (node (node (lf 1946378259) (lf 1135014318951071772) (lf 14496170052) (lf 1946378259)) (node (lf 532543) (lf 9150449837458353291292) (lf 532543) (lf 532543)) (node (lf 876579) (lf 860277698713649172) (lf 876579) (lf 876579)) (node (lf 8657838145) (lf 122610311397468) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 79187223900077411688054791) (lf 3424567) (lf 765693308298412052) (lf 79187223900077411688054791)) (node (lf 6509830161) (lf 1008913531800387648) (lf 6509830161) (lf 6509830161)) (node (lf 61028197556239) (lf 117661971955796) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175177957) (lf 1004411579695415334) (lf 16175177957) (lf 16175177957))) (node (node (lf 702640716170477700) (lf 3408225) (lf 90166933356580) (lf 702640716170477700)) (node (lf 7046766601) (lf 123154966773776) (lf 7046766601) (lf 7046766601)) (node (lf 47834326425623) (lf 8043735292514105196622) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147495) (lf 129755190755384) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268876933) (lf 9663963152) (lf 14496170040) (lf 10268876933)) (node (lf 1107989974220161174) (lf 9150404799263056248856) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12839366271999406669852) (lf 74773166686216) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792889672658288700) (lf 122609103339594) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237069845) (lf 1135014319756378152) (lf 7748542346939895201862) (lf 51129237069845)) (node (lf 1597507) (lf 9298275991627431346204) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 1004413777510744084) (lf 1990819) (lf 1990819)) (node (lf 3252619) (lf 666607519426314248) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548869) (lf 3178773) (lf 1062924286098538504) (lf 548869)) (node (lf 121506572181645) (lf 14631329882) (lf 115455700910160) (lf 121506572181645)) (node (lf 14430101703) (lf 9150539916047970631720) (lf 14430101703) (lf 14430101703)) (node (lf 16040911047) (lf 860285396368900132) (lf 16040911047) (lf 16040911047))) (node (node (lf 92919001325703) (lf 3227973) (lf 81371645640724) (lf 92919001325703)) (node (lf 1466531) (lf 1080981571400237142) (lf 1466531) (lf 1466531)) (node (lf 63228026216531) (lf 1116992771199516718) (lf 63228026216531) (lf 63228026216531)) (node (lf 1974385) (lf 1004413778987139114) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 3244397) (lf 91267250192422) (lf 44531361882121)) (node (lf 61026049810447) (lf 8265123208911926280208) (lf 61026049810447) (lf 61026049810447)) (node (lf 15101272279) (lf 8855419056655101018196) (lf 15101272279) (lf 15101272279)) (node (lf 66528440295481) (lf 122608834625604) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14429642899) (lf 107212584632344) (lf 891816087292264508) (lf 14429642899)) (node (lf 32439015923739) (lf 9298122867041077215256) (lf 32439015923739) (lf 32439015923739)) (node (lf 9298167940976811344028) (lf 860278797688422412) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 974959) (lf 122610043732050) (lf 974959) (lf 974959)))) (node (node (node (lf 1335443) (lf 3473695) (lf 891789696731381772) (lf 1335443)) (node (lf 188431) (lf 107214866432046) (lf 129756868542572) (lf 188431)) (node (lf 58829174300683) (lf 102266795671606) (lf 58829174300683) (lf 58829174300683)) (node (lf 1925227) (lf 122606553006116) (lf 1925227) (lf 1925227))) (node (node (lf 5033271307) (lf 3457359) (lf 990910675210174484) (lf 5033271307)) (node (lf 88859811084653856798556166) (lf 5756068777307456864272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8929206032956583854226) (lf 9150449851752004452406) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 17181843694) (lf 97862910869554) (lf 17181843694) (lf 17181843694))) (node (node (lf 5570207763) (lf 3449251) (lf 118758665257002) (lf 5570207763)) (node (lf 11289920813158002606098) (lf 8264843990133075312664) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51133398278171) (lf 9298276025712291807322) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056315) (lf 129755190755396) (lf 2056315) (lf 2056315))) (node (node (lf 84122774184073) (lf 10940022812) (lf 1062952873937961020) (lf 84122774184073)) (node (lf 68723570860061) (lf 117658213859356) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890961569) (lf 1004418175020449804) (lf 123709890961569) (lf 123709890961569)) (node (lf 1958079) (lf 14497079400) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11074084997) (lf 3326251) (lf 118756651892748) (lf 11074084997)) (node (lf 1564815) (lf 1080971125167358006) (lf 1564815) (lf 1564815)) (node (lf 15906611341) (lf 116561118134336) (lf 15906611341) (lf 15906611341)) (node (lf 1941613) (lf 90167738884132) (lf 1941613) (lf 1941613))) (node (node (lf 9887580933094851559428) (lf 3490135) (lf 118758262112292) (lf 9887580933094851559428)) (node (lf 7046766631) (lf 7600815242275805528080) (lf 7046766631) (lf 7046766631)) (node (lf 12544308438262509764628) (lf 8265069192104676802624) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68727597867123) (lf 14965932088) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 83418980732527781374738436) (lf 3506559) (lf 108856349327416) (lf 83418980732527781374738436)) (node (lf 12617924756) (lf 117657945423896) (lf 12617924756) (lf 12617924756)) (node (lf 1810525) (lf 1004393985495842824) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 122608834904134) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107389979) (lf 13087604776) (lf 7785283652) (lf 6107389979)) (node (lf 1581247) (lf 8855364982673246896156) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 860280997248581652) (lf 1925349) (lf 1925349)) (node (lf 17249050817) (lf 7785480287) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13355786375) (lf 3211577) (lf 81369229623316) (lf 13355786375)) (node (lf 12953329821) (lf 963883583041880142) (lf 12953329821) (lf 12953329821)) (node (lf 131405532717255) (lf 136353669906516) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 122610043371558) (lf 1957999) (lf 1957999))) (node (node (lf 5301739535) (lf 3514795) (lf 118758262308900) (lf 5301739535)) (node (lf 11342758052) (lf 1008885487811018768) (lf 11342758052) (lf 11342758052)) (node (lf 12618104422856248573974) (lf 8043744299713359953998) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986798679) (lf 14966227000) (lf 7986798679) (lf 7986798679))) (node (node (lf 14295474325) (lf 107212047761424) (lf 118761349333048) (lf 14295474325)) (node (lf 35737953558553) (lf 8855301930079440338968) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832853205) (lf 118756383383560) (lf 14832853205) (lf 14832853205)) (node (lf 139105067180253) (lf 111058459811914) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51129237020685) (lf 1597486) (lf 972892981521170502) (lf 51129237020685)) (node (lf 680003) (lf 105564391079976) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 1004418175557320724) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 738665113464373256) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3375385) (lf 666609714423037964) (lf 155659)) (node (lf 8117288054694580748428) (lf 15033983072) (lf 129756868477008) (lf 8117288054694580748428)) (node (lf 14430036103) (lf 9298275998224501112872) (lf 14430036103) (lf 14430036103)) (node (lf 15503777959) (lf 860290893927120932) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731907717) (lf 3162439) (lf 7748542319452104507412) (lf 9731907717)) (node (lf 10773348921001831055364) (lf 1080983770423492698) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 102158438020455122562727954) (lf 1008923970718318638) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7584211049) (lf 122610043404330) (lf 7584211049) (lf 7584211049))) (node (node (lf 79724190736521) (lf 3285391) (lf 91267250389030) (lf 79724190736521)) (node (lf 3154452497) (lf 9150593946049359642640) (lf 3154452497) (lf 3154452497)) (node (lf 14564384921) (lf 9298167936022699835476) (lf 14564384921) (lf 14564384921)) (node (lf 70926621024313) (lf 12818448452) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 7896026202252887867526) (lf 927848735823216664) (lf 118759872921660) (lf 7896026202252887867526)) (node (lf 103916399648939) (lf 9298140881439586730008) (lf 103916399648939) (lf 103916399648939)) (node (lf 778327) (lf 122604942196748) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 115461539561554) (lf 2105591) (lf 2105591)))) (node (node (node (lf 872488965) (lf 3195173) (lf 846753701128798220) (lf 872488965)) (node (lf 1319067) (lf 117660831105070) (lf 1319067) (lf 1319067)) (node (lf 12175328519691862294538) (lf 123157516910646) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449960491) (lf 118758262169636) (lf 7449960491) (lf 7449960491))) (node (node (lf 9597722763) (lf 3244369) (lf 1062930883168501780) (lf 9597722763)) (node (lf 819747502366670982) (lf 7822104113566684741648) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 64327672045651) (lf 8265123229802647207990) (lf 64327672045651) (lf 64327672045651)) (node (lf 7852679251) (lf 122607492726834) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013707411) (lf 3219847) (lf 1062947375842525234) (lf 12013707411)) (node (lf 16308953267) (lf 92369177608216) (lf 16308953267) (lf 16308953267)) (node (lf 104576584825608357357961290) (lf 122606552866852) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615675) (lf 7785406532) (lf 8389615675) (lf 8389615675))) (node (node (lf 119307280490633) (lf 878304192388087836) (lf 990900775847247940) (lf 119307280490633)) (node (lf 12685107357) (lf 136349911810076) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214564941984) (lf 1004423672578670604) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067569) (lf 129757339123820) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1105927) (lf 3326257) (lf 738671707312914452) (lf 1105927)) (node (lf 2214830105) (lf 954870335869190202) (lf 2214830105) (lf 2214830105)) (node (lf 15839494284) (lf 131954281152576) (lf 15839494284) (lf 15839494284)) (node (lf 1639371844329750628) (lf 860285396503117862) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1206980094371930116) (lf 3440987) (lf 90167738564644) (lf 1206980094371930116)) (node (lf 3825541157) (lf 9664053264) (lf 3825541157) (lf 3825541157)) (node (lf 121510599237781) (lf 9150566950839874437184) (lf 121510599237781) (lf 121510599237781)) (node (lf 68727597867093) (lf 14497079352) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981046451145187332) (lf 13086605347) (lf 120952453627960) (lf 10182981046451145187332)) (node (lf 31339772796967) (lf 138548666662936) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605909) (lf 860290892048072712) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727732019293) (lf 122608835002438) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14698127515) (lf 878304193193394216) (lf 115456506216516) (lf 14698127515)) (node (lf 4362575929) (lf 9298113862040845713436) (lf 4362575929) (lf 4362575929)) (node (lf 1925351) (lf 122605479067668) (lf 1925351) (lf 1925351)) (node (lf 17248952545) (lf 630578718380752904) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355901063) (lf 3391803) (lf 81370840236052) (lf 13355901063)) (node (lf 15100813465) (lf 1080977173353726030) (lf 15100813465) (lf 15100813465)) (node (lf 1071978770998018190) (lf 138552827412566) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7449960527) (lf 1062954526560845862) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301723143) (lf 3228003) (lf 90167738761252) (lf 5301723143)) (node (lf 1400875) (lf 9150449830861283524624) (lf 1400875) (lf 1400875)) (node (lf 119311441649815) (lf 9298122896727891165262) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130791) (lf 122608163618876) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677910035) (lf 954870333050617872) (lf 120960775323704) (lf 1677910035)) (node (lf 66524279136281) (lf 8043708241229526974488) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832853149) (lf 105012488110088) (lf 14832853149) (lf 14832853149)) (node (lf 139104127525053) (lf 14496292944) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 85837127663781805736280084) (lf 13087719478) (lf 990900777458040902) (lf 85837127663781805736280084)) (node (lf 1459221260487139394) (lf 131952670539816) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7315693637) (lf 1004423673115541524) (lf 7315693637) (lf 7315693637)) (node (lf 3383707) (lf 74772159856648) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 3522841) (lf 7305649320498383061004) (lf 1204357)) (node (lf 8117414157133615890572) (lf 16107724912) (lf 129750157590608) (lf 8117414157133615890572)) (node (lf 1769670) (lf 13825065006) (lf 1769670) (lf 1769670)) (node (lf 66528037642341) (lf 891817740586237988) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 92919001391241) (lf 3293511) (lf 118757188567060) (lf 92919001391241)) (node (lf 15369314469) (lf 1117015863829921888) (lf 15369314469) (lf 15369314469)) (node (lf 118211795902611) (lf 7084387493895012302902) (lf 118211795902611) (lf 118211795902611)) (node (lf 8657969261) (lf 1062954526829281322) (lf 8657969261) (lf 8657969261))) (node (node (lf 79724123619464) (lf 3195253) (lf 118758664765482) (lf 79724123619464)) (node (lf 7583686673) (lf 85772107743256) (lf 7583686673) (lf 7583686673)) (node (lf 16711885013) (lf 9298140915524447191126) (lf 16711885013) (lf 16711885013)) (node (lf 13872528070710259417144) (lf 122609640030276) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 18143619751945) (lf 981874339165716504) (lf 103361878294588) (lf 18143619751945)) (node (lf 7010609527555859234970) (lf 92369446043676) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827031) (lf 76972189843468) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 1062972121699680338) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1409392645) (lf 3326245) (lf 76972793823244) (lf 1409392645)) (node (lf 1826977) (lf 138551552344110) (lf 1826977) (lf 1826977)) (node (lf 13893197963) (lf 105565599039546) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 990882084351082532) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 3195219) (lf 972868789983297572) (lf 11476787339)) (node (lf 1035927981061849222) (lf 9297843639466133225488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 64327135158293) (lf 9298239977124063477814) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255332403) (lf 105015977410616) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161240211) (lf 3441021) (lf 118759202127922) (lf 14161240211)) (node (lf 133602945163411) (lf 8264898033328603856920) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733439179) (lf 14966128703) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599027) (lf 122608834707526) (lf 16980599027) (lf 16980599027))) (node (node (lf 972861642219094152) (lf 981891931620196380) (lf 118760812396612) (lf 972861642219094152)) (node (lf 16980123837) (lf 9150404801462079504412) (lf 16980123837) (lf 16980123837)) (node (lf 876647) (lf 1062926485121916940) (lf 876647) (lf 876647)) (node (lf 8658034785) (lf 122610311299164) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2617368583) (lf 3277107) (lf 747678905762365460) (lf 2617368583)) (node (lf 2214797329) (lf 1080971125435793466) (lf 2214797329) (lf 2214797329)) (node (lf 61028331806791) (lf 123159127523406) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104396091627) (lf 860290894061338662) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 86321394720901) (lf 3244381) (lf 846766896878944292) (lf 86321394720901)) (node (lf 57728185999397) (lf 113259361976336) (lf 57728185999397) (lf 57728185999397)) (node (lf 120960574963860) (lf 9298167925027583557696) (lf 120960574963860) (lf 120960574963860)) (node (lf 13724918087124272316500) (lf 6979838008) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10537312403) (lf 123158389325859) (lf 108857020432440) (lf 10537312403)) (node (lf 93696104730989123407757334) (lf 7600878297068635340824) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555767837) (lf 891817738707189768) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329235005) (lf 118760812568650) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111115) (lf 963877533915988008) (lf 120954064437316) (lf 14698111115)) (node (lf 140750441922748) (lf 9298140883638609985564) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990891) (lf 122605479165972) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 666607515399782408) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13745036271621) (lf 3375425) (lf 8707709960891962720276) (lf 13745036271621)) (node (lf 8265006124671490523280) (lf 1008922875703066708) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 62127843434513) (lf 138553095848026) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449731119) (lf 105014769418282) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892722831) (lf 3178857) (lf 118758262603812) (lf 13892722831)) (node (lf 102266058326154) (lf 9298086833846011674640) (lf 102266058326154) (lf 102266058326154)) (node (lf 9076798002144061571270) (lf 9150593980134220103758) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880247) (lf 105015977771068) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838659603) (lf 1080971122617221136) (lf 120954064437304) (lf 5838659603)) (node (lf 66524279021593) (lf 7896161310237346398232) (lf 66524279021593) (lf 66524279021593)) (node (lf 123709890928797) (lf 74774576095240) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872513899808129212) (lf 6980100176) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86322065875085) (lf 12886237248) (lf 972892981789605962) (lf 86322065875085)) (node (lf 11953940565910645915652) (lf 9150404808059149271080) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6778560549) (lf 1062930883168428052) (lf 6778560549) (lf 6778560549)) (node (lf 3260681) (lf 846751502105542664) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 90117) (lf 3244301) (lf 74774575874056) (lf 90117)) (node (lf 121506840682645) (lf 14228414548) (lf 990902976481296458) (lf 121506840682645)) (node (lf 12027664488512300269574) (lf 8265069178910537269288) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274567) (lf 1004393987374891044) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740061028098951421956) (lf 3547567) (lf 945837291111743508) (lf 9740061028098951421956)) (node (lf 1351843) (lf 981902379597906006) (lf 1351843) (lf 1351843)) (node (lf 12396716473473078771728) (lf 138554572243056) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16040943823) (lf 93464864260138) (lf 16040943823) (lf 16040943823))) (node (node (lf 9346855575561) (lf 3342697) (lf 118758396330022) (lf 9346855575561)) (node (lf 3154468903) (lf 9298113855443775946768) (lf 3154468903) (lf 3154468903)) (node (lf 123709622509781) (lf 8265105231896812109908) (lf 123709622509781) (lf 123709622509781)) (node (lf 2039929) (lf 122608163913788) (lf 2039929) (lf 2039929))) (node (node (lf 12282175639) (lf 10939990040) (lf 103361072889916) (lf 12282175639)) (node (lf 67624059232307) (lf 8043744270026546003992) (lf 67624059232307) (lf 67624059232307)) (node (lf 14832803997) (lf 860277698176778252) (lf 14832803997) (lf 14832803997)) (node (lf 1056863) (lf 14966227024) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1597575) (lf 3359007) (lf 801717704855011340) (lf 1597575)) (node (lf 221199) (lf 16912769148) (lf 120960775520348) (lf 221199)) (node (lf 1663051) (lf 16107044910) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004648) (lf 1004413778584485924) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1138699) (lf 3260747) (lf 8117513229723985657876) (lf 1138699)) (node (lf 56628540203047) (lf 1117024662070427760) (lf 56628540203047) (lf 56628540203047)) (node (lf 8929206034056162730178) (lf 8043645207327418089526) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140753663541484) (lf 105015306387506) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1543675923) (lf 3252619) (lf 118758664962090) (lf 1543675923)) (node (lf 1369155863667081232) (lf 7822122132363240767512) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 9150593986187843240088) (lf 8855446081551400173658) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 16712122584) (lf 12818645060) (lf 16712122584) (lf 16712122584))) (node (node (lf 10330428896601853558792) (lf 1116999920173121560) (lf 8707854098070271393852) (lf 10330428896601853558792)) (node (lf 1548349) (lf 105563585773596) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450695200) (lf 76972189941772) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023647) (lf 120960775348316) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630814725) (lf 3195179) (lf 76972793921548) (lf 4630814725)) (node (lf 1237135) (lf 963877534855512118) (lf 1237135) (lf 1237135)) (node (lf 15906611403) (lf 136351925076026) (lf 15906611403) (lf 15906611403)) (node (lf 16040943787) (lf 1062954526426628132) (lf 16040943787) (lf 16040943787))) (node (node (lf 7453250302387237781643) (lf 3359063) (lf 90164517339172) (lf 7453250302387237781643)) (node (lf 57727112241189) (lf 8855139796094808195088) (lf 57727112241189) (lf 57727112241189)) (node (lf 12544308438262509879364) (lf 9298167921729048674362) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16846315699) (lf 122608834625592) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944596496389) (lf 3408255) (lf 103361072824376) (lf 15944596496389)) (node (lf 12684927125) (lf 105563317338136) (lf 12684927125) (lf 12684927125)) (node (lf 9224371956933029675162) (lf 860277697908342792) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 990900776048754758) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959660571) (lf 11274616867) (lf 120952453726276) (lf 3959660571)) (node (lf 516155) (lf 9298023790048298139676) (lf 516155) (lf 516155)) (node (lf 942147) (lf 1004392886789505044) (lf 942147) (lf 942147)) (node (lf 17249050873) (lf 129749620686943) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 9597689991) (lf 3506487) (lf 81368424316948) (lf 9597689991)) (node (lf 6510092321) (lf 1080971125838446656) (lf 6510092321) (lf 6510092321)) (node (lf 61028197523471) (lf 119860995244116) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980517101) (lf 1004413778718703654) (lf 16980517101) (lf 16980517101))) (node (node (lf 1171471) (lf 3440993) (lf 891802891542118436) (lf 1171471)) (node (lf 57728185999369) (lf 131951059927056) (lf 57728185999369) (lf 57728185999369)) (node (lf 12618104422856248672326) (lf 8265096221399022469198) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8121147479) (lf 129749620613176) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108257235077) (lf 10939924496) (lf 120952453726264) (lf 117108257235077)) (node (lf 1107989974220062870) (lf 7600923333064909127704) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709890978005) (lf 122604673957896) (lf 123709890978005) (lf 123709890978005)) (node (lf 114852675792889672121417788) (lf 1062960569982378058) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537319477269) (lf 376867) (lf 909835984165224518) (lf 33537319477269)) (node (lf 565315) (lf 11274666024) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 81370236452884) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260675) (lf 6125057697579801018376) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 90119) (lf 3277077) (lf 945830696323792904) (lf 90119)) (node (lf 121508719730837) (lf 15033172003) (lf 115456506216528) (lf 121508719730837)) (node (lf 15503843527) (lf 8855446054063609479208) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 1004400584444756004) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268778631) (lf 3260741) (lf 891794095449096212) (lf 10268778631)) (node (lf 1351717) (lf 1117010368419266646) (lf 1351717) (lf 1351717)) (node (lf 50033618214931) (lf 954868679756480558) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129856946281) (lf 93464864358442) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5435957261) (lf 3309933) (lf 846767996390572070) (lf 5435957261)) (node (lf 61026049777679) (lf 8855419019271705673744) (lf 61026049777679) (lf 61026049777679)) (node (lf 136904298930391) (lf 9150566961834990714964) (lf 136904298930391) (lf 136904298930391)) (node (lf 70926621122665) (lf 111063492804676) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12282159239) (lf 878301993096364056) (lf 909830485801779260) (lf 12282159239)) (node (lf 67623924949035) (lf 8265123213309972791320) (lf 67623924949035) (lf 67623924949035)) (node (lf 1826911) (lf 1004393985764278284) (lf 1826911) (lf 1826911)) (node (lf 974943) (lf 990907379560972370) (lf 974943) (lf 974943)))) (node (node (node (lf 1597587) (lf 3490079) (lf 76971183112204) (lf 1597587)) (node (lf 778263) (lf 107215269134382) (lf 129750157590632) (lf 778263)) (node (lf 12175328519692063694914) (lf 105565330604086) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7315742795) (lf 945860936114782244) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885804043) (lf 3490127) (lf 118757188763668) (lf 2885804043)) (node (lf 88859811120682653817520134) (lf 83572547584016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8929206034056095482002) (lf 9150512902146787754038) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17181843692) (lf 122607492530226) (lf 17181843692) (lf 17181843692))) (node (node (lf 5570453523) (lf 3506553) (lf 990885384295252010) (lf 5570453523)) (node (lf 11289920815357025861650) (lf 8855139800492854706200) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 67626206978075) (lf 9150666047623862812768) (lf 67626206978075) (lf 67626206978075)) (node (lf 8389615731) (lf 129749620613188) (lf 8389615731) (lf 8389615731))) (node (node (lf 119307280507029) (lf 13087506460) (lf 108857020432452) (lf 119307280507029)) (node (lf 68723839311901) (lf 119857237147676) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564942040) (lf 118756651819020) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9445859000902036996286) (lf 14496366687) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 118756651991052) (lf 10000375941)) (node (lf 1826959) (lf 1116999922186387510) (lf 1826959) (lf 1826959)) (node (lf 15839494346) (lf 117660629778496) (lf 15839494346) (lf 15839494346)) (node (lf 68727060930667) (lf 122606553301028) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1206973497100812292) (lf 3539287) (lf 990882084149461028) (lf 1206973497100812292)) (node (lf 31338833174537) (lf 8264898028930557345808) (lf 31338833174537) (lf 31338833174537)) (node (lf 121510599237843) (lf 9150512907644345892928) (lf 121510599237843) (lf 121510599237843)) (node (lf 66528306159701) (lf 115461539381304) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10182981046451145187346) (lf 3539327) (lf 5369266232) (lf 10182981046451145187346)) (node (lf 11946721428) (lf 123155503644696) (lf 11946721428) (lf 11946721428)) (node (lf 53332555817045) (lf 1004400582565707784) (lf 53332555817045) (lf 53332555817045)) (node (lf 9298289549712696230074) (lf 1062958370959122502) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361555) (lf 92369915854888) (lf 118761349333060) (lf 10537361555)) (node (lf 1564859) (lf 7896161312436369653788) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 1004396185324437524) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 14966227048) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208351879) (lf 3277113) (lf 945837291111645204) (lf 11208351879)) (node (lf 15100813469) (lf 981897981551394894) (lf 15100813469) (lf 15100813469)) (node (lf 1071978770998051014) (lf 138552693194836) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211047) (lf 1004423674323501094) (lf 7584211047) (lf 7584211047))) (node (node (lf 3154239499) (lf 3539297) (lf 990882084149657636) (lf 3154239499)) (node (lf 92919873962120) (lf 7084369458605781860368) (lf 92919873962120) (lf 92919873962120)) (node (lf 119311441748167) (lf 8265105228598277226574) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798647) (lf 105015977476156) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295408773) (lf 878301992559493136) (lf 990907372917112888) (lf 14295408773)) (node (lf 66524816023607) (lf 9150449835259330035736) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053766869) (lf 122610043125768) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067180221) (lf 122609103437898) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51131384569869) (lf 12214255651) (lf 8117513257211776352326) (lf 51131384569869)) (node (lf 1630403) (lf 113260972589096) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 118757188689940) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 747672308692598792) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408153) (lf 666609715228344332) (lf 77978150488493595035746308)) (node (lf 8117414157133615939732) (lf 16107044899) (lf 14496464976) (lf 8117414157133615939732)) (node (lf 127008023109831) (lf 12214255662) (lf 127008023109831) (lf 127008023109831)) (node (lf 1108016365720617126) (lf 105014366863396) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 92919001325701) (lf 3211591) (lf 972888580119150612) (lf 92919001325701)) (node (lf 10773348921001831055364) (lf 1117012567442522202) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 102158438020456222074355730) (lf 1008926169741606958) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7584211025) (lf 1004423674591936554) (lf 7584211025) (lf 7584211025))) (node (node (lf 88520417976457) (lf 3457393) (lf 118758396723238) (lf 88520417976457)) (node (lf 7583686697) (lf 9298167898639304491024) (lf 7583686697) (lf 7583686697)) (node (lf 15101272277) (lf 8265123247394833252438) (lf 15101272277) (lf 15101272277)) (node (lf 13872528070710259515496) (lf 6375997508) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1253401) (lf 954870333587488792) (lf 990895278289190972) (lf 1253401)) (node (lf 138001394393267) (lf 9150593950447406153752) (lf 138001394393267) (lf 138001394393267)) (node (lf 778319) (lf 860290892316508172) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 115455701016658) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 846753702739410956) (lf 1409359877)) (node (lf 1319063) (lf 119859854393390) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385788735498) (lf 131953610063926) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255266891) (lf 118758262431780) (lf 8255266891) (lf 8255266891))) (node (node (lf 10403029131) (lf 3260753) (lf 81371645935636) (lf 10403029131)) (node (lf 1035927981128999074) (lf 8043465042451602014224) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 51132995624981) (lf 9150566945342316298294) (lf 51132995624981) (lf 51132995624981)) (node (lf 7852679219) (lf 1062972119552196658) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161191059) (lf 3375485) (lf 945853783786258482) (lf 14161191059)) (node (lf 12550824083) (lf 6715371531134182948888) (lf 12550824083) (lf 12550824083)) (node (lf 104575551798932480008470554) (lf 122606687084582) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8255332443) (lf 14966227012) (lf 8255332443) (lf 8255332443))) (node (node (lf 720660063086346376) (lf 927848736091652124) (lf 108859436351556) (lf 720660063086346376)) (node (lf 16980091067) (lf 138548935098396) (lf 16980091067) (lf 16980091067)) (node (lf 1153045214564909216) (lf 76972794044428) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658067553) (lf 14497079412) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1006706695) (lf 3162419) (lf 738671708118220820) (lf 1006706695)) (node (lf 2214830097) (lf 963877535123947578) (lf 2214830097) (lf 2214830097)) (node (lf 1695823) (lf 136352327729216) (lf 1695823) (lf 1695823)) (node (lf 1639378441600868458) (lf 1004400584578973734) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 86321394720907) (lf 3490139) (lf 7305757420083579682852) (lf 86321394720907)) (node (lf 2751766537) (lf 100065222246416) (lf 2751766537) (lf 2751766537)) (node (lf 120960776315090) (lf 9298140903429819285568) (lf 120960776315090) (lf 120960776315090)) (node (lf 66528306045013) (lf 14496292920) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 86321931657363) (lf 107214866432035) (lf 6979878968) (lf 86321931657363)) (node (lf 31339772698647) (lf 819738698689396760) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398294557) (lf 105012487815176) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926889492573) (lf 111057050402890) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12550627475) (lf 878307491728326696) (lf 120960775323716) (lf 12550627475)) (node (lf 96718788228421268288241696) (lf 8043744272225569259548) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990887) (lf 860290892853379092) (lf 1990887) (lf 1990887)) (node (lf 17248952513) (lf 6936606350433440595976) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13356032135) (lf 3506491) (lf 1062930883168108564) (lf 13356032135)) (node (lf 12953329809) (lf 1135020368882270286) (lf 12953329809) (lf 12953329809)) (node (lf 8781650092016033906830) (lf 123159932829786) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449960495) (lf 1062972118746890278) (lf 7449960495) (lf 7449960495))) (node (node (lf 5301985295) (lf 3260771) (lf 972892979239469092) (lf 5301985295)) (node (lf 10994736874783047434250) (lf 7896134284241535614992) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 135804116164807) (lf 8265123242996786741326) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130775) (lf 945860937725395004) (lf 16712130775) (lf 16712130775))) (node (node (lf 1677910023) (lf 963877532305375248) (lf 14496366648) (lf 1677910023)) (node (lf 35737953443865) (lf 8265069170114444247064) (lf 35737953443865) (lf 35737953443865)) (node (lf 139103053766813) (lf 74773770788872) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606910172) (lf 14967046224) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85837127663781805736280076) (lf 12483584058) (lf 945866977925791818) (lf 85837127663781805736280076)) (node (lf 1459212463387459588) (lf 136350717116456) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7315693605) (lf 105013293416468) (lf 7315693605) (lf 7315693605)) (node (lf 3408135) (lf 118756383064072) (lf 3408135) (lf 3408135))))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 738667310071709708) (lf 1335429)) (node (lf 270363) (lf 16643981347) (lf 990910679370924114) (lf 270363)) (node (lf 14497136776) (lf 14227767342) (lf 14497136776) (lf 14497136776)) (node (lf 66528037642281) (lf 891802892548751396) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10268844169) (lf 3342663) (lf 81370840432660) (lf 10268844169)) (node (lf 15369281669) (lf 1117015865977405536) (lf 15369281669) (lf 15369281669)) (node (lf 133605361361107) (lf 8855274924974350483510) (lf 133605361361107) (lf 133605361361107)) (node (lf 7584194641) (lf 1062972119015325738) (lf 7584194641) (lf 7584194641))) (node (node (lf 87970662170764) (lf 3228021) (lf 93465468141610) (lf 87970662170764)) (node (lf 4362412049) (lf 6715317487938654404632) (lf 4362412049) (lf 4362412049)) (node (lf 14564368537) (lf 8855446079352376918102) (lf 14564368537) (lf 14564368537)) (node (lf 13872528070710125199416) (lf 14496292932) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 31338296188949) (lf 981891931351760920) (lf 8707809062073997606972) (lf 31338296188949)) (node (lf 9224227824150620029098) (lf 9150341751067296202780) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 122604942295052) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 115456506216511) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 891789697402585100) (lf 2483134469)) (node (lf 1269911) (lf 878304194132918326) (lf 1269911) (lf 1269911)) (node (lf 15772377291) (lf 113262180548666) (lf 15772377291) (lf 15772377291)) (node (lf 16846266603) (lf 1004423674189283364) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624270987) (lf 3227987) (lf 747687705076613156) (lf 13624270987)) (node (lf 1384489) (lf 85771570872336) (lf 1384489) (lf 1384489)) (node (lf 64327672045637) (lf 8265006138411358617658) (lf 64327672045637) (lf 64327672045637)) (node (lf 7718199347) (lf 103360468844600) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161436819) (lf 3506557) (lf 990889782341763122) (lf 14161436819)) (node (lf 8929061901273685835922) (lf 9150341748868272947224) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139091) (lf 12818645087) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599019) (lf 945864779774967878) (lf 16980599019) (lf 16980599019))) (node (node (lf 972865490711134344) (lf 1008913529384468508) (lf 990902974870536260) (lf 972865490711134344)) (node (lf 139101174472861) (lf 8264979100320919928860) (lf 139101174472861) (lf 139101174472861)) (node (lf 942183) (lf 105012756643852) (lf 942183) (lf 942183)) (node (lf 8658034753) (lf 1062970465587028060) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4764852231) (lf 3309875) (lf 747678907372978196) (lf 4764852231)) (node (lf 4362346521) (lf 1116999922454822970) (lf 4362346521) (lf 4362346521)) (node (lf 44535523106831) (lf 131955220676686) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177963) (lf 1004406082137194534) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731940485) (lf 3277149) (lf 8707709969688055742500) (lf 9731940485)) (node (lf 57727112224777) (lf 116557896908816) (lf 57727112224777) (lf 57727112224777)) (node (lf 120960776315028) (lf 9150666030031676768320) (lf 120960776315028) (lf 120960776315028)) (node (lf 13724936101522781798484) (lf 12818645048) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 117108525670547) (lf 136352529055779) (lf 118760543928376) (lf 117108525670547)) (node (lf 100617327796375) (lf 8043600154838469885976) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057693) (lf 891787499385962504) (lf 68725987057693) (lf 68725987057693)) (node (lf 68726792364093) (lf 990902975072010314) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698373275) (lf 1008913530189774888) (lf 129749620686916) (lf 14698373275)) (node (lf 1153027620231151776) (lf 8855446047466539712540) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925315) (lf 891794096455729172) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 666607516205088776) (lf 3187075) (lf 3187075)))) (node (node (node (lf 22541666230281) (lf 3408193) (lf 846758101591228436) (lf 22541666230281)) (node (lf 303139) (lf 1008922877850550356) (lf 303139) (lf 303139)) (node (lf 62128917192721) (lf 131956428636256) (lf 62128917192721) (lf 62128917192721)) (node (lf 110620845065368920025317422) (lf 122606955462698) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13892706443) (lf 3211625) (lf 1062939679261524004) (lf 13892706443)) (node (lf 128655344099490) (lf 7896161305839299887120) (lf 128655344099490) (lf 128655344099490)) (node (lf 8191327264458147414166) (lf 9298167932724164952142) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 122608163815484) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838659591) (lf 1135014318145765392) (lf 129749620686904) (lf 5838659591)) (node (lf 11511056563710617518104) (lf 8043735262827291246616) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 16980386013) (lf 122604674252808) (lf 16980386013) (lf 16980386013)) (node (lf 1139548160517701820) (lf 14966128720) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 103914386186389) (lf 12885450816) (lf 8117513259410799607882) (lf 103914386186389)) (node (lf 1630279) (lf 7600923341861002149928) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 1062972117538930708) (lf 15906676901) (lf 15906676901)) (node (lf 3293449) (lf 846751503716155400) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 155653) (lf 3293453) (lf 945830694042075144) (lf 155653)) (node (lf 103914654638221) (lf 14228676692) (lf 118761349333072) (lf 103914654638221)) (node (lf 12027736546106338197510) (lf 8855364989270316662824) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274535) (lf 860280998322323492) (lf 7047274535) (lf 7047274535))) (node (node (lf 92918464454791) (lf 3178821) (lf 118757188468756) (lf 92918464454791)) (node (lf 1368227) (lf 1008923975214694486) (lf 1368227) (lf 1368227)) (node (lf 1728595) (lf 138555109113976) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 122606955561002) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973581) (lf 3178861) (lf 91266444886054) (lf 1140973581)) (node (lf 3154468879) (lf 8265105194513416765456) (lf 3154468879) (lf 3154468879)) (node (lf 14564384981) (lf 8855401042256591503444) (lf 14564384981) (lf 14564384981)) (node (lf 66528440393833) (lf 108864469516356) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429659287) (lf 10201096216) (lf 1062952873400762428) (lf 14429659287)) (node (lf 33539064422427) (lf 8265105198911463276568) (lf 33539064422427) (lf 33539064422427)) (node (lf 139103053717661) (lf 738667311078342668) (lf 139103053717661) (lf 139103053717661)) (node (lf 1007735) (lf 118761350226002) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1204363) (lf 3408159) (lf 846753699786588172) (lf 1204363)) (node (lf 516123) (lf 16913031292) (lf 129756868477032) (lf 516123)) (node (lf 58829979639883) (lf 16643981358) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196226605860044840) (lf 105014366961700) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1006739467) (lf 3293515) (lf 945837292588253204) (lf 1006739467)) (node (lf 56628003266567) (lf 1135039060579942512) (lf 56628003266567) (lf 56628003266567)) (node (lf 8043744303020015894674) (lf 8265006136212335362102) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175186156) (lf 122607492431922) (lf 16175186156) (lf 16175186156))) (node (node (lf 1812111379) (lf 3375481) (lf 8117513241818613563434) (lf 1812111379)) (node (lf 1466419) (lf 7895909108658213191704) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 9150593986731289870426) (lf 1794139) (lf 1794139)) (node (lf 140754200477912) (lf 6980100164) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10330428900450345598984) (lf 1135014318682636312) (lf 990895279899902012) (lf 10330428900450345598984)) (node (lf 35738222026781) (lf 113260167282716) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095471648) (lf 945860934504169484) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023615) (lf 122610312216668) (lf 2023615) (lf 2023615)))) (node (node (node (lf 9463472261) (lf 3244331) (lf 76973599227916) (lf 9463472261)) (node (lf 1564823) (lf 981891933365026870) (lf 1564823) (lf 1564823)) (node (lf 14832722061) (lf 138550948364346) (lf 14832722061) (lf 14832722061)) (node (lf 16846250155) (lf 1062972118612672548) (lf 16846250155) (lf 16846250155))) (node (node (lf 1155085) (lf 3408215) (lf 90165322645540) (lf 1155085)) (node (lf 3825541159) (lf 92368640737296) (lf 3825541159) (lf 3825541159)) (node (lf 12544200348022960848916) (lf 9298276008120105762874) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16309182643) (lf 122609103093816) (lf 16309182643) (lf 16309182643))) (node (node (lf 46731190542357) (lf 3441023) (lf 1062952873400696888) (lf 46731190542357)) (node (lf 103366039732372) (lf 113259898847256) (lf 103366039732372) (lf 103366039732372)) (node (lf 9224371956933029609626) (lf 1004392885984198664) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 1004423676470984774) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107144219) (lf 11275624488) (lf 6979977284) (lf 6107144219)) (node (lf 516151) (lf 8043708243428550230044) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 860278798225293332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 129757338239080) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10134560903) (lf 3522871) (lf 891794094777892884) (lf 10134560903)) (node (lf 10805813401) (lf 1116999922857476160) (lf 10805813401) (lf 10805813401)) (node (lf 100949364644900102929465358) (lf 123159530176596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484325) (lf 122606687223846) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140973575) (lf 3473761) (lf 8117459195324550135844) (lf 1140973575)) (node (lf 92919941079177) (lf 136349106503696) (lf 92919941079177) (lf 92919941079177)) (node (lf 12617996332616565440534) (lf 8855392031758801862734) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8121147447) (lf 129757338239032) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295441557) (lf 9664225296) (lf 6979977272) (lf 14295441557)) (node (lf 9076653868811560468630) (lf 8043645190834743672856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305051) (lf 945860934235734024) (lf 15101305051) (lf 15101305051)) (node (lf 114852565098911132447113276) (lf 1062972121162809418) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51129505521685) (lf 1335342) (lf 945864778902536262) (lf 51129505521685)) (node (lf 581699) (lf 100066832859176) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 122605479264276) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 738665109437841416) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155655) (lf 3293461) (lf 1062924286098735112) (lf 155655)) (node (lf 121508719730829) (lf 15033720928) (lf 120960775323728) (lf 121508719730829)) (node (lf 13893165191) (lf 9150593959243499175976) (lf 13893165191) (lf 13893165191)) (node (lf 16577781959) (lf 105014366765092) (lf 16577781959) (lf 16577781959))) (node (node (lf 11342520455) (lf 3293509) (lf 7748524305053594992660) (lf 11342520455)) (node (lf 1315073083908046852) (lf 1135024766928781398) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 102158438020456222141603906) (lf 1008911876090232878) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129856946257) (lf 945860936517435434) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5435957257) (lf 3342701) (lf 91264834371622) (lf 5435957257)) (node (lf 91277957943849737030778894) (lf 9298140877041540218896) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123709622509721) (lf 9298140914424935563348) (lf 123709622509721) (lf 123709622509721)) (node (lf 70926621122617) (lf 111057050353732) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14429642887) (lf 878304192119652376) (lf 909830486607085628) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 8855419023669752184856) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 860280996711710732) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 990907373118521426) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 118756651499532) (lf 7158066364012550996100)) (node (lf 516111) (lf 113262784528430) (lf 516111) (lf 516111)) (node (lf 12175256455500754599946) (lf 113261912113206) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315742763) (lf 945846088077295652) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033287691) (lf 3178833) (lf 118757188861972) (lf 5033287691)) (node (lf 100616656707719) (lf 6715299469142098378768) (lf 100616656707719) (lf 100616656707719)) (node (lf 1744981) (lf 8855392018564662329398) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 1004418177570586674) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 3539321) (lf 118759201636402) (lf 10134659219)) (node (lf 12550856883) (lf 9150287705672744402968) (lf 12550856883) (lf 12550856883)) (node (lf 67626072694859) (lf 9298240000213807661152) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615723) (lf 129757338239044) (lf 8389615723) (lf 8389615723))) (node (node (lf 88520954912905) (lf 107212853067804) (lf 945864778902454340) (lf 88520954912905)) (node (lf 12953559227) (lf 123155772080156) (lf 12953559227) (lf 12953559227)) (node (lf 1013431976714764448) (lf 122610043158540) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2105473) (lf 14967046248) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074117765) (lf 3457327) (lf 1062926485658894348) (lf 11074117765)) (node (lf 8191210140627507527822) (lf 1135014320695902262) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14765605004) (lf 119859653066816) (lf 14765605004) (lf 14765605004)) (node (lf 68727060930661) (lf 860280998456541222) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1206980094371930122) (lf 3359067) (lf 90166933258276) (lf 1206980094371930122)) (node (lf 57728185999399) (lf 8855193839290336739344) (lf 57728185999399) (lf 57728185999399)) (node (lf 119311307530389) (lf 8043744292016778559552) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727329415253) (lf 122609640030264) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10182981044251920580612) (lf 107212852977692) (lf 115454224400440) (lf 10182981044251920580612)) (node (lf 12617810068) (lf 131951596797976) (lf 12617810068) (lf 12617810068)) (node (lf 68725987057755) (lf 105012487716872) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 108859436351551) (lf 2072701) (lf 2072701))) (node (node (lf 10537361547) (lf 107213658374184) (lf 990907372917112900) (lf 10537361547)) (node (lf 1564855) (lf 8043735265026314502172) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 1004400583371014164) (lf 1876163) (lf 1876163)) (node (lf 17249018081) (lf 129755190820972) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13355835527) (lf 3326265) (lf 118757188370452) (lf 13355835527)) (node (lf 10805780625) (lf 1008919579315667022) (lf 10805780625) (lf 10805780625)) (node (lf 999912930287337614) (lf 123159664394326) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584211023) (lf 105014501376038) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301723147) (lf 3162467) (lf 90166933454884) (lf 5301723147)) (node (lf 11342758024) (lf 9150404794865009737744) (lf 11342758024) (lf 11342758024)) (node (lf 119311441748119) (lf 8855401038958056620110) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 122608163520572) (lf 7986667575) (lf 7986667575))) (node (node (lf 7822122132367603810436) (lf 878304191582781456) (lf 115455700910136) (lf 7822122132367603810436)) (node (lf 31339772715033) (lf 7822347312344609701912) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733455517) (lf 990866691188293640) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224653533) (lf 115455096930384) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85835946946058649289785356) (lf 12215148598) (lf 945864781184254022) (lf 85835946946058649289785356)) (node (lf 1663171) (lf 116559507521576) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 122610043224084) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 747672311913824264) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 666609716033650700) (lf 1106053)) (node (lf 8117414157133615939724) (lf 16107462768) (lf 120954064437328) (lf 8117414157133615939724)) (node (lf 8486466157489704943750) (lf 12482723886) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642343) (lf 90166329376804) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10268778629) (lf 3227975) (lf 909808496374530068) (lf 10268778629)) (node (lf 1315106069256880132) (lf 1135026965952036954) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 120410953392339) (lf 1080987063388209198) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129722695761) (lf 105014769811498) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 720655664502898824) (lf 3482023) (lf 118758396821542) (lf 720655664502898824)) (node (lf 4362461201) (lf 9150666003643397701648) (lf 4362461201) (lf 4362461201)) (node (lf 136904298930389) (lf 8855419057754612645974) (lf 136904298930389) (lf 136904298930389)) (node (lf 13872528070710259515448) (lf 14965932100) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 31337759301653) (lf 963859940656201752) (lf 103361072988220) (lf 31337759301653)) (node (lf 103916399583387) (lf 9298167903037351002136) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843423) (lf 1004406080392364044) (lf 1843423) (lf 1843423)) (node (lf 2105567) (lf 122609640210514) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 891789696731480076) (lf 2483101701)) (node (lf 1319055) (lf 123158389325870) (lf 1319055) (lf 1319055)) (node (lf 14698537163) (lf 136351656640566) (lf 14698537163) (lf 14698537163)) (node (lf 8255266859) (lf 122610043355172) (lf 8255266859) (lf 8255266859))) (node (node (lf 11476770955) (lf 3293521) (lf 1062930883705405460) (lf 11476770955)) (node (lf 1035920284480454790) (lf 8264825971336519286800) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 64327135158341) (lf 9150593966940080570422) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896979) (lf 97864320278578) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161207443) (lf 3391869) (lf 118759201833010) (lf 14161207443)) (node (lf 16308986035) (lf 7084306412609045069848) (lf 16308986035) (lf 16308986035)) (node (lf 104576584825608357357961242) (lf 122608834625599) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255266907) (lf 909835982755938374) (lf 8255266907) (lf 8255266907))) (node (node (lf 7969714099905612644488) (lf 954870333855924252) (lf 111056043720772) (lf 7969714099905612644488)) (node (lf 139100906021021) (lf 7084369465202851627036) (lf 139100906021021) (lf 139100906021021)) (node (lf 843877) (lf 122604942589964) (lf 843877) (lf 843877)) (node (lf 8658067521) (lf 14967046260) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2617319431) (lf 3195187) (lf 738671709728833556) (lf 2617319431)) (node (lf 4362346525) (lf 981891933633462330) (lf 4362346525) (lf 4362346525)) (node (lf 44535523139655) (lf 138551351017536) (lf 44535523139655) (lf 44535523139655)) (node (lf 1639378441399517284) (lf 105014500982822) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9731940491) (lf 3539291) (lf 7453331372673524531236) (lf 9731940491)) (node (lf 7046766629) (lf 102264245534736) (lf 7046766629) (lf 7046766629)) (node (lf 990910679573217428) (lf 8855446067257749012544) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 68727329300565) (lf 14967046200) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10268876947) (lf 116561319460899) (lf 129749620391992) (lf 10268876947)) (node (lf 93696104730989123407855654) (lf 864774695634190360) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605853) (lf 74773166587912) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366109) (lf 945866978798223434) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111123) (lf 927848736896958504) (lf 14496366660) (lf 14698111123)) (node (lf 141300197728417) (lf 8265123215508996046876) (lf 141300197728417) (lf 141300197728417)) (node (lf 1892547) (lf 1004406080929234964) (lf 1892547) (lf 1892547)) (node (lf 17248821441) (lf 630578719991365640) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1122313) (lf 3522875) (lf 81371645542420) (lf 1122313)) (node (lf 15100813457) (lf 963886881576763476) (lf 15100813457) (lf 15100813457)) (node (lf 62128917192783) (lf 131956025983066) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927759) (lf 105014501474342) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731956875) (lf 3309923) (lf 945846088681275428) (lf 9731956875)) (node (lf 10994736881380117200906) (lf 8855364976076177129488) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 118211661586583) (lf 9150566958536455831630) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130743) (lf 122610043551804) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691192343) (lf 981891930814890000) (lf 129756868476984) (lf 3691192343)) (node (lf 66524816023593) (lf 9150512885654113337368) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101305045) (lf 122604674154504) (lf 15101305045) (lf 15101305045)) (node (lf 1153060609606910140) (lf 120952655151184) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 85837127663780156267462668) (lf 13087752250) (lf 118760812445770) (lf 85837127663780156267462668)) (node (lf 1459221259480481796) (lf 138549740404776) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852564549) (lf 81370840555540) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 74773770469384) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 972867688861040652) (lf 1597573)) (node (lf 270359) (lf 16644333688) (lf 118761349611602) (lf 270359)) (node (lf 1622152) (lf 14362001454) (lf 1622152) (lf 1622152)) (node (lf 13282196226605860044900) (lf 1004411579561197604) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11342585993) (lf 3162443) (lf 1062930883168305172) (lf 11342585993)) (node (lf 1026913085091496068) (lf 1135030262339436640) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 120410819158163) (lf 9150422830154240180278) (lf 120410819158163) (lf 120410819158163)) (node (lf 7584161873) (lf 105014769909802) (lf 7584161873) (lf 7584161873))) (node (node (lf 87970662170760) (lf 3277173) (lf 1062942977796014122) (lf 87970662170760)) (node (lf 7583834153) (lf 6862891440528599253016) (lf 7583834153) (lf 7583834153)) (node (lf 16711950553) (lf 9150593984532266614870) (lf 16711950553) (lf 16711950553)) (node (lf 140754200477912) (lf 14967046212) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 31337759285257) (lf 1008895936929988632) (lf 945859283626115132) (lf 31337759285257)) (node (lf 9224227824150620029082) (lf 10469359644) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 891789698409218060) (lf 1843297) (lf 1843297)) (node (lf 2056415) (lf 115461539659858) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630618117) (lf 3211559) (lf 7748542315054057996300) (lf 4630618117)) (node (lf 1269903) (lf 878307492667850806) (lf 1269903) (lf 1269903)) (node (lf 14698504331) (lf 116560715481146) (lf 14698504331) (lf 14698504331)) (node (lf 15906726091) (lf 105014367158308) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476885643) (lf 3277139) (lf 6936741473815424745508) (lf 11476885643)) (node (lf 2751782949) (lf 7084252365015470014480) (lf 2751782949) (lf 2751782949)) (node (lf 51132995510293) (lf 9150449853951027707962) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880275) (lf 122608163455032) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 1062947375842918450) (lf 7748434236364146507923)) (node (lf 12685041829) (lf 10200924184) (lf 12685041829) (lf 12685041829)) (node (lf 121510733439131) (lf 630578720997998600) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599003) (lf 1004418178912763974) (lf 16980599003) (lf 16980599003))) (node (node (lf 972865490711117960) (lf 1080971123422527516) (lf 111058459639876) (lf 972865490711117960)) (node (lf 16980091037) (lf 8043645193033766928412) (lf 16980091037) (lf 16980091037)) (node (lf 942187) (lf 76973599350796) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 1062972122370768988) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4764917767) (lf 3326259) (lf 747678909788897300) (lf 4764917767)) (node (lf 6509830169) (lf 1135014320964337722) (lf 6509830169) (lf 6509830169)) (node (lf 61028197556295) (lf 136353267253326) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980484331) (lf 105014501081126) (lf 16980484331) (lf 16980484331))) (node (node (lf 10537279629) (lf 3318163) (lf 846766897684250660) (lf 10537279629)) (node (lf 3825541129) (lf 117657408552976) (lf 3825541129) (lf 3825541129)) (node (lf 1761367) (lf 9298239982621621616704) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 6980100152) (lf 2023543) (lf 2023543))) (node (node (lf 14295408787) (lf 878285499884830736) (lf 118760812396600) (lf 14295408787)) (node (lf 855784546461073558) (lf 8264961083723387158552) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 68725718556701) (lf 1004411577682149384) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658419804) (lf 1004423676739420234) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1286173) (lf 1080971124227833896) (lf 7785480260) (lf 1286173)) (node (lf 1153027620231151776) (lf 9150593952646429409308) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925283) (lf 1004411578487455764) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 7748299118475156291592) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9739988966106397196292) (lf 3440961) (lf 891794094777991188) (lf 9739988966106397196292)) (node (lf 319523) (lf 1080980466318344227) (lf 319523) (lf 319523)) (node (lf 1513271053890756686) (lf 136354475212896) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175194347) (lf 860290894329774122) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706439) (lf 3228009) (lf 1062939679798427684) (lf 13892706439)) (node (lf 128654337392778) (lf 8043735258429244735504) (lf 128654337392778) (lf 128654337392778)) (node (lf 9076798002144061571222) (lf 9150666037728258162766) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781943) (lf 1062954528037240892) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838921751) (lf 878287699444989976) (lf 7785480248) (lf 5838921751)) (node (lf 11511308769138242289688) (lf 8265096191712208519192) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 15101304989) (lf 860268902083624972) (lf 15101304989) (lf 15101304989)) (node (lf 1153060608667254972) (lf 129749620613200) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 121506572230805) (lf 13087801408) (lf 945866980207509578) (lf 121506572230805)) (node (lf 56630687948871) (lf 8265006128515753967656) (lf 56630687948871) (lf 56630687948871)) (node (lf 15839568036) (lf 81371645861908) (lf 15839568036) (lf 15839568036)) (node (lf 3326217) (lf 8707709954294892953608) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 286725) (lf 3326221) (lf 74773770665992) (lf 286725)) (node (lf 103914386137229) (lf 14362894422) (lf 990907372917112912) (lf 103914386137229)) (node (lf 12027736550504384708614) (lf 9150512894450206359592) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6912794663) (lf 1004396186398179364) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731907719) (lf 3195205) (lf 990873288056537108) (lf 9731907719)) (node (lf 1400995) (lf 1008923977362178134) (lf 1400995) (lf 1400995)) (node (lf 50033618231379) (lf 864791188308672558) (lf 50033618231379) (lf 50033618231379)) (node (lf 1080995317913796814) (lf 1004411579963850794) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1140957193) (lf 3195245) (lf 1062940778772758566) (lf 1140957193)) (node (lf 3154436111) (lf 8855401004873196158992) (lf 3154436111) (lf 3154436111)) (node (lf 119311441764505) (lf 8265123246295321624660) (lf 119311441764505) (lf 119311441764505)) (node (lf 66528440393785) (lf 108858027065412) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12282159251) (lf 13087473688) (lf 103361878196284) (lf 12282159251)) (node (lf 67624059232299) (lf 8855401009271242670104) (lf 67624059232299) (lf 67624059232299)) (node (lf 16980353181) (lf 1004392886252634124) (lf 16980353181) (lf 16980353181)) (node (lf 1007727) (lf 118761349439570) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1597579) (lf 3440927) (lf 76970377805836) (lf 1597579)) (node (lf 778267) (lf 107214597963822) (lf 14496465000) (lf 778267)) (node (lf 50033081278475) (lf 16912449582) (lf 50033081278475) (lf 50033081278475)) (node (lf 13282196226605860028456) (lf 90166329475108) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 2885787659) (lf 3359055) (lf 945837293393559572) (lf 2885787659)) (node (lf 88859811120685952419553314) (lf 1135043453861691459) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8929188018558074372242) (lf 8855301946572114755638) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753663541484) (lf 1004411580500721714) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3422724115) (lf 3424633) (lf 118758665158698) (lf 3422724115)) (node (lf 11289668611578869858322) (lf 8043483061248158040088) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 51133398278219) (lf 9298167939321234718810) (lf 51133398278219) (lf 51133398278219)) (node (lf 17181909208) (lf 14966128708) (lf 17181909208) (lf 17181909208))) (node (node (lf 10330428900450345582600) (lf 878294296783290396) (lf 1062952873401057340) (lf 10330428900450345582600)) (node (lf 68723839311931) (lf 116558702215196) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976450596896) (lf 945832893937762316) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1958111) (lf 14496366655) (lf 1958111) (lf 1958111)))) (node (node (node (lf 10000343173) (lf 3309867) (lf 945832895347048460) (lf 10000343173)) (node (lf 1826967) (lf 1008913531129298998) (lf 1826967) (lf 1826967)) (node (lf 15906463885) (lf 113262583201856) (lf 15906463885) (lf 15906463885)) (node (lf 15772246187) (lf 105014367256612) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944059559947) (lf 3424599) (lf 945846087204667428) (lf 15944059559947)) (node (lf 2751782921) (lf 7084306408210998558736) (lf 2751782921) (lf 2751782921)) (node (lf 12544308438262509879316) (lf 7896134310629814681664) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1126035163082014898) (lf 6375997496) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 10182728842672787832836) (lf 3473791) (lf 103361878130744) (lf 10182728842672787832836)) (node (lf 12617924772) (lf 116558433779736) (lf 12617924772) (lf 12617924772)) (node (lf 9224371956382669815962) (lf 860278797419986952) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 108858631249990) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959644171) (lf 11274838056) (lf 129749620490308) (lf 3959644171)) (node (lf 516143) (lf 8265069172313467502620) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 1004393986301149204) (lf 1892581) (lf 1892581)) (node (lf 17249050849) (lf 12818743400) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208302727) (lf 3178809) (lf 909808493555810324) (lf 11208302727)) (node (lf 10805813393) (lf 954876383787122766) (lf 10805813393) (lf 10805813393)) (node (lf 100949364644900102929432590) (lf 131955623329876) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135039063399416036) (lf 1004418176765280294) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3154255887) (lf 3490145) (lf 891802893958037540) (lf 3154255887)) (node (lf 92919873962120) (lf 138548129792016) (lf 92919873962120) (lf 92919873962120)) (node (lf 12618104422856248672278) (lf 9298113889528636407886) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986896983) (lf 12818743352) (lf 7986896983) (lf 7986896983))) (node (node (lf 10537312389) (lf 13087408144) (lf 129749620490296) (lf 10537312389)) (node (lf 35737953558569) (lf 8265006119719660945432) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103322218715) (lf 1004418174752014344) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792886373586534460) (lf 111058459639871) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537050976269) (lf 548910) (lf 108859436433478) (lf 33537050976269)) (node (lf 614467) (lf 102265856147496) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 945837291984273428) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 738665112659066888) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 286727) (lf 3326229) (lf 6051198665889813790732) (lf 286727)) (node (lf 6936696433977169445004) (lf 15033172035) (lf 14496366672) (lf 6936696433977169445004)) (node (lf 15503909063) (lf 9150666016837537234984) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 122606552809508) (lf 16577781927) (lf 16577781927))) (node (node (lf 92918464454789) (lf 3342661) (lf 891794097865015316) (lf 92918464454789)) (node (lf 1315106069458231330) (lf 1008926176385433690) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 102158438002440724053245970) (lf 1116998268757737518) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856913489) (lf 1004418177033715754) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5436088337) (lf 3211631) (lf 118758396526630) (lf 5436088337)) (node (lf 4362461225) (lf 8855446040869469945872) (lf 4362461225) (lf 4362461225)) (node (lf 16711885015) (lf 9150593983432754987092) (lf 16711885015) (lf 16711885015)) (node (lf 66528306077753) (lf 122609103093828) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429905047) (lf 878307490654584856) (lf 945859281344397372) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 9150566928849641881624) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778331) (lf 105012756152332) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 1004423677276291154) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1089541) (lf 3178789) (lf 76972793724940) (lf 1089541)) (node (lf 86441664369572614215221262) (lf 116561319460910) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175328513094792527882) (lf 116560447045686) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449960523) (lf 1004418176631062564) (lf 7449960523) (lf 7449960523))) (node (node (lf 5033517067) (lf 3211601) (lf 990873289667346452) (lf 5033517067)) (node (lf 127005875314855) (lf 7084234350616960499728) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132995625029) (lf 8855401025763917086774) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255348851) (lf 1004423675128807474) (lf 8255348851) (lf 8255348851))) (node (node (lf 10403094675) (lf 3187075) (lf 97863514652722) (lf 10403094675)) (node (lf 12282388627) (lf 9297861658262689251352) (lf 12282388627) (lf 12282388627)) (node (lf 50033349713947) (lf 9298276029010826690656) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615707) (lf 12818743364) (lf 8389615707) (lf 8389615707))) (node (node (lf 119307817394325) (lf 878301993364799516) (lf 118760543928388) (lf 119307817394325)) (node (lf 139101174472891) (lf 131951865233436) (lf 139101174472891) (lf 139101174472891)) (node (lf 9445746397716005191840) (lf 990868890211549196) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658067577) (lf 129756868477023) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11074183301) (lf 3178801) (lf 738671706507608084) (lf 11074183301)) (node (lf 1318945) (lf 927848738104918074) (lf 1318945) (lf 1318945)) (node (lf 15839346828) (lf 123158187999296) (lf 15839346828) (lf 15839346828)) (node (lf 13429788193594314408036) (lf 1004396186532397094) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1206980094170578948) (lf 3391835) (lf 1062939679261130788) (lf 1206980094170578948)) (node (lf 57727112241161) (lf 9150341744470226436112) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510330785941) (lf 8265123235300205346880) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727597867109) (lf 14496030776) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10182981046450943836164) (lf 1597475) (lf 14496071736) (lf 10182981046450943836164)) (node (lf 1499191) (lf 136349643374616) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 122604673761288) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732084845) (lf 108859436556358) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550643867) (lf 878301994170105896) (lf 115455700910148) (lf 12550643867)) (node (lf 1581121) (lf 8265096193911231774748) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 105013293023252) (lf 1876131) (lf 1876131)) (node (lf 17249018049) (lf 129757338304620) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11208417415) (lf 3359035) (lf 990873288056438804) (lf 11208417415)) (node (lf 12953329817) (lf 1080977167783411747) (lf 12953329817) (lf 12953329817)) (node (lf 1071978770998050958) (lf 131955757547606) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584210991) (lf 122606687420454) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154239495) (lf 3195235) (lf 1062939679261327396) (lf 3154239495)) (node (lf 11342741640) (lf 8265006115321614434320) (lf 11342741640) (lf 11342741640)) (node (lf 135804250415303) (lf 9150548944137946316878) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130803) (lf 103360469008444) (lf 16712130803) (lf 16712130803))) (node (node (lf 1237015) (lf 927848735286345744) (lf 115456506216504) (lf 1237015)) (node (lf 66524279136297) (lf 7896134288639582126104) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353243) (lf 1004423672310235144) (lf 16980353243) (lf 16980353243)) (node (lf 141304224653501) (lf 122609640030288) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85837127537679366701088780) (lf 12214362166) (lf 118760544305222) (lf 85837127537679366701088780)) (node (lf 1728707) (lf 123156577386536) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 990873288258060308) (lf 7852630117) (lf 7852630117)) (node (lf 3416479) (lf 846751500763332616) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 3490073) (lf 738667309266403340) (lf 1138821)) (node (lf 8117414155484147122316) (lf 16107044931) (lf 7785480272) (lf 8117414155484147122316)) (node (lf 14564253833) (lf 12885426222) (lf 14564253833) (lf 14564253833)) (node (lf 66527500754985) (lf 122606552907812) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11342520453) (lf 3260743) (lf 945837291111841812) (lf 11342520453)) (node (lf 11342749829) (lf 1080987068958376032) (lf 11342749829) (lf 11342749829)) (node (lf 133605092925651) (lf 1117024657037197358) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584194665) (lf 122606955855914) (lf 7584194665) (lf 7584194665))) (node (node (lf 720655664502898824) (lf 3178869) (lf 1062940779310055462) (lf 720655664502898824)) (node (lf 7583834159) (lf 9298239956233342550032) (lf 7583834159) (lf 7583834159)) (node (lf 123709622493337) (lf 9150566962934502342742) (lf 123709622493337) (lf 123709622493337)) (node (lf 13872496543863466164280) (lf 115455096930372) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 31337759301641) (lf 963877532842246168) (lf 1062952873400860732) (lf 31337759301641)) (node (lf 138001394393259) (lf 9150666008041444212760) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827035) (lf 105012756250636) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 1062964968028889170) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 76971183210508) (lf 4630585349)) (node (lf 1564833) (lf 131954482479150) (lf 1564833) (lf 1564833)) (node (lf 15772278987) (lf 138550679928886) (lf 15772278987) (lf 15772278987)) (node (lf 7181262891) (lf 990896932388569124) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624254603) (lf 3162451) (lf 747687701855387684) (lf 13624254603)) (node (lf 8486322021408760414342) (lf 9150269686876188377104) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 46734814781461) (lf 9150666024534118629430) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255332435) (lf 122607492825138) (lf 8255332435) (lf 8255332435))) (node (node (lf 12013756563) (lf 3416479) (lf 118759202029618) (lf 12013756563)) (node (lf 102816619585683) (lf 8043537104443686584344) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357895706) (lf 14965932095) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 1004413780866187334) (lf 8255135803) (lf 8255135803))) (node (node (lf 972865490711134356) (lf 963877533110681628) (lf 945866977925742660) (lf 972865490711134356)) (node (lf 12953559197) (lf 8855256896282189807644) (lf 12953559197) (lf 12953559197)) (node (lf 876645) (lf 1062954524816015372) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 120953259155548) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4764803079) (lf 3227955) (lf 738671710534139924) (lf 4764803079)) (node (lf 6509830173) (lf 1008913531397734458) (lf 6509830173) (lf 6509830173)) (node (lf 61028331806795) (lf 116562057658446) (lf 61028331806795) (lf 61028331806795)) (node (lf 1639378441600868452) (lf 122606687027238) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 10537246859) (lf 3178845) (lf 846766895268331556) (lf 10537246859)) (node (lf 31338833158153) (lf 105562780467216) (lf 31338833158153) (lf 31338833158153)) (node (lf 118761551708308) (lf 9150593972437638709312) (lf 118761551708308) (lf 118761551708308)) (node (lf 112434676557187077582389332) (lf 122610311200824) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 117108257235091) (lf 119859854393379) (lf 7785185336) (lf 117108257235091)) (node (lf 93696104730989123407855638) (lf 7084369463003828371480) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057749) (lf 122604673859592) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366077) (lf 1004418179181199434) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627467) (lf 954870334661230632) (lf 14496464964) (lf 12550627467)) (node (lf 106115624304800) (lf 9150566931048665137180) (lf 106115624304800) (lf 106115624304800)) (node (lf 1892515) (lf 81370236354580) (lf 1892515) (lf 1892515)) (node (lf 9482761497348356702400) (lf 630578721601978376) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13745036271623) (lf 3350935) (lf 846758099175309332) (lf 13745036271623)) (node (lf 15101075617) (lf 981901280086278228) (lf 15101075617) (lf 15101075617)) (node (lf 53331750412305) (lf 136354072559706) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449927727) (lf 122606687518758) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956871) (lf 3342691) (lf 118758262505508) (lf 9731956871)) (node (lf 129205167022219) (lf 9150512881256066826256) (lf 129205167022219) (lf 129205167022219)) (node (lf 135804116066455) (lf 9298140911126400680014) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 1004423675799896124) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838675991) (lf 1008913528579162128) (lf 14496464952) (lf 5838675991)) (node (lf 66524816023577) (lf 9298086838244058185752) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103322218709) (lf 105012488208392) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153060609606779068) (lf 122610311200848) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 85837127663781805736230924) (lf 12885426211) (lf 111058459689034) (lf 85837127663781805736230924)) (node (lf 11953940565910645915652) (lf 7084369471799921393704) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852564517) (lf 122605479460884) (lf 7852564517) (lf 7852564517)) (node (lf 3227913) (lf 1062924286098341896) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 738667311682322444) (lf 1138823)) (node (lf 778273) (lf 16643981379) (lf 990907374527807570) (lf 778273)) (node (lf 14497136776) (lf 14630469678) (lf 14497136776) (lf 14497136776)) (node (lf 108807751488355205487820840) (lf 909832139095752740) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11342651529) (lf 3195211) (lf 81371645739028) (lf 11342651529)) (node (lf 1368103) (lf 1135030264486920288) (lf 1368103) (lf 1368103)) (node (lf 133605361377491) (lf 7600923349557583544374) (lf 133605361377491) (lf 133605361377491)) (node (lf 111225898279995991999184976) (lf 122606955954218) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 87970662154376) (lf 3309941) (lf 846770195413827626) (lf 87970662154376)) (node (lf 7583637521) (lf 7084252369413516525592) (lf 7583637521) (lf 7583637521)) (node (lf 15101272217) (lf 9298167937122211463254) (lf 15101272217) (lf 15101272217)) (node (lf 17181909238) (lf 120952655151172) (lf 17181909238) (lf 17181909238))) (node (node (lf 10330320810210796666888) (lf 1008913529116033048) (lf 118759873118268) (lf 10330320810210796666888)) (node (lf 9224227824150619963546) (lf 100066027552796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12987084341976450695248) (lf 1004411577950584844) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2056383) (lf 115456506323026) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483200005) (lf 3309863) (lf 945832893065330700) (lf 2483200005)) (node (lf 1564827) (lf 927848737836482614) (lf 1564827) (lf 1564827)) (node (lf 129206509461643) (lf 123157785346106) (lf 129206509461643) (lf 129206509461643)) (node (lf 15906726059) (lf 90166933577764) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624369291) (lf 3391829) (lf 972870989006585892) (lf 13624369291)) (node (lf 31338833174565) (lf 7600761199080276983824) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327672045589) (lf 8265069188806141919290) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880243) (lf 12818350136) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 3359103) (lf 103358656905272) (lf 1220629)) (node (lf 12685041813) (lf 100065759117336) (lf 12685041813) (lf 12685041813)) (node (lf 9224371956933029675210) (lf 1004379691844468744) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 118760544133190) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269787) (lf 1116999920441557020) (lf 115454224498756) (lf 1269787)) (node (lf 1135012671898730652) (lf 8265006121918684200988) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 876611) (lf 122604942688268) (lf 876611) (lf 876611)) (node (lf 8657969217) (lf 120959097798748) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 765693304271880212) (lf 4765048839)) (node (lf 4362346513) (lf 927848738507571264) (lf 4362346513) (lf 4362346513)) (node (lf 43435743043599) (lf 138552290541646) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091621) (lf 122606687125542) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10537246853) (lf 3375457) (lf 90165322743844) (lf 10537246853)) (node (lf 7046897705) (lf 119856431841296) (lf 7046897705) (lf 7046897705)) (node (lf 65426781003847) (lf 7896161339924160348238) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147507) (lf 14966128696) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537345173) (lf 878287698908119056) (lf 111058459639864) (lf 10537345173)) (node (lf 1107989974220161190) (lf 8855256894083166552088) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12839492374438441861204) (lf 909801897895477256) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672658419772) (lf 111057654505546) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 33537051025429) (lf 1116999921246863400) (lf 129750157590596) (lf 33537051025429)) (node (lf 140750441922720) (lf 9298167905236374257692) (lf 140750441922720) (lf 140750441922720)) (node (lf 1990851) (lf 909808494965243924) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 666607518621007880) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740061023700435124228) (lf 3506497) (lf 909808493555908628) (lf 9740061023700435124228)) (node (lf 352291) (lf 1080980471888609364) (lf 352291) (lf 352291)) (node (lf 1513262256791076880) (lf 138553498501216) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16175194343) (lf 1004406082405629994) (lf 16175194343) (lf 16175194343))) (node (node (lf 927820697673220230) (lf 3260777) (lf 846767993437749286) (lf 927820697673220230)) (node (lf 1053944578863022218) (lf 8265096187314162008080) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9076798002144061472918) (lf 9298239990318203011150) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 1062972120223285308) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893331) (lf 878294296514854936) (lf 129750157590584) (lf 10268893331)) (node (lf 1531963) (lf 8855392002071987912728) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 666609717040283660) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056891) (lf 129757338239056) (lf 1056891) (lf 1056891))) (node (node (lf 88521223348365) (lf 13825761358) (lf 118760812642378) (lf 88521223348365)) (node (lf 56630687883271) (lf 8855301938875533361192) (lf 56630687883271) (lf 56630687883271)) (node (lf 1892455) (lf 122605479559188) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 74772159954952) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p34117 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12d494d47e58fca45d4420c5e522ee08148a787ef111a1fa441b85bf8bf6432413d88410b7d1f9610291770bca453c3f788890fc21f94484915d01824464405c62d25211fbe1f183f507e200f4256902d01664a323f2c62b040a4aac864914f22ee17948b086952526193c3ab91410fde1f6c3f284188fdf453c1f19177110a1fc48ad47e5a2ee17943158695040a4aac864914f2526193c3ab91410eaa45c41f180a3004a007c2e685cb0b8e3b3c76987d910a6227445b88ed086210bc2928453082a4ad425484ad099e0fc48368889111601043f087e51006202c19e912d0502049c195929d03921fba95ac4dd229e0f8c8b484b5091e04ac094912d068241b2949c3e3014600942f285cd0b96241448487db0fc22274444843107e2149425684b525254aae32492a7851617f294ac5c524bf241449788ec840b08148a752538eaa12fc36d525182164582147c27b051d492e16a90c8912309ec94a43958c561942102c2052192010c1f1827b22ee17941ca804720da22443f84395840a4324021827b072a45dc2f285cf0b9a00b49258891911a1fa441b85bf85aa0a4a14ac27b052908161ca85cf0b9a0124016914f22ee1794102902d007a16fc448924b87c61fc41fc906d096a04cc8b448918bf645d42e785cd009200b409091770bca172444288890fb61f84429890911220cf489682810d660cac1bf82ff223223ee3168650912317ec8ba917722821d5c2db45bf8bf61a5c8ba4205872a173c2e68049005a17ec8ba820522821a5c2df47df84ca06da2dfc5fb22ea45dc3ab914f0bca16fc2db914f07c601248bb85e5120e24243ef87e111f6222444887f10142055483645bfa2ea1d5c1f18ed11daa0444089926b20da01042df92b0840b3b547688049072a173c2e6802d040a41b48a783e30bf645d48bb85e50fe2222434b87e1121216fc328489185760b9441dc6210c0a440a102c205040e49ac08880e0872b22444209175107645041ca914f0082456e1a1906c872b22444209175107645042e785c91da23b54864803b205a456c88c839505fd456e44890c900ce440c161884122ea09f4034915b0c060144181924b24bd21062fd92aa9077019c88182c90bca45dc0288067220601a48ad86030042224495391190c5a1d5c41d87db24a120ee316800304fa173c2e5883b1082214c15582f524a60d3c1bf833b22594aae8648043229d4a9e2e785c905f922f607081f903fe09321cac06500c6005410283950499224695380672206453c95590c900d2456c30183e500a217941fa88850fb6224420284530bca17ec8ba83f511121f84484827d22ee17342e492b50b7a18ac8ae8441117a45043ab86970b6d22f644587e50bf645d42f2834311794ad62f283f5110a1f6c47685fb22ea171495886b30eae44b4959c33d22814ac61fa8655255f2224956c92312110816102811301c14aae033910304fa17941618292a54f01a48ad805100424a9c8a752a986064462953c8370fd2223441787db1122180c1f291770bca17342e5840707ee137425684b5094e45a245ec8bd20d94a963ab86daa5471a5c310528185aa0a4245ec8bd097e12e48b8853922d122f645e891d25021b6c3aa91708b7f18ac8ae84c10b7e16f422287f122e2222c3aa92a18fca247436d529d88a645dc3248325050217942e785cd0b8e3b4435985fd0b8a180c302915b220601cc20a929d056e4a7e37f818f06c14a761728ff3020e032a94dd1690a7212a294cc89d125e221294bc7e112124a4294ac03b05294a4e2549168a5231a5c328528f913a24bc417528d87c61fc48368025002e3b4476a83f107ea12ec01e803722e240b47f98209016205b4945c1ad035209323f8c5f5008213041fc47ef829e0534009825102e607cc40d881d0fe21fbc4118813045e014c0d25289897204a40a752878bee0a52942c6ff031e13f2941c257045e168c411894111bd4a06292853922d20fa43588129092149fe41a927d9222202a93dc22f119e24dc4125279913a24bc3ff527782ee1b8c0d2871924eb205c474892aa4e718fc2f1802705fd49c61e281750dca0d6438c885f12822492355c73d0a85195e05a80e08ca716542d945b78cae16dc32946a58d4a1e4c355526f8bd21fd43fd87df0fd22464480926d8db216ec3115269800e0014934526b825e04b4126477d90a624bc48b477b8ef61e3c3be52698d660ca2237c59b08dd226646e8898a4cf24bc44e52658fb62242931c007000218141545253800e00149295261925e210292fc007000618b4179525d8eae1952436c18504991fb63f6886ca4b71f9445e40098012000492cc6030809495e31192558fbe23ea929c3810d660caa42cc7e510b1224e3ef889290ab228449188ba907b20f44988854a4a3241432a524f885e2294423524d8caa22744978904a497210c15452498bf6476a452c7e91149210e41e89311085491e3db871490af24bc41d484590ae248c42252458c0a188a0c6c189031a00b2921c18b030e00b2920c18102fe00b21eec3c907b948fe03982b6a47b165c21a846ea47721bc4a08932810b0214047802ca4731a7434d917aa46f0a1401185d5057148d625d84af22dd0a4613d8290a4631e5c3c781cf073925e69188a37062a25e2919c69b0d3a469a918c317064225a2917c06b00de0932916c26307a5) (ReplayFast.packedGroup 6 0x4a3f1c7e300251f763ee80128fb31f64009438d87860e321c7c3c3071d14d62c7853489c7164427144e78b22139a272c59109c913a62c884e888cf164c233442d87ce10b2218c3e7086110ae1f3842a89230fa424853618b1a168a2cfc58d0b3d16862c685a0a673098c99c533385ca4cca98ec3cb26391aae2cb86aa8b6716542d9530185ca4c021efc27707bd4bce14292f2a5af166496b52e987964ba297ec3ef25f94b0613092c0a5a718dc96952b78d8a4ada3f8c3e30fe115e6135857890830f0c42047e987ca1fa2769c5971da511ce2cd847285f30a1c17c42fd850e0bf217dc28705f514fe2cb853e88830fb4220446d8b3611b2235c59b08d511c62cd847086bf0f341af4363879a0d8a1b2c3cd06c9128e1f784a287430f2c1d0439b87960e6a1ccc3cb07310ade14282b685670a1415942b9850a0ae2255c3ef095512961f784a485630a1415845018b32140227fc59909fd13f62cc84fc86bb0f341ae4361879a0d8219dc28906750c061438300882b0fac20a44a987de12a227cc59909f113ee2cc84fa87b30f241ec43d787920f5a2d7c5950b5d4d7e340923c8a8f165c2a345438b2e150a2a0c5970a8115162cb85448b5b16542d645ab8b2a16aa2d8c5950b614cee1f5933aa6bb17ec94e52f187de4bc217fc28705fd0eee13483baa50b1664942529f879a4a7a9adc11d00d60ad29acc04501414d5e0d0935591c620564948814904b2094117535380820fda9a8d2cb07ed4d3e0948bf8919323a44644861925221829a6c06b04994d2e136811ca6931b649a3c3f7268b223448f5343824e2fe29a0c26907b94cfe13783dca67b203448f472780ce1c9a99dc0730c2210521fbc3e307ed008e2ea802305694ce62c687c10b454cde3e08559028a2d5c949932ea66b4cd425c84b521094cd685084c12395129e1f784a6a6670a0c02492f32663171c14e532f84aa0e94996c1c303e14cae25c91cca653130425c91cea64f1ee42c89321090e23344678941126e237c46285a3043a139a992c7b90ab22d5c991c25711d607c4410c88310414c860e48737090e14d298fc26d03654c7639f839a8b4f16342d3531b8cfe19f42f15319879a060c1ae531784ae15647fdc58d0f72168c3898bf791c6249e494892696af163412b85590b452cce5ab8bf7166a0dac5994bf786ee0dc45fb4b5786f20dbc1ba8b569fbf3f7c4bf837713a53f7e1bc8375131d3f5e7fd8fd703ce3f7a98ac067008e0282989c3292623047c442530fa15e476425b921ea61b1e443cc877297f30f8c020814d25960fda253c6c5094d2d865fc8b60a6174c0c5d853098b321bec20784fea60f37fc7d084b71e654c1683d919d096e461a253c13b094d277e4ef8a6506e6268a981cc53074a310a1cec3cb07394c060248067014132a631680a70b8a0bcc47b884990ee21225fccca906e60da45fc4ca998020db46544b6b8472091c0d94b6196c22cec1b38b6aa5ff4bb4132823b04254bf609984a8a5f7007401180a0a5f34bbc97952f7808e05b401080a0a5eb16642ca8522a5e7019c15b52f18b2e166425152ef8c1e182c3d5432985020ca2976c26503654bae1f78133094d4ba639f839ca5cf0fbc25352e58c06015c311808114bf24043fdc8dd0ff527564ea899106e6297a971c5e30c721dd28d9d1b3237a11548e443db879209bc1dc83da873f0f2c1cf42ff8c8e030417f52e1879209a41eb52df8bd6188a1f9c3e307e54b7613f80a705e916ce3e885b287bf1f541ef52db8bd60fda7e8c10b021a3f4296cc7b10ec14b5e0c284fca49f0f9c31b924f25a54b5601e83f8a5a709fc05782f487f317c41fc488d91ba2232968c231047606ea406c8dd10194b3e1bc86d8a59b0f8c0f487f10fde4b2e447880f90ee203a91fc611247d4b263ea85b0a58f1f5413b83dc87770eec962c7c907b94b0e3da83d2a58316343de847b0b494afe13983dca57b0f8c2f883f48063029c018525d8bde497295dc7390f861eaa95cc3eb0b36166420a41bd8faa06f2429c0af05e5047e49788528233047c11a8118837b165413b85b2837306e411981bca56f04ec2554357878a0d5a95ac03707ea01f4959c7db110d4aae01b83f4867300b4921833906c14a76026829c90972504425529b8b1a16940f7929391c2207649b881c8e7709bc0c281ba8e731cec39c85e2853b0a0c14e42b5850a0ad291fc285247d4a361e487cf07bd497e1e483dea2bb0fac139811d00da03e420a515b838a14da769c7410936150a484c87f11cf23a4473489d809649ac01648418e6e07241c645798b2a15e42d742198a321c7210bc217046208623fac5c524be19523f7c4c1024e053a149c5ed05251fa6303805f080d1f96148807f0fc320c43edc9310fe9081610291728e4f01cc20f47238e4e1e443914205840a10822e1c8c3128220422dfc2db052114963aa8654806300c408480ca840b453c8bb87e50b861794102917109760fc4444888d0fc21fa448488370b7e456a102d1770fca170c2de8205004a1794292915d1da6458442083f122ea222434a87e112121942292c20522ee1f9435891690b8616f405180250bca17342e587ef2526221444687db0fd2227441b84310a4a12a4267906d0082456c2fd92812191456e8bb87e50d6644b42de91750bfa179432a875725653b4e2e685cb095a)) (q (ReplayFast.packedGroup 6 0x514604e811ca89f18fc17e544d85fa02e405a811aa767073c97453aba876076c9d9839ea723160439e843527224e0c29f844b047a126c32e93ab08d9512e02a82aaa85f50bc0f8446588ca22a645488e482b7072c0ad8210a893155c12e944489ff063c27f5447863e2fcaa22d36126da1d82a21c865121d4e8e3d993a2a8830fbc1f68540a87f146c0db543d8dda0d5aa1dc43d03b21512a1cc5750a2616b2a1bc435286550d69be81eca8671e3c3c994318a8a08f4237542f903e21ca9b4c7d526d124f60e18731127a07caa16c5eb07e950ae02580e0a8530f0c43787eb071a05bc1928360a84f071429a5425847a1512a11d25511d950861fa941f8196201c4474847911e0fd23f3c7e7108d5076311941ba4aa221aa0cc07528094f8e13593e2a82f011c966802ca82b4b340505413a6da4d82a08c23d02394e4639e9390a7fb095c0a293fd16ad503e0ed839ca7670bf417c86472765503646388e2a817233c47053c9a7920fdaa04c0750839216646188df0b4d1f8e033802c82e71f4c95f417182e605c419488590fc50e3e0e1838ea80f072c0e6802ca80b0a7c176438f87520e3aa01c1750349500613992c4a7ff169c9fed355034d1bde37b87aaa7f719e423246bf8d7e1eaa9fcc26927ef1f4c1ee53f58c464fce92a8830a7e321fc47385a6a7df1d1c1cf53ed83860e940f953eb875219da9f4c55b27cf1ecc2d2533f8f924cfa9f2c1c3071f1cc41c753e38fa216c29f0c63f05f521b62cc886ca6cf1f449b353df8fa61aa243dc91d10f54d7e9af843501fa03ec2a0849d005922ae45588f4a7bb03749d8457f8f8e15fa9edc7d525914f662be826b12694f5e2d3935503494dbe3de936f25814f563e3857b26fd4f4e03a811ca7a3198c352538f8af61f1c9c753cf8bf24f3602193cb87e20a449e4c839111d4f1e04c826d27764f1612181b2a7870f4c9bd81a4a783490c1b153bf81e6119a9dec7490a8d19de39881c30786156c3d982570b1a237c470886f103a24741c7838d03e207cc3b18761249e029c31686b3024e19444829261023e20b417983290dd619dc47853bb813209b408a53b983060d829dbc11f105a0ca4375866b11e14ed607b811ca767076c2a2493d8ec62086410893ca763027408c53af81f204729d6c18306c54eae20585e2a753019c15a53a785fa0e829d2c6690d4d4e8e9b785a4a74305dc0d2457f84d615fc2d8539f8af616c29cec1d10a894e6e11e8116a73307142aa93978e5e14da9cac41702394e4e060844ca72310d42a2538f84ee16c29c2c0dd04ce4e129c6c43901854e2e06e811aa6cf09ac9b35389881211b29c3c14503e1206640c88d4a70b03e408d53838cca1dca9c0d29303e54dfe13a85b0a6fb2074409537b902e21fa9bcc1c50e5e121c29a5377a4b6222a9bac72f0a694dce48e88f6a6e34d849b7c76326db247447043df87920f7a9b5c51f04e2194a9b4c5130ca54d9e2be85b0a6cb0fd49b1c88d10512126424882aa64f23c446f53218fd6237a97cc41508394b6e134925ea59b018c032824ca59309bc92f52c3845e23d295ac68108e14ac602280e1003e0282955c5f526914a6e3978922a50f1a0435452838f6649ce2ad9360a4e301049a4525990ea23aa929c0c50231493e3b085ef0ec522f602588bc995309fc6544339879a0ce2916c58d2505456e1f192b09fbf1b8c9934b61850a4be2599c2572535277e1f192b48b471ee42d1494b850e49ca4a4c5ef24a514962f78524928f0dc493849458b1e4c824a1c03725b52506057924e927f3f7c4ef493796662d8249ac595259124c61e092c287f30f8c1fc492f87c64aaa494c0412599214e31b88529247163c8ad491587ca4962474c03f250d23762fb8294852709ec14947ef80821fba10cc6f10431234e2f69280864f0a04193428d84f60a3217ac27f05e90bce13f82f288670f9c21945a58b1a1692200c3e50801101e1f2840686b30f141ac42ab84fa0aaa153c27d054d0aa613e82a8885f0f9c2174355878a0d52186c3c706190cae140832a91070f0491643d387820f4a1fac3e307e90fc61f183f0891f0fa4247440387ca100a202c3e5080912361f4848c89270fa424945338b1e14ca29bc58f0a6d11962c984648a63163c29848239106208a440c883110121d6441887490cb220c432481991062062117c8e9045d207e474881e915723a4455487791d2234a40bc8e9102d004e43b801290a321dc428483990ee20e2403c877100d1ff643b87fc90bb21dc42e47e791ba1f9a45ac8dd1169201646e88049227245448948a9922a22a2426c9151099230649488c0918f24a4463491d926e24d2467c937119d22fe49b88be90e324dc43848f1928223c23f5c9410fd523364a088cc9187250446148a79282229a437c94110dd217e4a0885e9223244448e48db9222236a435c91110d5236649188d89163248c45848a192462282401c923100519ee498867a915f24c44574869926221a2416c92f10591f6649787d8916f24bc45b478d928e1e32487c94b0f1923de4a1878c91eb25243c648f3928a1e32478c93f0f1919ee487867a8b8b23cc2e248ef91e21712476c8ef0b8920b647685c4905723dc2e2482991ea1712117c82b045d209e414822e904720b411747f3904e08ba3f5c823045d01863f9806080271fac00947e78fce) (ReplayFast.packedGroup 6 0x20e414782bb2952354a14acc01051a2c5401a8d590076010c0008e751e0a365c2238f0b052a3c426a1cc01051a2c542f68d7129520aec6a1828e9ae32c5401a80431aa5350e58a804310664ab458a828d0bda3ca4a6e9290852b1154202428d851a2c540218f22851b300414a94a905762c541468837111a35c46a14295852a35c658a828b29e90a5658a8d71006a0a5441b888d1e462c5401a83f49a870fd47914b15aa0e3004a7b8d431c7a192458a8e469a873f1c6008e75266238f470c8e430c06535470984471a8617ac70f8e252952115415d80090d3a499447c8620a9ab3f1c9988d83007a384a998cc0129ee54127e3cc011cea53ac99882bb1c2653dc6a98f051e463f1c75f89010ff65352a6ec62d0c565372a85c6030c41542634e8ae295eb1aa408d869d02162bd2998d4eb1c264cc460054eb9802541ca7b94f51c7a0fd4443925529ee53aaa83cc012a0b39d420e550386d22b4a6a1c043006e350a704c1270252382465e8e2aa9bb3a04a6e8f0aaa0300dc1fb92b300fd53fe44c8828a9fb4a8444b48498c6e21249694fc79cea3c143018ebf05763f1c311870f1e5d53563cb87a519b61c7c1e683c929aa53ee1b8837718554cc61e682b1002a0f3499882b2a9f3005414e4e5d87960f3417d8e5d05f13f1ea7c8f230bea3f1aa7cc5eb0bd23cbaa7bc2e5295153d6a7a85ed0bd6384aa7acf230bf238f2a79cbe3062a2fa2a78c3cb079a04c419d54ef82ee5194a76d275034153ae73a8e190c0652a415d86210d3a3892a74c1b1041205b2a73c9110db153962609342992f010c64b829099b7015c0404c9790624954a574b158f521e5c3d283c929521a8c706871f0d2e1c3c64b8cdb013a0c5458a54e380ae067404054e1816a0c02a6fc0a70195356673a83cd0bfe180c15c80671ab153761e582fea9b7232447a4293806a0a4aa6cc62d1059530631b842ea7eb17b49fa8292a4ff17dc14852698b2603cc1174aad955a0dac5574fa9824e49fa73ac3cd1ce3184403982b89cdb3b447d9870f1f5139762e8801f0571396610387769803300472e4e558216032a700c0430bf23942600cc011c02351e2fc80431a8d39469e482948803180c2004e4d8d2a19426e2c0af0c6e10c26c4c20d077d351ea5c8294990f0ea461c4b55879a0f24643837116a932f61e583cd02761b1419d4ca7851a53040654c9d99b60dc46534c019b1252c47268e5507961e5c1e687a5079239b46008dc506820d0c73a871f1ca23964387930b070232740af8cbd06d22d3a600cc01027e39b472a82450f2e08dc3d28e750e3e17a43878e7124d2351c0d994c9833a2d3a934ce5529920f4472c833d1ca21acca6686d9122e047c93494b586d22d3c6128099062a2b92738ce751b1239543cf879726ba3974738804109825334728833d1cb21dd43ab8c84980352d460094d929ae39543cb83cd0f4a0f2461583710e3e314aa6cc7a90f2e0f2404c8c1715ae0c643548c50a9af0f245a154b5827e395412282370792351c0d9819d168552c61e594b49b1336241a18e751caa091411b83cd29ae5364736870f186a53541b38b4f29622fcaa6cce751caa0f24629870f1cd9535e3cb87a50e3d36266c48e591caa08dc11f83c929ae371410781e707a22e8aa6bce751caa1e5c3d28e6d0e3e1c3c1e583c9261653540af8b4ea9ab0f341e494d398a60da461a54d187964f82a67c38118895336359812729960ca442d811f101a245c0a683770db1532e1b5836929954b3e3598127299a0ca442d811f101a245c967814ca99b0db41b794cb829a4cf436c54c989823972600ce551cea1e5c3d283c91cda1c7c16f870f1801531e2f39290a98b029c06754c38c5a4b72a60c803106552fe2378414a97b52e414854bb852652e641b94b7911a0fd2a5ac0b505f149fe0a6927f0525101e3018057080d52ce0a6927f052152c604f81b2a95f180c96f54ad89d64baaa55c6b30db152a61e694a780ce0ac2a52c3c30e6223c2a51c85f10f1243e440890ea9431f4c96446c38f961a8a35fc6c30d7d527e3988762a93b1f449bf549b846a11baa4cc0f327f5119613080e908ca169aa4bc0dd04ce0852a4ac26f07ad1f8601a82d70bee02043f08290a927015401b808125660fcaa48c51b0841523e371817704ba068440888c309d252361fd841ca917076c3a48542a88b1ecca2254898f9a1c82a43c0f501ee00b2138c271273f1f1c9cf548583861cc41c6493584ee24d2329c2750ca5520e376817d06b15206139928ca8ff0ea4620547d8ab607caa3dc17728f31b8c273547788ea2d123c6c69f12261e32a3ac5f907ed24f61d4893c9fcb3f9417082d321993f967fa82d51fc951ce2d3946f10cb2194475489da48600b41978360850f02d4143889ca8e3095c0e2854f27034e049b0545f86e2517aa37c37102ea1b941ac546da8d631e42a78bb2a8d715342ad8baaa8d3063c2804b2f8a9a2cbaa33c25d034951963718714a8bf05d4a2f5463827204d4126546182d2083aa2fc7b927af09749eb545d8f26497aa2dc3b9280151660e783b1041d515e0e7839e9a57074421d854499fb1e3c3544b1181ba046257bcaf71a562c5423b8cfc95ef2bdc23d847919f12bde588847515ed514ea298c80a71b073407d938ca87b05f4a1e5455816a513aa29cc7d08f62b92a0ed41d07e9))) (q (q (ReplayFast.packedGroup 6 0x35d473789df80aa277a674cce90b32152c7d68d150a36341268ac5990b3611d428d8cde99d316542cc85970b36344c68a847519d138663d387950d512e1e3d387950d52166c2cc8b6f0b2a2e145c38dad88ea3dea69fcd3f1b59384e09984aa9c23244447f4e0d8d12199a6cac5990b2e38aa69fcdb51c2236543ce8795047209043d18e0d008600dc0208d871a7e36040d883411b220f746df871f073a1c3c97a9461261538366da8e190bd6364471b83f7110e49547098e0c9c6f1e543d184ad1c6e38f638f92f49c6f38dc6c084ad0b32165c0aa8dbf094a36a625a8da89c6f13046df4e2b82661292712c80f029d387e1f792b69c23384470cc2df1b21384670885eb07ea221c92a8e0d1b22384e3878dbe9b3f367c99d8d8a9c23010c0208d8706863602706c5eb0b32166ca578d9f267649146c54e098cce18f42264e058f661d9a5e6c54d179937ce3a481db073d1ae635c87310655374e142828305d1373e2c685570da2168c5fb8714965f0ecc9744b27964e2cbc5944dc9a8361882438c2e125450ffe118939a854b0dfc18040ef80be0aa2030c0a704fe498496e82f307d222dc3ec8491091e05ec07782a507fe210443880609b834a547264dbb83ce4a226dbc73d0a7d36969f982909b2f064c2914d938152032a6c6c0a91b19363e301805708093636315842e9b131814a254d83901e05326bec6ff28d1359620a806908413566054862b249a10ba6a9c53925f935460219474997b1eec1e988550e29323e2fb86b305220ca408f882e8d5f1abc7404c8b8fd621e2153c35106060a9a5aac12b16a932260218e5096ab1aec248492d8606214a490d26911e92376008832a90bb17e402183f490ab2204496482b8656217441546af86060a321bec3ab188902ae9a386da80b309f4055805900250afe3168654851f149c2484245851e0914723828f048a360c15f94b11c090afe14782451c260df46c182bf29e2370402083cb079a0cec0908cbd1c5612d43588c8b0db221543f88e43111e2484407814f029a09443578e0c857f32f471584b50d6217646a98e05057e390c46e88558892111c71b8e1f015e18dc293849110aa10c246ec5d91aa6381465e8e2b096a1ac40028e091b820cfc7068e1116aa222c48888dc96ab359471548dd96aa1b6215fc5d91aa638143168cbd1c5612d435882bf1b820cfc70887570db6246c956925c857f32f471584b50d62356448f86db0e9a0f2c1e487570eaa38446c48e36848b09141a0837d197a0cf415f88dd1d7e373c7658c8f1d71237615f833d048a0d041be8cbd1912365c77594b111ba3a02644cc891afa374ca5888dd1b9132263cb86490f3e1dd46448d51191e364a6a8c3c92962354473e875707a231526a8c1290d621304020828d07920c0c6a894cb182d35461e68c12991f2484645cd59123d32266d28ef32962237474642bf867a36ec7808ee72962237474e4245851e0afc64582451b6e3b8419e8efd2962237474c424586fa09146c7833d1b26534446e8d8c96a71c7c387930a848b534465e83cb0f2e1e941e48341067a09146e48e8d1cf239f40208b5325121c7c74a870f26052d4e93e888b0fe1091614683cb079209146e78eb909820c0c60d8c17182a13641d383a5184e16145ce4245a6ba23746e98ef30082130435881291ba60a341228237079a0c0c64481b31aa20674a6b94cb16a532263cb83cd0f4a0f2438f8ef90e1e323ca5a8c889aef06745fc4c8b9e525344740833d1dd621ae46e8ebe86fb0a3c14683c906fa17d42f78e131e520cf4a688eeb1d7e21ac740437d851e3cbc2f882bf851a0f247238fcd067a53447808ee710d63a72147c28b29ea322c1be828f1be632f47c884b700860a3415f8eda9acb12d41fb4c99808652f2357ccbd064a0f2c1e683c906e20ddc64c8ca1038613642a481f3103621bc1c694850d5e1b6a6acc88d0fe1322e1478f22924312e435892a486fb53c42ec833f06fa365c75f8d531d023bac46ec28d079221ae18183d1182d0df6146804306fa248441c82bd05210df60218cbd051a0df46d28dbb1b1e12d415f437d826232f41be886b1ab2010c9e488dc96ab0a341e483d106062d540b28c8a9ab3010c14682bf1dcd354e1e594e0857f0afc9e5486b809612b44358f9d095e3ecca748fbe90d712b402584b509763e14a748f8a86fb012c021833f026232f46b282911ab220d44358d531aee12b470c84b509763bcc1be8f8a9c3335dc25680431aca0a4441a886b00963e7478084af1f7e0df6104816d03260f441be4d77808635949e54d53a9e21ab47738d530db1359614682bf058235326acc70300860f341458cbd051a0a7c1e48291106e1fec44683f71aa6356402a808103260b9c49b4d599aca12d46bb4d53997a3b9c25a8eca9a871c3c36c428f9a860a3a40cc8190349350e021828d058652ea147c28d05860a3c4189255051a18141618e188a4b18b42924c01804a0cea58ac6950c41297e03f8a5f0c410a5641188cb28f50a3614a8b15051a17b46008e751a863c143018d591aa652a415d82911062495470ccf111ae31a743104d59851a300473a8f050c062c542f682db00ae0a444178837106249943fd9255080a01fc31084791e21350e14a8b15051a17b49408b15051a17b4a5c4295962a00d4021828d0bda30046a182951136) (ReplayFast.packedGroup 6 0x165411c85970b36341c6708f7b08aa11dc7a4939515f92666558814c921b3f2c4868fb913322ae46ca8f950d6203c42ca85971e4e00f42fa84b507ee222c48886db0e9a2f2a55cc99902ca03c24cccfcb0b32165c6fb803915722c941f792b71d623c9c0938998964b3f2c6fb8ab900723e540948b7902992ae62608f26956705946ca490d82921524485c0c5089905262cc85970b3605247ca890b1bee365409984cd0956174c2ec8441003e4ae420c490b921636d42cc859707da05247ca92b71d6224347e284431e4e3ee44948fca921b3c9c4858db5007216642cb83ed02923e5495b8eb1024e166c1f18ab30882009448684a495670f8c4858db5007216642cb83ed02923e5495b8eb1024e1764978890d895a2e1c96a490b8b32165c1f681491f2a4adc7588127088e3f142228fb91e4e12f42f88bf8829305246da84471f8a11147dc8f270be212bc485934f1bed242e0a48db51f5a11147dc8f27095e111c3ca80f10f3a146c3b98fc502be17cc3aa8fca8be716542cb8bd11a1a153c688414981e205246fb815f01e205246fb8ab31f8a17cc4858fb9121a059457d859715720d0c77d4ab98eb607ac5e8848717b124360a48df71566242c2f9879d0f2a1de61a18778921703c40a48df715663f145918e970c5a0fa4486820b15721d347e585ef0caa3c9c48584b5111a4b5255cc5950b2e2c942c4490d9f8a2c8c74b862d1df62ae448684ad1e4e3f2c96a92af24b92ae63ce87950ee917ce2f98e40921b16542cb8bca8be700ec5598fc50be62c8c74b80a70c5a2ae43ff8807100a4984486883705e6194418982909647165c2cd80c10c8e110255cc03b029237dca6f8ab91aea04247bd4ab981e206c47d64ab38b2e166c31e84431ef611047938fb9014600f425783f30f1b223c4038e54829304a401c878d1f8a110c7938fb9096e07a40a48ab1a4fa222c1f9478d8f1a3c9c01c812907d212dc72892d48f1b3f2c0f48fb903ba121425c878d16463c9a3c6c13f01e216542cb874d0b12146c26b40f18f1a3eb407884ad09a2132c6fb8d051e4d26665c387f089bf138426f845f08ba4b0a0a3c01f01c103c67d68afb049608e42cb81471f2a26646da80f11ec22db47a484171ef6045c6ba81091566121c55840f195f6051c7ca8b390f1a1e9c3ca85950b2e110c7bd86a101e2121c55c8b8a96db2bec0a38f95167211547bd4b398b2e166c5b8848716d926660a38f950b2a165c3c689990e9a16241048b771e4e12dc6fb41479b2a37dc0a38db516722dda0a3c5970b3212946ca8df71f9604842ca878d13321d342c481dd0072051c5bcd27d11161fc47934b778f1a1e9c3ca84491ef61a840784b2b9b2a3e5255cc4751719266655c87a70f2a2cac6fb89991ef61a840788b399c8e3c9a078c5950b362df45b6847516fd03b607680f10fb126665958df713323f2a59bc9110dad26663c689991f592cae3c68b2196422c962688fac96431e542ca85990f461c7c5bc4ab98f1a2c842248ab91e4e36d42c0803d1b2a3f2c7ca85f50d6202ae25a80aa96432c846fb4999895a132c7938f95008217d409486b113312c8e2cc8597008217d43f8888f1116203c488814d0db6048409486ad09563e52590c78d08923c9c6da8ab90b02161c3b88e471df6079c5914ab98f1a3dec224824b0b2a08e42cd8b77172a11dc08d8ab88ebf21ec3af4b1d8b32165c70f499d8582524a4ccc14d267a1b6a3c6cfb90f3a1e543d185971dbe1c7c59287730eee0ef41dc899d0f1a2e3c2a78b2c8f1b3ee476f87950f461c7c592879d0ee61ddc1de83b9133a0ecc7e58d39048e165c3dc87070f1a266c4cc8b6506d60dd45ad8b89166d1e36324858b0b36153c5908b1d0e6e198c3c68b2a933b1e7412387950b2a1e8c4cf899d17262d9c1b5837516ba2ce45c4d3830cba2e161b0836306622dee15785e28f1b19b423a878c964b3ee42ca8597164e1e543d1871f1f963b7c123859916f62c945ca899f172615443ac8b7d1df605a41db84d916ce4adc1b5836116b92dee7dc85950b2e2c9c3ca87a30e3e3f2c76f82470b322e2c4cd8b91171e155c3ac8b7b1df605a41db84d916ca4adc1b5836116b52c9e5938b851716156c5c84b858a9e15545ca4b798a463eb2592c54d16a12bee2ca85990b2e2de45c18b8515f63ee42a7854d164a2e243ce8795077a1dda57dcafb1a2b12b47938fad09a2132c6fb8d059f2a3f2c0948ced8bea2fe25c3cd83111d2de657d8165048e08e4a1f4afb95f62de47dc8b871b2a3e54674c4af1e4d2e1e6fb84bd1e4d2de65c38afb1e4e391c6fb87a70f2a16542cb8b790d42198c5e5c15f0b112de67bd85950b322de46748c6c96f316642cd8e2b1c6e33b47218477160d2bee2cc8b791a0a3ee42cc85971a021654681854f1796092c11c8f7b15f6037468a4d058b321654681859b19be39e46d68d049cf316642ca8d030f4e092c3ca82391ef61a8457d84491a2939d633186a29ca34b2c0a44afb8b32166c66f847715f5391e2608fca8fef01f406488030fed390e12582391a2938de12585990472166c23a847b1a2a2bca715c24b0b2a166411c859b19d6346c23c8b051a2b026c08b4ce99ef616642cd8ce91f7211242228fc51e4e3d842f88e2b08ea11ec579809b1a2a1072715c5990b3633b423b8455160e3d2404d8d15a676)) (q (ReplayFast.packedGroup 6 0x223401d85ed16fa242c25684d107ee3c72485c537106e223401d85ed16011e3648589df1a121e32685c10b1efd3426684803b002617b45be8537106e223470c8b0187ea2c0478c4d09802612b4268803b0bda3c741fb888f107214da3c6c9df0f2a08e43c6803d1c2e0d0c1ee8d091e652c06062824b04723c5408d869d160133964168bd18d623cca580c10b0b32165c580478d8f1a2e1e062844e96ff0d0c77f478d9216277c672879504721e3470b834307ba34223c6cb7d002617a43ce82410f1a0d0c1a0839d16fe2f4468783f7110a223c445811f100e24445c38d0b01952dfe0518b7f1a19342e0858f6f1de23aac3588d0a8f1b004c2f48b7d1c5e388c25a80a907ee1e347144d0f802617a45be80c5049608e425a8f571ace3e241fa81b1082e046c7b7888526023cf49328e67029311540a44d0d8152029c7444d0b8db604ac1d4832a9a130d0c77680130f2a1e8c38f8ec107a21c3c6294ce599ca3daa682ce4b19d30d0c7814ce59e6602a400985eb1f061e341fa4bd18bd6041ca104bcb890e31d25cac6050c06211a32ac5950b2e223c4448807255a033c32a8b9183ba1d342c44b078c0a015416782a896032c045858487160d2e3637288f097133e843878ecc970f033ca6280a301523a245bfc63f06012df62678d9496ef18143018af59c064cec70e49df9bc2277c6f284551bca031400987a704961e5411c859b15e9277e6ec8ddd00262ddc2f5803d07ea221c92a8b710b36166499d8dc70592188c3818ded082e4bd46f28d41032604244ef4b77807a004c2f584ad07ee37742cd85992676371c443925516e237941648d7096e316642cd86050c06371c59cd33b1bb92cde7da870f1da92cae3878ec495731e543d1871e9567105c7a884551f0523562cc859b0c0a180c468ce5f26763c2220fd33b083d22462cc859b1cd24cec7a04875807a17ac2ca85970b761814301884710ea12ec26983f71a16343c445854d166d21d601e8d95095a4d22423c5990b3639dc99d8f508d1b16642cb8e128cf716642cd86050c0618c6735933b1e8918be40388468b8318fc33345378bda2242230d2550c390fce1f98e25111d109e389892711e5052602f86070809004e0098f2681e3129497880210ba64ae2009cfcb002612b459540139f96004c0208df71f5a2bec7ca86b1007a36d400285f501e2064c3ca87a30e3e24347dc83f1110a222c45b89110922149c7b0844702923f12009cfcb0bea0fdc445891110ea1ac436c80f11f9621d4468813f090a109c0c987031f5a4bd400984d886130974056c7b926c201865fb87188027152407886b10bea0fdc44288b70252123c7d686e302ee222c488888f1072203c933811f110e0f8c69c858b25121b6c12881c50e5e1ebc2308719033a0de41b883771aea0a4419484171c823ac47bd8f4900263d8429b8b230886111446a88771d2e3f146da882311ea0c2431887570d1a018422d867a80271e542ca82390b361154009922d19920cf41ee4013815a016c21785c1002511860e2892b124a21dc11788f1124602b4230862f085d23467e588750d62109c2fa83f711162444447880701e2064c6fb8ab90e061b6c4688ab31f712ae67e588750d624aaa468c5970b36149c2aa87551ec23f14223863d088236d405180ce90eb109c7e585f507ee222c4888885023e223c0788d390b32162c2cb8f9507de4adc75880591bee2bec7d640598d66203c2fa83e30fde049c36d86d904a2071435c832b0652155429a83a902ea234446a886110ea208ca37805927c9109e7e585f507ee222c488888f101e221408f83e301e234e42cc8597084e3e541f792b71d620a043598ab91f723eb457d8df70fde049c36c825103c20ca4590855b0db52c862ca85990b16165c2cd8d1319e605f4a3d80ed118e1fca57dc4cd1b292ae67e5888b1222223c40785f515721d3457d84cb1f592bee2cc859707de4adc75885951b2a16246fb81dd0fdd2ae67e585990b2e0fbc95b8eb10d661b6a213cfcb0bea0fdc44288b70d6212440948df7084e3ee4078819316412ace7d6890d89a24bd2218c17704ba1ecc9ab9360884f3f2c2fa83f7110a22dc3588491025237dc5aa8eb11116244436d8759067e3bea0a4c7550db503c60a48f61121a18ac79384271f7203c47ca8527095e2acc7e586b109220044002843125320fe2559c62b1176496c450888b0862000c1fc40f1884e3ee44868f270b32165c1f792b71d6203c46fb8041097a049c5c383f881e32acc07844279a2a109a245c0692571109e4868f270be219243d387950b32165c7bd86a116722ae4213848b1f2a36542528df702422fe2245c90d1e4e17c457d848b09122dc46ba8b7716f322141f84b77921a3c9c2f881491ec218ac1f385990b36499c21784551e924cec0348e6f257209f42ff882c96e3243479385f102923d8431583e70b32166c01b892f110a499c21784551e924cec737827d16db01543ec4427967224340a48f610b36109c34d8ce496733c9c7e58b2b898212d45958df69573166c2cb8ce10b2a341c3d387951ef61a8455c490d921a03c428d8fac964b4a844454ab1824e0532486c90d1b6a3f142cc859715623e546ca84a51bee04847e584491f7212fc6768f26957311d46844ab1921a36d47e284491f723eb40a48f610a4e33a40a48f610496) (q (ReplayFast.packedGroup 6 0x193c36883f08eb716642cb86b10d6637a470f8dcc8c3f1b64708861e8daf1d44147844900260a3c3a8875b16fa1de436b8f991f9e12d435883f11116244448546d780261d44147875b0ef21e9c3ca86a1088a08245be87a30e3e20cc36b88ab0f1a1e543d1871f0ea2013400985950b32166c59b8419084235942e38af7013a0a72455cf6f0d623e0a419c5990b3617fc3c6880b9aca10623c6c79d0f2a16542cb84d10b120d0c3ba46d787c61b5c7748f831ed61a54315878d1af6202c47692550c3a19ec59b480b8b362a845378ab3166d1e36171892f28362c5236bc69707c62df436b84b517123d5c550861d0c56508a36bc3e307e2221444392550c3a2cdc38784d11d8a29f436b47798f4e1e54350844500261d6c5be87a31e5a23547608f191e1e3c5434a83e90c561c7c799870f0d622a8441688f90c391d6e2f38b008ea307ac32a46d78c5620b233dc1b11219195669f8d9a8b6f09fc2f394d8851f1e743ca828f0b6e1de432a42a78c0a0a9a32ac5b7051e195433d8fcf1f821d6c674467b8cf61d543ac8b7e8cf73ef43ab83431ded195614787a70f2a1a8c00987a30e3e320c34b8fcf1dca1c3c64245b79be20a3c6fd8dff0eaa1e743ca87731bf6004c3d387950d461a5c641428f83d60a3c6c0844726ba378415d94550b6e37fc009879d0f2a08e412087a3067a084c6ea839f1ba20f745a945b7802637fc2f48dcb0c6e09fc1f38b711b9a1acc47692551ba21c3c311452582561aec415428f8bf61e9c3ce879506860a3c31f87770d52199a147c6550686004c3ca87a307c617ac69f8525088e4d74003800506821c7c1478f5d1d2619ec77b8fc11d5e18dc359838110550a3e2f586d7166e2bec5c484af07e2221445b85b70e1e1ac41478ec48daf0aec1a182410f3a0e7c14586d71a0a3a7c75b838118851b5e2f584bb07e2222c443891124aa49b232ac34304821e741cf80130f2a1e8c7428f211dda0d04799871f0eee3a94760875907021c3c66245258686004ca168d3f110a222c443844726ba22dc488925506820aec292867b1dae3f0438792de8a4b17ac2928b3715f616dc5c484bb0e1e1ac436d87591d7916de7b58fa11d6e149c2578b548a4b17ac96f94af0b76181442384bb269107ae00985970b361e3459185b70a4a110c31e844101461b5c3a881eb1c0e3a4c7428343285a195473f4751818a004c3d3824b0f2a165411c82410b2e00f470b8f211e2a046c354834302161a745858b0f042a153c56141eb8b2e166c31e84410146110c00981eb1c523ddc78a8343285a3bc432ac88f100e1d420f5c443002607ac32a942c8ea711dc62f41eb818a08e41208e171e420d0c776821503d6042c062824b0472046c55d475183d6033a36bcdcb1bca37642f5803d07ea195644788070216537a292c78d1646004c41985e70dae2dc46e5827f0c5a37b42928655095a132c6f48dff1bb20fa468446559646372c2f38dd9007a1952292c6d70f1a2c8c6e588331be237fc2928dd88daf20cc2db878d0dae004c5918e070c5a179c70b803d07ea22249568e4d1c511b5e009878d10661d445be8b230dae1d4c4558e8f10163e22455cb230d623ed44058e9e8ea72df45e88f188daf2df42f38b230dae3a1446a8f1904fe18b41f48dc11e291b5e59188ab0ea61b5a455c3e316fa179c13f862d10163e247da84b525aa221441686050c062242405c03d0bce134432ac3f50c5a029c01e86548daf179c74884d10dae3a7a3fad41b25bd1b5e5be8e8f07c616542cb84b525aa222c48886d70e9a1d5c2c4820b1cfd1d4600985e716461d443fa8e931d0a0f8c7488afb1d1e12bc96a888b122221d4358880a90eb2c8c74f480b8eaa1b5a3fac01316461fd4356868d115633923fac80b0ea2004c2f3879d0f2a1e8c3b9871d0fea277c43a867a93bf342c7d247f58c5a09fc2f388d51e423ccc3aa8aa70fe9202e13f80130bce2c8c57d88ab172a343478c83e9101624144ef4d0d80262bec4558b950bce3f046858fa10d760d0475b4b95972a004a685c03d07c618b413f88ef105a1fd44018885298a157496a48ab8c5a09fc2f388ab07c6149433d8f8f096a3426358936325a922ae316827f0bce3c6446a88ab1e411d4600985e71646342c57d87511d0a3c6446a8f211e6609fc31688ab87d21d5435887f48ea32c8c21187510ea73a7c3878e7a8ea334347e0862d014e00f42f385950b16165c2cd915b1a120fd43a987510dbe2214447888924c2201c95694c305e65314a6f8e4d0ca20f0c2aa855b01ce1a2c67988ab27f5343601e8afb0a4a3e3c3588d089a172c8c6858e911e3a3e94292c3e30976149495792d49a17004c5918ce49a1318b413f85e707c60fd44428889105a4ab430a865099cb179c7998e9f007a0fd43169297111120ce0098833160317a47e74833906600f479648339066004a485c90b0db120ce6fd8f2d10663e647e786b1096a4d24485c70f1dc920ce57d8fb0901718b467245b78076004c2f6878d0b2e166c29b8837100a22342db863d08820fd40518e551e2916de009853710664ab42f6878d164616dc6e5880b1bf516de59187a70f2a1a8c009853710664ab441b8805007617b448585b71d36342ca6f45b78b2a165c34b92910b6e31ec63a862d0a9a3a4a4efcf2d10163a12485c7a70f2a1a8c0098537106e) (ReplayFast.packedGroup 6 0xdac1b48b928e1736a46cd45bf8f725192214c8751ed50e463598328856f1ee412e885928f501664618924801f003c1478e030bda078473b8e5705b21c3c64b8e5e801f39dc00782a51cbe10a42f583f71116244402c8e670b7e39a43588bf90db2064c385400f801e39cc15281e11cbe10a42f583f7110a1f6473580591cce39dc358882f1cc6223c4079267023e11246c58e651b7602a422a8e5b085e18a431b8e4f05f616fc1bf83910656394a007c0591cce0a940f08e5f085217ac1fb88850fb239ac73b86b1105e398c93283e511aa18ac416800f056e2452417c1e107ca235459184431c9e16dc73947d980b204fc35cc54909b1016672f85990b7e0a9473481e107ca16542f5842900b24bc473b86ad26922fe43818d9680b30fdc4458911111e203c442811f0b32165c1f792b71ca60a0424285bf1a66162c2658e6b1cee1acc02c45bf8b32165c09481271cce387c72944298082010c1478e02856f115473242a5854a0a2c09f85990b2e0adc79984b91e320fbc95b834a856f0a9401f85ed095a04fc0f088d50b2a16642cb859b09824c1c73b8fb507de4adc25292f11d6e048401280210ba61ab42ec84411ed61ae4194834f056e0aec64b87030a4610a404f8d7a885317b413d83e500ae16fc41792650fb220b42148d8e8d7352dc42d42a5854a1ae470b84c11c951ae6256813f048e16643d185970d72397c78c83ef256e12949788f1d06c200842e98a7d05ca0ada35cc4ad027e091c2cc87a30b2e13049838e771f6a0fbc95b92f114fa0d842e98b54854b12dc25c8f3285270d841ee893683cb00cca7141e1852617a442340598fde4d245fc86db065207840f280590ab62c82149c8d1112212b41528aa705261ae4147883512162fe2448c2930d720a941478891027e29f63ca85950b321e8c5b588ef8e3e148a41ac19d125903c62cc859701e11ae62cc859b15e90a4e1528aa70f2a1e8c14585ed05b60a4c47788470d7220d459c892d0e3e0bbc3878c08906b1ac401a890b09720a44a5988350326244444886d90e171c0c97a46b9854a2a9c01a85ed0b7e12b414988ef07d20a945538837111a250c4684293908e16642cb83ef256e29f41528aa7006a235457d8293095a129497880210ba64ae45854293854a2a9c16d8293106a244401a890b191e20c492a882f023e1acc2f68aa111aa162c36c86db1f521c2c382946f0d72218447986910c412bee3a88afb112123462cc859b11a12ce63a885990b3612b46ca88ef16724cec42384b51e112ce63a884ad1b2a23bc42384b51cbd242e0948127121623bc3628a7c921716642cb8121025212ac477448b91aa193a152c48b0baa211c48582a5082e2242485c5990b2e1ac435988ef256e29f2152cb531c3a09ec7308067108e17a424585d70baa174c2e888d516e22ce40f587511216011c346846111de3cdc1f4882d0c6e3a1c05a802d024204c41528a7c96732d4c59c8e1c96e320bc2f482d50522010c7844b539cc2122c2e3877985ca012414e448b89162d4c53e8b1d11de24b43bc8e1d051e211c3878f090d6217ac02084b726911de62458f09125a0b643bc4b538916398403382470f460c941b082b8854b2c8c79b83e7016a047c140882d065618a41524b39807e2354585cf39160317b416a8da50c9d29f62cc859b14f92ace02083f7110a047c093832928de2fe2550c5990b3634d499d8d3291ab180c30288d5112129f6753933b1ca523be2cc859b1cce4cec79e48d58c0a180c4968b01154e0b8c5508b1d0b6a17fc4238b0b051e1d444778a7d006a064c1488837106a1fec4888ab316ee235425a8f3c96171814301892d108e1c3c3ca87a30e3e2c0455382e30b2a166409f8033033a2dac29184ad16a60034937808096032a8458e86050c0624b42da85bb082e3cf45858b7116022ce4423870f269223525bbc5b50b76350a59cc4b711a92c2e0d88a7c9603010446a4aa18c0a180c49685ff048e1e8c1b08b0116e22ce47308aa1007e00cc4778b551ab92a863028603125a2c045b88b391cc2091c3d183610bfe2a844778b0b16ab0b949794b0b96022dc43018605125a2ce47538127154e2c2c5a9c19d0c0618142da85bb095a0534406891f1a86211a585cb0116161e543d18e3c967318142da85ff0b32165c2cd933b2572105c7298d490042049c0ce88d517f212dc25684a51ccd2a863028603125a0b645504b0b848e1e8c1b086030c0a17fc5b584171cc2027c9794b01848e1e8c1b086050c0624b42da85ff027e1b5c47782d914fa064c0d88aa7006a0a4441b87fb15663984040805105de0ada559d2b900a20202553c5990b36357499d8d48954316d41488837111a23542da83f494fb04fc36b88ef0c0a180c49685b50b761e542ca85990f46211c38f870f0a4612b446a89df80864d22496c5990b363b0c99d8e56921b0b6c149490b8b32166c6cf48ef8b32166c5bb48ab84fe24b244dc0b505f920ce3fe889a8f1b33842ab8cf68eb71d6c00987798bda32623adc2d500251d46147801316e2370c2f68dd900860fd444392551bca193e2f682d51ae111862cb859b016e1102147c6d71bfe1b5c3ad80130bd22dc43a8828f0f4e1e5422284491bc237646fd86a11bca0f9c31586950ef223b432784608ef316642cd827d14de371c22a8b388c9f23bc41492ad111a))))) (q (q (q (ReplayFast.packedGroup 6 0x1042608c67024e1acc3dd83c10bca1e6c3c9866910f20fdc6c588851906047c3a78b8d06510e265b086170dd639fc3c9925f04de08cc1278e8707be1e8438f83a305320d0c19e83ad077237a41b0869907123a34555831f16610e262e485e50cd20bec1c44e8d86e20de45f243899db245f476e915320e244bc1c4911a9cff185c5b086eb0f421e4c38f8299067a39fc74c8e951d2e4ee4746836f06d62fa274cc69b22c93a5e598831d16853a561bb837917d13a36615831d17c9395e24282b69ca74d5c2d34e5196860c845554de9a88e2b92472c8e5062e0c745f14b618c2e1a5c14c879317e218d45718e87156731441878c228c6b0c4461146178dd61e4c3d086170e3e45ec31a8c811ca61c161ba837918a24b245a646358f421e4c38f922b2492179414c917b0f2618d47438343067a42c489e804109824b3ca668be88c6b1e4c3d08e5724be08cc137917b06860cf4858913d06c2010426092cf17ca2fcc1b88b308c2f1bac3828b611d1a02743c98b611d0e31443d0871f19021eec1e08a13142e17943348bf105920b7c728861706860cf4771915522fe37a48399131223a1acc55981270c6a0e2c4154b619d1a0a643cd87a70f261e845f88e51067a2d849dc93009d1b394c16f82e11fed3a26121811492134ce448488829cf31f049f888828e0b1e4c3d0871f0e0a3a1c14c8e789d0f09cc92f4e798d3a39e473fcc53063a2fca382c2990f421e4c38f87051cfb2b1418c8be29cf3459c38792189cef1cdc9934e7395ca39be18c8c249cd3309c18c8ae69ccf00940704e658b021dca72dce5b06320c5c56b4e5b982e0c84568491386422b9a382c31f0c362b92375c7930e0a244c1ec86eb1cc2314486c83d12199018603085a68dd71e4c1ec879b0f421dd438f86eb18a2320c6408e5b07a21d5c8be4e5ba2860dd4729c29917e11bae3c98e5b0f261bac1ec875722fa0f447294e5b8532396a731c31f157503463728718819b034400180cc9cc31a6c8764e5f874a311272ac0371ca9396e5fa8699063a4afc62a4c5b88ee316a72bce5715ae0c745624e57863e0c845f44e5580fe2fde959892e8fdf2fdc2d346eb8d36465234ccbf5063e2b9a1c4c1270d6618b413f86990d36130402083e30eaa1d3c3f88885111e047c9db882d101e0e4419588df10361bac3f7814d0712169447a817503e608bc0828ae09ca7314462a869b232a1d5c90b49138e0a469c87d82990f260f648bd83d118a223965f48313182d1f8e57383a715a91a7e47289130d3d1c1638287e29c9f2b8c723c31518451c1634b879307b231443cd86690f421dd438f8c8319021c141e885250eae0eac8688baf0532515c5f88de905924422382c6970e0a2fc414c90dd0e1e4302382c7b507821a5c16f82e106363aec8a38fef15c61c143a7809b11e22d3443c825b12611f8e3c983d90fc6436c86783d118a238de34e90ee8fc70a643d087930e3e1e6c3ba83d91c8e393c3f18e371ca30b2416f91069c6f2fa45f883d10d3a459a3f1c7a10f261c7c723879b0eea17346f4839f03ae074c71b82df05c23fdc02487e29c9f1494726861b063a314a726cbe917ea0e9c5f34e47a352451438782df17e5390e5ce831717453906133820e9c7b05dc9eb4e3797ea38dc5f38231039e0f746fd4e37874e0ea45f4934117312ace35984c100824aac3829443156538ae2dc94c69c4b181431088f91202215c446926307e9384e39894429c23042c5714e07807a37266e483f49c0718143104de98b92171c6f44dff824e0e426fdcbf517320eac5f44df791e237c649287148a4b320c6208525074e4d046284de9856a007c17e40bd817a0bf26f0cabb15aa0ea45734ddd8f361e4c3ba4525975e51fc64143e987d214926bbc5eb283921262f58d7687cf0f9c4244dd584ba4ffa67ec79b19f90ce62ef83389a8717a46a148758a9621d2153c2c9054d2c562f38b149b9f00f41fa4dcd8f5e373a6e5c5e71c9921c62f388709b8f00fc7d4446588ee119264bc5eb192d370612b947c9b771ecca244db58e924eaa5b0d4a916c136b66888962932f095c4cb4da9807e0a426d2c5eb26a5367e01e83f69b2f0f1c9344d8f84de06ca6c5c581270536262a993788b4716342d14d838f72251a6bac7d324bd2dfe0c58b7e9abb0b3c6c44d498752521269fc4cd295934ae2b88d2a9a7309dc9b4494384ae4fa2474c3e31285214e13f885284f709ec47448838f82220a36bc13f0dad34d607c92b487b71f241ed4d33801e39ba68ac231047a046a688c3111389343e4fc830f138934362f5892e991317e425e8c889a171a5c5f84d099fca0b4416f8fe69a0b029c31682f299d317d41fb4ce5887203ec23644ff8dfe13fa662c55b26dd323e2b68c8e86af1b941ab48a98b4a22a42334c8f892a30260e8854297a31e843cd86c726352e5611d823304212e26036824c96ff0ab41b14b7785ba3f925b8c60505512d560c0934c96a7096c0d049978a9e4d824cac995132e178a59cc25504be096c55448bb91b222ea590c6830bc52c2e2b28435286e16c411882350a8a1e6c2374afb81d211e4336846695eb1e4c3cd8772954f1f3c9644aa18e7e0cb41d9839d04760d72485c5190e45224613293c7013203640699241036521d64a2940b0b41216612b81f0906b09549f6482f81d203b43ff80ca8fb3) (ReplayFast.packedGroup 6 0xddc1ef8c50a71715640a285a126aa067a9c1c57d26fd49d693a8b528ac7158c769537b80b203429bcc87d0eee0e8c1e9536f8f361e4c1d183ab0eea2d429b4c79b0f42125c363536387de0fac5038d7d13e14d6e025816c907b20f419552918f261e849485353813a0bb29a7c547189913e61f783eb09f14d36a7d94d2a693143c39253479ef65064a2f533d9306261c2f15331943a28842f149ff93fe28042f15323941a28442f15311940628142f1530786620d82981c36b01a14afe376817d0f361e844638861257d4bce19893b8a5bb146496752d584ba05149ab8b56a59f1e4c3d08720a497492c8b952cb864a0d2295cc5130ca53a5e74b82d525714afe273943d090a0c9436352b9857a444a3c0c79325911c6e28e81bc8e2f1c6c3c08716a56f14240de52b592ce258c2f152b38dc61c62953c3ad07b14a96282849709f14a861dc83d89a130ee43bb4b7796ee342294bc30f183545ee8bd8beea52b2b9418a8c24a1a3434457052918a421c92940c5490ab615345d18c4d01ba0744108526f874e1cc43688760a4db027c177526987ce0c32662ccc5173120ce4198bf4a4c702e417e525d984e2fd41878c54a49b151c11d8500a4931d84410c82103e148e60bb8ed6a42301d4a46520da826527a2bcc3770af1465e5f98c53061e30928bdcc21061e313a8b3c2d5057a3fb28b2c7b327ad456e39682a3105545561d58baca28f0c3c610513d96620c3c59e5131a7524d6a897cbef22362fb2163c2e1058e0b4c85d511d890e482a88dc25d1b9a1b443c28dbaa21305140fa510783a215c42a245738ae64e7287dcc4718330c5460c50ef984e0c5462a50db967a0c545a150d1989e0c5461050cfa9da1c52858d09d190a250c5d8509d8f72169a7fbd2930b413fd633086a486370c6c7fa8ad7061e2b427facac5063753cc18d8311182d3fae196929e87130e24352866107113f1e1db93f89de342cc16a90569c0b504c7024cc595760c445ce483395ce0c4461343898f263bc4964838910662d321c4cef10f264b2477887931d0e20cc77883890c921e4c1ec83df07460eb41dc83b7198924f60be84e690673bc41ef8fc71de20e242fd86490b9e17342e485c70f361e4c3d0869910661a1c31a8c7b19020bbc174825d0f720f6492f808d012e0eb41dc83b7046208d415c889d05f610e406180c5089215146208c83175e51ac49e4fe782ea205449381a505c203426f4c07b28bd20ce1c48ef10d323f1c2fd85cf0b9a17242e3879b0f261e8434386351ce63f0417782e90f6e0f6492f808d012e0e8c1d683b7046208cc11a82b9113a0bec1b0843901860cfc23680c50892105c2a2883308f637a27f1cc7d06e230c22d2d3230b493f2e23d8fca9f9b316c5714fcb88ea2b627e3c7931d0e3bc2644d29326c120ce84c920d21d232248e0440780ae101c419807e9f8b410c38790449f832b8418c8c209f7f22640774fbd82ea1edca2f94670d3a205c49580d09de33bc44724fb984ce4e2a7d9c48709cd3e561bb8369196d3bc67ca8ef118a202747274fad8b8606927d4cc83175e3e962ad83ab12113e567ca88e49f3b15d42d5471d8a3a1c727cace5b013a3bc27c8c32d165d1f760ba83568fb71f6c3ee4f8f8f723dea7c5d37b16a53e1637184e89eff21e44414f7b84ba51ca7b0c17503413d76128943503413d261d08c389e8b159c2a24f3da6761072778cf3d11c9391e72d8ae31567391c62848e59de223945594f3d87123cde2fd82ee9e5f2d0c59e831716993ca602183f6832349ac0c84f2781b6490a788c6e506e21c6234fc7bd0d3e169a1c4c5cf07113c2e04e82ee9e0b13fc20486869e0711d4a2f4f01989e3bfe18b8c209dfb1cdc4784efb982e0ddc59e4843860603bc42188529df31ee477bc1a524ea1c52779c18f06c50e26953838881df181c0774ef191ca2fc2776c2670235086e01a80550fc907de9ea8c8283eb07d410d81f69dcf1cbc47941a7834e48cc8ca41a78d2e1a748cb41a3834e08740d14ee383864c9273ec22103e1398e7318b988c6b39f45f8863515c53b863dd8ed695932b345648acb88ea2b2a76fd23922ce1a5c8b24edd9dba3fd41648fea9dbb0b8416391049db34c441c84ed784b64f0a765c56f0ee53b163a686da9d87076c1d04ebd80e60ad275dcfe305923f9a041d2b301051d3e3dd825b0e9d3ae61e988550e313ac63728dcc9d5f1a5c8e34e9d9d3e3a72753d20f0d2e484274fc69d0d3642c274ed09d0d2e426a74dc69721690e261c485fc8c2f0eb41dc8c410c2e320a74cc6e502ea4b0a74bd0f7059242e274ac7b904ba169a0a3c015028d39f673e8313063e2b4273fcb3d06262cc244cc83f11321fa273cc2631cf139865558319167938de609831915a537a655d8ae128e22b7a662caab16822d4458c8b4b0e6233125c6ce5b01322d865a1831716791bae3758c528e9f51bca5183d28e0b0dac59f46eb862e309234cc7930f421c7a076c0ed122d145e28b8e6121f5145e34b8e3687131bac1c485171426285c1d187930f420eb41dc83b70e3e0f7c92f8c4119062ebc6408c7b049e1ebc30bc67724e5145e1c48b610c2e1bac28b8c508af3096c73c451787461e4c3d0829906860cf45f8871f19021eec382917d1dba454c838912f0982319c34c83d31106096c12a8c7b169a2ebc28b85788d33)) (q (ReplayFast.packedGroup 6 0x4b8c068852b0d1223945c686eb0e2e494a5aac6e329491c5e06889470a561a244728b8d16c21b442ab87bd0b1a09b43d4879b0f4e1e4c33487a116ae238c46f88e1124e21bc48e87171eba3bf41e286e506d64f2c47893c30e5e0bb462692ef0572076c5aa4f5d83063d72929cb111c85145628a94889f7b1e6c1d89457262e083a295c6990a553d7698483608ca71474329485ba6aa4d82420c23b074114ae06886890a56174c2ec868701f2251c472884104ea5142420c9470d1214ac2e985d90d0e03447809385128e1bac34488e501a214ac2e985d90d0e03e43d0884129f60cc41b0823328a121064a38e430dd61edc29587a110b63bf4198884106c21a0c0b792d49da709746e6452b81a21e4c29589470dd64d3477e885b1e024e0c4a386eb0a564d3477e885b1e0203447218ed327aa4b8a769c85b1e021b940ba80d10f264ae412887b70d061b440a290ce90b71a244728ed310b64b8c7de807502ea1edc06892d50d063c141d183b32786070c992813f24a63d72992c7b702ea4b54341885b25c6160426c84db090a14149e482b728f61a749bd485b9f7a1a2447282bb01a204043348ed304ba16343728175078a1edc2ad936111c6237c40a8861294a23c40d0835728de1cac0a080330656015403f87fb10b53bf66098317185522fe31c86668a5714ac4a388be9cd3073c1d8832d073914ae29580d10f264ae44a38e4304a21bac3db868911ca14ac06883890f361e4c33487a11e0216349f8884106ee305c4fe83c7264a4b8c78283b3278639a49e486e327f21dcc2a4856b1dfa4d829fcc37713fa18e42f1860b26a539a63cd87931cd23992992c7a127e216343db83890f521e6c3d387930cd2156c9b088df10de4c2494f835f06c24f24977823b0dc6178ca52864307424f0a420c251264a4b8c2c687b70cd23c141d183b327860f0c42093c90dc64fe42a4856b26c2242477ec8df1dfa31329fcc68911ca3c141d993c310824f243d093f116fe034404e948f023204fc06d80d509b20fbc44e53f1850a0a241af48419e0a0e8c3db879b0f264a7c1928e690ee615242b593611212210446f4e698d1218e473453258b1a09443db80d10f3619a43d0855b26c2238c46f881510de4c2494f8361279205bc11d823304861b8c0d294a500ea4f0c08a83a1262f190c44d5309864a0cb46a493c29cd3063c7344f058f361e4c2c087769cfb39f40d04e698a0a4c24782452b928e14ac45fc6891cd22392320d47b098e22fc462452b928e1a0c721814504a21bac29593c90dc61edc06883890c823c0498b94ef06ee305c1e393f1264a27f44fc87a90f361e9c3c986690f421d3447b83bf189a0cb40ed835f07424bbc32185e2a7e34c942c8879b0cd2157447b8c4d279630e4196940ea797529439883a912661d8247bc5911b121cbc46788f6a62f390c06886d1262e0ddc992d3d518a94c5e368814504a205dc37187b70d12239406881a1102e24ac38c869d20d2027417682ef068639ca320c9470d06390c0a282510dd614ac9e481770dc61edc34488e50576034408092d50ab22d5c1bb88e3102a231c460819f28f613a403a8485090e015c62686410da24c5c26486191ca919064fe89f90d12239417683890f521e6c3d3879325de39cc2f183a30c824c940df8546a793307418b8c4aa5bb42cc34e909e8a5714ac4a38f0125ba1e4c9c180d0a5c7315418b8c26a5bb251c94f832d064a1e8477986830a563c049e18e4304a2051497192dd1ce54b8e2ae92e2a78730e418b8c14a5c735241d481c3285d4b7606893d5077d4a9643f881f265d210643788411899251e06887931d0d14ae06887930a563a1c4a38ed39cd2390a38bc7bd0da2155c9cd87170f0a1a5c3ae4e738f261ea43d3879b25de0a141c48e73062e27f49718c549ce71e4c3d487a70f364bbc14289e925c6309a734d3dd01a138de18b8b9c928f1e4c0688e870d0609743de83890f521e6c3d387a10ab205145ab88df11c221bc40e8ef3253e0a149778325065a251c18b89fd1872178c6a4863918aa070c0f883a30ee9251e60a9337182d1a0e60d8317189114ae3448e8711c903469e192dd27861e4c72d92c91cc219a473987b71cd23f04341858d04ba4a949e486e302ee4f2c71b83c506e24fc495f88f30d3a11ec471894701a22b449b0892b060e152411781bf0a563b4c56f53cb8f26396c73486830f424f2a952ce690d06174c34485d90d0e4f0c3d0840925494f2660e831915b939a61ef8e5a8d0739cc3db87931cb64b2473083890f423f0412e86830b4e237c43793f11c6e497c1ec823304d20d849f483251cb60ee41d68e691a924f229f8c25d0f6e1a2431a83711f7a01d4a0294728d0711d423d868315b12c863428b20a7db0c6460a53e9973a4f9618c8abaa7871a649e146838d0a1a0c95a53d78386208a9e1ce5b07be4f0a9e5d25f04664c1a9e1c7931cb64b247308fc104ba4f0c73993cb0a464f5c9e187931cb64b247308e730f42497c1ec823304d20e8c1b083b9075a0cfc73486d11b7642b4398814517414f2e73993c30f26396c7e0825d27964f5e71b83710dca37349508e68a79739cc9e187931cb61e840c7836107b20e8c1dc832d1cd21b446dd8731279330549e3c31915a94f0e60d831915b54ede19a839ca7572ebc1d58c82a7371ebc3688714a72b) (ReplayFast.packedGroup 6 0x49745118a250c2e4c1c1198243030e047408d80d5010931861c487a10dd63e945ce89ab13520c3c98d8b99260e08cc50d46eb8f7209743cd87a113f227f45d1931b0ab60cc49b093690d8e238c6258485118e51ea05ec39b017a0e72292cfa918a10e2e4c2846701a20e24292838b269a1bac50f93dd1c992d56a528f7e943f073c1d88f008dd71ee412e86eb121f3d746e686e518563e945cf438b81a2261429287b904ba16341c4879b0cd21e8450f8e6907160ddc9f889fd18aa312461c931b0aae0cc42d1929f11be125e5aa8c4a871703444c285250cfa1e6c50f8e6905f619fc1c486690716125c30b8331253e148c88c94cf2259125e3dc825d092e14be62483a718790e2e3dc858d213a0cc494f85231d9e4464896890f18aa31146388883071614ba487c7b90b1a446c6248c3d121e3182726c7b904ba49747a48e4d092e39e27a4d12f223639e694b8c48943f03444c285250d021ee412e858d07121e6c33487a1143e0ddc9f88c1713fa31246238ba3078e4c6c0798b5706624c1c46f835f02de08ec425829f0fd60c340e182f11e91287e06889850a4a09742338389143e0e8c73c8f7b18aa2ecc622933718d53dee3dc8f7a943f19fc33e879b0f4242741989307253e08ec11985232282287c1df509da622446c30b4f7b9eba125e36885571b9a168c3c288e1123a125c3ae4f5d98923e945d34e798cfa1e6c1968e659e020e6c662c1d705f9287ea2683a08a4b09743cd879318a2320c63383771f4a446c6e68baf074614943728e6918651f8e3cd87930fc5286e04e87168dd71bac5d949eb93e227b498d49c391c64d824c2c7931d0e119a0adc0dd0b06046408d8d1502b60844023948692c7090c08d47e38cc6399230bca23144a178a24bc6490d49119e06883890cd2185c868858d13de1ee44ff825d08ce2b8c568896712c62b5c1e3931b06ee1f8c56986e513862aec9e88ae71b9a2b6c2c1816909b2125c24d8add13d62b7a3f1c37712c6259c98d8ad1078e1ee42c6879b0cd21e849e88ae71f4a2aec9838e69031e2b543f18add121f1cc4441852f8dc6243a233c61713de27fc868825d06360aec06883890cd22acc34090fb01d211dc84e88df114e119c297934d130a344418a8c2a8a5f27fc868825d01a22acc34090fb08ee427446f87b90cd2119421180e90b1a0e243cd87a127e2286c1bb8c1713fa0f1c98d930702de08ec0c787eb18960adc242852f269d286e3d093f113fe434412e80d115661a0487d84770f720e2450d83151cf227a41d1931b260e0cc40b78349027e394a50dc7a127e21e6c4fe931b260e0cc40c78c4b056e121436349ffa1b62aaa4f7d29518a527ae95f8ee693874f447d28ae6930b097484e88e30f7227a44f28c1326363dec95f8fbe930321844fc89fd18564c6c0ba92bf06ae312c4a7c32526d114ae624852b185520ce5d18677862a2e7230bc0d107121e4c30b8c81143e286c5728c7d0d02098462e847724be0f6413483a31762494c1dc8c43190a19dc858461781a20e243c986690f42185c63d8ae1184228345088b4b0d0209641e3931b18b2164c92f83d9046609a45d69253077230fc63f81c30f5e1cc49838c3102ea1b94490461781a20e243c987b924be0f6412782690746185c5a68aab1302261458c868124a60ee45a28b4116a211dc33b85a68c2f1e4c1ec83a324be09a412787b90b1a03441c487a10c2e2b8c5688abb0d020f1c92983b915b22b5457380f303861cc42ad9361245a237c0ba942915a5185e3c983d90746497c1348233049e1ee406883890c2e1a044198371129e2e7c4f589ef185a494c1dc84771852270c61b494f8f72185c33f86810cfa0e8c3d093f106c233141d6833113fe4c6c23b83e1129e26ac4fa89c38cee4272419c0d10f721e4c1ec925f049e09a430b868104660e243d08833138626ac4d48ba5263611dc6889307173d270e06887b90f260f6492f824f04d2185c34082330b1a0e244e18cc5075a0ee46228c2718be30dc1e181c301ce11dc0ba9321213933163d093f106c20ee41988a252635270e06887b90f260f6492f824f04d2185c1d182330712156c9b088e311be205443789c324a633140ba8d11021a519a662c9ef198934463dc9346998b30a44f5867693871e849f88361064a35241d689f506624c6a419c0d10f721e4c1ec925f049e09a430b823307121e846628d111eba20cc983931a8c2f0e8c5098a170c2e2eba419c3890c6a494c068879b0f26270c41983b92523198c3ba52538f260eb4780924984620f724e1c7b904ba156c9b088e324922f9c1d489c2a4930c447f38c129387270c5f389c70ced3d764f483111391344668889e49e0319f43cd839d073e0a2419a82fd004e4c6a721c6630ee52e362ae924896c30cb41b0494798ce14ac61946eb986e31ac295c17525a903463c980d10a56251c9b58b6081a3251c068852b16c21a244728b8d292103464a380d10a562d84136868911ca2e343758e4302be4bb438bc24302391bae4a386eb0e9a3c0438b868911ca14ac5b086830f7a2e3406882571dfb15645ab88e1103a39ce176818184da1ea43cd87a70f264bbc15c806b03024eec12681b3018a06fc09f81ee8e2f1a244a388e50a562d84068826d171a1e840c193ad25e64ee40d9833f1ce51bae4a38f010a562d8494889470d06))) (q (q (ReplayFast.packedGroup 6 0xc945978c388c8320cc55d438b8f424fc451183890f361e4c128814507161eec2929307066205bc0c781870d8e2d4c25288150ace4de2292c67f0cfa0e2495a931b092f0c544f4438b8f361e844fe931b260e0cc40b7818f0d8e06846258485071508be047811503ee0e243cd86690f4208bc1bb94fb182e27e44fe8ba3189231541e3931b028a157436887af260e08ec0c78c4b0dc623dc3208c4d090a15942a1422f8f360e2408a808f03ee19f434086690f4208bc4198ba3173a2e944d589a917662e9c55d83c10f76096c18780f30b264c6c13a8b99289a14bc5cf81750dca2d249cd422f8f360e2408a808f03ee19f433f868104a2125c4208275293a1524a26852507460efc1178c5518d630dc3dd83d3028a286a117c25115ea05146248c1b18ae4c4461783c1126203cc2c9833502ea21fc1d081bf045d2bd61288af5189230bc4988a1b82ea3e2a420c9f31446051457a44978cfe19f404783890f424fc45aa8275293a1524a26849724ba185c297ca1b260d125e33f867d0f42125c0a28c4926220eac983816f04864f4c770449784a219fc33e879b0f42125c988852f260e0cc442044978f5e09443d084968a5f31242978c3d254a24c25aac7a127e209441c489f314461ebc0a284978da2251ca7789fd1896125c98d4b4992562494117885f294a06fc1ab8ba1064a0e82292c67f0d0219f4292814518924c4463583ab130a2d22292c67f0cfa149462a8617186e26140ba8c4516a64df4997452584a21a04292898515ea14bc5a44af58f5e094457a4b4984a2312460d8c57185e30f41e0893101e6164c0ba81c319152d1673c8bec95eb1b444a384671855288e6248c1b062a2b6a4f9d0ef15cd261633e879b066a39920fbc0d118a22acc5d7939518ce2b8c0fb8947828a096c1d5855d12621f8e43e887f102a207c73e45b393e627d498d452b8a2616ca0e0c6e502ea0f1c3d7825110be1fac478946f06ae07048ad45258cfe19f498886d10cfe19f430b89eb0f5e119e0ba86e5219d04561ef808f81a20e242338985011e2d345a78b4b168644f408a852527ba2c62292c5250fc62d42292cb4304c61ee44c1898726361e842ad8fa526c20dac4718b3f118e0cc498393690a5504565a58b4f167a2d1c08a852527a22d42292cb4304c61ee42ab85a311c224749378a1f168104565a38681168a03cc5a587b91306261c98d8b430f422c645ab855911c6231c08a8b510a4a24241b58b3f06624c1c94f852b97a205bc5a4848528f1149658c866326dd04563dc8b5711c2247446f884b0ab22d0c3cd86690f423e94937836b16820cd459f835f06c20a7c11d830d05e20e82047c98508ce03441c4808f1902465c08a93dd17610456612868118ba03cc62983c7022a32143f18a1d14424c6c33e8c7d18d24cdc62183b3066a3c0498e889b1a29045663e8c530f8209742c68a1d14424c6c3d0855b022a4d847d288eb269a4c1c198816f17a2208c24d81c518ed0a8e11984fc822b31f42ad8c5307561f0412e8c6926c23e940a288e311c24d3440a881d10b207d49838221018a08cc121819f00ea0452047c0d10546023c9e88c7a8717170ca3d408f88ce2614151808f27a20ef40688a151432239406e8587292e07340e5808507fd0c1e2c389c2811f0a8c4c2846701a2023c9a6852507160f043dc825d0b1a03446118baf1866251c0ba8f0507460ecc441874f188221e418381c30fd514963dc8c5117461f8c295408f81a20e243d093f10a4a0e2c0474a0fa53a0a74024811887171e6c3c9838b06ee2424505c5491387198c57a46eb8cfe19f4988931b16ae26aa047c3770f424fc43dc80d10f3628644728baf16fe1bac6338f05074624242a4854f18ea50ec44e808f01b60462375d33725aa31040b78b608a4b1ee43cd87a118a227f45d1931b06621b1c24287e318922d5c471929f118e51ec625438b87464a42151c98508ce03441c4838b18f62834508917b0d024c6c62c93dd0545125e0c793068547164c3568c4f04b60ddc3dd83c118fe30845058a0f0cd22eb41d583d310fa21fc43c8861124e212c24b8c3102ea1b943a783571b2e529447882a303821cb441586cf0e29125e079879b0cd21e84198930706be05bc11d829f1b2e0c340e182f1074230fa1c5c98508ce03441c4879b04ba0e2c292837729f6314462a86eb04ce05a473484968a4b0e2c4c2846718c214941338a2304ce05a4638838901a2270c3dc858d0cd2384c76789f116aa27d2709c7b90b1a27b44f98b558dca0e9c5aa4c71839e3ef24e1c7b904ba314462a89812502270a292cc61071609742c6898508ce03441c485250cfa1a0433f8e1324ba30dc62a8bb3184e317c30b83c502ea03cc04e84210a0a31c495f948f10fa1fcc0ef88829c271ee42c686691c9a0f047d28b9f135626a40ba86e526363b9c192833506ae384c5d04ee7935226ac98d866926d22f445d4849b257e3b9c5d54e4d8f7209745d189810ab6270a630c38b130a119c0688c611c9a3d249ee925c9e931e849f8879b1cd205a413387b904ba16341c48669092e3b3c1f783eb13ea35f41d38a0711061b8ca5288789d9f099c0ad44978f72163433489f913fa4a0461c931b26c20cc446f9369092d39361338a151432056a511ca23144a056a630c38b130a119c06883890f42149433e867f18c2) (ReplayFast.packedGroup 6 0xbf243fc41d0842144420a4863a5de0ae21b7d24106de00b20e6c33d0741072e132815f25fe084c049808903960734016828305120d1242ac17d0a4921061968b2f106708ec1b0478185720ba2375c02502d919f6118941086a70dc41a946178466258a2d5c377128d14be91d949e8a57163473b89968a4b153c0e2922c87170fbca458a948713156c6448dc08707190c17d4355a9da1c621a9c7af04a2051419ac6d108cd0b9e3979372845f013432b41f7931e0dc451e41c187d606d697d841c822b0d5c431885f11ce205c49285a3034212fc38a40d19cc62eba047c699022a03440478181813e524208ac11501a2023c18d826d0a36026c9a5824302ca06d2068c0d1011e1e4c9b540d181a204540fb8c7d18d2465c4f783890cfa19fc9988a21143a023c0c081c11761060662987c104c602641368a21143a1e842ac8b5711c22074979818083ef023c068811507160e241178a0d14224344627917b04da02640fb81c1175907de3d0867d0cfe4c8c9798c3106d61b943dd868118b2164c61083c70f3619a412a81f718fe20cc61f83a503860f4c43e887f10f24afc6cb88f118da05bc39b81b318e60bbc1a085aa845f023c068811507160e24117833506d60f44173815f06a627c44f685631122185a173c2630f721e841aa85df0bc24bcc5cf85630c2e15645ab826d0132238440e818183020b9c14b934b0486521c1b7c15503650d5633f867d07121e8429289eb06de09b404c818327e24ee40d9931b065a04fc4d58ee313e90cd61c4808f01a204541c5822f04c60cd40af835306aa177c2f083831122158c3728dcd060e27ca1c1c2630c2e1b946e6852a86ab023c0af811501a219fc33e83890a4a0dbc04c92ed04864d2a1a9c15f04ca19fc33e83890f42060c97981b30a4a02641b74335871208bc13183c10f7216343348335121e0d4c29788330f020c3c42086eb013221545cf8ba10dca282c99c890911c6237c43088f1070650141aa48558132098c77e46eb8f020c5432086eb15a921065cc86eb17cd1e065ce8c150dd715641d289088c2f304c1878be48a5f19fc33e83890a4a0dbc04c852f0b670a1414182e68a5f4c6c91b82ec86df0dbc2f184659a1e27921b7c9e9061e27221a9c67f0cfa185c5d9855912120e8c1d2898518890cd61c487a103064fc497983610dd64c6c19688eb135616cc44083a5110508be3dc858d0cfe1a0433e879b0cd21e8460b89f913fa311c1e385e325e630ac372822f06de2fa419a8ba3143e057c4488c3915ae1194297842311be23c4a52873718aa15cc62643358f4227e433f867d13fa178c9798c2b0dca305c3408c4701e60f1c3dc858d0cd215645ab88df11e20cd462a88331872070c39b922d189a05f43c08c4a866b1b943dc86690b1a305c1e38b5711be23c442588e3118e15643cd86d127961cbc61c8c4d066a076c1d082f105fa0304186854706a6121424f84e7189508be3d089f90cfe19f44fe85e325e616343348841143e08bc1838c54845f1b4411748418f4227e433f867d13fa178c9798c2b0dca305c1e387b90b1a19a45d1825716ae243c47188df18aa4afc4788833189630e439b8c4d0f03127c28892d68b57127c363456398260c54569452f84c211dc2d3452ba7a249721c5c38918ca2d145118c490cfe19f49888a0514061e849798c2f06d60704624867f0cfa4c443cd8793174e3d746358833187a0e9448485491c8504563c0808e81a3023c0688793142a28646408c7b18ce4b244728ab315c604545d781c182be224208ac09904da1e4c9648c5104c61ee43d08b570ab2238440e8e7303064ee40d9832d027e4cbc620408f8f26023c0e0811507164ae44ff438b81a20e2c5a64115838203445a6808f071204544ff8b43227a14ac9b38b188a5709d45a78b43168e261c4c1931b0f4214bc59f86e506d607dc9ea8b5083ef09541d5893110aa4e6a0e0c08f0f2607040fb852b257227ba295c0d119020e2e13b852a83ef070461280d119021a0462e80f30712288450e931b078e023c3d0811513de465ca4e81f726ce2ec20fbcc5304b609d46348593028a14bc9a68c35128e05d464281a10ace204463b81c50fd5070604781c126ce07da117c7af182e30e461583c70e621b946fb41f781a21e4c9ec8ab327062b8a0e0c08f01a20e243d0811503ee07041bb939529f64fc44fe85ab263507063c992b9045e1e4c32081c10aee0e2a0e0c38913e6158c12887af07560f4c43e892710f2149435686810cd2210447b831512c2259456c8ad30b2603cc3729303294a1c542f481c091ef21846098175257e0d5c4a78c1c908314943d085aa8ac709443408c1713f227f462383c7263603cc2b18681188e164c4fe89f926361e842d58981185605d43f94563837e07142b18c4c8b574c1c119852a8717144c2d5422f81a21e4c55992b915c507de08a808f07121e6c3d081f70d0208bc1c5837729f64fc460b89fd1746311c98d83c701e609442c98331260e4a7c363816f0476312c2428b2f28f630e49eb88ca871708bc047811527aa0e2a419c3b313090e2e0fb86810712288c3208145071620cc3dd8525138615243f183a3074a261456a831518291f8e12887e307a5149633f867d07124ad4292831513c920ce1288c17188e30ac1e380f30b2605d40d0881110be1fac1ab81bf0386)) (q (ReplayFast.packedGroup 6 0x3e7a028ce3f10ba2214932888f1072164c2c8827b1bea3ea4028806908053ea62f280431e8e3e4c09980471a76217444588db110a499c2e785cd0b26163c2c5858d1f5200b47db80a3085a3d7c05f80bb097615849458fab03ba330a7d4c5cf0b9a172c2c9858f008e133c09992fd005a14e4051842d1ebd3d1e25a8fdc9c7f3f0c2fd8e3e863f040418f805100d2164c2c8858d08fe22b4932840388063d1a18fc1010bca164c2c68fa9063e0fd27eec3f726ee3f227edcfbb1b7211147b14fc98b1e1644358848c9f7b164c2c6847f1ef60fc27d4c041007a00bc2e785cd0b1634ec6d98df50226044493580d5005922ee2c785910d6212c47d488bb09193ea62c7858d0eaa12c42af4f69816e00b21fcc58f0b2212d43588f6907f13e7e3aa855e9bb712ec2608f431bb63e160d88a629ed34ddc2464f31816202dc2374dfd8b26163c315842a800b001479844018b2616442004005800a37f402085930b1a3f242f58f4f87ea3ad64438d79915e35e2724c0a9085936f634a847c800b00147984d798d3a11f264cc1330059124e45888fc863f3dec23f4005800a39242fc85930b1a21740048887115e11fc18f8c988013164c2c68f84800b164c2c785910b1a0a0c0278fbd1b7a3f242f58fa91af21a7423e88ad115e499493388b7110e0fd40018005001210b47a78f6907d601a405b802d026604c47cf8eb50d76124a7dec03d0b261634085847f115e221ca168fc89f53164c2c6810d08fe22bc4438d0d1f910e0e3e483d885ff0e0c17f846e9f2b0ef43bd4f8ba45e0ae235ec6c10d7a1eaa7c2c85d1ef611f27bfc7af0e620e3c91d87609ef722c44444f5d8e5e15443ae4ed587562162768ced51da209322e1c1450342170c27346ef8de21bbc2f14d938f9e4b6a6c6cd9324f236327a4c7d10d51240e481814e9e8b05dc7c24f278f7a098423d85a69e0b18f42204f038c1a1eaa15ec2bd05a24412780c551090e487a77ec3ed0bb61734333844a9de72b6c624832118cd17462e385d10ccd3b9e2a886d1261d3b8e31d86669d9f16043bd4cdd8f361e3c3534bbb827e4cba0a8c7cb0d51052e0a88005029528465dd8a1099b31ef43d98cdc977f2efc66c8555199d3af62a58fde94c708245314a218e7e288255ec25915793aee39e8f449d731f249504ea78df24c1a3eec3710fb93a2633c93be8ca71f3432945738e7a15ca73ec6ff1de539e63088ebc9a571d14695482f876a4eca26fc59309bd0296052882e90570a04415417182ea05c273bd44126bd39ce0248e4c9ccb2a24548848714fd2fae5f78beb17ca2fcc5988f0317e10ad603382b491b3157c46c88889cc7010402190529c9b17ec14e4e43877205ca709c32d263937de3df87e29b8335f429147e3828a1f8a6cbcbe916620ddc5f94c3f987e313a6c1c0af2981343e5328c5099ab31245d383a51879334e1dc92c4998b418c83a84b520d532d609484b717f1182e1a68cb5068d0b1e16391671d750ad630582b4998713345064caf995e130425b916e995f455c25c914c85830b047ed8fdd096a3f82160c2c1098212dc80542c1a00612e4800421b8582086a653c5010a45298e02584cf141928ae35886da93a74a6421749cd890e051484b431d939a0c74531831314550c7618e830f146d27364ee89cd062e274a5acc36b16b106ee92081ba810724bc01b8082993f010426092aa95db1b145764b29814e329a487cb29121d2ee69a68b4296bb0dc464f4705a69a1c145a74a2187660e7a233c37108cd26165108bb8921f26144874a65995e2eba510c37714c9268e14c85fc8fb31f64510837716b907de0fb89a2947b428c25a908690b307142a7885883ef28f41bb81f69977096c0cf4cb5826205b261fcc3f175932be1d28c40987f0e9461f4b8581aa3c9a5bdd3f11709063e9f8818f1de64c1c5bd4c9da63a33149744c9587d6106a594c98504b609545944bbb992a0e9c1d58bba992b330c1d28bde991b04ec26b4c8b8e62070c410c8210ec52ee65dc8369165932264a19259071d31de440888294431f6465a49a39442268a3f7c7b90fde16fa638c09f05d931862b58772988b1b442ab9444985f40ac0838ff080bf017c1554bc38aba4e1a5dec7af24e514be297838e94c325dc51a831514c1240e407890296d31a7434d922a96c31e6c3c985770eed2af612d825115792d7e8b08b55a4261c3c9074b498a9a2ef2578c505250901863dc86e300c12bb609d84a895d7057c9764833865a20cc1ce49ed8dca0dac4f64ab78bf23262556cab7155a0ddc1b88aea956f2bc455b836915d92d163d988a8961f08c42d84ae995d22d241908b4495d32ba45874b4999aa0c5464a4b4586323232574cae9062e2bba58dc13309a52bd619886c695b31a746c14ab38f361e849264a65963e0dac58d4a3d83ee0dac4c54a2194ca0da45254a1f8ab6483250ec2e506c5286e3dd83d294232efc65d83a919b12836099816c941713ac20e4a038c1210524fcc9f90d3a1a5c80449f9a00e1a6c80649f381f211b24f6c7bb1d711f9601a87e493d72d7c1b58b6893cb3e5464e49c39d4e1a7434d9224931f1b8c3728cae930b098c12b825d163d260e5bf889c930308cc74449639786153c669494f96fe0ce238bc2330e2d243e5b38251177d218e3d4879b0f4e1e4c43148f7816602c412648918c86) (q (ReplayFast.packedGroup 6 0x1004932806d110a3d8c1fa803d1c7111fe09984ad0b22163425285390aca15bc2278d1f14c614843688d1c886717a47958faf0b2216341f8888524ca22dc2008fc91e963e5c275842b1c5a15942658d028857163c2c8858d1b0a3402001c003089236ac2198f1f088e3c3400285930b1e228423f86290bb210ac2f28f5f113d11fe6d58003086600142248f1f114212c478b84bf1bae04cc25684471e1a01442c9858d11363a0c057889f112622bc200847f08fa3c1c08086890bca13ac33386c1094a15cca1d942a9143000c6d58433088e112402888a11e3e3c342c9858f0b1a226c74180af1146227c46d88af0abe11f43a68e0c9143111c78685930b1e16343148d790855120e02680e08867111c22480050bd201442c9858f0b1a10cc1f88fbd110a223c44588870202499445b883911b622bc2008fc908fa1a242418f5b1e6a3d542b0855f09d607743a686671dc6176420b8db91abe50ec48680e1009a3882241ce1b000910ce25d8e1b1eb501b62c9858f1aa5000e6d580050bd2164c2c7806d089a22cc57984830866100444a9265114222141fa8003007a10b46d04483800a17a425a8d3f0b2616341fd84eb09061a2423e88af110e0fd4497803d1a79120e00285e9096a34fc70d8005098212b402884831bbe199c099856f094934fe6d38df51ea922ce0368dab11662bce6cc8f0d0a7a227c44988af1e9e355420b8e48916700142f48e1507e110ce6ce8df51e6901b66d580050bd2164c2c6806d08663ad41f84433800a36ac03684430b26163c2c8858d1b323c7c2198f07082e35547a788ad116622dc46d8fc90ac23c5c0f484eb1bae13347ee843519bd01b62218daf1e3e12c478b84bf1bae04cc6cc84ad0b2616442c6810b08fe22b493284011e0e13ac69f84a50ba610d420b8af319d609d408b806d082936be2f484bb1b5e00f41fa8885110e499445784011f0a105c7a14dab800a3d647cf84431b563c6c25d8fa29f3f17a47cf4f59888e3c6c70d8f589b5700142f48f1b1b56042c7de4f9f9e3636ac6fa8f589f0b36bc6b68f4f8b261634084847e9c73108c7ed4e1b8bd2164c2c68f4f0b26163c2c68003085a35e66bc889e9c2b164c2c68eb49beb00f429e929907e9120e26084b5090534f66ce8d3d082e36aa45ccda11eb63d546af8f591f0a377a241c5d90c7a3d5479a8f591a7e377a219c401112a22c42c9858d0d3a042c24140af8b26163c05786370865225e2c9858f0b221634689840919e517f62c9858d1bfa11f4246c8af113d0086010816c80a3123402885fd112e110c78648978bf6385471c8f248bfb014478d8f250b261634795869508fa22b493284011e0e22d448088af120e531c2dc8871082e3552246c0511e4a014424680048bcb12c425f8f171a7e375a246cf1b1e3e164c2c785910b1a179478b86b1096212346bc88b88bcb3c7c2fe8f9f0b96164c2c885e508023c1c2758e1b1b7117962e585e51e56111c6cc858f0b1a225c46d856103d237d46eb4f9f8b963c7c2f28f2b0bf6385471c8f0c9ebf224c724c4011e0d38e62c9858f0b1a1a7423e88ad116a499c480842b0b72193a2fec5cb1e3e179479585fb1c2a12fc6eb8d3f1e0e180c2fe4df58b9634fc78386030bf638542fec40124ca23e432745e58b26163434a88bb08fa3c5c45688b324ca236c200827b1e0e12fc6eb8d3f1e35014600285cb0bca01442fe8df51c9201047af84bb07e2221471c88b71f913d7e2e585e51f7637bc6de88ad115e3e8c932888708020fc47a184b51a7e3e32724cdf50b9617947a383f51c7322144439265115e10046de8fbb1f2e3d2c25d8faf09d636e4716c5930b22112c70dc4351a7734ec66f4dbd8b2616346de4df58bf617942c9858d1d6a36ca6dcc58f0b2216346c284a29b6721741f884bb1c7136162898d129a77164c2c8858d0a2633aa2fec051000a172c2f285930b1a36cc2fe803d1e8e0fd4442888724ca499c45784010a7a11f434a8d850bf638b470d8e211a7638ca6c2cf971e963d8c7d78d3b8a7213ac26584a28bfb00142f285fd096a3f2492d888b07e117f600280511b6617f42248d3a9aa7225493288a1110a10b400183f49a7700140288db30bfa15242e585930b2216346c284011a7613043f88887115e11f434a8f971f5e3d2c27584cb094615946814d3b8b9617942c9858d1a760fc444388af1aa536162f285930b1e163444a926511622284442847d07ea1a54001842d1fb534ee2e585930b1a34ec6a9c47d0d2a3e5c6fc8faf1a7e3d2a69dc5cb0bca164c2c788ad115e499c44383f5000610b469d8d53088a3d5469f8f348bfb172c2f285930b1a36142fd8db90d2a11f445688af24ca221c20087f107e212d42fe4db380a21a74004453d8b26163c7244051800a014429e4d3b888a377a2fecda71afe367469f8daa8a7b17946b9853d1f6e12ec0868fbc8a7b179401b8f471f26172c18f8f9f1bea13047ee84cb1f550c7e2c9858f0a723d7c497888524ce37f42168fc3015211246d94051800a172c2f2858b063e01443248d3b0bfa01247ef84ad0976130425a8fab1f6e37d47c981b125fa283429e89a3040650527efc5930b1a38fc1f84fdd8b26163c2c8858d19c234047d4cd070812142420c4f9f899e4bf26a9c4ad09763e8c7c38d531eb138fe44388af0d3611f213dc58f0b1a) (ReplayFast.packedGroup 6 0x3c8c16494d10d5e2f8a351c3511d4518c61e7870484bf096c12f8ab48bfb0fc49a28d428b5b18141a882cd0c4623e442b811f0556003419444618b5a35bc0098f770f4e1e542ca82390b361aa434e8461013a497c7e68ae888c318c422885fd1c764a742e48461089518c67bb80130d3a1e9c3ca86a90bfa38ec2d68d6f009239341728e6b0c6251547498303184518c611c879504961e9c7bb80130d3a1aa46d8811b1c2116b62fe8e3b051e00cc2d680131eee0b84086807f0ffa223c6868f208bfb351c79045e5a83e24ba2d6c5990b36015402b86308b53274c42e45738f6638122b3d1ef096a47a2285c6b10921140e3e986a28953156c12b9444893f15444a2447f8aa6509a234c8cf118910ee98d86a8885709cca28441384ae4e02201c5670d5500160ec800487ff01147b4405180a2148a1aac27307ad0c7e13a85ac84e309c41bb836b16b509c65b283711945089e3b0887b14350146204805108e10756282841880db10d4a18402f83b61d241ce40099afa2bb494f400583aa00b2001c0031f5600142c9858f0b221634004806d044e00bc6898cf319260c7c275846b08da1e4c34082351a46143c69286d1062e349c1388cce863f002403685930b1e16340178cf30b22344c44b821f88d611b43d0805184861402017c0090006001410f8051005e11ac236879b047a151a028c21f00120c7c2358009043e0c7c115856f00a10c7e1138003000a105c7928d730bea12ec18f8fb680a3087c113806d0012000c02880050b2216341ff8d1f0daa100c792835509763eda201c6810b22163468d8c9113e60c6458243ff87de127c2878b2115321b4454e422b88d611b43cd9424843f089c03680050b2616442c68ceb043e33ec368822a84ef076c9de421f80da089c00480030ade16342c98573178e1cf42c88ceb0a8a08c428885910b1a164c6758b73028a143c67c821f06ee334c664422780da00242c985910b1a09dc1ff822719d6338c67d84950ad636da113c3ff04ee01b400485910b1a089c5438a851a06347c2b59433272110062b7853e844f0144004806d044d0ffe036800900a2163c2c8858d044e344a13bc06d0012014413b82278b26163c2c6850519c629e46838a7b0812089c559849f164109de03680090006014400285930b1e16442c68a871a2633ac5428d030a32347436782770f362c8424d802f0a8e08f423642778b2216340368d03150a164c675858f1a262a1c004800300a20014237846b047a102c01783551c5a126c2a2863b0bc501b628e8509000600142c785910a3e01b468b842b17061b4468c857f0f8e2f4c0a2821f06ee333413b827187720f72036c5130a12002400282711616164c2c8806c84e31f1c13843558006001420b802f1e4a0c7c6b942718ace2c3c75d422788d611bc2758413047a151c03bc7410e8a178a004c5930b22163403b8435044e33ac004851d19dd002600480031f6e01dc21a8591044e164c2c68ceb126a331c0028d3b0b2216342c98ceb0da212fc678827116de0ddc10f422b8a1e33e2113c077086a002400180050a123edc2c9858d0a0a089c6714077801201dc28483fe843f1e2c10f822b0f060d521ffc00900063edc2c7858d00ee00142828d07044f12ec79240bf81f211c203bc5910b1e16346898935199a000c00280771a2e10ac2c7858d0b22344c3c5822b0f061b4468c82710afe2e0c5e9814506ee49d438c40778b1e16342c8851d1a250026002858f0b22163400480771a2615d42bd8d011a321b4428e8d1680ef164c2c8858d0aca10d4675406d99be33bc3688cf0805f105c6b98f251f2600dc2fa8f46801300bc28485110802089c0368445000a17d400185930b1e16442c68b8b001201d449783ff110a2c2444b926500ee100a004c58f0b1a10045c5822700da08ec0018005043e08ac3c18009099604e468384a90982067c40b892b0a1e34947888ea7196100262008009044e01b405f8441047a08ec21d42278802164c2c7858d046608d42d48cf3044e10ee21d889708e110ee3d084690a01089e20085930b1e16342d48cf3046a13ac047847080db100403684cb15da1524002858f043e08ac2c685091a0e1304288850f171634943688d270b0e2cbc5ea8cc1044e06841b8929f1961089e2c78227043e1634409881d03e24cbc1d192c5199d01b623f84010006001403684d10b1e163421d447f800a17d4222847f096a3f2492d888b0fe20fdc01e8d7e88ff1004002858f0b1a379c26085050877142468344338b26163c2c68cf30a063382200c003000a00bc29c85930b1a159421a856919c601b625a8f92805f000c792401b803600a40b64017802e1baa004c43b000a164c2c7858d086e33cc281850b0af6338467a86d119ed000e036802f000a000c00486950bd2164c2c6847d115e22d44838901082e355443885b90ca101b6002800300121a542c9858d1e0e100444a88b108f900be00280031e36002634a85e91b7a00242fe88ad115e499444384010fe20fc495e892f097612d4017803d1a7a22e41f680b700da38cc79f8deb1ad210cc7c3406d87e212d425d892f00da11fc2228f8c88ff02dc1f683f1097624bc3f884451b6637bc6b68433850604cc034802c80db12d479d8ddb1ab5000e00285e900063cac7d784330976130425a8fbb1bf23e5c23f84eb1e96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x193ea038267049a046c06992428a5f14e42c4443f8f66156c29743ff8a9211321c3cbef17d22e647d28bf4870b2b8c62d8c7a8653301423b8c0a864f145c6a383270d3a3aba193d1c50d36476a17ac4170e450bce3c7839e857b452c08590268557223c41c88d2854718343798414835b193c9f985368247105c0914195920a372a091c12322260b7c8814123858a0b248b9410f832a048c08790ba82470b14091419585be048a050c5f529c9004655a80110142025404f841722e6065410282c905aa440c3bc90c8832b105c102829d02a902860088ab5082e0284048809d040a0a740ca40a180222ad44e1841700d206b4024930101420aec15142a7a552440a151c1e7054645cc41d8901111a0fd401e804122ee12d425d906d205a45a453191708547079c1f8888724aa20ec8b941e78bea17ac8be41e38d660caa0efc5eb1c4906b60088ab5082e06b40088ab5082e39e40918154835b0aec0aa41a9807a066e2f586051b9106569258155956e4322091c10f216e0b24866410f85aa0af2067c7d10dd5028e3c882a280232ad45428011082e1c3c87c80110e1e105c05182df156a17ac4e190ad068244e408792290bf61de488a860506a2188447c885705560034067410f8bd61924352810f07ea00f482581230c4223f495694c711f618a444d91288247181488a82e517e1043e443888924aa4ab47158620814700443878417014643e43878417021e0cf48d0410f956a010438782df0bd6270c20b9139024e043c95e80cf2451043e20b8885110e047c92a86210b7618141949115069e29e2067c41722720b7c2fd8779222a18141a8862111f2215c08f82a7064e44a41bf93e08147004416f8ab51386105c03483eb07460f44051810f019e0114141802d0246048409f870f0bd604ec90e84b717f20dc40d44123827e0d22087cab50022105c08740cd8bd6042c066410f80821c3c2f58b55021e412a067c041027e17ac20b90e9068a033c80e810f8216079c06640cf851201042f5841700d20fac022802d02760cbc87984b707ee221c92a86210c0a39c485c40a387a22ad402080110e221c3c38482df0bd6270c20b80a307ea2214447888724c21fb4403885124aa033c31085b90c0a180482580b50246000c0aa8e31217e42e417a8a9d06460e141bd810f032a0e1a0aad11505ca39e2091c41716a9004655a89c3082e01a41f58155051243dc024833d0682489c8cf90ab0e1a17d438383d1008213041fb8885111e4984933880f100e00441b8819b032a06a401681ad0146105c03483eb019e41241ff812323fd06b60ef8125029d06a609d832f09ae32844358cac82473e9c7d580a3016a06a2008c04107ee221493392611f4e3eac5fc814b00220484091812503c6079c0169049016e02d48ff81a9a24e18dc21782f505e619e41c34155882e44dc55a841702aa06a491385f50d6642ac02084c1024e53941fb8371262506a687b8343233d05564e1841707460f44574843f02aa0b1473c911282ab0d1c14184171cda1c0c0aa809b06aa2ffc0d486a526ba185a0d4cbff126e1a941ae85fb0ef1055620b920f008e004c03483eb014252540aa81a9035a2b1c01688f70216412221fc3a3068e0a0c57480471386105c03483eb05ca0a640478ab306ba0d7c12192430c1a1be421f4af38f221e843544ae987460d22559c3d10746444c1a88ab2956b105c8ea8417156a453a1c3c38705e60c1496148dd8702237417a4ab5882e1c3c8eb4ab398560e0c1ec83d725c21e3c3e98231176e0e7464d83a9197110fe27b85e3087e11ba54ec34f1ce12a6631e8666950b0b4455b4a7985ca48fa4e1c41715322d5420b8a9914f22a144e1869d23aa2a74824935d088e112417291ff2442444c91385f509760fc44429261115651548934a9d882e47540858e4d013e02741729113153a0d0c19e9227215644dc3f8812706a23b6254ed19f07a22aac56b837107b20f5c569879104662872542ca99009229e654282d114f12a668b0869d22e52a16874869d21ed29e6501869d156e4752501cab72381274e0bb8fad1e89241e3408a02917309d4a1c45ad8d6616b20a5d35102951fd63fa8d0c916b14e457642ff881202fa0f9c1c3075207ca17cc2f901f60bfa459c369280522c625d8d9e8def166437b48ad8f8a39d227bc4f7082922860628834913f27945cb4897808e326244ac3c502ea208a449c6cf0c9a1d7243dc23b073921c637c833106c921563dc885485970b2c167871890d71f4c1ec478b8e864eda3c1c3af07b91d161d683d68e8301542f595008e0b1f4c375c08f0d511b0e1db92e08d5f32bc66246a7890e51ea0c8c19104991a8e2268f0508a118c63188bb88c5f17c42f585f52455033631780cc8acf159c8d7456389fe39e473e43cb8dea0d8217dc32f06b906e604f81b8819f00e40f380ce848b1a8c3d487970dd609143538562848b1a8c75f82fb07960a3412483cd18260d441b48ea3167a091406293ba8ac71a8c75f82fb079609241e686af062e52c461993bb06d22d321e5c7a90792396c2b186c31c9d0bee14683cb079a0f2460b8c2b0d5e0d4417d82f91d4617646004563879a4a541b585628dd71ea43cb83c90d4e2392351c6a329a221ac74046a39dd65344357828d079a304c3758ebf067a1a8a375c6eb051a0a7c17446eb851a) (ReplayFast.packedGroup 6 0x316a549c3ef04ba068440a84d911c615242d14a8b84a209644af4a8387d60fbc3718d9894b705dc5a94a4b8bbe17342ed85d507d60fbc37186e5132a35f44c549bf87da0fbc47894a50e5e28a413b8a32863b0fac69a831c838f0dd47d240a599c6146c05281c712b5266e7e389fc92b7177c2e685db0baa4c8a4a6c3eb07de1b8c3728cc08ec716442c78a8283c7039c51a41c78a26338a092c3ed07de266a052c987144a049405281c713fa078c504460181ce25d21c4c3ad065a0d22179c3ad004e176c1eb83d905fa08c417942a987524cb20f1c55b0f66095c9b088e1103a0fb41f7856909b2510429f813f037e08c43c78d7903e1071e2ad87b304ae4d84470881d07da0fbc7d28377152609dc2b48a5b17761362052c55b0f66095c9b088e1123a237c46683e10e5e071494d81e30282050c0e389fd07820eac7d283890ec60ddc4ad8601014a04146c641c7838e0e8c2ad87b304ae4d84470891d0e5e1d8c32481c5198e0e220e3c55b0e5e1ecc0e286730552156c3d9825726c2239c2c681c6907f0fac1f78a3f1afa29a2406c3eb07de32c20e3c967038e05cc50c46b588da25ba339c5df0b9a176c2ea93308c03095c9b088eb0b1a0fac1f7922d112a05dc5458a4a83c71ecc2ad81c504ae4d84470881d1daa21644fe83a30552078a185ca89063228c2154c25726c223ac2c689e9078e039c916889502ee4d8a0f1c35512cd071e4f483c70cde35fc47a412587de0494154897c824b0fbc09282a9137d049612e8a250f6616742c683eb07da0fbc0928811102a230c4718e9526c2152426c81691942324c13b94410a7e08ac4d8823b0f3226cca52850108b23d144db4125944a0fac1f781251afa071c15483eb136e05dca049466838f0ddc66689fc824b04941b88cc903ed049612e87b307de071c26c854926c2238c49381250246160c4d741c7827e05a40d08175135d049612e87b30b1a0f841f78861024a071c18581750dca1f74788946f03421c5414081270bd20b3c3028055027e00cc94484d91012152442b811f105a4d845b881e311be19cca52430b87de26bc154c1690b0613620e3c6b50d921c52092c861118e01d464a825d28f604940d081751b09049603a8c9504ba1ecc2c684ad07de04fc01984d90a924d8446f88eb055204940a78809023e071c6d581c91b0a078e37287dd03c61c520e3c3e107da0fbc13b856d136225344d781c716da51ba154c8cd0a9200cc25683ed07de4dd46d582770ada26c465089af294a1c643ee889528de0c2c300812700a60b3c154814f101a20fa6d5c075192a14145414da784ee29726d0c3eb07de05dc0ba8d029b3b1ee41f583ef0e2a16fc6ccc6e51a0536162828a4294630fac1f78a271afa28c26bfc6e30dca4d8a4ecc3eb07de27646be89ce99430fac1f786e30dca32826bcc3a307b9248633c89209ae70eec4fe44d582ca13526b7c7c10f6a2a7a41ac9bb106a295a195c6bb065535b611d81b69ad3027c64a4d5f81f211ca6adc3c7146935563378a349aa70c645184d3f951205cc4b94d3d8cde29c269dca5304ee2a0a5dbc72f0f6a1d822d7c3ef0b5e2edc25984bd239516be1f683ef210a135484990a12152149c25785ae908b1bd41af432b82560e04195884525a5331e0628cc6964b2c941f84d1f8746347a2d7c3ed07de29dc64c9441171614fc54082310f1e16bc6484d238f66149268fc3d1292a27f268ec7b30711346e3e783d890f70cb41af835d0f3221ea450c8a113f92fde1f683ef237212d48fc460797ee020202fc60700bd34661f78d17a66a475c85684b72439344e3cc8774951735f45454d03949a35f45464cf787da33dc512866319f3161c2254cf7804e00741f680e1089e198c5124cef804e00741f6847719c229cc331844b19de113a67ac401004e161c06e86a299e30fac1f689f299df161c0704ccf8cc60fb46674ceb8f961c7a286c57d16e506160c2850c99c70fac20c4ce187d60fb45cb4c9b9926326c4e04cdfa8b627f2669c09d0839333e2c0844a999b1b0c4d54cc98d8626ba286c3eb07de143427d499b933609dc4c64cc787da113a662ceb913f933065238d7d150d32e61d183d8996325ac6be8972995b1ee42cf4aa390c251ba54dccad15361ef45514cad8f6e1ee454b4c9b99362a7a651c47708f629c2650c9af1afa26da21fc3a9087d326e2a78a9499330fb41f78db69927324c2aa855b151d324e4dd854d13713246648855d0ab629ea648c9b50aae26ea27cc50f0de613e262dc16909b1302e070844e980b0fac1f781850a2213ea600c3a9293d10061f683ef0e7a10025ffc23b0466084a5e9c3ef1773486c8e984b524452ede1f7921b23a612dc8544b978d0211aa5c5c1d128812e0e24b896696e74d9c77e4b6f8e7e1dda5b2c3eb07de05d40bb8a4096b709940af821287970cb41e54a41948235f453a4b0f8dea0d84119928c960b1b8c1bb947b00b21c52574c269076e084a432c25d177a21943ee4ab5956a43d416f90c6956b0b54168916c95670e9c6224a9d8d36322253cc58109b1270e3b687690f55234e7bd84809077470490984c121311fb612b854f0b491d2e1d3949e8e23141c96b470d8ab6095c9d1453b8a761d2a17ac7cb259e1aa2008c2f5002118e631c863b0f55048e0ba837128cd004673c812300222fca384c32d077d)) (q (ReplayFast.packedGroup 6 0x1a461f583ef1afa171650386731d7a28222d8c5a304ba30144d245858a5628920fac52b03ea289229fc51f19c507d60ee800707da0fbc0fa8549192215542ae8a77288214fc118878f0b6115fe1f583ed07de48b453d8b0b043e11ac3b18669258507d60fa84c9800e28120fac3a90ce61cc40ee80070a560dfc015801d07de1b4425481f502da4c141df83df12b507d6295867303ea0ea436883ef260a1cc425481dd06fe13241e783be899307742e680270bb600741f689fd2942199c4ad87d51d0e302a0fac1c30e6219cc3d783a90da23dfc3b0893310de352449d881f1272230409f8b8d0992131c0fa932f04a604ac4fe857f068652522bfc57f0362338a2bfc03d014e064c13f83e107d615fc5948fe921ce015c3ed807c8aff0aec01182c68a571004295456b8ce6001c1f583ef0b8908b681b822d207d14ae29581e387da15ec0f1844c8a5728242b586730a56253433187370b1e1f141bf83c307da112c22785490b0e03142c287bb106a15fc40d458587da198c2258587089e009c00e89fd1c860382295c007140a198c1f68cf90a9619cc75e87b919c21cdc2c783c30a5632844d989b7135a19e447888df0b460974602897c8aff4e94478452b8a9619cc03f88e1103a3af4670866307da338c2c282570ce61ee40e487370b1e0f0c2958e430afd14ae339807f11d6095c0e4858f0a5628b451880e9112a0f6c4c4452b8ce61ee41e1800707d60fbc073852502de1a4441f86790a561b7428083db0a451a4603f88eb04ae1ee40e4858f07861b9444a852b0cf20f6c4c8457f92de25a440683db01e619e474c895c8ad72864504856b12b515de243893c8ad72a6c2b5857719e215fc336866f145915fe003857f1409171637186e5148115fe54d856b0aee15fc23a8cf10e6e163c1e186731d7a152c2cf88df11e21b9467a8ca10b8a186c4ec860187d6334a2e2c2570b3e238440e83ed0d3e1924a2d85859142113a2bfccf1078619cc0038a671d7a20fc372852b19ea26ca2bbc7370b1e0f0c339800707d60fb41f789711d7a152c4b9880d0dca15dc47888df195a11d410f896e8aef19bc4b4456b83921cdc2c783c30ce6001c130847b1e4e237c2b586e310ea15da2b5c56b0ce515de478866f145d15ae2c78d531e4e23ac46f826107d60fbc2b5857711e21b74280816f1046039c51845778cde28c22b5cf2711be1b94478866d0cde0fac1f683ef043e28b2294c66d0cf228da231c45508c507be33183ed170e07ba26ac3ef237e13049054489a13e12d4840446387d6423c25a907c88b70fac1f683ef2122425c22a908c86af130481e820921210c760c2816c845b12d482241e3804e00742bf93d501c1001e0038672814b09747294007800e0294282858107de134a003c007140d040e047846a800f001c28d80a507de160426a40ed87d60fb46af4007800e177c2e685db0baa4cf203fc7b9132d001e2c280a50ad60fbc0bb80071372094403f881111be03b426c813f18b503b62b585490aee168c547407f814a15ac2c28007137209440bb859110be230c03f8a33078e1fac0df81c314aa3e445978a45064a0dc41ab407f9e8a51ec052856b000e255c2c289b902ee1b8c2c8874d045a01fc54787b902063a5447188e7102a078c535846301d223d44ba86b70fe61fbca47813f028203b20f1ccf10c0228ca081c0e307d60fb422d846d14d501fe1f785770a26134a003c0a502ee1614371859107d60fb4081800700fe2a2c66283c10f760ddc77081a513a60e8c408881510be078c3e3857716c21ddc394873f11e60c743f580e308c611cc52783a513650c760e28a9283c726ec6ad8977038a078c3f5407f800e040c05287f30a5205dc37185910e9a12b43dd825b034a3bdc4e992771022205440b85e90c06230ca3d84891456245c48c891124aa171430183c1079e0f84a8582bb063a338c03f882d0e6a23cc338851314d917163dd83c10dc616441f0869111ea338c39a85c500ff144c4ac400782061b8c2c880a50e9a12b41f089231022205c461892b28f63d142448057127e04043f9852907821eec38a871905c217a43018b6d0db6245c48f89190ff6495403f950b000e19b4416873511e924fe461947b09123d1403a8c950dc61d3425689bd0f760ddc38a871905c217a436d891924aa542c190851312ed248e08180a502ee24fc49189bd93fa0ee496383b912ee28d44358319152d248e1f78377124524fe052817707de1fcc294892396a604fc53c452999be0292081c0a502ee16141f5810319e214a43f7841c8fe70ddc66f47ef80ea0274a33945b127d14a612e87b902ee164440888151186238ca3d8f450b463a544cb85290fde26cc22d87f289bf4d542d141038b0a029412e87b902ee16441f583ed177604fc4de8e95056e394c47188df16e20ddc40a88c7119a07142a78b330b4a27f40cf8f4507461f249628075046a3254268877716de1ca43cd892308e628a429284df020625ba514c3c3078e28a24decc9312be11ec66789bc992709743dc8177132e238c40a8c5b83420ddc6624bbb87de29e25b8c8e310c2237c4af87ef15261fac07389ac952706fc0e489b1165e3e4419287dd135d1fbe1e389ac81db016c12e8177095a0f8454987ef00c2050c2f48b6d01da1b6a5b6c5e929fa24522b5c56b19311616052858507de) (ReplayFast.packedGroup 6 0x19cc368838b14b9083611581c90ce615242be820d0da212d42608a5d153e073c1d882e7134a09940af845b041e29cc06e87da85cf2a0c1f583ef04ba36842d188e3102a231c0d084e706e2340a106c57d04560c74003867307d60fb41f78457243a47b422a82e7041a148c26e821f107e29cc536821d13210836020813f07d60fbc8f6845503ba17342ed83ed0d5e0834823844f0152042c0648801115e199c3448480841b0fbc1068d1f23390b9e11583eb07de115c8f68f9b243a07742b8857d0a920c741f690a70412411c22780a9007a192417381930362402c08480570fed115e2b8857d04560c7433984b708ae1d2c243852688af15f42a483eb07da11547a6908f0412082c2278649141205ce22b80030a5a121c0b98a83153e2a343dc93270b6105ce00183eb07de1ebc7ae893b1266239c47886e5129a11dc23a9339101a27f40b98d3f1afa2922115c22b08ce15c4233822b063a19cc1f583ef0faa1b4454a857d153e118c8d6845514e633c43edcce112f611ec55244638da215241f583ed07de12e42438a8d043e11642318a728fab0fbc8e8822b08ce0fb41f591b30e96121c339857d0a4f149c670875c8a4f19cc00385270ebb29cc41f8a6914da087460289908a4f0fac1f683ef19e2087c4b98527150d1d2e00383eb07da0fbc535857d19e2338410f8a8f12ea149e23d8e6488cf08ac18e83eb07da0fbc5c58467071647648d991d10a4e29ac39bcce11df90e2e0e786730da20ec4a4b835796e625ec77e8cef153d08ae18e867307d60fb41f783570456119c39b86d113820e2c2a991cd2362121c22a8a8d043e29ca39bc3ef23b2474429389b90aba0e2a233c1c90ce6297452a86d10aa24762115c1c90ce60fac1f683ef04ee08ac52e8a4f0da246ca1abc007039219cc015801d07da0fbc1ab91d123961b4452e89c104ee162428f816d134a05148414357800e07241f583ed07de0d5c8d984670b1209dc5278a570e6b33c4670859f92da11ec52c4467800e0d5c8eb83ed07d646cc0e48673005600742b281850b3e121c4dc851f02da119c092459fa3ae177c01585cd0bb6175400e89b70a3e05b44ca8467828a42220c2c3eb07da0fbc26e821f030a20fc53989b306a626421abc31d000e0724339802b003a0fac1f683ef0da212e452e8277152a16242438a8d043e0614539816d08c50c7600381c90ce600ac00e83ed07de0d5c8db91bd0da212c425c8a5d0b3e41fc13b8a95090e2a3422c831d0b1111661f583ef1afa29342be815f153e26942d8825d1b420dc49ab435787da0fbc39a835723fa12bc2cf857107de0fb41ab91fd095e167c39a857d07da0d5c39a83ef23fa12bc2cf84b7212a082c8c6820907d6478c7b39201089e19241738d1f22bd0b9e0018673000e0fac1f683ef0a4635f410f84670f5e11644a68a8f05ce29b222cc6730f5e11644c58a4504ba3d749b685a288b319cc3d7800303921b9410e8991024a0b9e22c82e71eb90876372821c88cf2a7c4d28a4d0f72097423343578e6a001c33983eb07da0fbc36886d309762fdc25a84c10b3e4784848857d06ae057c54f8dcf134a148c44284dd1afa16c49328a4d11c61fa45514735800e00ac00e83ed07de1cd43a584bb17ee12d4260859f0e6e42423a5c735000e00ac00e83ed07de47f490084af096e167c84a87378a56162239ac007039219cc015801d07d60fb41f7827714ba1b448fe9201096e4254348c16d0b8b06c420e435787da0fbc25a83568b3f0fb41f791bb23f612d4901458587da0fbc8da84b523e514ae28f816c893f1b941b58714876b073c1da8b5a884f0fac1f78a531afa28ea1c0c7990eed07d63a5936d2671072629581c90a1a07d20e4c1c903eb07d44d541c98b0a001c0e48b8b070229ec5478551093d0e060e48007140a2e2c33985850bbe0dfc01580270bb60fb41f786d10aae4c3c348833b060244ec8958381234a081c226421d86e23b4a0e4c5490ce616143d787310786001c2b8821d039215ac53d858d0d3e299c517867911ea239c9b0825d180a2d1a0e4c5490ae2087434886730b0a127c0e486e513e107262b88549084e072451986790cde29ac6708a90884f17144fe858d0da21ebc39883c307d60fb41f788f511e2109c47389330b3e1d843ae83a30c921a5410f9341089e1f4c06e838483930fac1f683ef0392087c35bc5291a7a28b20e4c1c90b8a27f413485490e62338435b83a327ed1ade3e986d10f5e31143b082611276239c43b859f272e115c743896e8b8b1cc41318ab2893f161433986d1043a1a4439883c307d625345478a470b1e072424f93970b8a2a5c6708a6d0d6e117422b91e68d6f1ebc39883c311e224cc937899a8b8b25343d78d5511e6249c602939b06e2267a24fc94d0da21ebc39883c3119a21dc49988f524de1d846aa89fd074621ac54b421d8d221614339821d0b8a2a1c4a68a8f148e15dc234849e8b8b171410ec7630ce616143d787310786001c10e46918ce616143d787310786001c1f583ef1afa1d8c348821d8ad629ec53b8a7503921a7c533821d11ea19e4517421d91ce232443b93610b3e4e5c10e845509d11a7e6788ce1145e25c453f8f270cde4c9a348c3eb07de35f43b186730b0a1ebc39883c307da1b443488a87129a2a3c24f848710ee47f48f688f508ba35545368ce1152d))) (q (q (ReplayFast.packedGroup 6 0x212c46083e1098e130c02085eb07ea2214416827d04fe0c344a841cf83c6008a0c2c3ed07de25d413b896c82e70fb41f78d3a804705cc011895a82f33014543417399c6142428f822a804719cc3dc8173041a0c742ab8cad11c6249c0bc80070b3a0a541a9871300460f0447381850392009c2ed83ed07de27d413b832d069e16240e7835787620bf41cc434f8b260fac1f683ef23b247c490f9203227617ac301845d05020fa431988f480470a543398173041a0c742ab8cad11c6249c2ce802306a64e6a011c9fd052a19cc0b9820d063a155c65688e3124e05e43dc859d03920d4c389834f00460d5c166911086af27441d6887a869f001c2ce820d052a0d4c4fe83eb07de35f4015801d05760d3ca508d750a4609a40b68d1886a70fac1f78d7d039219cc00386dd0dc6294c671832d2772148a1a7c3eb07de0a546be834f0b3a001c1a9837b0326148c67143538ce61ee40b9820d063a155c65688e3124e05e4389818508a61adc14a834f11be229c42588e70b260fb41f7886710d2215c933835304ee0d5c4df88f501e65264744872f1b8a017c186435787de0f1c7cd8a33090e28c21a9c1c90ce60f844a98a2914b223d430c86150e5a1cac4764295839227d43398173041a0c742ab8cad11c6249c47387b9030a164c0e489f1078a1b9410e939b06d627f41a988f50e5e0a5409243538cf214a4a508988863b05e43398173041a0fbc1f681c914ba09dc54a854b195a238c4938d9d07d60c745268d7d223a2a3218ec37106d626944fe8295875a52520bcc6730f7216740c28593041a05cc0e483eb07da0fbc36886d30d9629745418277152a152c65688e311ce231c2c2842502f229341e28577151a0a5425a852d2356117447a429587de0fb40e48a5d04ee06141068173000e19cc90384d50b12116422d417987de0fb452e8277152a0f841f58d7d065a2a3424391e509ce44cc1fe81791055087e24384e704424dd20c2c185041a05cc00381c90ce60fb41f782952392482c90984af096e4854244831d0f5e087c5278a6d04ee32b4535858911c2082448e844f0c923d7210fc00707d60fb41f7846d08d6087c11e82430f36148c2a381b115d6162218ec3eb07da0fbc52e8a7304ee087c54a848715190a5610686730da229cc6788ce1147225ec18c8aa4830b083433982950a1a061214ac53f045708340b981c90ce6001c015801d07da0fbc11586d114ba2a344d282770a1a2a540b689cd138108ae1068173000e00ac00e83ef2392482c25b84af091248542be816c841b0724339800707da0fbc2b58a51150209dc3d78a770b1e1cbc115829514ce1a7c1068a7a852b001c54083ef07da0724528827714ee163c10683ed02e60a548da829502e619cc0038a8107de0fb40e48a5104ee29dc53d854d195a237c397858f0f5e15ac11588f10cea19c44aa83e1063a05cc1f691f6852b001c53d867302e62a041f783ed0392294413b8a770a9a32b42c787af11be1cbc2b5822b11e219d433883eb08ba0a548f38673000e25541f0831d8d9e1b24173c82d16f10a561f591aa84570f1c5174173800e05cc502420d8a1a26d400383ef07da0724528827714ee07142aa872f0ce61ebc2b5853f13262d94128820d14ce28bc107c3c7124108361288b6507d60fb42368a2f01c60f1c2bf41738ce60c741158173041a0a5410782e70aca0d5c22a81850a7e0724339835314aa26e454a81250b560bce17989fc86a700ac003801d02da177c2e681c90ce6176c2ea8487151a294c4db89950b560d4c4fe838914850d5e25b8007005600741f583ef0ace14ac84742e78456083c25b8295041a05cc18e8007039200ac00e83eb07da0fbc2c4827714ae1cd452784550ace1a44847420f852a08340b9831d000e07241f583ed07de47b422a820f0b1209dc52b8a4f19c227cc2cf420f8ce6083c11583eb052a0fbc8f6831d08aa48740b9820d030a147c1f7802b000e00740b690a70082167433987af07d647b422a8f9b0a9207242b283570e5e0b9c29a88cd12663d7471f92bc86af26e40a2812485cf1ebc00183eb07da071439789b312fa32844db846b28f619a4a6d420f87d60a5400383ef23da0c7422a820d02e6072433983ed14ba270413b8589152a0714107429582e619cc36889c107de0fb40e48a5d04ee2a540e28007041a162411584c1096a0c74015801d07d6083c22a845b0a56159a107c9c100060fac1f6818514e62a344f9846d08d628e44bd80e30f260f1c129936b134a368414a420d82e608ac18e8673004e0fac1f683ef041a1154107835705ce1b4425a84c114e6428c22689f328550b9e0b9822b041e0d5c1f782e7243d0d5e0e4800707da0fbc64d8c911b4d0b9e1158173063a083422a820f039219cc1f683ef05ce293c13b835685cf0fac1f68102841f001c015801d07de083c17384af17a614ac98742e7805600741f7921f243a12f429590a6841f001c015801d07de12ec25a84c117a614ac851420d87d60fbc10684bb096a47aa106c3eb07de083a0b9c20d16e605ca107d1ed095e47c20b9c20d05ce083c5c5831d0ce60fac1f683ef0716356c547844d089615447738f01040e192490f8a8702e6087c1ab438b841a0b9c1078b8b063a19cc1f583ef0aae47c490f84550e6e0d5e3ae848714d50b9e1f6844d01ba0d5a107c20d0392) (ReplayFast.packedGroup 6 0x148420c41258f9e1bd438f40278dda15da011c023000e009c2908d68804f009c4c340238046001c1f58ce30a4206d2011c023004e05e44bf830f1311008e01189fc804f04940c280270326001ca4089fd06d20dcc3298cf1013a27540e489d913a2276c37a81770f8207b44ee890b039e1a944eb89e10c92155c0fa41ed8f82096c03a84750b4e238c4708815123a32ec3e0825b000e0fbc48581cf13ae27841d385570e625114a4f86972651078e27c8006839f1f0c38f41c986d20dcc4e74185800e049403a83eb07da2e0c4fe87cf24be0f7c127823504d2338c287851908da177c2e685db0baa259c5039323140a26ac500817708ee4e2a092c3eb083903ce3e783d9067a2c3a076c79b0eed009e179836913e2061400386f501da0bcc12d836907820fbc1f6827707d60f2c196884102de08ec1218125039235bc0138473039e078a013c007079608ec19680270bb603ca0f1ca6b14da14944d941c9800e1bd428a81e319e2072453341e3800e0f2c12183eb07da1ad20e4c0070dea1f341e5816f10820fbc1f6827707d635f43b183c119e229ac41f8a73270626cc6c481c524f5049600382f306e603b40c289c90dea04941f783ed04ee072430089748393001c37a88411ade0cb4422829f079608ec0b783ef07da09dc1f58d7d0ec6096c1e0837f03922a1c51a8959153e19e439781cf1376326c0e283ab0fd62094413820f1266233c42686e70dd2493c934929a839f009c2ed83568393001c37a88411ade0f2c0b783c10a4a001c19683cb0476009c2ed82fd07320ec44d54185892e0bca0bdc6f5024b1f3438e40ed85e60da400381250dea03b4675800681e71e6c9d340ed824a001c013897902e628dc1e5832d01e608ec53880ed0f3622441d04173862e27a2092ca2701ce03cc4b58cf1147d04563f5881b03d901fe3d9936080475204003c67300fe0724003837702f5001e1f783ed039209dc0c2807f02e6097433987b90b1a064c0e78023000e00ac00e83eb022a05b44da8ca1137204942d188e3102a218449387190e2a4cd42918d7d135e05d4a37812316e20b3c30089a6822b001c50281c9004620bc192807f02e619cc08a81c900461cfc73489f0822b09743dc86e502ea04520e4c18500fe05cc12e86730326073c01181c9000e0fac1f78a511362078c200858714aa152c2d188e3102a07bc0d0813f0b5e148c1de8bff0a0207de3c8838083df01fc011867306ee35ca0c2c67302e61ee403f80230392001c0c28a5116ae10044718a55118e078c96a83710d4e109a0f1c07f039205d40bb8426830b19cc03f817b06ee132433981730f7201fc1f5940927f905ee011817b13f905ce0e7895a80ff073c1f5807f030a05cc4cf418580fe008c339818503c618044bf861b27a226820f1c007030a264c33987b900fe008c6788cf512fa2d5c471892704ae073c2008125005600740b68a4b07d60fbc7fd8719266a148ca2d8d7d03ed061603f817987d605ce04d841c80ff008c20081cf039219cc01385db07d60fb41f7807f0b0e13240bc895314ae29544b6898d030a0c043dc854b04c230148fd91eb239a44942d18a530c6e238c46f86e3118e233427382210a6a1ccc0b984c102be428a0bcc02300fe161c4c383b5004501fe0118401039e001c03f812514ee26d42a78a7a824b04942a58559137104964dd8553151d01fe0118401039e19cc092807f02f2267c0e780230392295c0f18a6082f31ee42d18b5704c2257a03fc1cf0ce6001c53b89b500fe29ea092c023000e04940c2817912e2264c0f189fd062a28ba0f1c26f03c505e60bc8125004610042438a0883c71f243c14179824a06140f180070bbe00ac2e685db0baa00741f583ef02f1078e6028a06830b008c20081c9000e294452a898d090e30145294125839204944fa4173924e230433983e10309049600385df005617342ed85d5003a0fac1f7812502e605e64ca816d1afa05e20bdc3af070505e6003899300460ecc39f802707de1abc0fb87c907ba1dd4118944f144105ce33981cf024a05e4470881d0046072400383ef180a25cc53a8173136e09840e283db13fa05ec521836b195e0c840f78a8882f70ecc01385db05fa384a0bcc179133d049646f88cd1096238c46380230802073c33980070dc6139c114817d024a29ec4dd8a8f148e11fc3c3817a830b1c4c26384c30c0617ac020936482f7073c01183b31542384c14f82f1061a28d2092c02308021d340e4817b030a04941ed89fd19ee0c84548417b83c6083447188c70ce61b8c273829509821b4c3dc817b02fa137449381cf000e0fac671852304fa1c642e2822a84fb19cc38781cf000e0fbc291827d0362429213ec0230ce60fbc1ed89fd06ea09f480280370c0d09f601183b30bb609f44b5832d193909f601183eb07da11ec13e8ce108da292411e8f9084fb008c3a6827c852b19cc46083ef098a04fc11591ce84fb33dc651422b87de1c3c357420d91be233447188c70ce61b8c27382210a6a1ccc00383ef12e208348df847b08ee29fc6708a66841b008c3a685f51649078e46f88cd11c6231c33986e309ce088429a87330a6618cc3dc84e3124e001c1f087130c06078c4aa820d0bd60b9a106c3ef23a1078e33986e311c6249c3dc88c709c61c4c30188df119a139c11085350e661e1c29986330452)) (q (ReplayFast.packedGroup 6 0x129600985eb003a12b40a683f683cb1c3c725414d9c1e221c92a801311aa392c38782df25bd052e0a5828f029a385c01b81e4829b053401a81e50956015425244ab91a2015c252c7e11e650796009814d05c6235400e84ad11d21fd4a49888f0e1e07920a6c01d02960a3c00984ad1d82383c474803705b62674447814d12590796423814d8ffa336a0a5c13f0be62c74009801d095a052c7608ea10bd64d0a0a5c01d027e17cc58e803300ea004c25680810ff21ff493e888f15621292040c2e3006602040f285de824f36440848ec882432c7400e84ad0b2a16642cb814d0242049c2558d4b1d6e1ab40ce85f50fe2052c44581dd12223b14593414d8c6e18cc00e84ad101222140a687f1033a35ea31bc01d095a352c75b819d19d918ce08f801d095a18dc35986331bfd18de00e84ad1af606744cc46338bea1fc4676888b06e2539a313c627008200dc6a046279bb200cc6ab462585ae2ada304c3d11de9181e06e8e468427092c12382390482084a1f9c04107e5176e2a4801d0bb61ab42568fb51e3a189471a460182ba00b22a9c6b10d66154c71745f38d7200722eec5990b2e3acc70f8f988aa72c7470544a59a96343475242139da235ac0ce8dec803b00742a4879d0f2a16642cb859b0ee6154c7828025094a182410986011f41084e25885dc803b084c00e86270be500762ca8597003a181c2a5855117bd181e2cb8595003a2f642ab8bd48aa7084c30486330c6e181c32285530c8d18de7b584b10c6d191e2ca85970b362f142ac8cf28c0f115430386468c6f3d5c6ca86368c8f191c25d86371b2a3c62323cfa101e23d42322c5950b2e166c5e3854b178918ce3198f6f1b2a3e0c31bc4bf0ea118ce2588f828c13084c5d385970c12153c6314627842616542cb8627179a2f3a313c5950b2e156c2aa8d068c4b17d44ef46158d5a1ac435992f11d59177625d8f188427084c2ca85dd0c2a18942a883bd18fd189631286158bba084c2cb83bd0bf117762cb8c630bba31ac1de82128bbb16542a68c648427165c2ee82130bf21836635854d18c517e62ab854b18f1084e10985950b32165c6368c73090e3192109c5f90a9208e412082131b2a3dba2fcc5dd0a9208e412082131b2a525c2ca85f90c1a185463246258b2a165c63946159e3212ec7d0460d8bba09042a494970bf2181c304c59518c9181e2588601895e3cca2fcc59b0bf2152c2a68ce708ee2c0a2fcc5970b36178c23b878c8bc72bf42ab8b0c8bbb152411c82410bba084a2f0c16915d1177e02a81e08bbb1e743ca813f03d6396432a40a582ee02922edc4db0d1a134a2eac5e90bda392a2e7c6b10d663c64274cb1d1d4903be376943d0b9a13a435d883d01dd087e49d88771272231c10f45cd8dda24f2185c3a7121107060e0883306c21e3c18545c58cb6198426145b58cba199429f45b1825212dc24740ab8bf2010c05545af8e7a3b2a180cdd30601126e0388b8884331cf43e184730432134c6c5865d0936130a2d2c7c91a110bf6060864705f903f607e802c8b3f0374720458588f22b2a000c001001a05322bfd4ff08091246094849080ff1cbc2a688f111be01fa2bec5f524e1045e06a81168aef226402f456b8c4e16d4312420f8c123c0a013c20f004d0e2e2c181d1071610d406f844c800f001c3274567800e225a03bc00700ed001600380048877001c21d4565800e501a29fc0070ddd14ce00393c08377001c0dd452d800e2e12295c00716f5063e003818e8a53001c4c1436f800e0dba0e5c0070395149e0038b2082b7001c0ad4525800e2f4228fc007290d1456003889c850f001c143450d800e505a27cc007263513de00392ba89ab001c39c44c9800e490a262c00724810636003818c810b001c042402d800e00b2261c0070bc5125e09386b3105512262a186a2875f095c1d7447f84ae3472239c73d18c10dee2f0837a8673178419c41b583a606d2234c60d09ed119e2fa88b084bf098c12f42fb830e0bea231c7c119b111760018de288b7000c78944598006358222bc0031ef1109e0018f74884b000c754440780063b1a200c0031d150ff60018e2687df000c6d143ed80063df21f5c0031ea50fa60018f6c87cf000c7c043e180063dc21eec36d1fcd0f061d48c8a876b095c2d243af8f66287a1ccc251271505c61408170871715a473b4389879e26121c0c25117850dee37c894e84ff09fc1f343398df20ce21abc25117790d4e1b4874e869f03e4237433780063bba18ec289050a2112185c23307b90c066d681ee85e705dc3d983790dc63be4a33875910b50b9e144828526310a562b2893484fb0a241418346845708d4a2e420f88d22512106c5cf0bba199a0fac58302d2136a0f7c283050a07bc17489ca83df0a0c142810e83db1d9c3bf876483c7095c5de41c984a235242ad887311ce01fa0e0c7990f220eb4924839c836b0cdc1d04173873a0e64322889a80b34acc02c8f44805718142f682c30c45008e3788612803b154c2ae85591a4d001e00389fd02e606d2003cce3000e14742ef85cd0bb617549918ce3000e14645028ce3000e14844c38007003a52046718007057614840e0401d836a1ef467180070a3214840f18689004600ac00e83eb1b2605b4666814527fa4b54832906320e205d40bb80370616101a0dac0071432061634c815082f3) (q (ReplayFast.packedGroup 6 0xb2469880f100620104009942d110e22bc4458911110a499c93285eb11aa05340f082a508aa392c20285530016003402e805b193e1b6c21683f30c36348c23e4195829a0aec0ca8e23029f004c0788031008250b44439255091505360188041029a50b4009414d910e49540788031002623542f58d7081e303c47b9405f806212d42f58da5111e222c407891100bd03c6018800f08c205343818519029e3dbc5be8b1d1f0603c46f2414f9f0605343818031096a1ac464f92ab051e010c714414d8062007400985eb082e3ce469b8075001e11842ca85990b1619ec6f28041029a064c29184ad09960fdc7c18f6f110a223c44586b10252499445b880f1222123c285814f1a8628ac27081c504a2069440888cd0fd64e6402d845f1229017e01884c1008204fc00784610b2a165c24292891456135c5c84031801e118401884491b363c5400988d500be06640d68e16836711ec601419980620656739801c80bf386400e87950472027492f8e4680633c5479985cf1e3a007420b805f1e1200c47878f2d0bde016631584550f4e1e542cd80130d42235434a8a6f105215fc452800b085d00c678a801d1e3a105c02f8f330b9e003c2308b2308863a14796862d002623542db8194803b007402c82d10062355c55b801c81e3185464f403180b2007416b8ab71e2a007402c82d7156e3ccc2fb80f1001e118408480310892366a078c7e50436015c468403180b2007416b8ab71e2a00d479985f7052220dc402803101e2004a018cd9b0062113a00ec013003a351402c82e311aa385c0f287f480632c8c74280311e29053665a8f6f163a3e0c0508eaa824f003c222846081e3235400784611aae0b6c486883124aa2c542248f2c815720c492a950a810307143f6407d801e11847178b7d1b85016611c824700b2353c00e8e0f049609047688ec1027e004c16d93cf095a29f202cc01d1c1e353c00784610496091c2ca8599047209046e88ed109a2016429181931d823ba4007846116fa3b3435884d1006a16542cb84b519d202ac4ce888f0e9a24b43fe858900ae0824093807c80b31c0c01a801311aa0b6c9fa401d8482092c00e82470472020476680591da10206078801d001e11841258247047209042658ed080b3007477486b101e2353c256800f08c2162c2688ec11ba2189c2fa92ab19d204a4442888f11162fe442b88b7101e24440cc84910b62053c36d81c50f5e10741fd892d00b23d141678055160e3574465950101ce225200ec21303660a4c078814d003a12942568013051e0b8c0408b3b0ffa1c3c44788e91e650a4e0a6819d051d084e00e84a50f2a1e8c39083e50526084a1f2c7a30f2a1c840a6801d094a091c3ca82390f46497c49b82dd06c22cd419e86088527091c3ca82390f460d041a18292829b35ec00e80f1095a003c230824b0f2a165411c859b1ad6132c26886271aae359c6a085f502521ac492f8bf9029a04746b1837906ee2b1c5fe847717f506ce28c80f0803b03c4256800f08c2004c147801d166e1c3c26581b2803b0a3c3d187950e3e1294a64801311aa0aec07884ad1af617a400e8d4b0d66187c34e8d62803b004c6bd85e911aa0aec07884ad064a00743588d4324ae24621a8c6b306a237fc3be8d42836735ec7998fa102522122078c2470b2a166411c83e515721b5c0d985231bda084c7da8d6b0066004c2f48b3705c64b945c08f41097203c47c443e58f2a16542cc87a307ca23bc252c6d716d50f9612582470472090476842818f16130a0a6cd57255635ea090c5830a45017e1f183e51e1100762cc85971a96387c6b3400f801e1b5c009801d095a175409084cd029a017c70b8e2f1c961ac42fe405f829a003c090801d099a1b5c00985d511aa12b416c93cd1e663c6438786b100be188a0a6c00f003a1b5c00985d5095a05347074121801e004c59b86d70bb5017e00786d70026175400e84ad120223fc446891107e2350c799400f803a152426d84ab001e12942f98b1d0ea20a040ce8013003a12b42f58da50082048428d841700bd12ae00785f3094a2c743a88281033a004c7998d571d4a17a438785ad095512962f98b1d06950a0600e84ad0ea2004c7608da5110e49544458911111e20e444280410bd60f8c46a84e90c421a242f98ee9094a2c7475082810d6649fc4a4882d0db6383c77286290e9a0a6433344e98576129600e84ad0ea2004c7608da5111624442f98ee9163a3a8449486b31b222524772935d0695003e009800f0bda00742568549094a0b642ef813f1b8e13649e684e88bbf1d44009800f094a0b643d187950e3e17b400e84ad0b2a165c9e68f330e1e05940b48b2d171e153c5c944a58026003c2f6801d095a05367608ee900863ca4447883905aa49fa0a5cb1d1d41003e0a5814d1aae129414786d7029a004c00e84ad0a92091c3d18ec109b23ccc58e83611d4a1acc6a18917023e37fc1a8800e894b385c0a6c4a500820a3c00985eb003a12b40a683f0894b004c2f5801d095a0fdc0a584a50dae0a3c09080130bd6052c00e854909b2136c58e851b082e017c77494e51d41017e4439255110a215c46a82cd0c461c3c75b8f5106a2017a28dc0131a9e35ec6a5870f0b59048614786d7003a152426c84db0a3612ac0908d4e8957091c3d1801d0dae152426c8b1d06c2004c007d333001d) (ReplayFast.packedGroup 6 0x92e85e90d721a6123486a4217a312447c8ca848d2315085613e8215042e011c2b2423f847e092a090d367024108ee11d80c3099119c619681728cd3129c68b43f18e920fc209bc3cd099200b4007813706c919562058d348c9f1ecc9b846478a321082322c521084118e61df832d277118762968980885301048074189831218721f8c5450a8e132c97342c3808618141618428859f0b3c1f8463784260efa246c455090212346c14633882200b2315c5c729f1189e196836486df09b41b7931e8b9f0abc32c865f09aa173a311caf306c1187e29f8360839b07341df461d893213ea30ac0872769083e9a580f701ea0dbc107457f87421d0c2bf436f82c20dba304c6ff0a5117f68a5870f23910d4689a920f10764584887921306a242622f9c55b1691056e0ad86668bc71d24761407d8c0601f22cbc6650cba14fa0e9d45501aa037401683bf03a6165a0dad45501aa06d22efc43908dd07ae0f582b08bbb19f40f545db84ce08420dac1b5005917561c981b48b9f14fc00943938f320e4c1b045bd8dea073a2dbc10d0245078e0f183dd11c516c6a06947a8b5b159c0ae8ca68b5312f40d2459b834a13049874599827a00b22cbc3330741165637b86fb09850b06160810d020e08b2124cca50492335a2a5c5e30a961534581458b84ba2aba2bfc747098515f6282842080bf017c97345539416148a297c52f089d150626084bf23a514fe37e86f9098501de03b80050a89146e268844c8a1b2b647c7450b8ed61dbc00944f785c210a2124c37116cd08de11b8249023902e605c80fe89e31c3c8c344e98f96139629f871e89c73f1481541e18e1e0782270c7770f32184c26a44b9883a13c421044ab838611fa140c39f0e8e0a02248c4912061126e302849a894b117c3cc81ce816702cc070449b8d3a10a2248c10b020e3fe2247c5fb0b81122e2908722805700ac333447d809a027406a8447083a39c429487a10dfe11861a7933a88bf1f0c3ba428184fa0a64140442f869e4cec27780d50a5102d63cc878f0e3d016605a8059285501f6020842880df234c6864059816a01640ff806f00f900ae29f802a885b180c214c5eb1b911016738841c87e717ac703411b84e6046a1f8c0550c0a297a1f2c565001d0f8e098802c86570f341b1824303161c5c30b8045000d0b6e47188df118e233427184e50f0a088429a42c9898a1f7a152cad715a60dac5724293800a150a147c51f018600b2143c9e513d6227a126cccb06d232aa125c79f0a89091e90291352246464419591f4848305941a4423980ee151210dc43d0a81084e0eb81d30059083e11a93c483830cb41d681c083db1b442ae81ec83d701bc035800e83cb17a492241e18bd216b20d6c4c120f212d425d919b14c6468a0d2c1a5035a429c25d9082835b12bc2589088834b28f485741998e620ea425441958de64d22000c00109350646000820e82b7000431c414f8002270a003c001000d053600081908297000447b414980021af2093c0011f1503c6000928a8143000435f407d80020a1a02fc00128c50176000850c80b700049664059800222f2018c00125dd00ae00084f6803b0004935401380021eaa007c00104990036133815a800300040f58001001e118400680131b022df43858dbe8027049c256800101e200c41f1801d001e11840098751051e17ac104844900564d6c098805b1c4601f47228e0b1c6a1aec20b80591c39016e3ad8030805700043a8803100260a3c00e824b048e08e412081b11c6a2adc16c8ed0801b016c009800d006203c402188d516010036018800d0bd6004a006c127000203c4018801d001e11840098751051e388c1f888851116499493389110056078422a8e4b001a1b64381867b1c6900ae01880f100020a3c1f8888524ca049c711801d029200aa02dc0011b02016c36b8d8680b73804018400d8b7a16ec217800b080900060a680310082003c2308013285a222495680011646110c00682cd006217ac0788e7b00b63b92006c001001e1184221842301e200c40208013285a222495685eb001a3f3c214805b8d2a23ea006c013054a0004007846108862c8c0188041285a222495685eb029a016c006805f00ba186c7d888fb1d21016e0188041002650b444589110e1e350c358805c801b0004007846108862c8c0188041002650b444492ad029a003402e805b032602840a58ecc80bb003c2308001088603c40188041002650b444392550bd6235430e857d0d2a1acc2ee405b806217ac00784610e06186c97a84cb1d1e23ec7cc400d8002108c0188041002650b44458911111e203c44288b70bd6007403a805a800303c40188041002650b444392550bd6235400680011eca1a5430e8b2b1ed5016e09486b12512142c5158cb50b6209449cc817710310006009814d003a016c00081e1058600ae70e84171c690006006805b005603c40188041002650b444388af111e203c442926511aa053415d801d0292115469982a5080a12040338001089e04040c99358805703c40188041002650b44439255110a499446a814d0d2a186c722802b03c20a9422a8fcf080a15f400585bd0b51016e07880310082004ca168887115e223c407888524ca23540a6801d0d3a0b240f08d33054a11542028481000204040c99300801b053415d801d032a39cc0a78013029a))))) (q (q (q (ReplayFast.packedGroup 6 0x13b663e84ed15c9170e7e88c2e8b533fac99d459f875a21aa2c2c4d709b615a470f45278a7e0d7a036c56900d914060b5860089db11dc62e40e98cda03a45a244ab8a4e0d3a1b6c5d90b09083e368820e83df07bc1b68b1308f233ea1b6c47508f62be208dc66d1151044e23b8c46800b00142a340118aba0044296811b02264a320f7cb171a5a11dc67f410f83de27141898a14810f001c47240118236157403a8011010e529c00380c5011e239428080bf28b61b0c1ef835517d60e8c1d6810f26ba0db476f8baf190631ec2558c4086db3a341b68c34810f046c2ae8087008a001c27688e48a0339fc5a644ed9d0e1e4406a83ae831b063427e84170a0112fe27a84ed08310ad694284171af90696234867f0c25024604881a5097e0ad2299ca0321d112de3e486a0819b07a40664451a3922adc878422b88da08ac23541a38346097442d444f82623232193c5a915b500ee021803a861f1f0c272413d811e053a08dc52d0d860f7c75c8533061e0a0c024855d06aa046c68a86170b3e0cf41a180f501f204f2187c52d0d860f7c75c8533075601d41938bf1169a31ec6418baf021e1ecc10d8451089e237c21188cd273231d4187853918ce4ff41bc84b71902520498a44b785a20b7c25b8ab486571bd41d7413d827a0a742e4832a8b5b0d34384834a885300f4214403b807600fc80942d58c060b522d4cc6508f6319a2cfc51f023514be3d0879b0d8e149a195c451065614ba257c4af2439166ea5580cb1006246a25bd055096e43822cac1cf0ba116162e58666854711bc1514533875614b42ae945b06aa39cc2e893a9021e0eb41db83df0c9214cc5cc457188f611e465f455d875618d2299cbef17ea071c5f3432997922b0c23b8bda83672b241948ac90b0a06ca296c3ab11c90f0612881450aba0f0228dc53f05651456047850a89f312b433442d585aa4fd2259cc6515b611dc62b43ab800e023c1d540599cba016210fc551043d0cd63d7833488630944218449f8f76127a08bc0f5022d12263dd8b04819b00f4066418f8dfe063a10dc257250507660ec821a88d311f42e2407180e211a223ec0070601119604b808d013a0c040164031853e00c2220c0370bc90cd61b88334886305dc2e143dd8f6e224a1e6c3c510a90ebe9f8851487574f7c18d438789f2184a1bdc3ab18a50dd61ba8d9686e7474c8eb84bf21090d968cc9181098241da195c44f08820c3e2b4845085eb0d849f884c885e7187c142835c856b12cc2d491d0844f1ebc11342b3a7e214ca124c7d904910ac633e839e841f1ed43af89308133063427e4091a61e166c99581a4800f001c04880990b6609b41074007800e2714048826d0136083a048d3d101210a861bb8c5c851f0dec261415582aa453a0dacb4b18fa0ddc62740918d4a06d41428091013a0bbc23e8118812306d473c841d000e06145f9870517d22cc41bb828f15e606d4142809100ce0ad428a8f4901ea3ee41c3428f836a092e7388cd31ce2529c20e41b5a6a62bcc0c28705000e27145f48b3117ea2fcc12d8377011e3d245f7838706562f9475881b4842f1f1414f828d050a173a10ac5950025075614f828d00ce17720e9c69f1685071e1d483ae836b00345f641398d22313a09bc2b30c560ac2003c6a3057639e420e809b000d03661a583b30675001e9e8808f000d034e06980d90059001e15d80070d4a04649ae82f527be0dd47f240078d4a04dc7a493df051e0aec73986a915e633f403a82f505420f343448101010e024400381d30c2207540898111088e515406e852d01aa06d4007890f005a04e46be81c7042e0b5412541d58c220a8432a8091010e174c14782f50c2e345410a8419051e0aec3528e7315e633f403a82f3089a0bf41cf81d485e7110c1a6851b002e16b40b641d58832243c3d6837519fa0aec1a6813f061e0754266854306ca071e508930b038e2d0c1798c5486cb49741b2946b08610c3e00b8a0d09110bce1798c4a842b34540438267042a167c006857125fa370420c41d3861e184a003c091010e1a947a493df051e33f40e982a10122021c14785650746185c00383bf065a188a003c2f506ea0a841e68007001a147c33a81590bb615244849146826f4f7c14782bb275204da1b3c68d16850d966278b4b247231b2147c2bb08c904de3528091010e2bcc1508ff5051e044c08880d5026d0a3e30b8d1510e2189c1b284c312960cbc31e828e861f105c74b42f58f961aa434086a505760bd4287830f02324d7479e82c6861f1f2c35482bb056a1a8a150c185011e0a8415d8f4927be1aa46278b431856314c3d687c504ba1a8c62a83dd06e6238c1ab8ba285434f4415083670d4e06143e883cf05764ae431b830f24ba2e7459e85ab18350a8615081850d4e071e1e782bb061e497461281c717390a860c286a70d220a82353c2bb06e61a8e15d86a5021e17ec507437384ce1854158436786e60d9c59f42a1969631f46188353054230821d5cbb1075632121bec3a506f91a8639e80128c6f18dc634469f96a20e9c5a04691a2aa31fa0b3c15902ce00b2346cb5107562c6231bcc53169e2ec44a38c8486eb0dd46298373169d0dd61ba8379168515962b286368cf709742b94031851a00c233acc4f18a62d0c62a911b189119ce2a88c72886324246258b4308623152167c5e9059d) (ReplayFast.packedGroup 6 0x3d42eb836e8c2738dc5d7411b8f7a046a2f9c68318cd176614280730059174e6238ba5074a30ea2c5c62f0b1647742f791da8b17179c2f491de8adf0d741b0860f226105aea36816a89ef205446393a124223d1212fc25f09ed096612f856f04b22bba2b8cbf50ab62fba2b7c25f09ee2d9a2aacc4d18aa4e645d145458be6258a1e6c3cd157502b630f80ac8933313418a8c1e8133009424c80988a7731fc3a98ae68a6714cc57242158cba0852299ce6f1901140631e846a804f312c6158c4d004e30e219acc2b1686314c19a8c5489ef09842c543cd95a62b7c5708add079a2b92188cb9d06222e62089c113189d13c656f8ae10a9a2b9a275cc27173a30540e38c20896f0cc423444af96722c7a251cb5916c511f601882b88353450c89f9025035243fa166c90727bd093620e8e790c6d007600b801d02d90346068824c8433146410c41e5859a07921c5c47d0715127606b938c883f18ec29d441b8ada1272206c3c9096d0f8e321926285130a241f1417d8602001c50a40ef82fa03ba03fc58f00fd08662b78218839300dc27b40e981d200bc0d9c011084105ae63f8c730aaa2eb2074c0e9039200bc723816b0bf60e0c1eb81b306da199c77182310c7a151425183f105032b6c6338319183506ce2fd838307ae0f641b686671dc608c411987910c7a13f42a292fd0bb105ae07485fb039213bc0178e47037a1b9c324830109b61adc0b583411d720f6404883d70ba2123c3c8823104660a041b0838503650b0620f82ec81d30b0422380e886cb119420d42c183920aec0178301089a391c0de86c307b23ae43c9834d068e0ba421081310e4e025c23285df087a0e143578b5f03dd024604885de83df184c5ee8be10a9a2f5a0e4c02f088611240e48e47070606f49708479070a07ba0e4c44301d30aec0178e47037a11e4074414f98aa244c64140e9870a14ca017c02f258e391a068c37716b9024620680fa805f391c75c80e91c8e00bc2578384805f03a42fd80d1005e4d74704402f81a213c4074848f0bf6391c373864906020f6414b83d70f2217443338231046618f414086a3036628741b18361064a0d0436c841d005e1ab40488b47187a072463240d189e203a424785fb1c8e0f243738443089207bc00885d10b9e0a7400a841d082a141427585890d9637cc160836501a2053c1d48ad483df123c324830107b20a5c1eb87910ba208c411a8281018614a40d9c62b0dae18ac35181b303de071c5a08d11185113c60748e47095f17ec54c847987b20f5c3c9949a870b0e147e58ae108f23162194c61f0b4507be610831918f506ce63e81c7188503a619481ef0022391c37383d7069a0d1c1c1824f16ee06cc22885e5036610741fd86a1095e1c3c6038acf181e303460886b501d10ca6723830107b20f5c1a68793046a11bc280847083df391c75c83d90f260f5c11a86db08e2174c373832903de174457b838507ae08d41ec879308e20aec20e82e909e202341d482b9038215c22e9ce4705761b9c2f285d308a11a8e6138ae70632320a2e9c6db069a0f5c11883d90f1e3ae415d841d012e182c66184ad0c0212bc36c86a30a861c3c30944f18ba613c455b86be8d5f470c55b90ea8ae315c456a46a1899a1aba328c53f0d9d13be07688be86530ca4328847b06521a84328414f811e107427584ef0582053c573434998660c84615433b8bbe1052017c5050692136409d8e1f0d8a00bc19d82ad055e01da373c6c31c8d1b6e20b82ee8db32e749f28bae8c27184c2ad854f1a511b5e5ce8319175d1b4e91a91568d9f08ec1b044f189e2460a35fc6bf21b91b2e5a38bed174e319c56d8c6900f6186c7eb461f84ba187a0f2c70f03c912be8e290ed095e4f3a360c01116ed1afe38790d88d0b17f48e241838306189e29f852a8817102c342846a8a97152c313405b840207ec02d46038c0635da07dc0fb08e1177e01680fb0bbd1af604e86bb8136004235cc7c726fd1ade58d84da8c4f189c57f46138c2634ba280c40d081210e428085228d6b3044606855b1735189e5898551161111060058440827b04f43b6862683fb07f401046b18f7a2cca230c46108391abe27584a68d5b13ac99d46878cde23d207ec687002503ee07d80fc8d4f01ac23846a3a3864f3c87540ed8f2603b2350c475157d080e4c78cb70dda34820fec20303fa003a343c0310d0d14ee3b486c10a7512be8e29209096a485a1f8cbb9095e12ec1f844af895e475a010c015004119461948ac108f22f1a313c7990f421e9410a43f18962472a199cc5f188e0e9c61d41db8c4e1942017c1db005e0ccc1f8469f843e3d72348c7970d511246248810b021a3f4a1b5cc1706d6304a262c4c525d9006600c8e668d1b037c06b84c4835706ac33fc14b285519d62f182fd04ed19a63348aaa8cdb2d2c6278369186119a6a818ad68cab2eb455d8477174918de17683aa8c572aac5728ae11a222b4a1c4c389176a2c7c1b88bc08c4f4abc1fa423b848608ea311cad715ca0ddc55542c785764d74163449d893a302230fc26104ae2aa230bc9250e25184e2aa8d248c0313441a645e5a2962adc86245dda2a22adc86540d981b20d322edc7d11f390ace03982b28bb32bb41a445d3a27e2adc860401d81fe00722e7c04f1c99172e34080071e6250aa2e4d3eb043517165a594771699)) (q (ReplayFast.packedGroup 6 0x134400b40b1a8aa1ada024d0890092415c55b80491de1020e2f580b0809342240248fe1216617ac83a82dd1a1a223c443885124aa427c34e810d064615ac1bb80828163110472a4049809242cc0588e4d053a42d47fa81db20e903f615b80108163023c14190b305ca41d482e80fd20c20c0c04f86bd01624b7461186a51fea196c9ef8151067a149c09440fda1660b9482e82bb0d7a03f40c590b50bce1a5c70188fd255a0e5417e90948317123c0a6ceb91c8d03f604f907505ca0a0c35285fb27c218fc2cf84e90c620cb429340b1a0ea41ec1e88c1710d6346c61180e91d3501c6397854d0c9d012e289816901fa172c0a3850500e205a4268942b016e112c28280fd0cc2196c33180b1046e06ac0a3804b0cae02cc26683012562105c0c5833f0a4a4f7c1df814d0afe0abc293418b8cc2196ca1580b10096051c0598001060208dc1a3886b04f2053433f853f06620d6c07840fd8a2614140b484d1285602dc22581ef0cca197428c80b1009608dc0d581470166133418080e9067e0ee43b7876b031605342cb80fd0a4d07be28985050a3205a4268942b0096006411b81ab099a076418081ef011e02420f7d42b016e112c2e88147095a000420a841d25620aec1c285e50d5e11440f7870f0d0a4f3c87640f18cc20e1c2344071883a18dc3088414800308dc0258001003201c40d5816d0a320004a1580b7009608dc03881ab003205b42688343045e03c4000804b046e01c40d5801902da18dc2e585051e7903c603880010032012c11b81ab02da1344a1580b70162051c059834106860c0495882e508960a64282851301d2196c4358527029901c6000942b016e02c40a3804b01660d041a1823701e20904391824703fe134c11785cb10d609e420c80710cfd091e2ba85db045d01c603884f5029a4cec1af422f81d2112a0ffc00106860d040788241045e0a64a158a63089207fa117d2b1084107fe05b822f0602062c3528385048d028e1eb80a307b1062e2978f3081e30004a1580170162012c059823701e2108202ec18b06b9000611b81f903fe012c180815901ae00b400081f902b207fc180823701ae0172122c2450da645e2122c24522d612d48a84245a46a12c48a640bf806e02fa000c001083908de12282370792391a122c7a90d2108fe2fc867318fd057e132852102be06dca2c809b06021a320ddc09b060201740dd419188d60f8c236405580aa43fa087c6bd0c8d03b6076876f0ed61af432e866501aa036c20e810f050a39e4018828f1ce1043e35e841d0afa037422380db01aa199432e890b01da1dbc95c876b074603142c084ad000e0b1c087851b047e06448ae82ed11c908fe08083c9051a091411f82711db61d046a6410f8b66043a076c6bd01da0bbca00808681db160407686bd0bf6283c1768421088e141423042718136001c124828707121ef4a388271196633441b48b8e846f1af411b4311862e343a17fc25104aa2d0a16dc545177d0b5e12b855b0ae50ade04d831b294218d2148c235048606da01ac5f7006a0b5c1484221892612020d7c0470362330a0d5c1af035502ae2f680ab1b51054e04d8153003106ae04d81aa83b70b7c685412986d627ba08bc5f103b502fe34b85e7039216e40ed40a58e620ea43864099813218ca050c7911a250276174801080f313fc282800880c3018458c809b157601e45d78b9d29420bfa03dc6590cbe189a03cc0611632026c9f4406180c21b6418882db175a26a404e807901422ec403d82731d0e34443c88b9f2762045c06d85288143520403dc0610c2501e60308baf0c820b6c5d6808f08ea2e9405f80f9247a51b2030c08f00c205445d8406185b619540038abb0d122eb43208bb30f6609742c6808f01422ea437185a711c6237c4638f4507f601841bb837117462e7c6ba81c1046a2e745d094a50cf211c45d2406182ee01ec3d9825d0b4e238c4638f45124e0adc3718e3d00c202942df8dcd00f217a4a858129120501ee03d837922c9028616d865501421bfc5cf800715760b6c5d68de91a222e62050c67705b6195404783c90fa6004c39482db175a001c55d8221173234445cf929f1cfa028415784690a05088616d8bad0c822ecc3d9825d0b4e237c466807b06f237a48b28b9f04421b2c5788495090a1b12365c64117660b6c5d6825d174e32e462246c5975651b49ba46418d8a3ae432046c5800e516c3094311973a2e6418883130d890bfe18a8ba285b7023c1ef8f490c250896371872f090e51ec46288c7119e23cc1129374817f2eb43658435175619545d787bd08f62aec04d80bf05fe2c641fd8ba904ba4d8447182db118e121c7a28ba712162ec2365cbad069e2aec23d8baf0cab001c32a868127be19de5d180070cee2aea362cbaf000e2aea35bc09b27621ada26fc25d09be068235fc09b0d6f004408c4429807610a235ac5f306de051430946a79fc62d2a0a6c27902991a869428e70826b4b9c9758135036d1a0e73886a7057103fe03180fe8c87311c23a8c508c77313c77f8c7a8c5f09d49d7461f8a12105210ac76f0ed608522ccd3ab18a1104620e84210a46154c20885988c27184c5d145d780660b3a2e2c09b000e17121d2cc8718a90dbe04d80071e5d0c5e18b8b9d074a3052136c4f90695015602a8fee8137026c136811d0e2e03dc07c887f01ee) (q (ReplayFast.packedGroup 6 0x31240b3829704d90be6003830105f22bcc24e852885970b0467e8e68858306147e38630856711dc14d4285830a0a12156cf490a450a167e3837484f705dc7d9405d855a017212fd459076219c20ffc66303fd07f61188d6c80cb0bfc07440638362018c03281fc80bf12b402f8d16803f007c159407f80fe2b4a112c0070602177a104cae515a601fc57041e9809600649ad408981122baa0e9c2e905de019c23e4035806a08920e5c035294906ae01a9428834300d43f54133806a208a07bc03511e102be2c380af1f2902de14482f4815f0c1405b80af077a072c0fb81cf01d102de3e283071ce902be18283bb063502b61b9828501ee42a2042c20b035501fe555825d06e201fc04288e30b4615240568ae7077601842a78adf0e7a1692056c5a30a921b946e6821b0a9a2b6c0308adf03a21782042c6e506e205d43dc881510c2249ca338359059601d414f82ed158901fe56b807f15ce4f44723407f8dca0dc412e8dcd1f4a2b6c030816900fe2b7c2a6890926720e8c471886104a901fe1b88fa500c209743728dcd15b607442b680850a86323c03f848515ba16c499c4085806a1b941b88175078a1ee412e87290e922b541d3857911063b5c4f68cbd06a621f443c881511e2068434785d680ff3e94030856d03a2150c647848515ba1224a3d875918ee232a036cad30dca2aac1b8870304ba023c2ce862b00da2b5c72380850d5201843c787c515ce373456d807f0a92153456f81d10a860e2c20d8c8f2876119416082ed0d5a107203fc37112124ce418583a311c62b54918886103a501b63728aab06e209741e2808f0b3a3ae45738dcd15b602b43c787d315c60e14349806d00fe2b7a056d25f0dd609a457180610d3a156c056408586e2023c56b8fa515ce22b4723403583d202bc1f383ed07de021405b813307d2116c26083e108ba082453181af013611640008445080e0ff41f58dfd251e00d2099c4b508b502de22d808507ce02bc1f685ef03d20fbc05b83fd008604ca05bc08503d20fbc05783ed07ce02dc22c80370bde04ce09983f6816f07a41f7808507ce02bc1f680b708ba1fc4099c88524ce37f422283ea816f07a41f786bd000102161f380af07da17bc0f483ef084e097c22d88bb04f60fa446b88db24ce222c6fe83f71aa21fc41f5803707fa117405b84590506000409980850d75097e1f384bb08b507a605783e707da07a42138755068e116a0f4c1e907fa351c22d41e987ce02bc1f6825f08b607a41f483e1099603142c785910b1a130418e85391a023ea4219425f87ce02bc1f681e907d20f8426585ef0b2611741a183370eae35641f588b5084a097c17e840083d3116c01e83f8815f0f9c057845b0bea0fbc6fa83eb0886109c0f48456863b0fbc1f5845b0bea130418e41e98b1e163423384bb068e223c44587591072236c19b856103d211741a1853707f90d1e2c7858d08ce12ec46c431d8a7a4a646cf43178bea33a495588870b76495a057c3e728aa163c2c68447089210041f5845b084e02bc25d88a324ce236c442855f0fe235443ac845d07fa0d0c19b43118bce03f495141978c1e1652049c1f7039d022604d8301012602240cb43058d7a2c4211bc11315ad06ee11b81ba80b708dc02d4215846e085200ec237003907f611b81fc827b08dc09e415b846e056a02fc23700bd0bfe11b850a85f708dc28a41eb846e07aa015c23700550b9e11b86f6829708dc0a54149846e0522093c237024d0b1611b886c802708dc009400f846e003a161c55b04ae250c94981f281ef12f407b42bf84b622ca15bc06106fa0e92128c2511ec1095696587dc83a70c943ee41ad86ee286a0cbc23704ca0f920c8cc890d921b8465440f58436238c493866f11ce237c2ad858d0f6e0dc443286e502ea143478894a5248e03d426f86050c321cb424b413180620bb207ec131057603f2098c13103223fb41628edc83230b7c76e413185ba3b7208ac2fd0321044634a82c281f3531c314889a81ef12ec02440f5878e1a1a043d30d039d000e19e8003009a03dc08880f901ea090c11e811505da0a7404382830136520412a4115822a04442024115867a0a0c026851f01ee044407c80f5048608d417d856f055e182497c400386860a0c026851f02ba056411a83d7026604c409f823d000e03140b98003022a001c6878061062230e41d281c30ef64f542a486b10c7504568c791990be612d48c04003813608d41eb8283009a147c0ac806105fe08f4098817302ba04fc08880f901c6001c062800303a60dbc2f98197035a1a6c6118c41078e070c08a41ada35206b48c2419782ea05dc15b869b228a065c7fe42b798de4a7c61941d380c2026c0038cd50ba6343c23a8c3f273e194c1bd81d3074a16ac72f429b81a2128c5ba41ef83de2af425741178c5a045a147c85d07ea17ac866428d8d4a2b3212cc62d04b10a161b98541097a488a138c0070d69097e3ab85ef0c5a0afc4829261023e1acc46e42598d36045a12ac421083a171c14d861f082a15f4208422f863a08ba0c1c2e70305091e37c8af4838b1af421040b984b2167412f406b80d602e2077c0ef290501fe3d9807e8103156c3de81c50e5e020434d88208483070c3d883c7038e48b434d8305191108be37a852883ff33743e2877283df09441298255155d076e22486b68357) (ReplayFast.packedGroup 6 0x513c0f783bf067e04fc1d08cfd07263bcc09e814f00c218c44a38334805700ac0ae84cd09a2007402380f5082e02342898465011e05a40ae833f060203ec01781ff029900be1a18301057600bc9ef8cfd077e15941d0402f83b205ac1c286ae8057012c0ae84d101ea4e4c232401d803a346c011c1851c8d007600e8417022a18fc0d8802f010a33f402c8341017a4f8200ec11300ce03041808047036203d40a9829900c608a407880e90a3a346c34c802304f200ac280801c80c7054c07a8299036203040f4806700d2018c2778e09012603d414c811300ce0c041c184e10f8e01920a9c06b0227019c0608047036203d4172860b01e31464017406781ea21ac07882e500cd03c607a82e9060203040d78341082e2bcc67e86c701e103060d886c30226019a042c86b005d01ae17480f480b306c407a82e900d60164a2780c100ce021422640658f2206c403287d68107147404141378a12020a03dc0d7059209940fc81530375019e09b80f51c8e0bbc03a82e900ce1a243d687910f1e1f143e587d102ca027c86889ef14461a2409f827d13fe06a403080df02ce068c2a4943b00f506a60d493fc82cb43444f7826d027e09f40b2816913fe01840d4804303461804661829302d506a63188377106627dc4fd8c390b92315209bc6eb1c8d044e723808f0d5217ec13e865b09d20d040278137000219440478f49022604fc3d689ff13de434403f85c300ea0ffc0d141378226023c2e785fb068209f431e8e470d1213a43318f490d522bcc67e87ad0736000409f89ff13de434410b8439087a06a45738ad5026e2b5a0d4c2bb0b8601d41728dd5035211dc199421780020aec1a0804f05ea01fc2e182e5035211940ac82b6822700042e78341009e0a14723863d011e17ec13e80df09d218c4311852705e6085c17282af0992044c2484285800217ec1a0804f04fa391c32d865109d218c2136c047009e099e17780f484b31e6411fc33f06c100ee3e185b5002500e601d901700724142114c41705d90846124829b08ea0a1a0f1c1e3105908160039481190107d6628800715ad077e63a800715bd05561a48ad2827b39445a6406389a2018a088c6bd260101163b8876d0cba09f433284e50cc60114074933f1c8d01163b6865d0ee209f433284e50b0215ec04d81c5027a148a021d16122e607148a7804322ea1a54022910302224324352821101fa00040cd804100dd011607a81f5008a3fca021c1f51fe6010c07a804585ca0552021c04322e6458410894550d3a0a9c6114043a29e45cc0fa8ff3040a1a24021902d008a08a4864829d05ca0aec8819455054e077a114c28b01ea055615d8154808749448a7804322c245cc8ba8695038a1a945714043838a45cc8b081f51fe6010c8648e7305ca0aec881869d0c0a2b8c56883f30cb60a9c44d902c8087010c145917305560a3a108c1c5205a4584085950922e507d603a842083c71b7c39586c90f5e03dc6f841c9811e3cc41c241919cc22d32090c7c308e5047677d8c24822f059c108410980060472041c0cf010503e604f80f48107020c05fc3df1c8d020e0ed831e80f708fc3068c6480ef2a9c008406fa0d2418c037869d20e101be03b8fd900de41cc07a82bb156e413c17280f920e101de0379073017e41c2037c06f20be020ca2a901080df01bc827807720e6078c7ec8121156d01de037904f0086045a037c06f1fb241c40f1907301f20b9407a406f806e01bc12c907280df020c808810d088e419c246906520e2020c808844920de17ec9ae8447021a01d40268283039201bc17685ff08a601cc7388077267610840c885090a0a12e4571807b0a95020e838808303c607d483940839fb20424170808283eb07d405f8fd883eb192435e86a51c2103e6831869520b2181407c901101fa0fca07cd0590c0a418c34a80fd0622077c47e8303255a03e482f41e3a0c603d415d81e3156e413a0f1c2bb20e217ac17290590c0a41a434e83f30c42404447c844728aa498483388ab20bd03ce15d80f2832341b435e82ef0232013417690710b663f64308807320c602fc839808f088e10bc15c40f58a5a03d40f18689290218d207ac1e30d1218d413381e30a5a026c13983d728b639fc07a8313184a186c1bc8c2713ce30841d183b7075a018460a84eb038611fc2ad81990d3617bc0c8830881eb026c0f18e7f0a5a09cc92f879107ae0e8ca2d8267138e2fcc5f78be317ea09741db83ad00c22f9c07a81c30ae20d5c3988be50482237c11481aa83c703cc296870517e103ce29681f5075a14b407983ab19024b1c1368c33292a0e0c9708c8300c231ec12b87b903c62d32136c52d038207d60fa80610d8614b20fac55d000e07d463d826787be14b20fac0071882070c29686bf018a516c64183a908fd075e003823104ce16647c88d0e826f2b7c2a6830a82430b4c16e904e81e703cc15d8aa70d8103ce15d8aa700224a340798273026e18dc31a4113856e075c3c584c305ee4fba06fc28505821a9406f8e7d253e0abc25b40df9f8e061414286eb0fa206d416082cb0d4a001c4f7862321b60ddc0478c4b03ea0ab40b4812101be13640898e5681bf001c180865b0cc2048431382f901be2e520facfc7030a0a1437587d105820b2c35293e115e62dfc00389ef0c46436c1bb830116aa044c0fa849d05f2)))) (q (q (ReplayFast.packedGroup 6 0x28637f82fa8127076c35c809b0a461974332827d0142024c044840f0986135412380b3813618c2050c1db0d72001c04982450be5024e35e809b0aa5022635e841c810b17448ae405d83ee076c050404b877a006a01dc2330a5500b6282818906c900360068c7b07be01ec6408c5100762d341bb805d005900ee04d8e46805b319c0068c7b007603d41ef8c5100f632040be8b4d06ee02140308947028a320c0378017004209b450680b7005a182436e812f009631ba042c07b1902003463d803b01ea0f7c628837704b605f4057826b19061b440428e69188202ec3988cbd044e1b742a4855116fe31d430381d12876045a042c00d18f60f7c3c793831c8d01ee0068c7b02f600ee0068c7b07be00cc619800d18f60f7c62883690076017628980428077003463d83df18a230cc1b4819300760184633814500de09b4506816d025e010c28e8509128e31bc1018c83009710c42018bca80770c1400680bf18f5003602e800d00c21b0c01d400d801a2b8c611809b169a095c079804b079e08141aa945b0646320c427821b0ab6047c47188df11c22184437881d075a31041c782a903323524181814128de0e42025c05d0077314403d890b190100360068b4d01120172006c05d0096156c2a78c8318ea0214628803b00190216025855b1d72320a025c04b074602146288d1b009602146288c810746285c50983d707b20e0c11887910f1e320c2e48c4110660e74619832510c902161e8800c8097064c08081dd01ea285c509808519020ca447188eb102a22040258c511d72320c2e48c410382024a042c90b00bb319c02e80850e0602cc3e78d1b040a4a345538d9307462b8c1278b4d00c206546378177017a041c0868ff7221102f60a28399033e042c409881d221102ce042848b18a200341e880f518ce0174042817d169a0da461993390dea2dfc47188df11c2231c42588cd103a391c2de8c8301661b3436a80bd18824cdc03080c1065e034c35b40c18dea2dfc1b08243030e034c77640bd98461bd41bf83cb1fd60cb40b78c6f06be0a7c05e80c109ce1e2437480d718ea1d242f18e6905e2018418682230701035e29a8531044609fc18640c1890a121c33a8c74817b1e1439784e718ea121433a40b3810a31440068369186616f46418c6700ba391c99c88e311820f446dd80b30e521cc42428c41098e39a413840b3a672238448e8dbb176e1cc463a8c41065a19d2042cc8100f631440428c8100f631446338b4d04ba02cc571835528b60e8c641821d188a30cc39881c1188102ce6338c8100ba2d3412e85a311c6205407a80b30127024c61940b398ce320402e8b4d04ba168c03d8c51142e284c36181c11d72018462093eb19050216633809b292a4b2457183a30f9209846418c450e62021203dc3cf00f60032049c5b71a2102161d68c408077023c0be873d010a320401d8120810b0f3c03dc37700670dbc723400d80660f3c00680610ab6320c2a78c7500ba319c2a482630f8205f4723836f00f60f4c43e82190d7a320433e86ab092a13dc637407b874636d405d400d80ba319c0be800d1c8d01762ac855701660182019c3cf02fa4ce448480f511c60e8c05d8815006630cc7f5832d18de0174723836f03ae296c09f8345052e084c7c8825f0b3100ce484933911c6010c05d837f10c2231c1d180f304c60f3c0198b4d06de2b8c18a8085190202f463780930a0e319c7588c830e7e01ea05ed43d0b9a04ac07740858746057c2cc873f010900ce99c88e3102a010c43080f5057e00cc03a8c8105da0a7ca41850f18dd02ee1e78d0f188202bc1d38c8280674ce4471892710c220543e081751e22048c688946f093e137c019810d059d02ce0578c82812716741e787d71902024c5a693391212238c1d180af102a21840308a651fd630cc128813f04a9024e28880428113060407a407b80f61dd2042c45f0f8601ee022877680f3106420e800f020618f420e841901ea110c21a86670bf6174403d8471046a090c672846505d21a0c03c8e47013e497c94689350f22148c1b080818276136203dc1030c7a107467280f5012e023433385fb0f421e4c3cd83af03a5019e2fd815a80c717441b685fb0e02056a026ca1d002100e61af833103490066047804d000e031434486a527be33f435487ad0fa21f14a2a80630032051c07080b3039a112401c839f28760adc868806102d6464c032947103bd018e352935d000e0c04579804d0002023c06b85290892111c031868d098a01ec04480ff082e2e5a031c6a90fa24f7c00390d102a227bc67e939d0f8a037c02c806d008612640318065172e39c41144065a1a211dc60c823680c7458c688854d186d016e04f864480b30dbc4ff40398d02089200fc4290071005600a801e8097096c0d6403584ae0202018c551006900be35084fa8057063c2b140238cca085200ecaad05660922007c301008e06c400e833f005600bc361815900b607ec1058201040e00b4011844d0176003c01893e31c8d00c6291929f097e391c1608245144500be0d8801d00560d0c02380f50042005c174802f045e06140cb82b8805f011c0d8802b003a0d0c07a82e9002e00840d78301009600bc3b5876f00620ae42cb852880970d0c02381b101ea0f7c291818d056a1e443cc81d2805f011c0d8802b02da04bc096801d002e) (ReplayFast.packedGroup 6 0x16b400e406385de0a5c176865b0cc2001c180841d0c2201cc26182b9031e0ce44838025804a0cea024c10b0c45008e20c841d0a3a1af40c28077083a1af40c280230c92391c0318d1a8047107400886bd0832061428c807b001a01fc74e828109820124011407f8686346c723401182f210740088185057601ec006807f156e145a03fc179083a00440c2807f05761af420c807b0e06003c04280410116438c30190ec811705e420e801105762adc03d4085a136414c64b908a80ff107435e84190a3a01da03dc185083a1af420c851d000201de047838508e208d49468e4680db2a7421f405588a22adc87690c521c61c3c301404b8c62010a01fc3831c8d00b681582e31fa900a605387e71a09000601491c7002a023c025815100f603d402a803f05ca3ffc000808f00960544723804b01ea015401f82e522962a9c68d802d1555012e01491c7238a005402585fd15c9012e01491c70096005400680f500aa00fc1728fff0003041c18c8001206d012e07a8055007e0b947ff804b2296023c344800727be1aa457980190f8a40dc08381f50c460a941e88639230100b61a1802c807f00fc07a8029238e0bbc35e800f2381019e003800c807f1a148e290df210200fc07a82d523561b6c8e0404b80ce023c0a880070d86012a033c6c30052471c00a8e4680ab03d417686bd221a0154890830301ea00a48e382e90532452c15d8ad100ce003472383df1d721b0c7e086a30cce0184130855b27ce18f405288df236a229c4218afb1281019e04793df15e6054408e93ad0251015607a8029238e0ba404780b127c2062c2cf815100971a144f74001818a452c00680011c8e00b41ef8eb90d862cf47e086a300c2525416183ad182900a632491c50d4a00a2023c00d1f8214cc036847b06322cf46888c12805f003423a864305421712016cfff033a420200dc86327bd004e03f8ae4800b06f400a830100260f5c92f87910f261f3c3e98005067e108407c8011012e006c1b0812d012200b200dc4210026497c3e98eb90ba20f5c00280f9002202341a182b901390016210802f0842004c92f87d30f9e00540de8005015a012a009c7231d7208cc11a826f036610840098047067e006c2e88067011a09a40de82e9057206cc04b801506020d843d0802d012211bc0ae844300aa012a00dc26f036610840098067011a08cc00a83010cc24f7c00d82e91d4e218a023c015008d019e00a83430e46011e43580e880271084009802f800a136a00dc7d30875004e13781b3084208cc75c8015037a1924391808f27be03a4009834b00c60054193838500f2102427c4013801a1924172833d00c614cc7e0835d08f601b2002c0450036001400881fd0522528413781b7012a0b1492f817f0f260212002c00524be08d40094005808a1f4c2e887930f22025c046801b0372110c0178015060200140de8419008e202c19d847908de0f54071823d0486012c2b48583089e0d84093800d079a010c1a8847b0d4d011e20c87d3088600bc00a81bd081200b61c28b5f0a65004e92f8045037a110c017826907b2011c04793df0ba208c404b801b000a106440580130f3213cc2a384d70b11004e1198231002a0c042218449002613f4025841f005a0e5c0614047888600bc00a8045003600140de928708de4e243d08067009616141a5402f8f9e01dc92f808d046a106439292cf0545006e00d8581099e110c224808b03661084046802f0832011c16685d11ac9011e94280a3068639c404e402f808e0054180840b08f208ac1a1809d1ce200bc0e093e0805f08ec11f87910f42497c0398233046a00bca5f408b803616042678163294209bc0ab925f0f221e4c38880858ba2026c18080911015006e00281bd0886011400d809b154e5284025c32716be31a2002c045037a12b404284430d86162400d816129424b24137836d0f1e001409a80f90e75001604d83010a8e001404592d0803706f436185890042005c00d809307b23a1c92f8343009608c411980990a8e1e6c12c93df0ba21e0204cc5670841024e361801b004206f42c4878f012609b45064093800a011c21040858e0a02140de87230ee20e8c2a4864901ea00340dc80151076514c0c886a31f821b4433d40859a3621ac1aa949501d102062888110805b00b4279809880c700347238eb90d860eb41ef86a300c213ac7e080a5278d01562568a0d07e1012e97b84208093485c014c6970019008e8ef9219004643f4014917f24560b7c35e8001209a00f45b4810b03360a3417291168053008c87e804901f2044488b91df2456486402080fd0935008e8bf8a8523bd005635e80b1083a00a435b80dd01b6035402a8015077e02142ec8405030e175200ac023117200a4087800700aa1f5c35b80dd0d7a15f4256809b020200540318405058e0bac49b8dfb009500560038055041a1adc06a80db08921af4011841d0c3a024c3d0836306c200542ec82890101024e35e86b7088e008c20e857d069e4cec042c6bd05da03d202ac6b701da008a025d13f1fde01540f3950080531af4011841d0afa001ca2d808480471af401180070d6e107406a80db088e03d4106836d05de17ec25582ed0496182499d40238d7a199432e802301ea16cc1874023a8b607140ed86b90136148c04980a10ed61dbc047802305ce0a0c014804b01b1)) (q (ReplayFast.packedGroup 6 0x12842068007006e00fc3688450801700bc001802b04ba004400687bd00b6023c07a8f3700ce01840a2855916ae238440e800b00820e8c01a8859002501060088383007900d639e8f3707461dbc3b881f1026206fc02085430c7a052400b400b80b60014008800d005e1ef4001802b04ba019c0308b5711c2247432486670b8200dc31e83c1003a002c00985e31be609dc1d184a703da143c00f400b80b60014008800d005e1ef45ab88df119a000c01581451b1200d400583a30a1e0122033c0110c9202bc33380371a56004c03883a325c200f2001c05b0022003407a80050c921484288809f1e6e019c00f802f00161edc37180690cce00dc36880031a561a7c00940038c92018400182d707465252034c3db0005019e008803d0022003418c8649292a4b243e486c300cb0eb4275405b8022016a002c011000a00f2031d1e70982422a02fd1110982416a010c3c701ce04ca001c003004101760018208808f000c023405b80060a0202cc00300f1015e0018fc080a7000c299405180060552027c003017101360018de08097000c1934049800603a2022c0030d45001e00380fa8087000c3344041800e08e201fc003070900f60018e468077000c4b240398006258201bc00315cd00be0018ae08057000c555401f80062b9200ec00315a9005e00384c2802b000c568401380062b7a005c00315b9001e180800381ea000c0098f0a80070c140058015002e0d5401c802b0006026c00384a5011e084435b834f088a1dea00bc01700160d5405980388017002c00a827d01ea268c07a86bd0c3a3a9c01f8626802f1c0c00e800b002a114c07a82bb0006007c9198003020208842b5400b801600e407a86bd0232005c37a8b7f01b600ba00bc3550056005a017c0d50655002e1aa80390056002a00ec355007200ac15b8089003a002c2d4887a803b0d5415b8039013600bc01b801d0f420d3c318832d05fa0e6a01bc35501360d9c015813906f60ddc0038463056e243c3cd8749069e0b6c211936111be23342aa402f816a0d5415b8699069e1af417e82b080571af408c86bd0056107421080730c5e00ba015c6bd083a4d4c01581c50a1209d435e929d0b8e18bc30a841480571af4177802a805f4cec207861e805701ac13a91310c1e1af433e81eb03aa09d435e81190e2e052c06d83ae8043004472340178006026c003802f0369002e001809b000e003400585c50cda0da43214013802a00e400980030d7a001c1a1800d1d3e27e40ce836e8027005435e827302121ada005cc3108ea30b2001c03b002a000408080f5057600ac01b858b1caa24bc005888f100e000c0ee80dd0192004a001c017002a019c01c802b0006067474e834306aa1af41a081190cfa069c0b982b6802f00e400180670056067400b801506863a7200bc0150072000c07a82bb0056067404d80af27aa516c487800100ce1af40808e9d009e00f402e877b1d9e162c6ee85490042005c5068e55084202dc028805300ae092408d80d0807f10dc255403d80ba073a001c6bd01ea0dbc08c801506aa10ac00182ee80771af4133403980ce005476f402d8c96078a015c6bd00ce00544fc40258036003200fd143003e4364168801f21b22adc8c1401fa32a009400f91a7002200ac8198e470d864b1c0e48482805700ac8c591952306007c8d38011004a031401e810b0152113406580450ffe123c9309267223e360c429845308aa0c0c8c4910b267604dc1c2402b803e469c2fd80250c7a004401f8666803f192400d801e804b0054003801f834e003200ec3a3056e0d9c419934c8027004c00dc0110d49004e009801b0232138c29940138036046407a801300b606140c8401b8036105c820401b81ea027c009802309c62d3a007c015001d004e2719043206e41140099041032640ac00d901b022240840f281e11202408c44687f10682405200dd03705b2325c20b903a8027004c81b8fd520361894815401383263f54815819d202a3f54822902b0026013c08c801b095a08b4506834325c2037c723401ba08640dc01b8316803319ac6544013805a410a008c011002639cc1264013802631c404f84050cb619840c1401380360044579866100c6105c3bc80390036004400c8661000e01d420b800f0ef2061438282bb000e1a2406786eb00b243444f786310f5a004c03782bd0082007408591592202344471e8576803b40bc216902880370044579865b0cc2001c2108723000a027c0258779009a00ac1af823304860d04198805f0b0a288a008c0f50cb61984003830100220ba430886db000a1c8c1778069012e027c579808f008618c4294818f0049004633180070d12107420c80f5001e0aec04f80970076006c2218447003e1a2415d803b15e6001c1808011011e033c9ef804900de037c318801d19ca14a2024c00700ee012455b90e5203203340324049a06a01248a44077800e1a2403b8ab7015640e4024915280ef001c3448065085a430c024901680cb4334024901e8077000455b90e321da01f4829401b972e107420c80f505d2027c0468007001e33f4579865b0cc619843248185019e006c05c803b09da14ec11b8077220e01941a684b307461b4410787851979019615d8663000e160c2ee806509e101de11b853b00c23e94868403b800e037c00e401b8fa6497c01d801a803b) (q (ReplayFast.packedGroup 5 0x12a40e385ef004a001c017801b0e62156c0e1802b0f7a086c20984a911be2384437881d071a0e3c1548381014e050c2cd400780020c64012400581ce03ac0654001800a006400083ad258d00160098c1700020eb40098c171a36003c610400180022cf45538001167a001400693db184100161ed8b3c800300146138001002e3082000c0210b3a00046138005800a001c6108269251a002a003c061182a00140128c210752279c4f1800700290016012871b184a4adc69c8c1b183a001414a8c1e8027004c0124021801e00660128c1700270c8400a400f9d720036613800b802a0024361800b001209843a6859d01ea000c0068025167a003c4f3801306ae070446f88e1182a13ac40e891d0031006e130825d0055001636880048033156c326801900da006c161400783861ec423d855b000e05041da401b8dc21b7c6544007a582238440e8261000e050c154401990de1ef40f987311a9230040e583a919120f7496c86b30031005e9c780088027009400a847b184100461ef8008801f006c023400d8036014a005c01b0dad00060008722800b1ebc371827b000a087c7ae88c30d16185a003c55b2582238448e881d11be21bc475847b0f660f0c6008d49038607cc3988c89018e1d8435981710042068407280288003002c00d8007077a01841d983b90a42146400083a30b7a021c2a485f3001a013c00785a10f7a2384475881d110200441e9805106d200ca008cb4318720514996400f989e2d2c3368df6801714842878519030a012c3e18001000e0ee40c285af001a0ef403083b3074616f40438549004e1efc005847b169619b43f1400b8002010c76f4007894a020c00040058f5e00c2001c0f524da00241ef80f52942003402b83db008a4b243d694950016027c00780610006086c2ad88e1103a1d141a180051b1e07cc0b78006801f1b0c004400b84de002600d803c800f070c1e1855b048248b40828014800b4fb400e400384ae094c01740018006004401e86c300c20044006800101ea0604002864900ae011402381c70382007418c84ea800b242c000c0010007004475c803c8003004400680070632000c3248001000a01241d18057183e309c1308070800b004400683190c9200f402b8c1f184e346c13083a300e1000600880f5000200141768405024a00f2002c0110ba20db407a80011e6e005c695800d000e0c64001804900221924032803c8003004400680070632000c02d80f50576001420b800f0046148c26e8059007e00040318fbf00be02047318054800f000c02d80f50576023c00280110016105c04b80230a46007c02e8e7d056a1bfc0048081007a) (ReplayFast.packedGroup 2 0x440018009004a001c005805d000219bc1e3802b005e007c00d87bd007200ec3618eb90382018401b801d009a0d5c2ad87310386071c0cc88df11c203dc209864d103a1b743708707055206ac01681430ffe0012005c0091a360e8c6c980610f9e1c0c003802f254e3ae400e80370e62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34117 : (runProg 6 (evenMask 217) (s34117,get4 s34117 0) p34117).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h44 h86 h87 h88 h90 h92 h98 h100 h102 h104 h116 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34117 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,(R Z6842 u98 98),(R u1 Z3 1)⟩,⟨Z709,(R (R Z4284 u22 22) u86 86),(R (R Z7811 u44 44) u122 122),Z709⟩,⟨(R Z1786 u36 36),Z5266,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2595 49),Z6170,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R Z165 u36 36),Z3619,(R (R Z7130 u98 98) u104 104),(R Z165 u36 36)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4672,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5415 u22 22) u86 86),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2840 127),(R Z6310 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z353,Z3799,(R (R Z7336 u92 92) u104 104),Z353⟩,⟨(R Z1075 u87 87),Z4886,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2241,Z5838,Z2241,Z2241⟩,⟨Z3068,(R Z6530 u122 122),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4057 u22 22) u86 86),(R (R Z7690 u98 98) u104 104),(R u79 Z543 79)⟩,⟨Z1452,Z5040,Z1452,Z1452⟩,⟨(R u102 Z2391 102),Z6032,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3233 63),(R (R Z6651 u104 104) u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3458,(R Z6925 u104 104),(R u65 Z25 65)⟩,⟨(R u15 Z731 15),(R (R Z4308 u22 22) u86 86),(R (R Z7843 u44 44) u116 116),(R u15 Z731 15)⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116),(R (R (R Z5323 u22 22) u86 86) u87 87),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116)⟩,⟨(R Z2670 u36 36),Z6203,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z188,Z3665,(R Z7158 u44 44),Z188⟩,⟨Z922,Z4721,Z922,Z922⟩,⟨Z2122,Z5601,Z2122,Z2122⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6404 u92 92),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z406,Z3849,(R (R Z7446 u98 98) u104 104),Z406⟩,⟨(R u24 Z1202 24),Z4913,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u100 Z2288 100),Z5860,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R (R Z3120 u92 92) u122 122),(R Z6556 u98 98),(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩,⟨⟨(R Z588 u44 44),Z4112,(R (R Z7726 u44 44) u122 122),(R Z588 u44 44)⟩,⟨Z1499,(R (R Z5076 u22 22) u86 86),Z1499,Z1499⟩,⟨(R Z2476 u44 44),Z6071,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3257 127),(R Z6672 u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3517,(R (R Z7017 u44 44) u104 104),(R u1 Z44 1)⟩,⟨(R u79 Z750 79),Z4444,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1923,(R (R Z5360 u22 22) u86 86),Z1923,Z1923⟩,⟨(R u113 Z2738 113),(R Z6224 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3710,(R Z7227 u92 92),(R u65 Z239 65)⟩,⟨Z973,Z4764,Z973,Z973⟩,⟨Z2156,Z5698,Z2156,Z2156⟩,⟨(R u113 Z2955 113),(R (R Z6456 u92 92) u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z460,Z3881,(R (R Z7638 u44 44) u92 92),Z460⟩,⟨(R u90 Z1322 90),(R (R Z4940 u22 22) u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2343,Z5960,Z2343,Z2343⟩,⟨(R u127 Z3162 127),(R Z6584 u44 44),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4188,(R (R (R Z7749 u44 44) u98 98) u104 104),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5146,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2520 49),Z6102,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3274 63),(R Z6700 u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z113,Z3575,(R Z7081 u122 122),Z113⟩,⟨(R u15 Z767 15),Z4540,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1993,(R (R Z5397 u22 22) u86 86),Z1993,Z1993⟩,⟨(R u102 Z2791 102),Z6260,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R Z294 u86 86),Z3759,(R (R Z7254 u98 98) u116 116),(R Z294 u86 86)⟩,⟨(R u24 Z989 24),(R (R Z4795 u22 22) u86 86),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2204,Z5818,Z2204,Z2204⟩,⟨(R u63 Z3023 63),(R Z6486 u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z3985 u22 22) u86 86),(R (R (R Z7668 u44 44) u92 92) u104 104),(R u90 Z499 90)⟩,⟨(R Z1390 u92 92),Z4989,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2370 u38 38),(R Z6003 u104 104),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3200,(R Z6620 u116 116),Z3200,Z3200⟩⟩,⟨⟨Z678,Z4252,Z7770,Z678⟩,⟨Z1659,Z5192,Z1659,Z1659⟩,⟨(R u113 Z2538 113),Z6140,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3322,(R Z6747 u122 122),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3412,(R Z6867 u104 104),(R u1 Z7 1)⟩,⟨Z715,(R (R Z4296 u22 22) u86 86),(R (R Z7820 u104 104) u116 116),Z715⟩,⟨(R u100 Z1796 100),Z5296,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2632 113),Z6182,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z175,Z3635,(R (R Z7136 u98 98) u122 122),Z175⟩,⟨(R u113 (R u65 Z857 65) 113),Z4684,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2095,(R Z5441 u87 87),Z2095,Z2095⟩,⟨Z2859,Z6320,Z2859,Z2859⟩⟩,⟨⟨Z366,Z3813,(R (R Z7342 u92 92) u122 122),Z366⟩,⟨Z1145,Z4894,Z1145,Z1145⟩,⟨(R u100 Z2273 100),Z5844,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3080,(R Z6536 u98 98),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z551 79),(R Z4064 u87 87),(R Z7702 u116 116),(R u79 Z551 79)⟩,⟨Z1464,Z5046,Z1464,Z1464⟩,⟨Z2397,Z6038,Z2397,Z2397⟩,⟨(R u63 Z3241 63),(R Z6656 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3464,(R Z6973 u92 92),(R u65 Z31 65)⟩,⟨(R u15 Z735 15),(R Z4324 u87 87),(R (R Z7848 u44 44) u122 122),(R u15 Z735 15)⟩,⟨Z1887,(R (R Z5340 u22 22) u86 86),Z1887,Z1887⟩,⟨Z2700,(R Z6208 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z201 1),Z3684,(R Z7163 u44 44),(R u1 Z201 1)⟩,⟨Z940,Z4733,Z940,Z940⟩,⟨Z2134,Z5606,Z2134,Z2134⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6423 u104 104),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3861,(R (R Z7482 u44 44) u122 122),(R u1 Z415 1)⟩,⟨(R Z1259 u26 26),Z4917,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2302,Z5868,Z2302,Z2302⟩,⟨Z3124,(R Z6562 u98 98),Z3124,Z3124⟩⟩,⟨⟨Z593,(R (R Z4126 u22 22) u86 86),(R Z7732 u122 122),Z593⟩,⟨Z1510,(R (R Z5082 u22 22) u86 86),Z1510,Z1510⟩,⟨Z2493,Z6080,Z2493,Z2493⟩,⟨(R u127 Z3261 127),(R (R Z6678 u44 44) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3525,(R (R Z7028 u44 44) u116 116),(R u65 Z64 65)⟩,⟨(R u79 Z754 79),Z4460,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1970 102),(R (R Z5366 u22 22) u86 86),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2753,(R Z6231 u122 122),Z2753,Z2753⟩⟩,⟨⟨(R Z269 u38 38),Z3722,(R (R Z7233 u44 44) u92 92),(R Z269 u38 38)⟩,⟨(R u24 Z977 24),Z4776,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z2162 u44 44),Z5728,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2966,(R (R Z6468 u92 92) u104 104),Z2966,Z2966⟩⟩,⟨⟨Z481,Z3885,(R (R Z7643 u92 92) u98 98),Z481⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R Z4946 u22 22) u86 86),(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R (R u90 Z1337 90) u92 92) u122 122)⟩,⟨Z2348,Z5968,Z2348,Z2348⟩,⟨(R u127 Z3166 127),(R Z6592 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4192 u22 22) u86 86),(R (R (R Z7753 u98 98) u104 104) u122 122),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5169,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2526 113),Z6110,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3294 127),(R (R Z6707 u116 116) u122 122),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3582,(R (R Z7111 u92 92) u104 104),(R u65 Z118 65)⟩,⟨(R u79 Z787 79),Z4628,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2015,(R (R Z5401 u22 22) u86 86),Z2015,Z2015⟩,⟨Z2806,(R Z6276 u44 44),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z309 15),Z3763,(R (R Z7273 u44 44) u104 104),(R u15 Z309 15)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),(R Z4809 u87 87),(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨(R Z2214 u44 44),Z5823,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3035 63),(R (R Z6492 u92 92) u122 122),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u90 Z504 90),(R Z3992 u87 87),(R (R Z7673 u44 44) u92 92),(R u90 Z504 90)⟩,⟨Z1400,Z5009,Z1400,Z1400⟩,⟨(R u102 Z2379 102),(R Z6011 u44 44),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3211,(R Z6627 u122 122),Z3211,Z3211⟩⟩,⟨⟨Z689,(R (R (R Z4256 u22 22) u86 86) u87 87),(R Z7782 u44 44),Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5197 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2543 49),Z6148,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,(R Z6763 u122 122),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3432,(R Z6889 u92 92),(R u1 Z12 1)⟩,⟨Z719,(R (R Z4300 u22 22) u86 86),(R (R Z7825 u44 44) u104 104),Z719⟩,⟨(R u100 Z1800 100),Z5312,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2636 113),Z6190,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3642,Z7146,(R u100 Z180 100)⟩,⟨(R Z887 u22 22),Z4700,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2108,(R Z5495 u87 87),Z2108,Z2108⟩,⟨(R u24 Z2866 24),(R Z6332 u44 44),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z380,Z3823,(R (R Z7382 u104 104) u122 122),Z380⟩,⟨(R u24 Z1188 24),Z4899,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u100 Z2277 100),Z5849,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3089,(R (R Z6542 u98 98) u104 104),Z3089,Z3089⟩⟩,⟨⟨Z562,Z4092,(R (R Z7713 u44 44) u104 104),Z562⟩,⟨Z1478,Z5050,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6056 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6662 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R Z6985 u104 104),(R u1 Z36 1)⟩,⟨(R u79 Z742 79),(R Z4348 u87 87),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1896 u38 38),(R (R Z5348 u22 22) u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2713 49),(R Z6213 u44 44),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3691,(R Z7170 u116 116),(R u65 Z221 65)⟩,⟨(R Z964 u87 87),Z4744,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z2142,Z5643,Z2142,Z2142⟩,⟨(R u49 Z2920 49),(R Z6440 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3868,(R Z7576 u92 92),(R u65 Z440 65)⟩,⟨(R u90 Z1265 90),(R (R Z4921 u22 22) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2316,Z5886,Z2316,Z2316⟩,⟨(R u63 Z3128 63),(R (R Z6567 u98 98) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z606,Z4144,(R Z7737 u98 98),Z606⟩,⟨(R u90 Z1532 90),(R (R Z5086 u22 22) u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2504 u104 104),Z6088,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3266 63),(R Z6684 u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z88,Z3551,(R Z7043 u98 98),Z88⟩,⟨(R u15 Z759 15),Z4488,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R Z5370 u22 22) u86 86),(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6242,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3737,(R (R Z7237 u92 92) u122 122),(R (R Z273 u22 22) u38 38)⟩,⟨(R u24 Z981 24),(R (R (R Z4784 u22 22) u86 86) u87 87),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2175,Z5745,Z2175,Z2175⟩,⟨Z2977,(R (R Z6474 u44 44) u92 92),Z2977,Z2977⟩⟩,⟨⟨(R Z485 u26 26),(R Z3914 u87 87),(R (R Z7648 u92 92) u98 98),(R Z485 u26 26)⟩,⟨Z1343,(R (R Z4951 u22 22) u86 86),Z1343,Z1343⟩,⟨Z2354,Z5986,Z2354,Z2354⟩,⟨Z3185,(R Z6600 u122 122),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z648 79),Z4208,(R (R Z7758 u98 98) u122 122),(R u79 Z648 79)⟩,⟨(R u24 Z1617 24),Z5177,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2530 113),(R Z6124 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3298 127),(R Z6719 u92 92),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3591,(R (R Z7115 u92 92) u116 116),(R u65 Z129 65)⟩,⟨(R u79 Z791 79),Z4640,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2028 u104 104),(R (R Z5407 u22 22) u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2820 63),Z6286,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3769,(R (R Z7277 u104 104) u122 122),(R u15 Z318 15)⟩,⟨Z1023,Z4857,Z1023,Z1023⟩,⟨Z2224,Z5827,Z2224,Z2224⟩,⟨(R u127 Z3049 127),(R Z6508 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4024,(R (R Z7678 u44 44) u92 92),(R u15 Z513 15)⟩,⟨Z1404,Z5031,Z1404,Z1404⟩,⟨(R u102 Z2383 102),(R Z6018 u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3223,(R (R Z6635 u44 44) u104 104),Z3223,Z3223⟩⟩,⟨⟨Z694,(R (R Z4264 u22 22) u86 86),(R Z7793 u122 122),Z694⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5205 u22 22) u86 86),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2547 49),Z6156,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3341,(R (R Z6822 u92 92) u104 104),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3439,Z6908,(R u65 Z21 65)⟩,⟨Z723,(R (R Z4304 u22 22) u86 86),(R (R Z7832 u104 104) u122 122),Z723⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116),(R (R (R Z5319 u22 22) u86 86) u87 87),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116)⟩,⟨Z2658,Z6198,Z2658,Z2658⟩⟩,⟨⟨Z184,Z3649,(R (R Z7153 u44 44) u104 104),Z184⟩,⟨(R u90 Z905 90),Z4714,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2113,Z5587,Z2113,Z2113⟩,⟨(R u24 Z2874 24),Z6342,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3843,(R (R Z7429 u44 44) u92 92),(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1192 24),(R (R Z4905 u22 22) u86 86),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u100 Z2282 100),Z5856,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R Z3096 u44 44),(R Z6548 u98 98),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z576,Z4102,(R (R Z7717 u104 104) u122 122),Z576⟩,⟨Z1494,(R (R Z5057 u22 22) u86 86),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6063 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),Z6668,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,(R (R Z6998 u98 98) u116 116),(R u1 Z40 1)⟩,⟨(R u79 Z746 79),(R Z4368 u87 87),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1901 102),(R (R Z5352 u22 22) u86 86),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2727 113),Z6219,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3699,(R Z7183 u44 44),(R u65 Z232 65)⟩,⟨(R Z969 u87 87),Z4750,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2146,Z5651,Z2146,Z2146⟩,⟨(R u49 Z2930 49),(R Z6450 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3876,(R (R Z7626 u44 44) u122 122),(R u65 Z450 65)⟩,⟨Z1277,Z4933,Z1277,Z1277⟩,⟨Z2326,(R Z5942 u116 116),Z2326,Z2326⟩,⟨(R u127 Z3151 127),(R Z6576 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z615 u92 92),Z4172,(R (R Z7743 u44 44) u98 98),(R Z615 u92 92)⟩,⟨(R u90 Z1539 90),Z5125,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2514 49),Z6095,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3270 63),(R Z6692 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3559,(R Z7056 u92 92),(R u1 Z100 1)⟩,⟨(R u15 Z763 15),Z4504,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1983,(R (R Z5393 u22 22) u86 86),Z1983,Z1983⟩,⟨Z2781,Z6250,Z2781,Z2781⟩⟩,⟨⟨Z284,Z3745,(R Z7245 u116 116),Z284⟩,⟨Z985,(R (R Z4791 u22 22) u86 86),Z985,Z985⟩,⟨(R (R Z2187 u98 98) u122 122),Z5749,(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨(R Z2989 u26 26),(R (R Z6481 u92 92) u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u90 Z491 90),Z3958,(R (R Z7653 u92 92) u104 104),(R u90 Z491 90)⟩,⟨Z1366,Z4983,Z1366,Z1366⟩,⟨Z2361,Z5994,Z2361,Z2361⟩,⟨Z3196,(R Z6611 u44 44),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z659 79),Z4232,(R (R Z7765 u98 98) u122 122),(R u79 Z659 79)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5186,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2534 113),(R Z6132 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,(R Z6736 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z152,Z3614,Z7126,Z152⟩,⟨Z810,Z4658,Z810,Z810⟩,⟨Z2040,(R (R Z5411 u22 22) u86 86),Z2040,Z2040⟩,⟨(R u63 Z2826 63),(R Z6302 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3793,(R (R Z7286 u44 44) u122 122),(R u79 Z335 79)⟩,⟨(R (R Z1070 u86 86) u87 87),Z4882,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2236,Z5833,Z2236,Z2236⟩,⟨(R u127 Z3057 127),(R Z6522 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4040,(R (R Z7684 u92 92) u122 122),(R u15 Z525 15)⟩,⟨Z1414,Z5036,Z1414,Z1414⟩,⟨Z2387,(R Z6027 u122 122),Z2387,Z2387⟩,⟨Z3227,(R (R Z6643 u104 104) u116 116),Z3227,Z3227⟩⟩,⟨⟨Z702,(R (R Z4270 u22 22) u86 86),(R Z7803 u44 44),Z702⟩,⟨(R Z1737 u38 38),Z5245,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2551 49),Z6163,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3355,(R Z6832 u104 104),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,(R (R Z6847 u98 98) u122 122),(R u1 Z4 1)⟩,⟨Z710,(R (R Z4286 u22 22) u86 86),(R Z7814 u122 122),Z710⟩,⟨(R Z1787 u36 36),Z5288,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2597 49),Z6172,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z167 u36 36),Z3620,(R Z7131 u98 98),(R Z167 u36 36)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4676,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2055 u36 36),(R (R Z5416 u22 22) u86 86),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z2846 127),(R Z6311 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z354,Z3800,(R (R Z7338 u44 44) u92 92),Z354⟩,⟨(R u24 Z1130 24),Z4888,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2269,Z5839,Z2269,Z2269⟩,⟨Z3071,(R Z6532 u122 122),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4058 u22 22) u86 86),(R (R Z7694 u98 98) u116 116),(R u79 Z544 79)⟩,⟨Z1454,Z5042,Z1454,Z1454⟩,⟨(R u102 Z2392 102),Z6034,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3235 63),(R (R Z6652 u104 104) u122 122),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3460,(R Z6964 u104 104),(R u65 Z27 65)⟩,⟨(R u15 Z732 15),(R (R Z4310 u22 22) u86 86),(R (R Z7845 u44 44) u122 122),(R u15 Z732 15)⟩,⟨Z1871,(R (R (R Z5324 u22 22) u86 86) u87 87),Z1871,Z1871⟩,⟨(R Z2671 u36 36),Z6204,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z194,Z3666,Z7159,Z194⟩,⟨Z935,Z4724,Z935,Z935⟩,⟨Z2130,Z5603,Z2130,Z2130⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6410 u98 98),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u1 Z408 1),Z3854,(R (R Z7469 u44 44) u104 104),(R u1 Z408 1)⟩,⟨(R u24 (R Z1208 u22 22) 24),Z4914,(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2291,Z5863,Z2291,Z2291⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R Z6558 u98 98) u116 116),(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R Z589 u44 44),Z4116,Z7728,(R Z589 u44 44)⟩,⟨Z1500,(R (R Z5077 u22 22) u86 86),Z1500,Z1500⟩,⟨(R Z2477 u44 44),(R Z6075 u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3258 127),(R Z6675 u44 44),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3519,(R (R Z7019 u104 104) u116 116),(R u1 Z45 1)⟩,⟨(R u79 Z751 79),Z4448,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1958 102),(R (R Z5361 u22 22) u86 86),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2739 113),Z6226,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z244,Z3716,(R (R Z7228 u92 92) u98 98),Z244⟩,⟨Z974,Z4765,Z974,Z974⟩,⟨(R Z2157 u44 44),Z5704,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2956 113),(R Z6460 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z470,Z3882,(R (R Z7640 u92 92) u116 116),Z470⟩,⟨(R u90 Z1331 90),(R (R Z4941 u22 22) u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2344,Z5962,Z2344,Z2344⟩,⟨(R u127 Z3163 127),Z6587,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4189 u22 22) u86 86),(R (R Z7750 u98 98) u104 104),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5147,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2521 49),Z6104,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3291 127),(R Z6703 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3578,(R (R Z7108 u92 92) u98 98),(R u65 Z115 65)⟩,⟨(R u15 Z768 15),Z4544,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1996,(R (R Z5398 u22 22) u86 86),Z1996,Z1996⟩,⟨(R u102 Z2793 102),Z6264,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z300,Z3760,(R Z7258 u104 104),Z300⟩,⟨Z990,(R (R Z4796 u22 22) u86 86),Z990,Z990⟩,⟨(R Z2210 u44 44),Z5819,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3024 63),(R Z6487 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z500,(R (R Z3986 u22 22) u86 86),(R (R Z7669 u92 92) u104 104),Z500⟩,⟨(R Z1392 u92 92),Z5004,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2375,(R Z6004 u104 104),Z2375,Z2375⟩,⟨Z3201,Z6623,Z3201,Z3201⟩⟩,⟨⟨Z683,(R (R (R Z4253 u22 22) u86 86) u87 87),(R Z7775 u122 122),Z683⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5193 u22 22) u86 86) u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2540 113),(R Z6143 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3323,Z6748,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3417,(R Z6873 u122 122),(R u1 Z8 1)⟩,⟨Z716,(R (R Z4297 u22 22) u86 86),(R (R Z7822 u104 104) u122 122),Z716⟩,⟨(R u100 Z1797 100),Z5307,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2633 113),Z6184,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3637,(R Z7138 u104 104),(R u100 Z176 100)⟩,⟨Z864,Z4688,Z864,Z864⟩,⟨Z2096,(R Z5457 u87 87),Z2096,Z2096⟩,⟨Z2860,(R Z6323 u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u24 Z369 24),Z3816,(R Z7350 u116 116),(R u24 Z369 24)⟩,⟨Z1148,Z4895,Z1148,Z1148⟩,⟨Z2274,Z5845,Z2274,Z2274⟩,⟨Z3082,(R Z6538 u98 98),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z555 79),Z4072,(R Z7709 u116 116),(R u79 Z555 79)⟩,⟨Z1465,Z5047,Z1465,Z1465⟩,⟨Z2401,Z6040,Z2401,Z2401⟩,⟨(R u63 Z3242 63),Z6658,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,(R (R Z6975 u92 92) u104 104),(R u65 Z32 65)⟩,⟨(R u15 Z737 15),(R Z4328 u87 87),(R (R Z7852 u116 116) u122 122),(R u15 Z737 15)⟩,⟨(R Z1892 u38 38),(R (R Z5341 u22 22) u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2706 49),Z6210,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3686,(R (R Z7164 u44 44) u116 116),(R u1 Z206 1)⟩,⟨Z941,(R (R Z4735 u22 22) u86 86),Z941,Z941⟩,⟨Z2135,Z5630,Z2135,Z2135⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6424 u104 104),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z426 1),Z3863,(R Z7485 u122 122),(R u1 Z426 1)⟩,⟨(R Z1260 u26 26),Z4918,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2305,Z5869,Z2305,Z2305⟩,⟨(R u63 Z3125 63),(R Z6563 u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z595,(R (R Z4128 u22 22) u86 86),(R (R Z7734 u98 98) u104 104),Z595⟩,⟨Z1516,(R (R Z5083 u22 22) u86 86),Z1516,Z1516⟩,⟨(R Z2501 u104 104),(R Z6083 u44 44),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3263 127),(R (R Z6679 u44 44) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,(R (R Z7030 u44 44) u122 122),(R u65 Z66 65)⟩,⟨(R u79 Z755 79),Z4464,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R Z5367 u22 22) u86 86),(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨Z2755,(R Z6232 u122 122),Z2755,Z2755⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3724,(R Z7234 u92 92),(R (R Z270 u22 22) u38 38)⟩,⟨Z978,Z4780,Z978,Z978⟩,⟨Z2163,Z5730,Z2163,Z2163⟩,⟨Z2968,(R Z6470 u92 92),Z2968,Z2968⟩⟩,⟨⟨(R Z482 u26 26),Z3886,(R (R (R Z7645 u92 92) u98 98) u104 104),(R Z482 u26 26)⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R Z4948 u22 22) u86 86),(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨Z2349,Z5980,Z2349,Z2349⟩,⟨Z3175,Z6595,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z645 79),(R Z4194 u87 87),(R (R Z7754 u44 44) u98 98),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5172,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),Z6112,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),(R (R Z6708 u116 116) u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3585,(R Z7112 u92 92),(R u65 Z126 65)⟩,⟨(R u79 Z788 79),Z4632,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2024 u104 104),(R (R Z5402 u22 22) u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2811 63),Z6280,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3764,(R Z7274 u104 104),(R u15 Z314 15)⟩,⟨(R (R Z1020 u92 92) u116 116),Z4827,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2217,Z5824,Z2217,Z2217⟩,⟨(R u63 Z3036 63),(R Z6494 u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u90 Z505 90),Z4000,(R Z7674 u92 92),(R u90 Z505 90)⟩,⟨Z1401,Z5010,Z1401,Z1401⟩,⟨Z2380,(R Z6012 u44 44),Z2380,Z2380⟩,⟨Z3212,(R Z6628 u122 122),Z3212,Z3212⟩⟩,⟨⟨Z691,(R (R Z4261 u22 22) u86 86),Z7783,Z691⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5200 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2544 49),(R Z6151 u44 44),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,(R Z6767 u92 92),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3433,(R Z6891 u98 98),(R u1 Z18 1)⟩,⟨Z720,(R (R Z4301 u22 22) u86 86),(R (R (R Z7826 u44 44) u104 104) u122 122),Z720⟩,⟨Z1808,(R (R (R Z5314 u22 22) u86 86) u87 87),Z1808,Z1808⟩,⟨(R Z2645 u116 116),(R Z6194 u98 98),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z181,Z3644,(R Z7147 u44 44),Z181⟩,⟨(R Z888 u26 26),Z4704,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2109,(R Z5499 u87 87),Z2109,Z2109⟩,⟨(R u24 Z2869 24),Z6336,(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨Z390,Z3829,(R (R Z7389 u44 44) u116 116),Z390⟩,⟨(R u24 Z1189 24),Z4900,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u100 Z2279 100),Z5853,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R Z3092 u44 44),(R (R Z6543 u98 98) u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z565,Z4096,(R Z7714 u104 104),Z565⟩,⟨Z1480,Z5052,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6058,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),(R Z6663 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,(R Z6989 u116 116),(R u1 Z37 1)⟩,⟨(R u79 Z743 79),(R Z4352 u87 87),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1897,(R (R Z5349 u22 22) u86 86),Z1897,Z1897⟩,⟨(R u49 Z2717 49),(R Z6215 u44 44),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3692,(R (R Z7171 u116 116) u122 122),(R u65 Z225 65)⟩,⟨(R Z965 u87 87),Z4746,(R Z965 u87 87),(R Z965 u87 87)⟩,⟨Z2143,Z5645,Z2143,Z2143⟩,⟨(R u49 Z2921 49),Z6444,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3873,(R Z7612 u104 104),(R u65 Z441 65)⟩,⟨(R u90 Z1267 90),Z4924,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2317,Z5890,Z2317,Z2317⟩,⟨(R u63 Z3136 63),(R (R Z6568 u98 98) u122 122),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z612 u92 92),Z4160,(R (R Z7740 u98 98) u122 122),(R Z612 u92 92)⟩,⟨(R u90 Z1533 90),(R (R Z5087 u22 22) u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2505 u104 104),(R Z6091 u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3267 63),(R (R Z6686 u44 44) u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3553,(R Z7046 u104 104),(R u1 Z89 1)⟩,⟨(R u15 Z760 15),Z4492,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1977,(R (R Z5371 u22 22) u86 86),Z1977,Z1977⟩,⟨(R (R Z2777 u22 22) u38 38),Z6244,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z275,Z3739,Z7239,Z275⟩,⟨(R u24 Z982 24),(R (R Z4786 u22 22) u86 86),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R (R Z2183 u98 98) u122 122),Z5746,(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨Z2979,(R (R Z6475 u44 44) u92 92),Z2979,Z2979⟩⟩,⟨⟨Z486,Z3926,(R (R (R Z7649 u92 92) u98 98) u116 116),Z486⟩,⟨Z1349,(R Z4953 u87 87),Z1349,Z1349⟩,⟨Z2355,(R Z5990 u98 98),Z2355,Z2355⟩,⟨Z3191,(R Z6603 u104 104),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z656 79),Z4212,(R (R Z7759 u44 44) u98 98),(R u79 Z656 79)⟩,⟨Z1629,Z5178,Z1629,Z1629⟩,⟨(R u113 Z2531 113),Z6126,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3299 127),Z6720,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3595,(R Z7116 u92 92),(R u65 Z130 65)⟩,⟨(R u79 Z792 79),Z4648,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2029,(R (R Z5408 u22 22) u86 86),Z2029,Z2029⟩,⟨(R u63 Z2821 63),Z6288,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3771,(R Z7278 u44 44),(R u15 Z320 15)⟩,⟨(R Z1046 u22 22),Z4877,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2229,Z5828,Z2229,Z2229⟩,⟨(R u127 Z3050 127),Z6510,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4028,(R (R (R Z7679 u44 44) u92 92) u116 116),(R u15 Z517 15)⟩,⟨Z1411,Z5032,Z1411,Z1411⟩,⟨Z2384,(R Z6019 u116 116),Z2384,Z2384⟩,⟨(R Z3224 u122 122),(R (R Z6636 u44 44) u104 104),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z695,(R (R Z4266 u22 22) u86 86),(R Z7797 u104 104),Z695⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5206 u22 22) u86 86),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2548 49),(R Z6158 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3342,(R (R Z6824 u44 44) u92 92),Z3342,Z3342⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,(R Z6910 u104 104),(R u65 Z22 65)⟩,⟨(R u15 Z726 15),(R (R Z4305 u22 22) u86 86),(R Z7833 u44 44),(R u15 Z726 15)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u104 104),(R (R (R Z5320 u22 22) u86 86) u87 87),(R (R u100 (R Z1866 u98 98) 100) u104 104),(R (R u100 (R Z1866 u98 98) 100) u104 104)⟩,⟨Z2665,Z6199,Z2665,Z2665⟩⟩,⟨⟨(R u100 Z185 100),Z3651,(R (R Z7155 u104 104) u116 116),(R u100 Z185 100)⟩,⟨(R u90 Z910 90),Z4716,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2115,Z5595,Z2115,Z2115⟩,⟨(R u24 Z2875 24),Z6344,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3845,(R (R Z7431 u92 92) u116 116),(R (R Z403 u88 88) u104 104)⟩,⟨(R u24 Z1199 24),Z4908,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u100 Z2283 100),Z5857,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R Z3097 u44 44),(R (R Z6551 u44 44) u98 98),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z577,Z4104,Z7721,Z577⟩,⟨Z1495,Z5071,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6064 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),(R Z6669 u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,(R Z7002 u104 104),(R u1 Z41 1)⟩,⟨(R u79 Z747 79),Z4424,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1905 102),(R (R Z5355 u22 22) u86 86),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2731 113),Z6220,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3701,(R Z7185 u116 116),(R u65 Z233 65)⟩,⟨Z970,(R (R Z4752 u22 22) u86 86),Z970,Z970⟩,⟨Z2153,Z5659,Z2153,Z2153⟩,⟨(R u49 Z2932 49),(R Z6451 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3878,(R Z7629 u122 122),(R u65 Z452 65)⟩,⟨Z1287,Z4935,Z1287,Z1287⟩,⟨Z2327,(R Z5943 u116 116),Z2327,Z2327⟩,⟨(R u127 Z3152 127),Z6579,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z616 u92 92),Z4176,(R Z7744 u98 98),(R Z616 u92 92)⟩,⟨Z1542,Z5134,Z1542,Z1542⟩,⟨(R u49 Z2515 49),(R Z6098 u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3271 63),Z6695,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3560,(R Z7061 u104 104),(R u1 Z101 1)⟩,⟨(R u15 Z764 15),Z4508,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1984,(R (R Z5394 u22 22) u86 86),Z1984,Z1984⟩,⟨(R u102 Z2782 102),Z6252,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u102 Z286 102),Z3746,Z7246,(R u102 Z286 102)⟩,⟨Z986,(R (R Z4792 u22 22) u86 86),Z986,Z986⟩,⟨(R (R Z2188 u98 98) u122 122),Z5750,(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,⟨(R Z2990 u26 26),(R (R Z6482 u92 92) u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z492,Z3966,(R (R Z7655 u44 44) u92 92),Z492⟩,⟨Z1381,Z4986,Z1381,Z1381⟩,⟨Z2364,Z5995,Z2364,Z2364⟩,⟨Z3197,Z6615,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z660 79),Z4240,(R (R Z7766 u98 98) u116 116),(R u79 Z660 79)⟩,⟨(R Z1655 u92 92),Z5187,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2535 113),Z6135,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,(R Z6738 u98 98),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z158,Z3615,(R Z7127 u122 122),Z158⟩,⟨(R u49 (R u1 Z821 1) 49),Z4660,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2050,(R (R Z5412 u22 22) u86 86),Z2050,Z2050⟩,⟨Z2829,(R Z6304 u92 92),Z2829,Z2829⟩⟩,⟨⟨(R u79 Z341 79),Z3794,(R Z7290 u116 116),(R u79 Z341 79)⟩,⟨(R (R Z1071 u86 86) u87 87),Z4883,(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨Z2237,Z5834,Z2237,Z2237⟩,⟨(R u127 Z3061 127),(R Z6524 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4048,(R (R Z7685 u92 92) u116 116),(R u15 Z530 15)⟩,⟨(R Z1415 u26 26),Z5037,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u102 Z2388 102),(R Z6028 u122 122),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R Z3228 u122 122),(R (R Z6644 u104 104) u116 116),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z703,(R (R Z4271 u22 22) u86 86),Z7804,Z703⟩,⟨Z1765,Z5260,Z1765,Z1765⟩,⟨(R u113 Z2574 113),Z6164,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3357,(R Z6836 u116 116),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3378,(R Z6863 u104 104),(R u1 Z5 1)⟩,⟨Z711,(R (R Z4288 u22 22) u86 86),(R (R Z7818 u44 44) u104 104),Z711⟩,⟨(R Z1788 u36 36),Z5289,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2598 49),Z6174,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z173,Z3632,(R (R Z7132 u44 44) u98 98),Z173⟩,⟨(R u113 (R u65 Z853 65) 113),Z4678,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2083,(R (R Z5417 u22 22) u86 86),Z2083,Z2083⟩,⟨(R u127 Z2849 127),(R Z6312 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u24 Z356 24),Z3810,(R (R Z7340 u92 92) u116 116),(R u24 Z356 24)⟩,⟨(R u24 Z1132 24),Z4890,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R u100 Z2270 100),Z5840,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3073,(R Z6534 u98 98),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4059 u22 22) u86 86),(R Z7695 u98 98),(R u79 Z545 79)⟩,⟨Z1455,Z5043,Z1455,Z1455⟩,⟨Z2393,Z6035,Z2393,Z2393⟩,⟨(R u63 Z3237 63),(R Z6654 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3462,(R Z6971 u92 92),(R u65 Z28 65)⟩,⟨(R u15 Z733 15),(R (R Z4312 u22 22) u86 86),(R (R Z7846 u44 44) u116 116),(R u15 Z733 15)⟩,⟨Z1885,(R (R (R Z5325 u22 22) u86 86) u87 87),Z1885,Z1885⟩,⟨(R Z2672 u36 36),(R Z6206 u104 104),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u1 Z195 1),Z3668,(R Z7160 u116 116),(R u1 Z195 1)⟩,⟨Z936,Z4728,Z936,Z936⟩,⟨Z2131,Z5604,Z2131,Z2131⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6412 u98 98),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3858,Z7475,(R u1 Z411 1)⟩,⟨Z1235,Z4915,Z1235,Z1235⟩,⟨Z2295,Z5864,Z2295,Z2295⟩,⟨(R (R Z3122 u92 92) u116 116),(R (R Z6559 u98 98) u116 116),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R Z590 u44 44),Z4120,(R Z7729 u122 122),(R Z590 u44 44)⟩,⟨Z1503,(R (R Z5080 u22 22) u86 86),Z1503,Z1503⟩,⟨Z2478,Z6078,Z2478,Z2478⟩,⟨(R u127 Z3259 127),(R Z6676 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3521,(R (R Z7021 u104 104) u122 122),(R u65 Z62 65)⟩,⟨(R u79 Z752 79),Z4452,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1959 102),(R (R Z5362 u22 22) u86 86),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2744 113),Z6228,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z247,Z3718,(R (R Z7231 u92 92) u104 104),Z247⟩,⟨(R u24 Z975 24),(R (R Z4768 u22 22) u86 86),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z2158 u44 44),Z5707,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2958 113),(R Z6464 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z472,Z3883,(R Z7641 u92 92),Z472⟩,⟨(R (R u90 Z1335 90) u92 92),(R (R Z4944 u22 22) u86 86),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2345,Z5964,Z2345,Z2345⟩,⟨(R u127 Z3164 127),Z6588,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4190 u22 22) u86 86),(R (R (R Z7751 u98 98) u104 104) u116 116),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5167,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),Z6106,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),(R Z6704 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3579,(R Z7109 u92 92),(R u65 Z116 65)⟩,⟨(R u79 Z785 79),Z4548,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2001,(R (R Z5399 u22 22) u86 86),Z2001,Z2001⟩,⟨(R u102 Z2796 102),(R Z6268 u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3761,Z7261,(R u15 Z305 15)⟩,⟨Z999,(R (R Z4797 u22 22) u86 86),Z999,Z999⟩,⟨(R Z2211 u44 44),Z5820,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3025 63),(R Z6488 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z3987 u22 22) u86 86),(R (R (R Z7670 u92 92) u104 104) u116 116),(R u90 Z501 90)⟩,⟨Z1393,Z5007,Z1393,Z1393⟩,⟨(R u102 Z2376 102),Z6006,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3202,Z6624,Z3202,Z3202⟩⟩,⟨⟨Z684,(R (R (R Z4254 u22 22) u86 86) u87 87),(R Z7776 u104 104),Z684⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5195 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2541,(R Z6144 u104 104),Z2541,Z2541⟩,⟨Z3324,(R Z6752 u92 92),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3418,(R Z6881 u116 116),(R u1 Z9 1)⟩,⟨Z717,(R (R Z4298 u22 22) u86 86),(R (R Z7823 u44 44) u104 104),Z717⟩,⟨(R u100 Z1798 100),Z5308,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2634 113),(R Z6186 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3639,Z7139,(R u100 Z177 100)⟩,⟨(R (R Z885 u22 22) u26 26),Z4692,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2104,(R Z5460 u87 87),Z2104,Z2104⟩,⟨Z2862,Z6326,Z2862,Z2862⟩⟩,⟨⟨(R u24 Z372 24),Z3817,(R (R Z7355 u98 98) u104 104),(R u24 Z372 24)⟩,⟨Z1155,Z4897,Z1155,Z1155⟩,⟨Z2275,Z5846,Z2275,Z2275⟩,⟨Z3084,(R Z6539 u98 98),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z556 79),Z4076,(R Z7711 u122 122),(R u79 Z556 79)⟩,⟨Z1470,Z5048,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6042,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),Z6659,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,(R (R Z6977 u44 44) u92 92),(R u65 Z34 65)⟩,⟨(R u15 Z738 15),(R Z4340 u87 87),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1893 u38 38),(R (R Z5344 u22 22) u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2707 49),Z6211,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3689,(R (R Z7166 u44 44) u122 122),(R u1 Z207 1)⟩,⟨Z951,Z4738,Z951,Z951⟩,⟨Z2136,Z5635,Z2136,Z2136⟩,⟨Z2912,Z6428,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z434 65),Z3864,(R (R Z7573 u44 44) u92 92),(R u65 Z434 65)⟩,⟨(R u90 Z1262 90),Z4919,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2312,Z5870,Z2312,Z2312⟩,⟨(R u63 Z3126 63),(R Z6564 u98 98),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z602,(R Z4132 u87 87),(R Z7735 u98 98),Z602⟩,⟨(R u90 Z1527 90),(R (R Z5084 u22 22) u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2502 u104 104),(R Z6084 u44 44),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3264,(R (R Z6680 u44 44) u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3540,(R Z7036 u122 122),(R u65 Z67 65)⟩,⟨(R u79 Z757 79),Z4468,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R Z5368 u22 22) u86 86),(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨Z2764,Z6234,Z2764,Z2764⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3733,(R (R Z7235 u92 92) u116 116),(R (R Z271 u22 22) u38 38)⟩,⟨Z979,Z4781,Z979,Z979⟩,⟨Z2166,Z5738,Z2166,Z2166⟩,⟨Z2971,(R Z6472 u92 92),Z2971,Z2971⟩⟩,⟨⟨(R Z483 u26 26),Z3902,(R (R Z7646 u92 92) u98 98),(R Z483 u26 26)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),(R (R Z4949 u22 22) u86 86),(R (R (R u90 Z1340 90) u92 92) u122 122),(R (R (R u90 Z1340 90) u92 92) u122 122)⟩,⟨Z2351,(R Z5982 u92 92),Z2351,Z2351⟩,⟨Z3177,(R Z6597 u122 122),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z646 79),(R Z4196 u87 87),(R Z7755 u98 98),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5173,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),Z6120,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3296 127),(R Z6710 u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3587,(R (R Z7113 u44 44) u92 92),(R u65 Z127 65)⟩,⟨(R u79 Z789 79),Z4636,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2025 u104 104),(R (R Z5404 u22 22) u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2814 63),(R Z6282 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3765,(R (R Z7275 u104 104) u116 116),(R u15 Z315 15)⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),Z4836,(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨Z2219,Z5825,Z2219,Z2219⟩,⟨(R u63 Z3037 63),(R Z6496 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z507,Z4004,(R (R Z7675 u92 92) u116 116),Z507⟩,⟨Z1402,Z5029,Z1402,Z1402⟩,⟨Z2381,Z6015,Z2381,Z2381⟩,⟨Z3217,(R Z6631 u104 104),Z3217,Z3217⟩⟩,⟨⟨Z692,(R (R Z4262 u22 22) u86 86),(R Z7786 u122 122),Z692⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5201 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2545 49),(R Z6152 u44 44),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3328,(R Z6776 u116 116),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,(R Z6894 u104 104),(R u65 Z19 65)⟩,⟨Z721,(R (R Z4302 u22 22) u86 86),(R (R Z7829 u104 104) u122 122),Z721⟩,⟨Z1817,(R (R (R Z5315 u22 22) u86 86) u87 87),Z1817,Z1817⟩,⟨Z2652,(R Z6195 u98 98),Z2652,Z2652⟩⟩,⟨⟨(R u100 Z182 100),Z3645,(R Z7151 u122 122),(R u100 Z182 100)⟩,⟨(R (R Z889 u22 22) u26 26),Z4708,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2110,(R Z5503 u87 87),Z2110,Z2110⟩,⟨Z2871,(R Z6338 u116 116),Z2871,Z2871⟩⟩,⟨⟨(R Z400 u88 88),Z3830,(R (R Z7391 u44 44) u122 122),(R Z400 u88 88)⟩,⟨(R u24 Z1190 24),Z4901,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2280,Z5854,Z2280,Z2280⟩,⟨(R Z3094 u44 44),(R (R Z6544 u98 98) u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z568,Z4098,(R (R Z7715 u104 104) u116 116),Z568⟩,⟨Z1481,Z5053,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6060,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3251 127),(R Z6664 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,(R Z6992 u98 98),(R u1 Z38 1)⟩,⟨(R u79 Z744 79),(R Z4356 u87 87),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1899 102),(R (R Z5350 u22 22) u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2718 49),(R Z6216 u44 44),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3694,(R Z7172 u122 122),(R u65 Z226 65)⟩,⟨(R Z966 u87 87),Z4747,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2144,Z5648,Z2144,Z2144⟩,⟨(R u49 Z2926 49),(R Z6447 u122 122),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3874,(R (R Z7613 u44 44) u104 104),(R u65 Z447 65)⟩,⟨(R u90 Z1268 90),Z4926,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2318,Z5918,Z2318,Z2318⟩,⟨(R u63 Z3138 63),Z6571,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z613,Z4164,(R (R Z7741 u98 98) u104 104),Z613⟩,⟨Z1536,Z5116,Z1536,Z1536⟩,⟨(R u49 Z2509 49),(R Z6092 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3268 63),(R (R Z6688 u44 44) u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3555,(R Z7050 u116 116),(R u1 Z91 1)⟩,⟨(R u15 Z761 15),Z4496,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1978,(R (R Z5372 u22 22) u86 86),Z1978,Z1978⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6246 u92 92),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z277 102),Z3741,Z7240,(R u102 Z277 102)⟩,⟨(R u24 Z983 24),(R (R Z4787 u22 22) u86 86),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z2184 u98 98),Z5747,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2982,(R (R Z6476 u44 44) u92 92),Z2982,Z2982⟩⟩,⟨⟨(R u90 Z488 90),Z3946,(R (R Z7650 u92 92) u98 98),(R u90 Z488 90)⟩,⟨Z1363,(R Z4955 u87 87),Z1363,Z1363⟩,⟨Z2358,(R Z5991 u98 98),Z2358,Z2358⟩,⟨Z3194,Z6607,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z657 79),Z4224,(R (R (R Z7760 u44 44) u98 98) u116 116),(R u79 Z657 79)⟩,⟨Z1648,Z5183,Z1648,Z1648⟩,⟨(R u113 Z2532 113),Z6128,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3300 127),(R Z6724 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z141,Z3596,(R (R Z7117 u92 92) u122 122),Z141⟩,⟨(R u79 Z793 79),Z4652,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2038,(R (R Z5409 u22 22) u86 86),Z2038,Z2038⟩,⟨(R u63 Z2823 63),(R Z6290 u122 122),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3773,(R Z7280 u116 116),(R u79 Z328 79)⟩,⟨(R Z1048 u22 22),Z4880,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2230,Z5830,Z2230,Z2230⟩,⟨(R u127 Z3051 127),(R Z6516 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4032,(R (R Z7680 u44 44) u92 92),(R u15 Z518 15)⟩,⟨Z1412,Z5034,Z1412,Z1412⟩,⟨(R u102 Z2385 102),(R Z6020 u116 116),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R Z3225 u122 122),(R Z6639 u104 104),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z696,(R (R Z4268 u22 22) u86 86),(R (R Z7798 u44 44) u104 104),Z696⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5207 u22 22) u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2549 49),(R Z6159 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,(R (R Z6826 u92 92) u116 116),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,(R Z6912 u44 44),(R u65 Z23 65)⟩,⟨(R u15 Z727 15),(R (R Z4306 u22 22) u86 86),(R (R Z7836 u44 44) u122 122),(R u15 Z727 15)⟩,⟨(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116),(R (R (R Z5321 u22 22) u86 86) u87 87),(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116)⟩,⟨(R Z2668 u36 36),Z6200,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u100 Z186 100),Z3661,(R Z7156 u104 104),(R u100 Z186 100)⟩,⟨(R Z913 u86 86),Z4718,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2116,Z5596,Z2116,Z2116⟩,⟨(R u24 Z2878 24),(R Z6346 u122 122),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3847,(R Z7432 u92 92),(R (R Z404 u88 88) u104 104)⟩,⟨(R u24 Z1200 24),Z4909,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u100 Z2285 100),Z5858,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R Z6552 u44 44) u98 98),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z579,Z4106,(R Z7722 u122 122),Z579⟩,⟨Z1496,(R (R (R Z5073 u22 22) u86 86) u87 87),Z1496,Z1496⟩,⟨Z2454,Z6067,Z2454,Z2454⟩,⟨(R u127 Z3255 127),(R Z6670 u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,Z7010,(R u1 Z42 1)⟩,⟨(R u79 Z748 79),Z4428,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1906 102),(R (R Z5356 u22 22) u86 86),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2732 113),(R Z6222 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3703,Z7191,(R u65 Z237 65)⟩,⟨(R u24 Z971 24),Z4757,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2154,Z5661,Z2154,Z2154⟩,⟨(R u113 Z2952 113),(R Z6452 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z455,Z3879,(R Z7630 u116 116),Z455⟩,⟨(R u90 Z1319 90),(R (R (R Z4937 u22 22) u86 86) u87 87),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2328,Z5955,Z2328,Z2328⟩,⟨(R u127 Z3153 127),Z6580,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z617 u92 92),Z4180,(R (R Z7747 u98 98) u122 122),(R Z617 u92 92)⟩,⟨(R u90 Z1545 90),Z5143,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2518 49),(R Z6099 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),Z6696,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3561,(R Z7067 u122 122),(R u1 Z103 1)⟩,⟨(R u15 Z765 15),Z4512,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1989,(R (R Z5395 u22 22) u86 86),Z1989,Z1989⟩,⟨(R u102 Z2787 102),(R Z6254 u98 98),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 Z288 102),Z3756,(R Z7247 u122 122),(R u102 Z288 102)⟩,⟨(R u24 Z987 24),(R (R Z4793 u22 22) u86 86),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2189,Z5751,Z2189,Z2189⟩,⟨Z3018,(R (R Z6483 u92 92) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u90 Z495 90),Z3976,(R (R Z7662 u44 44) u92 92),(R u90 Z495 90)⟩,⟨(R Z1388 u92 92),Z4987,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2367,Z5996,Z2367,Z2367⟩,⟨Z3198,Z6616,Z3198,Z3198⟩⟩,⟨⟨Z671,Z4244,(R (R (R Z7767 u98 98) u116 116) u122 122),Z671⟩,⟨(R Z1656 u88 88),Z5188,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2536 113),Z6136,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3319,Z6742,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3616,(R Z7128 u98 98),(R Z163 u36 36)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4661,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5413 u22 22) u86 86),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2834 127),Z6306,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3795,(R Z7292 u122 122),(R u79 Z344 79)⟩,⟨(R (R Z1072 u86 86) u87 87),Z4884,(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨Z2238,Z5835,Z2238,Z2238⟩,⟨(R u127 Z3062 127),Z6526,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4052,(R (R (R Z7686 u92 92) u116 116) u122 122),(R u15 Z531 15)⟩,⟨(R Z1420 u26 26),Z5038,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u102 Z2389 102),Z6030,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R Z3229 u122 122),(R Z6647 u104 104),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z704,(R (R Z4272 u22 22) u86 86),(R Z7807 u122 122),Z704⟩,⟨Z1782,Z5264,Z1782,Z1782⟩,⟨(R (R (R Z2593 u98 98) u116 116) u122 122),(R Z6167 u122 122),(R (R (R Z2593 u98 98) u116 116) u122 122),(R (R (R Z2593 u98 98) u116 116) u122 122)⟩,⟨Z3359,Z6837,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3380,(R (R Z6866 u104 104) u116 116),(R u1 Z6 1)⟩,⟨Z714,(R (R Z4292 u22 22) u86 86),(R Z7819 u104 104),Z714⟩,⟨(R Z1789 u36 36),Z5290,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2610 49),Z6176,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3633,(R Z7133 u98 98),(R u100 Z174 100)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4680,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2084,(R Z5432 u87 87),Z2084,Z2084⟩,⟨(R Z2855 u87 87),Z6316,(R Z2855 u87 87),(R Z2855 u87 87)⟩⟩,⟨⟨(R u24 Z365 24),Z3811,(R Z7341 u92 92),(R u24 Z365 24)⟩,⟨(R u24 Z1135 24),Z4891,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2272,Z5843,Z2272,Z2272⟩,⟨Z3075,(R Z6535 u98 98),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4060 u22 22) u86 86),(R (R Z7696 u98 98) u122 122),(R u79 Z550 79)⟩,⟨Z1456,Z5044,Z1456,Z1456⟩,⟨(R u102 Z2394 102),Z6036,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3238 63),(R Z6655 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3463,(R (R Z6972 u92 92) u98 98),(R u65 Z30 65)⟩,⟨(R u15 Z734 15),(R Z4320 u87 87),(R (R (R Z7847 u44 44) u116 116) u122 122),(R u15 Z734 15)⟩,⟨Z1886,(R (R (R Z5326 u22 22) u86 86) u87 87),Z1886,Z1886⟩,⟨(R Z2673 u36 36),(R Z6207 u104 104),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u1 Z200 1),Z3680,(R Z7162 u122 122),(R u1 Z200 1)⟩,⟨Z939,Z4731,Z939,Z939⟩,⟨Z2133,Z5605,Z2133,Z2133⟩,⟨(R (R Z2909 u88 88) u104 104),Z6416,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z414 1),Z3860,(R (R Z7480 u44 44) u116 116),(R u1 Z414 1)⟩,⟨(R Z1256 u26 26),Z4916,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2300,Z5865,Z2300,Z2300⟩,⟨(R (R (R Z3123 u92 92) u116 116) u122 122),(R (R Z6560 u98 98) u116 116),(R (R (R Z3123 u92 92) u116 116) u122 122),(R (R (R Z3123 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R Z591 u44 44),Z4124,(R Z7730 u116 116),(R Z591 u44 44)⟩,⟨Z1504,(R (R Z5081 u22 22) u86 86),Z1504,Z1504⟩,⟨(R Z2479 u44 44),Z6079,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3260 127),(R (R Z6677 u44 44) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3524,(R Z7026 u122 122),(R u65 Z63 65)⟩,⟨(R u79 Z753 79),Z4456,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1960 102),(R (R Z5365 u22 22) u86 86),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2745 113),(R Z6230 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z249,Z3719,(R Z7232 u92 92),Z249⟩,⟨(R u24 Z976 24),Z4773,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z2159 u44 44),Z5726,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2961 u122 122),(R (R Z6467 u92 92) u104 104),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R Z480 u26 26),Z3884,(R (R Z7642 u92 92) u122 122),(R Z480 u26 26)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u122 122),(R (R Z4945 u22 22) u86 86),(R (R (R u90 Z1336 90) u92 92) u122 122),(R (R (R u90 Z1336 90) u92 92) u122 122)⟩,⟨Z2347,Z5966,Z2347,Z2347⟩,⟨(R u127 Z3165 127),(R Z6591 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4191 u22 22) u86 86),(R (R Z7752 u98 98) u104 104),(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5168,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),Z6108,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3293 127),(R (R Z6706 u116 116) u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3581,(R Z7110 u92 92),(R u65 Z117 65)⟩,⟨(R u79 Z786 79),Z4624,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2002,(R (R Z5400 u22 22) u86 86),Z2002,Z2002⟩,⟨(R Z2801 u86 86),Z6272,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z308 15),Z3762,(R Z7264 u122 122),(R u15 Z308 15)⟩,⟨(R (R Z1017 u88 88) u92 92),(R (R Z4798 u22 22) u86 86),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R Z2212 u44 44),Z5822,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3030 63),(R (R Z6490 u92 92) u122 122),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z3988 u22 22) u86 86),(R (R Z7671 u92 92) u104 104),(R u90 Z502 90)⟩,⟨Z1399,Z5008,Z1399,Z1399⟩,⟨Z2377,Z6008,Z2377,Z2377⟩,⟨Z3203,(R Z6625 u122 122),Z3203,Z3203⟩⟩,⟨⟨Z688,(R (R (R Z4255 u22 22) u86 86) u87 87),(R (R Z7781 u104 104) u122 122),Z688⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5196 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2542 49),Z6147,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,(R Z6761 u116 116),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3420,Z6884,(R u1 Z10 1)⟩,⟨Z718,(R (R Z4299 u22 22) u86 86),(R (R (R Z7824 u44 44) u104 104) u116 116),Z718⟩,⟨(R u100 Z1799 100),Z5310,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2635 113),(R Z6188 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z179,Z3641,(R Z7144 u122 122),Z179⟩,⟨(R (R Z886 u22 22) u26 26),Z4696,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2107,(R Z5462 u87 87),Z2107,Z2107⟩,⟨Z2865,Z6328,Z2865,Z2865⟩⟩,⟨⟨(R u24 Z373 24),Z3820,(R (R Z7378 u44 44) u104 104),(R u24 Z373 24)⟩,⟨(R u24 Z1187 24),Z4898,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u100 Z2276 100),Z5848,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3086,(R Z6540 u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z557 79),Z4080,(R Z7712 u104 104),(R u79 Z557 79)⟩,⟨Z1471,Z5049,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6054 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),Z6660,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z35,Z3488,(R (R Z6979 u92 92) u116 116),Z35⟩,⟨(R u15 Z741 15),(R Z4344 u87 87),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1894 u38 38),(R (R Z5345 u22 22) u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2712 49),Z6212,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3690,(R Z7169 u122 122),(R u1 Z213 1)⟩,⟨Z952,Z4740,Z952,Z952⟩,⟨Z2141,Z5640,Z2141,Z2141⟩,⟨(R u49 Z2917 49),Z6436,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3866,(R (R Z7575 u92 92) u116 116),(R u65 Z437 65)⟩,⟨(R u90 Z1264 90),Z4920,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2313,Z5871,Z2313,Z2313⟩,⟨(R u63 Z3127 63),(R (R Z6566 u98 98) u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z604,Z4140,(R (R Z7736 u44 44) u98 98),Z604⟩,⟨Z1530,(R (R Z5085 u22 22) u86 86),Z1530,Z1530⟩,⟨Z2503,Z6087,Z2503,Z2503⟩,⟨(R u63 Z3265 63),(R Z6683 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3545,(R Z7041 u92 92),(R u65 Z69 65)⟩,⟨Z758,Z4484,Z758,Z758⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R Z5369 u22 22) u86 86),(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R Z2774 u38 38),Z6236,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3735,(R Z7236 u92 92),(R (R Z272 u22 22) u38 38)⟩,⟨Z980,Z4782,Z980,Z980⟩,⟨Z2169,Z5743,Z2169,Z2169⟩,⟨Z2976,(R (R Z6473 u44 44) u92 92),Z2976,Z2976⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z3910 u22 22) u86 86),(R (R (R Z7647 u44 44) u92 92) u98 98),(R Z484 u26 26)⟩,⟨Z1341,(R (R Z4950 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2352,(R Z5984 u92 92),Z2352,Z2352⟩,⟨Z3182,(R Z6599 u122 122),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z647 79),Z4204,(R (R Z7756 u98 98) u116 116),(R u79 Z647 79)⟩,⟨Z1606,Z5174,Z1606,Z1606⟩,⟨(R u113 Z2529 113),(R Z6122 u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3297 127),(R Z6712 u122 122),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,(R Z7114 u92 92),(R u65 Z128 65)⟩,⟨(R u79 Z790 79),Z4637,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2027 u104 104),(R (R Z5405 u22 22) u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2815 63),(R Z6284 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3767,(R Z7276 u104 104),(R u15 Z317 15)⟩,⟨(R (R (R Z1022 u88 88) u92 92) u116 116),Z4855,(R (R (R Z1022 u88 88) u92 92) u116 116),(R (R (R Z1022 u88 88) u92 92) u116 116)⟩,⟨Z2223,Z5826,Z2223,Z2223⟩,⟨(R u127 Z3045 127),(R Z6507 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z512,Z4020,(R (R Z7677 u92 92) u122 122),Z512⟩,⟨Z1403,Z5030,Z1403,Z1403⟩,⟨(R u102 Z2382 102),Z6016,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3218,(R Z6632 u104 104),Z3218,Z3218⟩⟩,⟨⟨Z693,(R (R Z4263 u22 22) u86 86),(R (R Z7790 u44 44) u122 122),Z693⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5204 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2546 49),Z6155,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3331,(R Z6818 u92 92),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3437,(R Z6907 u98 98),(R u65 Z20 65)⟩,⟨Z722,(R (R Z4303 u22 22) u86 86),(R (R (R Z7831 u104 104) u116 116) u122 122),Z722⟩,⟨(R u100 Z1853 100),(R (R (R Z5316 u22 22) u86 86) u87 87),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2656,(R Z6196 u98 98),Z2656,Z2656⟩⟩,⟨⟨(R u100 Z183 100),Z3647,(R Z7152 u104 104),(R u100 Z183 100)⟩,⟨(R u90 Z904 90),Z4712,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2112,(R Z5506 u87 87),Z2112,Z2112⟩,⟨(R u24 Z2872 24),(R Z6340 u116 116),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R Z401 u104 104),Z3842,(R Z7397 u122 122),(R Z401 u104 104)⟩,⟨(R u24 Z1191 24),Z4902,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2281,Z5855,Z2281,Z2281⟩,⟨(R Z3095 u44 44),(R Z6547 u98 98),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z573,Z4100,(R Z7716 u104 104),Z573⟩,⟨Z1482,Z5054,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6062 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),Z6667,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,(R (R Z6994 u98 98) u104 104),(R u1 Z39 1)⟩,⟨(R u79 Z745 79),(R Z4360 u87 87),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1900 102),(R (R Z5351 u22 22) u86 86),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2719 49),Z6218,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3697,(R Z7176 u92 92),(R u65 Z227 65)⟩,⟨Z967,Z4749,Z967,Z967⟩,⟨Z2145,Z5650,Z2145,Z2145⟩,⟨(R u49 Z2929 49),(R Z6448 u122 122),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3875,(R (R Z7624 u44 44) u116 116),(R u65 Z449 65)⟩,⟨Z1273,Z4932,Z1273,Z1273⟩,⟨Z2319,(R Z5926 u104 104),Z2319,Z2319⟩,⟨(R u63 Z3140 63),Z6572,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z614 u92 92),Z4168,(R Z7742 u98 98),(R Z614 u92 92)⟩,⟨(R u90 Z1538 90),Z5124,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2510 49),Z6094,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),(R Z6691 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3557,(R Z7052 u122 122),(R u1 Z92 1)⟩,⟨(R u15 Z762 15),Z4500,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1980,(R (R Z5390 u22 22) u86 86),Z1980,Z1980⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6248 u92 92),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z282 102),Z3742,(R Z7241 u104 104),(R u102 Z282 102)⟩,⟨Z984,(R (R Z4788 u22 22) u86 86),Z984,Z984⟩,⟨(R (R Z2186 u98 98) u122 122),Z5748,(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z2986,(R Z6480 u92 92),Z2986,Z2986⟩⟩,⟨⟨Z489,Z3954,(R (R (R Z7651 u92 92) u98 98) u122 122),Z489⟩,⟨Z1364,Z4980,Z1364,Z1364⟩,⟨Z2360,(R Z5992 u98 98),Z2360,Z2360⟩,⟨Z3195,Z6608,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z658 79),Z4228,(R (R (R Z7762 u44 44) u98 98) u122 122),(R u79 Z658 79)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5185,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2533 113),(R Z6131 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3316,(R Z6728 u116 116),Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z146,Z3613,(R Z7121 u104 104),Z146⟩,⟨(R u79 Z794 79),Z4656,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2039,(R (R Z5410 u22 22) u86 86),Z2039,Z2039⟩,⟨(R u63 Z2824 63),(R Z6292 u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3774,(R (R Z7284 u44 44) u116 116),(R u79 Z331 79)⟩,⟨Z1069,Z4881,Z1069,Z1069⟩,⟨Z2235,Z5831,Z2235,Z2235⟩,⟨(R u127 Z3056 127),Z6520,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4036,(R (R (R Z7681 u44 44) u92 92) u122 122),(R u15 Z519 15)⟩,⟨Z1413,Z5035,Z1413,Z1413⟩,⟨Z2386,(R Z6026 u122 122),Z2386,Z2386⟩,⟨(R Z3226 u122 122),(R Z6640 u104 104),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z697,(R (R Z4269 u22 22) u86 86),(R (R Z7802 u104 104) u122 122),Z697⟩,⟨(R Z1736 u36 36),Z5236,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2550 49),(R Z6160 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3353,(R Z6827 u92 92),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,(R Z6914 u116 116),(R u65 Z24 65)⟩,⟨(R u15 Z730 15),(R (R Z4307 u22 22) u86 86),(R Z7839 u122 122),(R u15 Z730 15)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u116 116),(R (R (R Z5322 u22 22) u86 86) u87 87),(R (R u100 (R Z1868 u98 98) 100) u116 116),(R (R u100 (R Z1868 u98 98) 100) u116 116)⟩,⟨Z2669,Z6202,Z2669,Z2669⟩⟩,⟨⟨(R u100 Z187 100),Z3663,(R (R Z7157 u104 104) u122 122),(R u100 Z187 100)⟩,⟨Z917,Z4720,Z917,Z917⟩,⟨Z2121,Z5600,Z2121,Z2121⟩,⟨Z2880,(R Z6348 u122 122),Z2880,Z2880⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3848,(R Z7441 u116 116),(R (R Z405 u88 88) u104 104)⟩,⟨(R u24 Z1201 24),Z4910,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u100 Z2286 100),Z5859,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u122 122),(R Z6555 u98 98),(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R (R Z3119 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R Z587 u44 44),Z4108,(R (R Z7724 u44 44) u116 116),(R Z587 u44 44)⟩,⟨Z1497,(R (R Z5075 u22 22) u86 86),Z1497,Z1497⟩,⟨(R Z2475 u44 44),Z6068,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3256 127),(R Z6671 u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,(R Z7016 u104 104),(R u1 Z43 1)⟩,⟨(R u79 Z749 79),Z4440,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1913,(R (R Z5359 u22 22) u86 86),Z1913,Z1913⟩,⟨(R u113 Z2733 113),(R Z6223 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3708,(R Z7197 u44 44),(R u65 Z238 65)⟩,⟨Z972,Z4760,Z972,Z972⟩,⟨Z2155,Z5683,Z2155,Z2155⟩,⟨(R u113 Z2953 113),(R (R Z6454 u92 92) u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z459,Z3880,(R (R Z7633 u92 92) u98 98),Z459⟩,⟨(R u90 Z1320 90),(R (R Z4939 u22 22) u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2342,Z5956,Z2342,Z2342⟩,⟨(R u127 Z3154 127),(R Z6583 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z618,Z4184,(R (R Z7748 u98 98) u104 104),Z618⟩,⟨(R Z1550 u86 86),Z5144,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2519 49),(R Z6100 u122 122),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3273 63),(R Z6698 u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,(R Z7070 u92 92),(R u1 Z104 1)⟩,⟨(R u15 Z766 15),Z4524,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1990,(R (R Z5396 u22 22) u86 86),Z1990,Z1990⟩,⟨Z2790,(R Z6256 u98 98),Z2790,Z2790⟩⟩,⟨⟨(R u102 Z291 102),Z3758,(R (R Z7250 u98 98) u104 104),(R u102 Z291 102)⟩,⟨(R u24 Z988 24),(R (R Z4794 u22 22) u86 86),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2203,Z5817,Z2203,Z2203⟩,⟨(R u63 Z3019 63),(R (R Z6484 u92 92) u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u90 Z497 90),Z3980,(R (R Z7666 u92 92) u122 122),(R u90 Z497 90)⟩,⟨(R Z1389 u92 92),Z4988,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2369 u38 38),Z5999,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3199,(R Z6619 u116 116),Z3199,Z3199⟩⟩,⟨⟨Z677,Z4248,(R (R Z7768 u98 98) u122 122),Z677⟩,⟨(R (R Z1657 u88 88) u92 92),Z5189,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2537 113),Z6139,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,(R Z6745 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3618,(R Z7129 u98 98),(R Z164 u36 36)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4664,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5414 u22 22) u86 86),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2837 127),Z6308,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z349 u87 87),Z3797,(R Z7332 u92 92),(R Z349 u87 87)⟩,⟨(R Z1074 u86 86),Z4885,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2240,Z5836,Z2240,Z2240⟩,⟨(R u127 Z3063 127),Z6528,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4056,(R (R Z7687 u92 92) u122 122),(R u79 Z539 79)⟩,⟨Z1447,Z5039,Z1447,Z1447⟩,⟨Z2390,Z6031,Z2390,Z2390⟩,⟨(R u63 Z3232 63),(R Z6648 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z708,(R (R Z4282 u22 22) u86 86),(R (R Z7809 u44 44) u116 116),Z708⟩,⟨Z1785,Z5265,Z1785,Z1785⟩,⟨Z2594,(R Z6168 u122 122),Z2594,Z2594⟩,⟨Z3372,(R (R Z6841 u98 98) u104 104),Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34117 ok34117)
